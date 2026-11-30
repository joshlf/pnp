/-
Copyright (c) 2026 Formal P vs NP Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import PNP.VTC0PKTReflectionAdequacy
import PNP.VTC0ToTC0FregeTranslation

/-!
# Proof of `VTC⁰ ⊢ RFN_d(PKT)` and Reflection-Driven `TC⁰`-Frege `p`-Simulation (Cook–Nguyen Ch. X)

This module proves the constant-depth `TC⁰`-Frege (`PKT`) reflection principle inside `VTC⁰`
(`vtc0_proves_pkt_reflection`) and derives Cook–Nguyen's propositional reflection-to-simulation
bridge (`vtc0_rfn_implies_pkt_p_simulates` and `tc0_frege_self_reflection`):

- **Section 3 (Proof inside `VTC⁰`):** Using `NUMONES` (`numOnesAx`) and `Σ^B_0`-comprehension
  (`comp`) bottom-up across circuit depths `ℓ = 0, ..., d`, `VTC⁰` constructs the truth table of all
  subformulas (`Var`, `C0`, `C1`, `Neg`, `And`, `Or`, and `Th_k` evaluated via prefix `NUMONES`
  bit-vector addition) and proves by bounded `Σ^B_0`-induction over steps `t < vM` that every
  derived sequent contains a satisfied literal, contradicting the final empty sequent.
- **Section 4 (Propositional Compilation & `p`-Simulation):** Translating `vtc0_proves_pkt_reflection d`
  via `vtc0_proof_translates_to_poly_pkt_env`, folding constant proof-code bits (`pkt_eval_const_sigmaB0`),
  and deriving `pktSatCNF` from `cnf` hypotheses (`pktSatCNF_derives_from_cnf`) turns any `VTC⁰`
  reflection certificate into a polynomial-size constant-depth `PKT` refutation.
-/

namespace PNP.VTC0PKTReflection

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith
open PNP.TC0Frege
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem)
open PNP.BussFregePHP (PSimulates cnfSize)
open PNP.VTC0ToTC0FregeTranslation

/-! ### Section 3A: Foundational `V0ExtProof` & `VTC0Proof` Combinators -/

/-- Local list-membership automation matching `VTC0PKTBitVecCore`. -/
private theorem v0mem_nil' {l : List SigmaB0Form} : ∀ φ ∈ ([] : List SigmaB0Form), φ ∈ l :=
  fun _ h => nomatch h

private theorem v0mem_cons' {a : SigmaB0Form} {l₁ l₂ : List SigmaB0Form} (ha : a ∈ l₂)
    (hl : ∀ x ∈ l₁, x ∈ l₂) : ∀ x ∈ (a :: l₁), x ∈ l₂ :=
  fun _ h => match h with | .head _ => ha | .tail _ h' => hl _ h'

private theorem v0InHead' {a : SigmaB0Form} {l : List SigmaB0Form} : a ∈ a :: l := .head l
private theorem v0InTail' {x b : SigmaB0Form} {l : List SigmaB0Form} (h : x ∈ l) : x ∈ b :: l := .tail b h

local macro "v0step" : tactic => `(tactic| (first
  | with_reducible rfl
  | with_reducible_and_instances exact v0InHead'
  | assumption
  | refine v0InTail' ?_))
local macro "v0lhs1" : tactic => `(tactic| first | exact v0mem_nil' | refine v0mem_cons' ?_ ?_)
local macro "v0lhs5" : tactic => `(tactic| (
  all_goals try v0lhs1; all_goals try v0lhs1; all_goals try v0lhs1
  all_goals try v0lhs1; all_goals try v0lhs1))
local macro "v0step6" : tactic => `(tactic| (
  all_goals try v0step; all_goals try v0step; all_goals try v0step
  all_goals try v0step; all_goals try v0step; all_goals try v0step))

-- Compact tactic discharging `V0ExtProof` subset and membership obligations.
local macro "v0r" : tactic => `(tactic| (
  dsimp (config := { zetaDelta := true, failIfUnchanged := false }) only [
    List.map, List.cons_append, List.nil_append,
    PropSchema.toSigmaB0, PropSchema.iff, PropSchema.imp, PropSchema.xorS,
    PropSchema.majS, v0EnvOf, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.getElem?_nil, Option.getD_some, Option.getD_none, SigmaB0Form.isArithAtom,
    SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.xorForm, majForm, mem2D, mem3D,
    rowBV_bitAt, zeroBV_bitAt, oneBV_bitAt, negBV_bitAt, binSumBV_bitAt]
  v0lhs5; v0lhs5; v0lhs5; v0lhs5; v0lhs5; v0lhs5
  all_goals (try intro _ _)
  v0step6; v0step6; v0step6; v0step6; v0step6))

/-- Checks whether numeric variable `v` appears in `NumTerm`. -/
def numTermHasVar (v : Nat) : NumTerm → Bool
  | .var x => decide (x = v)
  | .zero | .one | .len _ => false
  | .add a b | .mul a b => numTermHasVar v a || numTermHasVar v b

/-- Semantic invariance when a numeric variable does not appear in a `NumTerm`. -/
private theorem evalSub_numTerm_substNum (x : Nat) (s : NumTerm) (s₁ s₂ : Nat → NumTerm)
    (hsx : ∀ ρ L, evalSub s₁ ρ L (.var x) = evalSub s₂ ρ L s)
    (hoth : ∀ y ≠ x, ∀ ρ L, evalSub s₁ ρ L (.var y) = evalSub s₂ ρ L (.var y)) :
    ∀ (t : NumTerm) (ρ L : Nat → Nat),
      evalSub s₁ ρ L t = evalSub s₂ ρ L (t.substNum x s)
  | .var y, ρ, L => by
      dsimp only [NumTerm.substNum]
      by_cases hy : y = x
      · subst hy; simp [hsx ρ L]
      · simp [hy, hoth y hy ρ L]
  | .zero, _, _ | .one, _, _ | .len _, _, _ => rfl
  | .add a b, ρ, L =>
      congrArg₂ (· + ·)
        (evalSub_numTerm_substNum x s s₁ s₂ hsx hoth a ρ L)
        (evalSub_numTerm_substNum x s s₁ s₂ hsx hoth b ρ L)
  | .mul a b, ρ, L =>
      congrArg₂ (· * ·)
        (evalSub_numTerm_substNum x s s₁ s₂ hsx hoth a ρ L)
        (evalSub_numTerm_substNum x s s₁ s₂ hsx hoth b ρ L)

private theorem or_eq_false_pair {a b : Bool} (h : (a || b) = false) : a = false ∧ b = false := by
  cases a <;> cases b <;> simp at h ⊢

private theorem evalSub_updateEnv_same_subst (s : NumTerm) (y : Nat) (hny : numTermHasVar y s = false)
    (s₂ : Nat → NumTerm) (st : NumTerm) (ρ L : Nat → Nat) :
    evalSub (updateEnv s₂ y st) ρ L s = evalSub s₂ ρ L s := by
  induction s with
  | var w =>
      dsimp only [numTermHasVar] at hny
      have hne : w ≠ y := decide_eq_false_iff_not.mp hny
      dsimp only [evalSub, NumTerm.evalLen]
      exact congrArg (fun t => t.evalLen ρ L) (updateEnv_ne s₂ st hne)
  | zero | one | len _ => rfl
  | add a b iha ihb =>
      dsimp only [numTermHasVar] at hny
      have hp := or_eq_false_pair hny
      change evalSub (updateEnv s₂ y st) ρ L a + evalSub (updateEnv s₂ y st) ρ L b =
        evalSub s₂ ρ L a + evalSub s₂ ρ L b
      rw [iha hp.1, ihb hp.2]
  | mul a b iha ihb =>
      dsimp only [numTermHasVar] at hny
      have hp := or_eq_false_pair hny
      change evalSub (updateEnv s₂ y st) ρ L a * evalSub (updateEnv s₂ y st) ρ L b =
        evalSub s₂ ρ L a * evalSub s₂ ρ L b
      rw [iha hp.1, ihb hp.2]

/-- Checks that every bound numeric variable inside `φ` avoids predicate `avoid`. -/
def bindersAvoid (avoid : Nat → Bool) : SigmaB0Form → Bool
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => true
  | .neg φ => bindersAvoid avoid φ
  | .and φ ψ | .or φ ψ => bindersAvoid avoid φ && bindersAvoid avoid ψ
  | .bAll y _ φ | .bEx y _ φ => !avoid y && bindersAvoid avoid φ

private theorem bindersAvoid_gt (z : Nat) :
    ∀ φ : SigmaB0Form, φ.maxVar < z → bindersAvoid (fun y => decide (y = z)) φ = true
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => rfl
  | .neg φ, hz => bindersAvoid_gt z φ hz
  | .and φ ψ, hz | .or φ ψ, hz => by
      dsimp only [SigmaB0Form.maxVar] at hz
      simp only [bindersAvoid, Bool.and_eq_true]
      exact ⟨bindersAvoid_gt z φ (by omega), bindersAvoid_gt z ψ (by omega)⟩
  | .bAll y b φ, hz | .bEx y b φ, hz => by
      dsimp only [SigmaB0Form.maxVar] at hz
      simp only [bindersAvoid, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      exact ⟨by omega, bindersAvoid_gt z φ (by omega)⟩

/-- Generic `SameArithShapeEnv` invariance under non-capturing raw substitution `substNumRaw`. -/
theorem sameArithShapeEnv_substNumRaw (x : Nat) (s : NumTerm) (φ : SigmaB0Form)
    (s₁ s₂ : Nat → NumTerm)
    (hav : bindersAvoid (fun y => decide (y = x) || numTermHasVar y s) φ = true)
    (hsx : ∀ ρ L, evalSub s₁ ρ L (.var x) = evalSub s₂ ρ L s)
    (hoth : ∀ y ≠ x, ∀ ρ L, evalSub s₁ ρ L (.var y) = evalSub s₂ ρ L (.var y)) :
    SameArithShapeEnv [] s₁ s₂ φ (φ.substNumRaw x s) := by
  induction φ generalizing s₁ s₂ with
  | eq t₁ t₂ =>
      intro ρ L _
      rw [evalSub_numTerm_substNum x s s₁ s₂ hsx hoth t₁ ρ L,
          evalSub_numTerm_substNum x s s₁ s₂ hsx hoth t₂ ρ L]
  | le t₁ t₂ =>
      intro ρ L _
      rw [evalSub_numTerm_substNum x s s₁ s₂ hsx hoth t₁ ρ L,
          evalSub_numTerm_substNum x s s₁ s₂ hsx hoth t₂ ρ L]
  | lt t₁ t₂ =>
      intro ρ L _
      rw [evalSub_numTerm_substNum x s s₁ s₂ hsx hoth t₁ ρ L,
          evalSub_numTerm_substNum x s s₁ s₂ hsx hoth t₂ ρ L]
  | mem t X =>
      refine ⟨rfl, fun ρ L _ => evalSub_numTerm_substNum x s s₁ s₂ hsx hoth t ρ L⟩
  | const _ => trivial
  | neg φ ih => exact ih s₁ s₂ hav hsx hoth
  | and φ ψ ih1 ih2 =>
      simp only [bindersAvoid, Bool.and_eq_true] at hav
      exact ⟨ih1 s₁ s₂ hav.1 hsx hoth, ih2 s₁ s₂ hav.2 hsx hoth⟩
  | or φ ψ ih1 ih2 =>
      simp only [bindersAvoid, Bool.and_eq_true] at hav
      exact ⟨ih1 s₁ s₂ hav.1 hsx hoth, ih2 s₁ s₂ hav.2 hsx hoth⟩
  | bAll y b φ ih =>
      simp only [bindersAvoid, Bool.and_eq_true, Bool.not_eq_true'] at hav
      have hyx := or_eq_false_pair hav.1
      have hyne : y ≠ x := decide_eq_false_iff_not.mp hyx.1
      dsimp only [SigmaB0Form.substNumRaw]
      simp only [hyne, ↓reduceIte]
      refine ⟨fun ρ L _ => evalSub_numTerm_substNum x s s₁ s₂ hsx hoth b ρ L, fun st => ?_⟩
      refine ih (updateEnv s₁ y st) (updateEnv s₂ y st) hav.2 ?_ ?_
      · intro ρ L
        have hsub : NumTerm.evalLen (fun w => NumTerm.evalLen ρ L (updateEnv s₂ y st w)) L s =
            NumTerm.evalLen (fun w => NumTerm.evalLen ρ L (s₂ w)) L s :=
          evalSub_updateEnv_same_subst s y hyx.2 s₂ st ρ L
        dsimp only [evalSub, NumTerm.evalLen]
        rw [updateEnv_ne _ _ (Ne.symm hyne)]
        exact (hsx ρ L).trans hsub.symm
      · intro w hwx ρ L
        by_cases hwy : w = y
        · subst hwy; dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
        · dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ hwy, updateEnv_ne _ _ hwy]
          exact hoth w hwx ρ L
  | bEx y b φ ih =>
      simp only [bindersAvoid, Bool.and_eq_true, Bool.not_eq_true'] at hav
      have hyx := or_eq_false_pair hav.1
      have hyne : y ≠ x := decide_eq_false_iff_not.mp hyx.1
      dsimp only [SigmaB0Form.substNumRaw]
      simp only [hyne, ↓reduceIte]
      refine ⟨fun ρ L _ => evalSub_numTerm_substNum x s s₁ s₂ hsx hoth b ρ L, fun st => ?_⟩
      refine ih (updateEnv s₁ y st) (updateEnv s₂ y st) hav.2 ?_ ?_
      · intro ρ L
        have hsub : NumTerm.evalLen (fun w => NumTerm.evalLen ρ L (updateEnv s₂ y st w)) L s =
            NumTerm.evalLen (fun w => NumTerm.evalLen ρ L (s₂ w)) L s :=
          evalSub_updateEnv_same_subst s y hyx.2 s₂ st ρ L
        dsimp only [evalSub, NumTerm.evalLen]
        rw [updateEnv_ne _ _ (Ne.symm hyne)]
        exact (hsx ρ L).trans hsub.symm
      · intro w hwx ρ L
        by_cases hwy : w = y
        · subst hwy; dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
        · dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ hwy, updateEnv_ne _ _ hwy]
          exact hoth w hwx ρ L

/-- Convenience specialization of `sameArithShapeEnv_substNumRaw` at `updateEnv NumTerm.var x s`. -/
theorem sameShapeRaw {x : Nat} {s : NumTerm} {φ : SigmaB0Form}
    (hav : bindersAvoid (fun y => decide (y = x) || numTermHasVar y s) φ = true) :
    SameArithShapeEnv [] (updateEnv NumTerm.var x s) NumTerm.var φ (φ.substNumRaw x s) :=
  sameArithShapeEnv_substNumRaw x s φ (updateEnv NumTerm.var x s) NumTerm.var hav
    (fun _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same])
    (fun y hy _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ hy]; rfl)

/-- Instantiates `.bAll x b φ` on the LHS using clean `substNumRaw` when binders avoid `{x} ∪ vars(s)`. -/
def v0BAllUseRaw {Γ Δ : List SigmaB0Form} (x : Nat) (b s : NumTerm) (φ : SigmaB0Form)
    (hav : bindersAvoid (fun y => decide (y = x) || numTermHasVar y s) φ = true)
    (hlt : V0ExtProof Γ (.lt s b :: Δ))
    (hcont : V0ExtProof (φ.substNumRaw x s :: Γ) Δ) :
    V0ExtProof (.bAll x b φ :: Γ) Δ :=
  v0BAllUse x b s φ (φ.substNumRaw x s) (sameShapeRaw hav) hlt hcont

/-- Witnesses `.bEx x b φ` on the RHS using clean `substNumRaw` when binders avoid `{x} ∪ vars(s)`. -/
def v0BExWitRaw {Γ Δ : List SigmaB0Form} (x : Nat) (b s : NumTerm) (φ : SigmaB0Form)
    (hav : bindersAvoid (fun y => decide (y = x) || numTermHasVar y s) φ = true)
    (hlt : V0ExtProof Γ (.lt s b :: Δ))
    (hwit : V0ExtProof Γ (φ.substNumRaw x s :: Δ)) :
    V0ExtProof Γ (.bEx x b φ :: Δ) :=
  v0BExWit x b s φ (φ.substNumRaw x s) (sameShapeRaw hav) hlt hwit

private theorem bindersAvoid_or {p q : Nat → Bool} :
    ∀ φ : SigmaB0Form,
      bindersAvoid p φ = true → bindersAvoid q φ = true →
      bindersAvoid (fun y => p y || q y) φ = true
  | .eq _ _, _, _ | .le _ _, _, _ | .lt _ _, _, _ | .mem _ _, _, _ | .const _, _, _ => rfl
  | .neg φ, hp, hq => bindersAvoid_or φ hp hq
  | .and φ ψ, hp, hq | .or φ ψ, hp, hq => by
      simp only [bindersAvoid, Bool.and_eq_true] at hp hq ⊢
      exact ⟨bindersAvoid_or φ hp.1 hq.1, bindersAvoid_or ψ hp.2 hq.2⟩
  | .bAll y _ φ, hp, hq | .bEx y _ φ, hp, hq => by
      simp only [bindersAvoid, Bool.and_eq_true, Bool.not_eq_true'] at hp hq ⊢
      refine ⟨?_, bindersAvoid_or φ hp.2 hq.2⟩
      rw [hp.1, hq.1]; rfl

private theorem bindersAvoid_congr {p q : Nat → Bool} (hpq : ∀ y, p y = q y) :
    ∀ φ : SigmaB0Form, bindersAvoid p φ = bindersAvoid q φ
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => rfl
  | .neg φ => bindersAvoid_congr hpq φ
  | .and φ ψ | .or φ ψ => by
      dsimp only [bindersAvoid]; rw [bindersAvoid_congr hpq φ, bindersAvoid_congr hpq ψ]
  | .bAll y _ φ | .bEx y _ φ => by
      dsimp only [bindersAvoid]; rw [hpq y, bindersAvoid_congr hpq φ]

/-- Introduces `.bAll x b φ` on the RHS with automatic fresh variable `z` and `substNumRaw x (.var z)`. -/
def v0BAllIntroRaw {Γ Δ : List SigmaB0Form} (x : Nat) (b : NumTerm) (φ : SigmaB0Form)
    (hnoX : bindersAvoid (fun y => decide (y = x)) φ = true)
    (hbody : ∀ z, max b.maxVar (max φ.maxVar (max (listMaxVar Γ) (listMaxVar Δ))) < z →
      V0ExtProof (.lt (.var z) b :: Γ) (φ.substNumRaw x (.var z) :: Δ)) :
    V0ExtProof Γ (.bAll x b φ :: Δ) :=
  v0BAllIntro x b φ (fun z => φ.substNumRaw x (.var z))
    (fun z hz => sameShapeRaw (by
      rw [bindersAvoid_congr
        (p := fun y => decide (y = x) || numTermHasVar y (.var z))
        (q := fun y => decide (y = x) || decide (y = z))
        (fun y => by simp only [numTermHasVar, eq_comm]) φ]
      exact bindersAvoid_or φ hnoX (bindersAvoid_gt z φ (by omega))))
    hbody

/-- Eliminates `.bEx x b φ` on the LHS with automatic fresh variable `z` and `substNumRaw x (.var z)`. -/
def v0BExElimRaw {Γ Δ : List SigmaB0Form} (x : Nat) (b : NumTerm) (φ : SigmaB0Form)
    (hnoX : bindersAvoid (fun y => decide (y = x)) φ = true)
    (hbody : ∀ z, max b.maxVar (max φ.maxVar (max (listMaxVar Γ) (listMaxVar Δ))) < z →
      V0ExtProof (.lt (.var z) b :: φ.substNumRaw x (.var z) :: Γ) Δ) :
    V0ExtProof (.bEx x b φ :: Γ) Δ :=
  v0BExElim x b φ (fun z => φ.substNumRaw x (.var z))
    (fun z hz => sameShapeRaw (by
      rw [bindersAvoid_congr
        (p := fun y => decide (y = x) || numTermHasVar y (.var z))
        (q := fun y => decide (y = x) || decide (y = z))
        (fun y => by simp only [numTermHasVar, eq_comm]) φ]
      exact bindersAvoid_or φ hnoX (bindersAvoid_gt z φ (by omega))))
    hbody

/-- Self-renaming `numTermRenameStr Y Y t = t`. -/
theorem numTermRenameStr_self (Y : Nat) : ∀ t : NumTerm, numTermRenameStr Y Y t = t
  | .var _ | .zero | .one => rfl
  | .len X => by dsimp only [numTermRenameStr]; by_cases h : X = Y <;> simp [h]
  | .add a b => by dsimp only [numTermRenameStr]; rw [numTermRenameStr_self Y a, numTermRenameStr_self Y b]
  | .mul a b => by dsimp only [numTermRenameStr]; rw [numTermRenameStr_self Y a, numTermRenameStr_self Y b]

/-- Self-renaming `sigmaB0RenameStr Y Y φ = φ`. -/
theorem sigmaB0RenameStr_self (Y : Nat) : ∀ φ : SigmaB0Form, sigmaB0RenameStr Y Y φ = φ
  | .eq a b => by dsimp only [sigmaB0RenameStr]; rw [numTermRenameStr_self Y a, numTermRenameStr_self Y b]
  | .le a b => by dsimp only [sigmaB0RenameStr]; rw [numTermRenameStr_self Y a, numTermRenameStr_self Y b]
  | .lt a b => by dsimp only [sigmaB0RenameStr]; rw [numTermRenameStr_self Y a, numTermRenameStr_self Y b]
  | .mem t X => by
      dsimp only [sigmaB0RenameStr]; rw [numTermRenameStr_self Y t]; by_cases h : X = Y <;> simp [h]
  | .const _ => rfl
  | .neg φ => by dsimp only [sigmaB0RenameStr]; rw [sigmaB0RenameStr_self Y φ]
  | .and φ ψ => by
      dsimp only [sigmaB0RenameStr]; rw [sigmaB0RenameStr_self Y φ, sigmaB0RenameStr_self Y ψ]
  | .or φ ψ => by
      dsimp only [sigmaB0RenameStr]; rw [sigmaB0RenameStr_self Y φ, sigmaB0RenameStr_self Y ψ]
  | .bAll x b φ => by
      dsimp only [sigmaB0RenameStr]; rw [numTermRenameStr_self Y b, sigmaB0RenameStr_self Y φ]
  | .bEx x b φ => by
      dsimp only [sigmaB0RenameStr]; rw [numTermRenameStr_self Y b, sigmaB0RenameStr_self Y φ]

/-- `numTermMaxStrVar` vanishes on `numConst k`. -/
theorem numTermMaxStrVar_numConst : ∀ k : Nat, numTermMaxStrVar (numConst k) = 0
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
      dsimp only [numConst, numTermMaxStrVar]
      rw [numTermMaxStrVar_numConst (k + 1)]; rfl

/-- Upper bound on `sigmaB0MaxStrVar` for `andListForm`. -/
theorem sigmaB0MaxStrVar_andList (M : Nat) :
    ∀ fs : List SigmaB0Form, (∀ f ∈ fs, sigmaB0MaxStrVar f ≤ M) →
      sigmaB0MaxStrVar (andListForm fs) ≤ M
  | [], _ => Nat.zero_le _
  | [f], hf => hf f List.mem_cons_self
  | f :: g :: fs, hf => by
      dsimp only [andListForm, sigmaB0MaxStrVar]
      exact max_le (hf f List.mem_cons_self)
        (sigmaB0MaxStrVar_andList M (g :: fs) fun x hx => hf x (List.mem_cons_of_mem _ hx))

/-- Upper bound on `sigmaB0MaxStrVar` for `orListForm`. -/
theorem sigmaB0MaxStrVar_orList (M : Nat) :
    ∀ fs : List SigmaB0Form, (∀ f ∈ fs, sigmaB0MaxStrVar f ≤ M) →
      sigmaB0MaxStrVar (orListForm fs) ≤ M
  | [], _ => Nat.zero_le _
  | [f], hf => hf f List.mem_cons_self
  | f :: g :: fs, hf => by
      dsimp only [orListForm, sigmaB0MaxStrVar]
      exact max_le (hf f List.mem_cons_self)
        (sigmaB0MaxStrVar_orList M (g :: fs) fun x hx => hf x (List.mem_cons_of_mem _ hx))

/-- `pktSatCNF` uses string variables at most `19`. -/
theorem pktSatCNF_maxStrVar : sigmaB0MaxStrVar pktSatCNF ≤ 19 := by decide

/-- `pktLenCtx d` uses string variables at most `19`. -/
theorem pktLenCtx_maxStrVar (d : Nat) : lenCtxMaxStrVar (pktLenCtx d) ≤ 19 := by
  simp [pktLenCtx, lenCtxMaxStrVar, pktStride, sAlpha, sCPos, sCNeg, sKindVar, sKindC0, sKindC1,
    sKindNeg, sKindAnd, sKindOr, sKindTh, sVarLit, sNegCh, sBase, sPar, sChAct, sChId, sThK,
    sDepthLe, sL, sR, numTermMaxStrVar, numTermMaxStrVar_numConst]

/-- `pktValidCode d` uses string variables at most `19`. -/
theorem pktValidCode_maxStrVar (d : Nat) : sigmaB0MaxStrVar (pktValidCode d) ≤ 19 := by
  dsimp only [pktValidCode]
  refine sigmaB0MaxStrVar_andList 19 _ fun f hf => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · dsimp only [SigmaB0Form.iff, SigmaB0Form.imp, orListForm, andListForm,
      mem2D, mem3D, pktStride, sDepthLe, sKindVar, sKindC0, sKindC1, sBase,
      sigmaB0MaxStrVar, numTermMaxStrVar]
    simp [numTermMaxStrVar_numConst]
  · refine sigmaB0MaxStrVar_andList 19 _ fun g hg => ?_
    obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp hg
    simp [pktDepthStepForm, andListForm, sigmaB0MaxStrVar, numTermMaxStrVar, mem2D, mem3D,
      SigmaB0Form.iff, SigmaB0Form.imp, pktStride, sDepthLe, sKindNeg, sChAct, sChId, sBase,
      numTermMaxStrVar_numConst]
  · dsimp only [SigmaB0Form.iff, SigmaB0Form.imp, orListForm, andListForm,
      mem2D, mem3D, pktStride, sDepthLe, sKindVar, sKindC0, sKindC1, sBase,
      sigmaB0MaxStrVar, numTermMaxStrVar]
    simp [numTermMaxStrVar_numConst]
  · refine max_le (by decide) (sigmaB0MaxStrVar_orList 19 _ fun g hg => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  · decide

/-- Clean `cutSigmaB1` wrapper introducing string `Y` with bound proofs on `(L, t, Γ)` when `Δ = []`. -/
def vtc0CutStrNil {Y : Nat} {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form}
    {t : NumTerm} {φ : SigmaB0Form}
    (hL : lenCtxMaxStrVar L < Y)
    (ht : numTermMaxStrVar t < Y)
    (hΓ : listMaxStrVar Γ < Y)
    (hex : VTC0Proof L Γ [.bExStr Y t φ])
    (hcont : VTC0Proof ((Y, t) :: L) (φ :: Γ) []) :
    VTC0Proof L Γ [] :=
  .cutSigmaB1 Y Y t φ
    (lenCtx_fresh_of_gt L hL)
    (numTerm_hasStrVar_of_gt t ht)
    (list_hasStrVar_of_gt Γ hΓ)
    (fun _ h => (List.not_mem_nil h).elim)
    (Or.inl rfl)
    hex
    (by simpa only [sigmaB0RenameStr_self] using hcont)

/-! ### Section 3B: Evaluation Tables, `NUMONES` Threshold Logic & Depth Semantics -/

/-- Global all-ones auxiliary string variable (`length = pktStride`). -/
def sOStr : Nat := 20

/-- Global all-ones prefix counter (`numOnesForm sOStr sKCnt pktStride pktWTerm`). -/
def sKCnt : Nat := 21

/-- Global threshold-parameter prefix counter (`numOnesForm sThK sCntThK pktCELen pktWTerm`). -/
def sCntThK : Nat := 22

/-- Depth-`ℓ` node-truth table string variable (`length = vF`). -/
def sVal (ℓ : Nat) : Nat := 30 + 3 * ℓ

/-- Depth-`ℓ` child-evaluation string variable (`length = pktCELen`). -/
def sCE (ℓ : Nat) : Nat := 31 + 3 * ℓ

/-- Depth-`ℓ` child-count `NUMONES` table (`length = (pktCELen + 1) * pktWTerm`). -/
def sCnt (ℓ : Nat) : Nat := 32 + 3 * ℓ

/-- `Σ^B_0` formula for the truth value of node `u` given base-node truth string `V`:
`∃ b < vF, sBase(u, b) ∧ (u ∈ sPar ↔ ¬ (b ∈ V))`. -/
def nodeVal (V : Nat) (u : NumTerm) : SigmaB0Form :=
  let b := max u.maxVar vF + 1
  .bEx b (.var vF)
    (.and (mem2D sBase (.var vF) u (.var b))
      (.neg (.iff (.mem u sPar) (.mem (.var b) V))))

/-- `Σ^B_0` comprehension body for flattened child-evaluation string `CE` at flat index `p`. -/
def ceEntryForm (V : Nat) (p : NumTerm) : SigmaB0Form :=
  .bEx 55 (.var vF) (.bEx 56 pktStride
    (.and (.eq p (.add (.mul (.var 55) pktStride) (.var 56)))
      (.and (mem2D sChAct pktStride (.var 55) (.var 56))
        (.bEx 57 (.var vF)
          (.and (mem3D sChId pktStride (.var vF) (.var 55) (.var 56) (.var 57))
            (nodeVal V (.var 57)))))))

/-- Clean 2D specification `ceGridAx V CE` equating `(u, k) ∈ CE` with active child truth. -/
def ceGridAx (V CE : Nat) : SigmaB0Form :=
  .bAll 41 (.var vF) (.bAll 42 pktStride
    (.iff (mem2D CE pktStride (.var 41) (.var 42))
      (.and (mem2D sChAct pktStride (.var 41) (.var 42))
        (.bEx 43 (.var vF)
          (.and (mem3D sChId pktStride (.var vF) (.var 41) (.var 42) (.var 43))
            (nodeVal V (.var 43)))))))

/-- `Σ^B_0` `NUMONES` threshold gate satisfaction predicate `K(u) ≤ C(u)` via prefix-sum comparison
`row(CntThK, u*s + s) + row(Cnt, u*s) ≤ row(Cnt, u*s + s) + row(CntThK, u*s)` in `pktWTerm` bits. -/
def thGe (Cnt : Nat) (u : NumTerm) : SigmaB0Form :=
  binLeForm
    (binSumBV (rowBV sCntThK (.add (.mul u pktStride) pktStride) pktWTerm)
      (rowBV Cnt (.mul u pktStride) pktWTerm))
    (binSumBV (rowBV Cnt (.add (.mul u pktStride) pktStride) pktWTerm)
      (rowBV sCntThK (.mul u pktStride) pktWTerm))
    pktWTerm

/-- Local `And`/`Or`/`Th` gate evaluation predicate using `CE` and `Cnt`. -/
def gateEval (CE Cnt : Nat) (u : NumTerm) : SigmaB0Form :=
  let kv := max u.maxVar vSm1 + 1
  .or
    (.and (.mem u sKindAnd)
      (.bAll kv pktStride (.imp (mem2D sChAct pktStride u (.var kv)) (mem2D CE pktStride u (.var kv)))))
    (.or
      (.and (.mem u sKindOr)
        (.bEx kv pktStride (.and (mem2D sChAct pktStride u (.var kv)) (mem2D CE pktStride u (.var kv)))))
      (.and (.mem u sKindTh) (thGe Cnt u)))

/-- Depth-`0` comprehension body for base-node evaluation string `sVal 0`. -/
def valDef0 (u : NumTerm) : SigmaB0Form :=
  let vv := max u.maxVar vN + 1
  .or (.mem u sKindC1)
    (.and (.mem u sKindVar)
      (.bEx vv (.var vN) (.and (mem2D sVarLit (.var vN) u (.var vv)) (.mem (.var vv) sAlpha))))

/-- Inductive depth-`(ℓ + 1)` comprehension body preserving `sDepthLe(_, ℓ)` from `Vprev`. -/
def valDefSucc (d ℓ Vprev CEprev Cntprev : Nat) (u : NumTerm) : SigmaB0Form :=
  let dLe := mem2D sDepthLe (numConst (d + 1)) u (numConst ℓ)
  .or (.and dLe (.mem u Vprev)) (.and (.neg dLe) (gateEval CEprev Cntprev u))

/-- Variable-node body for `nodeVal V u`. -/
def semVarBody (V : Nat) (u : NumTerm) : SigmaB0Form :=
  let vv := max u.maxVar vN + 1
  .imp (.mem u sKindVar)
    (.iff (nodeVal V u)
      (.bEx vv (.var vN) (.and (mem2D sVarLit (.var vN) u (.var vv)) (.mem (.var vv) sAlpha))))

/-- Constant-`false` body for `nodeVal V u`. -/
def semC0Body (V : Nat) (u : NumTerm) : SigmaB0Form :=
  .imp (.and (.neg (.mem u sKindNeg)) (.mem u sKindC0)) (.neg (nodeVal V u))

/-- Constant-`true` body for `nodeVal V u`. -/
def semC1Body (V : Nat) (u : NumTerm) : SigmaB0Form :=
  .imp (.and (.neg (.mem u sKindNeg)) (.mem u sKindC1)) (nodeVal V u)

/-- Conjunction body for `nodeVal V u` via `CE`. -/
def semAndBody (V CE : Nat) (u : NumTerm) : SigmaB0Form :=
  let kv := max u.maxVar vSm1 + 1
  .imp (.and (.neg (.mem u sKindNeg)) (.mem u sKindAnd))
    (.iff (nodeVal V u)
      (.bAll kv pktStride (.imp (mem2D sChAct pktStride u (.var kv)) (mem2D CE pktStride u (.var kv)))))

/-- Disjunction body for `nodeVal V u` via `CE`. -/
def semOrBody (V CE : Nat) (u : NumTerm) : SigmaB0Form :=
  let kv := max u.maxVar vSm1 + 1
  .imp (.and (.neg (.mem u sKindNeg)) (.mem u sKindOr))
    (.iff (nodeVal V u)
      (.bEx kv pktStride (.and (mem2D sChAct pktStride u (.var kv)) (mem2D CE pktStride u (.var kv)))))

/-- Threshold body for `nodeVal V u` via `Cnt`. -/
def semThBody (V Cnt : Nat) (u : NumTerm) : SigmaB0Form :=
  .imp (.and (.neg (.mem u sKindNeg)) (.mem u sKindTh))
    (.iff (nodeVal V u) (thGe Cnt u))

/-- Combined non-negated gate semantics at node `u` under `(V, CE, Cnt)`. -/
def semNodeBody (V CE Cnt : Nat) (u : NumTerm) : SigmaB0Form :=
  andListForm
    [ semVarBody V u, semC0Body V u, semC1Body V u
    , semAndBody V CE u, semOrBody V CE u, semThBody V Cnt u ]

/-- Depth-`ℓ` node semantics invariant `semAtLevel d ℓ V CE Cnt`. -/
def semAtLevel (d ℓ V CE Cnt : Nat) : SigmaB0Form :=
  .bAll 40 (.var vF)
    (.imp (mem2D sDepthLe (numConst (d + 1)) (.var 40) (numConst ℓ))
      (semNodeBody V CE Cnt (.var 40)))

private theorem sigmaB0MaxStrVar_iff_imp (φ ψ : SigmaB0Form) :
    sigmaB0MaxStrVar (φ.imp ψ) = max (sigmaB0MaxStrVar φ) (sigmaB0MaxStrVar ψ) ∧
    sigmaB0MaxStrVar (φ.iff ψ) = max (sigmaB0MaxStrVar φ) (sigmaB0MaxStrVar ψ) := by
  simp only [SigmaB0Form.imp, SigmaB0Form.iff, sigmaB0MaxStrVar]
  exact ⟨trivial, by rw [max_comm (sigmaB0MaxStrVar ψ) (sigmaB0MaxStrVar φ), max_self]⟩

private theorem sigmaB0MaxStrVar_xorForm (φ ψ : SigmaB0Form) :
    sigmaB0MaxStrVar (φ.xorForm ψ) = max (sigmaB0MaxStrVar φ) (sigmaB0MaxStrVar ψ) := by
  dsimp only [SigmaB0Form.xorForm, sigmaB0MaxStrVar]
  omega

private theorem sigmaB0MaxStrVar_carryForm (A B : BitVecForm) (k : NumTerm) (M : Nat)
    (hA : ∀ t, sigmaB0MaxStrVar (A.bitAt t) ≤ max M (numTermMaxStrVar t))
    (hB : ∀ t, sigmaB0MaxStrVar (B.bitAt t) ≤ max M (numTermMaxStrVar t))
    (hk : numTermMaxStrVar k ≤ M) :
    sigmaB0MaxStrVar (carryForm A B k) ≤ M := by
  let j := max (max A.boundVar B.boundVar) k.maxVar + 1
  let r := j + 1
  have hA1 : sigmaB0MaxStrVar (A.bitAt (.var j)) ≤ M := by
    have h := hA (.var j); dsimp only [numTermMaxStrVar] at h; omega
  have hB1 : sigmaB0MaxStrVar (B.bitAt (.var j)) ≤ M := by
    have h := hB (.var j); dsimp only [numTermMaxStrVar] at h; omega
  have hA2 : sigmaB0MaxStrVar (A.bitAt (.var r)) ≤ M := by
    have h := hA (.var r); dsimp only [numTermMaxStrVar] at h; omega
  have hB2 : sigmaB0MaxStrVar (B.bitAt (.var r)) ≤ M := by
    have h := hB (.var r); dsimp only [numTermMaxStrVar] at h; omega
  dsimp only [carryForm, SigmaB0Form.imp, sigmaB0MaxStrVar]
  exact max_le hk (max_le (max_le hA1 hB1) (max_le hk (max_le (Nat.zero_le _) (max_le hA2 hB2))))

private theorem sigmaB0MaxStrVar_rowBV (X : Nat) (r w : NumTerm) (M : Nat)
    (hX : X ≤ M) (hr : numTermMaxStrVar r ≤ M) (hw : numTermMaxStrVar w ≤ M) :
    ∀ t, sigmaB0MaxStrVar ((rowBV X r w).bitAt t) ≤ max M (numTermMaxStrVar t) := fun t => by
  rw [rowBV_bitAt]
  simp only [sigmaB0MaxStrVar, numTermMaxStrVar]
  omega

private theorem sigmaB0MaxStrVar_negBV (B : BitVecForm) (M : Nat)
    (hB : ∀ t, sigmaB0MaxStrVar (B.bitAt t) ≤ max M (numTermMaxStrVar t)) :
    ∀ t, sigmaB0MaxStrVar ((negBV B).bitAt t) ≤ max M (numTermMaxStrVar t) := fun t => by
  rw [negBV_bitAt]; exact hB t

private theorem sigmaB0MaxStrVar_binSumBV (A B : BitVecForm) (M : Nat)
    (hA : ∀ t, sigmaB0MaxStrVar (A.bitAt t) ≤ max M (numTermMaxStrVar t))
    (hB : ∀ t, sigmaB0MaxStrVar (B.bitAt t) ≤ max M (numTermMaxStrVar t)) :
    ∀ t, sigmaB0MaxStrVar ((binSumBV A B).bitAt t) ≤ max M (numTermMaxStrVar t) := fun t => by
  rw [binSumBV_bitAt, sigmaB0MaxStrVar_xorForm, sigmaB0MaxStrVar_xorForm]
  have hc := sigmaB0MaxStrVar_carryForm A B t (max M (numTermMaxStrVar t))
    (fun q => le_trans (hA q) (max_le (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)))
    (fun q => le_trans (hB q) (max_le (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)))
    (le_max_right _ _)
  exact max_le (max_le (hA t) (hB t)) hc

/-- String-variable upper bound for `nodeVal`. -/
theorem nodeVal_maxStrVar (V : Nat) (u : NumTerm) (hu : numTermMaxStrVar u ≤ 19) (hV : 20 ≤ V) :
    sigmaB0MaxStrVar (nodeVal V u) ≤ V := by
  dsimp only [nodeVal, mem2D, SigmaB0Form.iff, SigmaB0Form.imp]
  simp only [sigmaB0MaxStrVar, numTermMaxStrVar, sBase, sPar]
  omega

/-- String-variable upper bound for `thGe`. -/
theorem thGe_maxStrVar (Cnt : Nat) (u : NumTerm) (hu : numTermMaxStrVar u ≤ 19) (hC : 22 ≤ Cnt) :
    sigmaB0MaxStrVar (thGe Cnt u) ≤ Cnt := by
  dsimp only [thGe, binLeForm, sigmaB0MaxStrVar]
  have hW0 : numTermMaxStrVar pktWTerm ≤ Cnt := Nat.zero_le _
  have h1 := sigmaB0MaxStrVar_rowBV sCntThK (.add (.mul u pktStride) pktStride) pktWTerm Cnt
    (by dsimp only [sCntThK]; omega) (by simp [numTermMaxStrVar]; omega) hW0
  have h2 := sigmaB0MaxStrVar_rowBV Cnt (.mul u pktStride) pktWTerm Cnt
    (le_refl _) (by simp [numTermMaxStrVar]; omega) hW0
  have h3 := sigmaB0MaxStrVar_rowBV Cnt (.add (.mul u pktStride) pktStride) pktWTerm Cnt
    (le_refl _) (by simp [numTermMaxStrVar]; omega) hW0
  have h4 := sigmaB0MaxStrVar_rowBV sCntThK (.mul u pktStride) pktWTerm Cnt
    (by dsimp only [sCntThK]; omega) (by simp [numTermMaxStrVar]; omega) hW0
  exact sigmaB0MaxStrVar_carryForm _ _ pktWTerm Cnt
    (sigmaB0MaxStrVar_binSumBV _ _ Cnt h1 h2)
    (sigmaB0MaxStrVar_negBV _ Cnt (sigmaB0MaxStrVar_binSumBV _ _ Cnt h3 h4))
    hW0

/-- String-variable upper bound for `ceEntryForm`. -/
theorem ceEntryForm_maxStrVar (V : Nat) (p : NumTerm) (hp : numTermMaxStrVar p ≤ 19) (hV : 20 ≤ V) :
    sigmaB0MaxStrVar (ceEntryForm V p) ≤ V := by
  dsimp only [ceEntryForm, mem2D, mem3D, pktStride, sChAct, sChId]
  have hn := nodeVal_maxStrVar V (.var 57) (Nat.zero_le _) hV
  simp only [sigmaB0MaxStrVar, numTermMaxStrVar]
  omega

/-- String-variable upper bound for `ceGridAx`. -/
theorem ceGridAx_maxStrVar (V CE : Nat) (hV : 20 ≤ V) (hCE : V < CE) :
    sigmaB0MaxStrVar (ceGridAx V CE) ≤ CE := by
  dsimp only [ceGridAx, SigmaB0Form.iff, SigmaB0Form.imp, mem2D, mem3D, pktStride, sChAct, sChId]
  have hn := nodeVal_maxStrVar V (.var 43) (Nat.zero_le _) hV
  simp only [sigmaB0MaxStrVar, numTermMaxStrVar]
  omega

/-- String-variable upper bound for `gateEval`. -/
theorem gateEval_maxStrVar (CE Cnt : Nat) (u : NumTerm) (hu : numTermMaxStrVar u ≤ 19)
    (hCE : 20 ≤ CE) (hC : 22 ≤ Cnt) (hCE_C : CE ≤ Cnt) :
    sigmaB0MaxStrVar (gateEval CE Cnt u) ≤ Cnt := by
  dsimp only [gateEval, SigmaB0Form.imp, mem2D, pktStride, sKindAnd, sChAct, sKindOr, sKindTh]
  have ht := thGe_maxStrVar Cnt u hu hC
  simp only [sigmaB0MaxStrVar, numTermMaxStrVar]
  omega

/-- String-variable upper bound for `valDef0`. -/
theorem valDef0_maxStrVar (u : NumTerm) (hu : numTermMaxStrVar u ≤ 19) :
    sigmaB0MaxStrVar (valDef0 u) ≤ 19 := by
  dsimp only [valDef0, mem2D, sKindC1, sKindVar, sVarLit, sAlpha]
  simp only [sigmaB0MaxStrVar, numTermMaxStrVar]; omega

/-- String-variable upper bound for `valDefSucc`. -/
theorem valDefSucc_maxStrVar (d ℓ Vprev CEprev Cntprev : Nat) (u : NumTerm)
    (hu : numTermMaxStrVar u ≤ 19) (hV : 20 ≤ Vprev) (hCE : 20 ≤ CEprev)
    (hC : 22 ≤ Cntprev) (hV_C : Vprev ≤ Cntprev) (hCE_C : CEprev ≤ Cntprev) :
    sigmaB0MaxStrVar (valDefSucc d ℓ Vprev CEprev Cntprev u) ≤ Cntprev := by
  dsimp only [valDefSucc, mem2D, sDepthLe]
  have hg := gateEval_maxStrVar CEprev Cntprev u hu hCE hC hCE_C
  simp only [sigmaB0MaxStrVar, numTermMaxStrVar, numTermMaxStrVar_numConst]
  omega

private theorem sigmaB0MaxStrVar_semVarBody (V : Nat) :
    sigmaB0MaxStrVar (semVarBody V (.var 40)) ≤ max 19 V := by
  dsimp only [semVarBody, SigmaB0Form.iff, SigmaB0Form.imp, mem2D, sKindVar, sVarLit, sAlpha]
  have hn := nodeVal_maxStrVar V (.var 40) (Nat.zero_le _)
  simp only [sigmaB0MaxStrVar, numTermMaxStrVar]
  by_cases hV : 20 ≤ V
  · have := hn hV; omega
  · dsimp only [nodeVal, mem2D, SigmaB0Form.iff, SigmaB0Form.imp, sBase, sPar]
    simp only [sigmaB0MaxStrVar, numTermMaxStrVar]; omega

private theorem sigmaB0MaxStrVar_semNodeBody (V CE Cnt : Nat) (hV : 20 ≤ V) (hCE : 20 ≤ CE)
    (hC : 22 ≤ Cnt) (hVC : V ≤ Cnt) (hCEC : CE ≤ Cnt) :
    sigmaB0MaxStrVar (semNodeBody V CE Cnt (.var 40)) ≤ Cnt := by
  have hn := nodeVal_maxStrVar V (.var 40) (Nat.zero_le _) hV
  have ht := thGe_maxStrVar Cnt (.var 40) (Nat.zero_le _) hC
  refine sigmaB0MaxStrVar_andList Cnt _ fun f hf => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp only [semVarBody, SigmaB0Form.iff, SigmaB0Form.imp, mem2D, sKindVar, sVarLit, sAlpha]
    dsimp only [sigmaB0MaxStrVar, numTermMaxStrVar]; omega
  · dsimp only [semC0Body, SigmaB0Form.imp, sKindNeg, sKindC0]
    dsimp only [sigmaB0MaxStrVar, numTermMaxStrVar]; omega
  · dsimp only [semC1Body, SigmaB0Form.imp, sKindNeg, sKindC1]
    dsimp only [sigmaB0MaxStrVar, numTermMaxStrVar]; omega
  · dsimp only [semAndBody, SigmaB0Form.iff, SigmaB0Form.imp, mem2D, pktStride, sKindNeg, sKindAnd, sChAct]
    dsimp only [sigmaB0MaxStrVar, numTermMaxStrVar]; omega
  · dsimp only [semOrBody, SigmaB0Form.iff, SigmaB0Form.imp, mem2D, pktStride, sKindNeg, sKindOr, sChAct]
    dsimp only [sigmaB0MaxStrVar, numTermMaxStrVar]; omega
  · dsimp only [semThBody, SigmaB0Form.iff, SigmaB0Form.imp, sKindNeg, sKindTh]
    dsimp only [sigmaB0MaxStrVar, numTermMaxStrVar]; omega

/-- String-variable upper bound for `semAtLevel`. -/
theorem semAtLevel_maxStrVar (d ℓ V CE Cnt : Nat) (hV : 20 ≤ V) (hCE : 20 ≤ CE)
    (hC : 22 ≤ Cnt) (hVC : V ≤ Cnt) (hCEC : CE ≤ Cnt) :
    sigmaB0MaxStrVar (semAtLevel d ℓ V CE Cnt) ≤ Cnt := by
  dsimp only [semAtLevel, SigmaB0Form.imp, mem2D, sDepthLe]
  have hb := sigmaB0MaxStrVar_semNodeBody V CE Cnt hV hCE hC hVC hCEC
  simp only [sigmaB0MaxStrVar, numTermMaxStrVar, numTermMaxStrVar_numConst]
  omega

/-- Freshness helper for `evalSub` when binder variable does not appear in a term `u`. -/
private theorem evalSub_upd_fresh_maxVar (x : Nat) (t s : NumTerm) (hx : t.maxVar < x)
    (s₁ : Nat → NumTerm) (ρ L : Nat → Nat) :
    evalSub (updateEnv s₁ x s) ρ L t = evalSub s₁ ρ L t := by
  induction t with
  | var w =>
      dsimp only [NumTerm.maxVar] at hx
      dsimp only [evalSub, NumTerm.evalLen]
      exact congrArg (fun q => q.evalLen ρ L) (updateEnv_ne s₁ s (Nat.ne_of_lt hx))
  | zero | one | len _ => rfl
  | add a b iha ihb | mul a b iha ihb =>
      dsimp only [NumTerm.maxVar] at hx
      first
        | (show evalSub (updateEnv s₁ x s) ρ L a + evalSub (updateEnv s₁ x s) ρ L b =
            evalSub s₁ ρ L a + evalSub s₁ ρ L b; rw [iha (by omega), ihb (by omega)])
        | (show evalSub (updateEnv s₁ x s) ρ L a * evalSub (updateEnv s₁ x s) ρ L b =
            evalSub s₁ ρ L a * evalSub s₁ ρ L b; rw [iha (by omega), ihb (by omega)])

/-- `SameArithShapeEnv` invariance for `nodeVal`. -/
theorem sameArithShapeEnv_nodeVal {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} (V : Nat)
    {u₁ u₂ : NumTerm}
    (hu : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L u₁ = evalSub s₂ ρ L u₂)
    (hF : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.var vF) = evalSub s₂ ρ L (.var vF)) :
    SameArithShapeEnv C s₁ s₂ (nodeVal V u₁) (nodeVal V u₂) := by
  dsimp only [nodeVal]
  let b1 := max u₁.maxVar vF + 1
  let b2 := max u₂.maxVar vF + 1
  refine ⟨hF, fun sb => ?_⟩
  have hu' : ∀ ρ L, satArithList C ρ L →
      evalSub (updateEnv s₁ b1 sb) ρ L u₁ = evalSub (updateEnv s₂ b2 sb) ρ L u₂ := fun ρ L hC => by
    rw [evalSub_upd_fresh_maxVar b1 u₁ sb (by dsimp only [b1]; omega),
        evalSub_upd_fresh_maxVar b2 u₂ sb (by dsimp only [b2]; omega)]
    exact hu ρ L hC
  have hF' : ∀ ρ L, satArithList C ρ L →
      evalSub (updateEnv s₁ b1 sb) ρ L (.var vF) = evalSub (updateEnv s₂ b2 sb) ρ L (.var vF) :=
    fun ρ L hC => by
      dsimp only [evalSub, NumTerm.evalLen]
      rw [updateEnv_ne _ _ (by dsimp only [b1]; omega), updateEnv_ne _ _ (by dsimp only [b2]; omega)]
      exact hF ρ L hC
  have hb' : ∀ ρ L, satArithList C ρ L →
      evalSub (updateEnv s₁ b1 sb) ρ L (.var b1) = evalSub (updateEnv s₂ b2 sb) ρ L (.var b2) :=
    fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
  have hm := mem2D_shape sBase hF' hu' hb' (C := C)
  have hp : SameArithShapeEnv C (updateEnv s₁ b1 sb) (updateEnv s₂ b2 sb)
      (.mem u₁ sPar) (.mem u₂ sPar) := ⟨rfl, hu'⟩
  have hv : SameArithShapeEnv C (updateEnv s₁ b1 sb) (updateEnv s₂ b2 sb)
      (.mem (.var b1) V) (.mem (.var b2) V) := ⟨rfl, hb'⟩
  exact ⟨hm, ⟨⟨hp, hv⟩, ⟨hv, hp⟩⟩⟩

/-- `SameArithShapeEnv` invariance for `thGe`. -/
theorem sameArithShapeEnv_thGe {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} (Cnt : Nat)
    {u₁ u₂ : NumTerm}
    (hu : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L u₁ = evalSub s₂ ρ L u₂)
    (hs : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L pktStride = evalSub s₂ ρ L pktStride)
    (hw : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L pktWTerm = evalSub s₂ ρ L pktWTerm) :
    SameArithShapeEnv C s₁ s₂ (thGe Cnt u₁) (thGe Cnt u₂) := by
  dsimp only [thGe]
  have hmul : ∀ ρ L, satArithList C ρ L →
      evalSub s₁ ρ L (.mul u₁ pktStride) = evalSub s₂ ρ L (.mul u₂ pktStride) := fun ρ L hC => by
    change evalSub s₁ ρ L u₁ * evalSub s₁ ρ L pktStride = evalSub s₂ ρ L u₂ * evalSub s₂ ρ L pktStride
    rw [hu ρ L hC, hs ρ L hC]
  have hadd : ∀ ρ L, satArithList C ρ L →
      evalSub s₁ ρ L (.add (.mul u₁ pktStride) pktStride) =
        evalSub s₂ ρ L (.add (.mul u₂ pktStride) pktStride) := fun ρ L hC => by
    change evalSub s₁ ρ L (.mul u₁ pktStride) + evalSub s₁ ρ L pktStride =
      evalSub s₂ ρ L (.mul u₂ pktStride) + evalSub s₂ ρ L pktStride
    rw [hmul ρ L hC, hs ρ L hC]
  exact sameArithShapeEnv_binLe2
    (sameBVEnv_binSumBV (sameBVEnv_rowBV sCntThK _ _ pktWTerm pktWTerm hadd hw)
      (sameBVEnv_rowBV Cnt _ _ pktWTerm pktWTerm hmul hw))
    (sameBVEnv_binSumBV (sameBVEnv_rowBV Cnt _ _ pktWTerm pktWTerm hadd hw)
      (sameBVEnv_rowBV sCntThK _ _ pktWTerm pktWTerm hmul hw))
    hw

/-- `SameArithShapeEnv` invariance for `gateEval`. -/
theorem sameArithShapeEnv_gateEval {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} (CE Cnt : Nat)
    {u₁ u₂ : NumTerm}
    (hu : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L u₁ = evalSub s₂ ρ L u₂)
    (hSm : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.var vSm1) = evalSub s₂ ρ L (.var vSm1))
    (hF : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.var vF) = evalSub s₂ ρ L (.var vF)) :
    SameArithShapeEnv C s₁ s₂ (gateEval CE Cnt u₁) (gateEval CE Cnt u₂) := by
  dsimp only [gateEval]
  let k1 := max u₁.maxVar vSm1 + 1
  let k2 := max u₂.maxVar vSm1 + 1
  have hs : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L pktStride = evalSub s₂ ρ L pktStride :=
    fun ρ L hC => by
      change evalSub s₁ ρ L (.var vSm1) + 1 = evalSub s₂ ρ L (.var vSm1) + 1
      rw [hSm ρ L hC]
  have hw : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L pktWTerm = evalSub s₂ ρ L pktWTerm :=
    fun ρ L hC => by
      change evalSub s₁ ρ L (.var vF) * (evalSub s₁ ρ L (.var vSm1) + 1) + 4 =
        evalSub s₂ ρ L (.var vF) * (evalSub s₂ ρ L (.var vSm1) + 1) + 4
      rw [hF ρ L hC, hSm ρ L hC]
  have hu' : ∀ sk ρ L, satArithList C ρ L →
      evalSub (updateEnv s₁ k1 sk) ρ L u₁ = evalSub (updateEnv s₂ k2 sk) ρ L u₂ := fun sk ρ L hC => by
    rw [evalSub_upd_fresh_maxVar k1 u₁ sk (by dsimp only [k1]; omega),
        evalSub_upd_fresh_maxVar k2 u₂ sk (by dsimp only [k2]; omega)]
    exact hu ρ L hC
  have hs' : ∀ sk ρ L, satArithList C ρ L →
      evalSub (updateEnv s₁ k1 sk) ρ L pktStride = evalSub (updateEnv s₂ k2 sk) ρ L pktStride :=
    fun sk ρ L hC => by
      change evalSub (updateEnv s₁ k1 sk) ρ L (.var vSm1) + 1 =
        evalSub (updateEnv s₂ k2 sk) ρ L (.var vSm1) + 1
      dsimp only [evalSub, NumTerm.evalLen]
      rw [updateEnv_ne _ _ (by dsimp only [k1]; omega), updateEnv_ne _ _ (by dsimp only [k2]; omega)]
      exact congrArg (· + 1) (hSm ρ L hC)
  have hk' : ∀ sk ρ L, satArithList C ρ L →
      evalSub (updateEnv s₁ k1 sk) ρ L (.var k1) = evalSub (updateEnv s₂ k2 sk) ρ L (.var k2) :=
    fun _ _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
  refine ⟨⟨⟨rfl, hu⟩, ⟨hs, fun sk => ⟨mem2D_shape sChAct (hs' sk) (hu' sk) (hk' sk),
      mem2D_shape CE (hs' sk) (hu' sk) (hk' sk)⟩⟩⟩,
    ⟨⟨⟨rfl, hu⟩, ⟨hs, fun sk => ⟨mem2D_shape sChAct (hs' sk) (hu' sk) (hk' sk),
      mem2D_shape CE (hs' sk) (hu' sk) (hk' sk)⟩⟩⟩,
     ⟨⟨rfl, hu⟩, sameArithShapeEnv_thGe Cnt hu hs hw⟩⟩⟩

/-- `SameArithShapeEnv` invariance for `semNodeBody`. -/
theorem sameArithShapeEnv_semNodeBody {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    (V CE Cnt : Nat) {u₁ u₂ : NumTerm}
    (hu : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L u₁ = evalSub s₂ ρ L u₂)
    (hN : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.var vN) = evalSub s₂ ρ L (.var vN))
    (hF : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.var vF) = evalSub s₂ ρ L (.var vF))
    (hSm : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.var vSm1) = evalSub s₂ ρ L (.var vSm1)) :
    SameArithShapeEnv C s₁ s₂ (semNodeBody V CE Cnt u₁) (semNodeBody V CE Cnt u₂) := by
  have hs : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L pktStride = evalSub s₂ ρ L pktStride :=
    fun ρ L hC => by
      change evalSub s₁ ρ L (.var vSm1) + 1 = evalSub s₂ ρ L (.var vSm1) + 1
      rw [hSm ρ L hC]
  have hw : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L pktWTerm = evalSub s₂ ρ L pktWTerm :=
    fun ρ L hC => by
      change evalSub s₁ ρ L (.var vF) * (evalSub s₁ ρ L (.var vSm1) + 1) + 4 =
        evalSub s₂ ρ L (.var vF) * (evalSub s₂ ρ L (.var vSm1) + 1) + 4
      rw [hF ρ L hC, hSm ρ L hC]
  have hn := sameArithShapeEnv_nodeVal V hu hF (C := C)
  have hth := sameArithShapeEnv_thGe Cnt hu hs hw (C := C)
  let v1 := max u₁.maxVar vN + 1; let v2 := max u₂.maxVar vN + 1
  let k1 := max u₁.maxVar vSm1 + 1; let k2 := max u₂.maxVar vSm1 + 1
  have huV : ∀ sv ρ L, satArithList C ρ L →
      evalSub (updateEnv s₁ v1 sv) ρ L u₁ = evalSub (updateEnv s₂ v2 sv) ρ L u₂ := fun sv ρ L hC => by
    rw [evalSub_upd_fresh_maxVar v1 u₁ sv (by dsimp only [v1]; omega),
        evalSub_upd_fresh_maxVar v2 u₂ sv (by dsimp only [v2]; omega)]
    exact hu ρ L hC
  have hNV : ∀ sv ρ L, satArithList C ρ L →
      evalSub (updateEnv s₁ v1 sv) ρ L (.var vN) = evalSub (updateEnv s₂ v2 sv) ρ L (.var vN) :=
    fun sv ρ L hC => by
      dsimp only [evalSub, NumTerm.evalLen]
      rw [updateEnv_ne _ _ (by dsimp only [v1]; omega), updateEnv_ne _ _ (by dsimp only [v2]; omega)]
      exact hN ρ L hC
  have hvV : ∀ sv ρ L, satArithList C ρ L →
      evalSub (updateEnv s₁ v1 sv) ρ L (.var v1) = evalSub (updateEnv s₂ v2 sv) ρ L (.var v2) :=
    fun _ _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
  have huK : ∀ sk ρ L, satArithList C ρ L →
      evalSub (updateEnv s₁ k1 sk) ρ L u₁ = evalSub (updateEnv s₂ k2 sk) ρ L u₂ := fun sk ρ L hC => by
    rw [evalSub_upd_fresh_maxVar k1 u₁ sk (by dsimp only [k1]; omega),
        evalSub_upd_fresh_maxVar k2 u₂ sk (by dsimp only [k2]; omega)]
    exact hu ρ L hC
  have hsK : ∀ sk ρ L, satArithList C ρ L →
      evalSub (updateEnv s₁ k1 sk) ρ L pktStride = evalSub (updateEnv s₂ k2 sk) ρ L pktStride :=
    fun sk ρ L hC => by
      change evalSub (updateEnv s₁ k1 sk) ρ L (.var vSm1) + 1 =
        evalSub (updateEnv s₂ k2 sk) ρ L (.var vSm1) + 1
      dsimp only [evalSub, NumTerm.evalLen]
      rw [updateEnv_ne _ _ (by dsimp only [k1]; omega), updateEnv_ne _ _ (by dsimp only [k2]; omega)]
      exact congrArg (· + 1) (hSm ρ L hC)
  have hkK : ∀ sk ρ L, satArithList C ρ L →
      evalSub (updateEnv s₁ k1 sk) ρ L (.var k1) = evalSub (updateEnv s₂ k2 sk) ρ L (.var k2) :=
    fun _ _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
  have hExV : SameArithShapeEnv C s₁ s₂
      (.bEx v1 (.var vN) (.and (mem2D sVarLit (.var vN) u₁ (.var v1)) (.mem (.var v1) sAlpha)))
      (.bEx v2 (.var vN) (.and (mem2D sVarLit (.var vN) u₂ (.var v2)) (.mem (.var v2) sAlpha))) :=
    ⟨hN, fun sv => ⟨mem2D_shape sVarLit (hNV sv) (huV sv) (hvV sv), ⟨rfl, hvV sv⟩⟩⟩
  have hAllK : SameArithShapeEnv C s₁ s₂
      (.bAll k1 pktStride (.imp (mem2D sChAct pktStride u₁ (.var k1)) (mem2D CE pktStride u₁ (.var k1))))
      (.bAll k2 pktStride (.imp (mem2D sChAct pktStride u₂ (.var k2)) (mem2D CE pktStride u₂ (.var k2)))) :=
    ⟨hs, fun sk => ⟨mem2D_shape sChAct (hsK sk) (huK sk) (hkK sk),
      mem2D_shape CE (hsK sk) (huK sk) (hkK sk)⟩⟩
  have hExK : SameArithShapeEnv C s₁ s₂
      (.bEx k1 pktStride (.and (mem2D sChAct pktStride u₁ (.var k1)) (mem2D CE pktStride u₁ (.var k1))))
      (.bEx k2 pktStride (.and (mem2D sChAct pktStride u₂ (.var k2)) (mem2D CE pktStride u₂ (.var k2)))) :=
    ⟨hs, fun sk => ⟨mem2D_shape sChAct (hsK sk) (huK sk) (hkK sk),
      mem2D_shape CE (hsK sk) (huK sk) (hkK sk)⟩⟩
  refine ⟨⟨⟨rfl, hu⟩, ⟨⟨hn, hExV⟩, ⟨hExV, hn⟩⟩⟩, ?_⟩
  refine ⟨⟨⟨⟨rfl, hu⟩, ⟨rfl, hu⟩⟩, hn⟩, ?_⟩
  refine ⟨⟨⟨⟨rfl, hu⟩, ⟨rfl, hu⟩⟩, hn⟩, ?_⟩
  refine ⟨⟨⟨⟨rfl, hu⟩, ⟨rfl, hu⟩⟩, ⟨⟨hn, hAllK⟩, ⟨hAllK, hn⟩⟩⟩, ?_⟩
  refine ⟨⟨⟨⟨rfl, hu⟩, ⟨rfl, hu⟩⟩, ⟨⟨hn, hExK⟩, ⟨hExK, hn⟩⟩⟩, ?_⟩
  exact ⟨⟨⟨rfl, hu⟩, ⟨rfl, hu⟩⟩, ⟨⟨hn, hth⟩, ⟨hth, hn⟩⟩⟩

/-- Extracts conjunct `idx` (`< fs.length`) from `andListForm fs`. -/
def v0AndListAt : (fs : List SigmaB0Form) → (idx : Nat) →
    V0ExtProof [andListForm fs] [fs.getD idx (.const true)]
  | [], _ => v0W .constTrueR (by v0r) (by v0r)
  | [f], 0 => .ax f
  | [_], _ + 1 => v0W .constTrueR (by v0r) (by v0r)
  | f :: g :: fs, 0 => v0AndL f (andListForm (g :: fs)) (v0W (.ax f) (by v0r) (by v0r))
  | f :: g :: fs, idx + 1 =>
      v0Cut1 (andListForm (g :: fs))
        (v0AndL f (andListForm (g :: fs)) (v0W (.ax (andListForm (g :: fs))) (by v0r) (by v0r)))
        (v0W (v0AndListAt (g :: fs) idx) (by v0r) (by v0r))

/-- Introduces `orListForm fs` from disjunct `idx` (`< fs.length`). -/
def v0OrListAt : (fs : List SigmaB0Form) → (idx : Nat) →
    idx < fs.length → V0ExtProof [fs.getD idx (.const false)] [orListForm fs]
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | [f], 0, _ => .ax f
  | [_], _ + 1, h => absurd h (by simp)
  | f :: g :: fs, 0, _ => .orR₁ f (orListForm (g :: fs)) (.ax f)
  | f :: g :: fs, idx + 1, h =>
      .orR₂ f (orListForm (g :: fs)) (v0OrListAt (g :: fs) idx (Nat.succ_lt_succ_iff.mp h))

/-- Eliminates `orListForm fs` given a branch proof for every index `idx < fs.length`. -/
def v0OrListElim : (fs : List SigmaB0Form) → {Γ Δ : List SigmaB0Form} →
    ((idx : Nat) → idx < fs.length → V0ExtProof (fs.getD idx (.const false) :: Γ) Δ) →
    V0ExtProof (orListForm fs :: Γ) Δ
  | [], Γ, Δ, _ => by
      change V0ExtProof (.const false :: Γ) Δ
      exact v0W .constFalseL (by v0r) (by v0r)
  | [f], _, _, h => h 0 (Nat.zero_lt_succ 0)
  | f :: g :: fs, Γ, Δ, h =>
      .orL f (orListForm (g :: fs))
        (h 0 (Nat.zero_lt_succ _))
        (v0OrListElim (g :: fs) fun i hi => h (i + 1) (Nat.succ_lt_succ hi))

/-! ### Section 3B-2: Structural `pktValidCode` Extractors & Node/Depth Algebra -/

/-- A `NumTerm` is clean for `pktValidCode` binders iff it contains no variables in `[10, 30)`. -/
def cleanTerm (u : NumTerm) : Prop :=
  ∀ y, 10 ≤ y → y < 30 → numTermHasVar y u = false

/-- Freshness helper: variables `≥ 30` or `< 10` satisfy `cleanTerm`. -/
theorem cleanTerm_var {z : Nat} (hz : z < 10 ∨ 30 ≤ z) : cleanTerm (.var z) := by
  intro y hy1 hy2
  dsimp only [numTermHasVar]
  exact decide_eq_false (by omega)

/-- Predicate checking that every bound variable of `φ` lies strictly in `[10, 30)`. -/
def bindersIn10_30 : SigmaB0Form → Bool :=
  bindersAvoid (fun y => !(decide (10 ≤ y) && decide (y < 30)))

private theorem bindersAvoid_mono' {p q : Nat → Bool} (hpq : ∀ y, p y = true → q y = true) :
    ∀ φ : SigmaB0Form, bindersAvoid q φ = true → bindersAvoid p φ = true
  | .eq _ _, h | .le _ _, h | .lt _ _, h | .mem _ _, h | .const _, h => h
  | .neg φ, h => bindersAvoid_mono' hpq φ h
  | .and φ ψ, h | .or φ ψ, h => by
      simp only [bindersAvoid, Bool.and_eq_true] at h ⊢
      exact ⟨bindersAvoid_mono' hpq φ h.1, bindersAvoid_mono' hpq ψ h.2⟩
  | .bAll y _ φ, h | .bEx y _ φ, h => by
      simp only [bindersAvoid, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
      refine ⟨?_, bindersAvoid_mono' hpq φ h.2⟩
      by_cases hp : p y = true
      · exact absurd (hpq y hp) (by rw [h.1]; decide)
      · cases hpv : p y <;> simp_all

/-- Non-capturing `sameShapeRaw` for any `x` and `s` when binders stay in `[10, 30)` and `cleanTerm s`. -/
theorem sameShapeRaw_clean {x : Nat} {s : NumTerm} {φ : SigmaB0Form}
    (hx : bindersAvoid (fun y => decide (y = x)) φ = true)
    (hB : bindersIn10_30 φ = true) (hs : cleanTerm s) :
    SameArithShapeEnv [] (updateEnv NumTerm.var x s) NumTerm.var φ (φ.substNumRaw x s) := by
  refine sameShapeRaw (bindersAvoid_mono' (p := fun y => decide (y = x) || numTermHasVar y s)
    (q := fun y => decide (y = x) || !(decide (10 ≤ y) && decide (y < 30))) ?_ φ
    (bindersAvoid_or φ hx hB))
  intro y hy
  rcases Bool.or_eq_true _ _ |>.mp hy with h1 | h2
  · simp [h1]
  · by_cases hlo : 10 ≤ y <;> by_cases hhi : y < 30
    · exact absurd h2 (by rw [hs y hlo hhi]; decide)
    · simp [hlo, hhi]
    · simp [hlo]
    · simp [hlo]

/-- Helper deriving equality-preserved `V0ExtProof` for `nodeVal V` from an arithmetic equation. -/
def v0_nodeVal_substEq (V : Nat) (s₁ s₂ : NumTerm) :
    V0ExtProof [.eq s₁ s₂, nodeVal V s₁] [nodeVal V s₂] :=
  (v0ShapeEqCond [.eq s₁ s₂] (fun _ h => by rcases List.mem_singleton.mp h with rfl; rfl)
    (nodeVal V s₁) (nodeVal V s₂)
    (sameArithShapeEnv_nodeVal V
      (fun ρ L hC => of_decide_eq_true (hC _ List.mem_cons_self))
      (fun _ _ _ => rfl))).1

/-- Helper deriving equality-preserved `V0ExtProof` for `thGe Cnt` from an arithmetic equation. -/
def v0_thGe_substEq (Cnt : Nat) (s₁ s₂ : NumTerm) :
    V0ExtProof [.eq s₁ s₂, thGe Cnt s₁] [thGe Cnt s₂] :=
  (v0ShapeEqCond [.eq s₁ s₂] (fun _ h => by rcases List.mem_singleton.mp h with rfl; rfl)
    (thGe Cnt s₁) (thGe Cnt s₂)
    (sameArithShapeEnv_thGe Cnt
      (fun ρ L hC => of_decide_eq_true (hC _ List.mem_cons_self))
      (fun _ _ _ => rfl) (fun _ _ _ => rfl))).1

/-- `V⁰` extracts positive node count `0 < vF` and positive step count `0 < vM` from `pktValidCode d`. -/
def v0_pkt_pos_vF (d : Nat) : V0ExtProof [pktValidCode d] [.lt .zero (.var vF)] := by
  dsimp only [pktValidCode]
  exact v0AndListAt _ 0

/-- `V⁰` extracts positive step count `0 < vM` from `pktValidCode d`. -/
def v0_pkt_pos_vM (d : Nat) : V0ExtProof [pktValidCode d] [.lt .zero (.var vM)] := by
  dsimp only [pktValidCode]
  exact v0AndListAt _ 1

/-- Convenience `v0Cut1` + `v0BAllUse` helper keeping `(Γ, Δ)` fixed with zero metavariable ambiguity. -/
private def v0CutBAllUse {Γ Δ : List SigmaB0Form} (x : Nat) (b s : NumTerm) (φ φs : SigmaB0Form)
    (hshape : SameArithShapeEnv [] (updateEnv NumTerm.var x s) NumTerm.var φ φs)
    (hall : V0ExtProof Γ [.bAll x b φ]) (hlt : V0ExtProof Γ [.lt s b])
    (hcont : V0ExtProof (φs :: Γ) Δ) : V0ExtProof Γ Δ :=
  v0Cut1 (.bAll x b φ) hall
    (v0BAllUse x b s φ φs hshape (v0W hlt (by v0r) (by v0r)) hcont)

/-- `V⁰` proves any two distinct `PKT` node-kind bits `(k₁, k₂) ∈ pktKindPairs` are disjoint. -/
def v0_pkt_kind_pair_disj (d : Nat) (u : NumTerm) (hu : cleanTerm u) (idx : Nat)
    (hidx : idx < pktKindPairs.length) :
    V0ExtProof
      [pktValidCode d, .lt u (.var vF),
       .mem u (pktKindPairs.getD idx (sKindVar, sKindC0)).1,
       .mem u (pktKindPairs.getD idx (sKindVar, sKindC0)).2] [] := by
  let kinds : SigmaB0Form := orListForm
    [.mem (.var 14) sKindVar, .mem (.var 14) sKindC0, .mem (.var 14) sKindC1,
     .mem (.var 14) sKindNeg, .mem (.var 14) sKindAnd, .mem (.var 14) sKindOr, .mem (.var 14) sKindTh]
  let pairs : SigmaB0Form := andListForm
    (pktKindPairs.map fun q => .neg (.and (.mem (.var 14) q.1) (.mem (.var 14) q.2)))
  let raw : SigmaB0Form := .and kinds pairs
  let p := pktKindPairs.getD idx (sKindVar, sKindC0)
  have hno : bindersAvoid (fun y => decide (y = 14)) raw = true := by decide
  have hB : bindersIn10_30 raw = true := by decide
  have h2₀ : V0ExtProof [pktValidCode d] [.bAll 14 (.var vF) raw] := by
    dsimp only [pktValidCode]; exact v0AndListAt _ 2
  have h2 : V0ExtProof [pktValidCode d, .lt u (.var vF), .mem u p.1, .mem u p.2]
      [.bAll 14 (.var vF) raw] :=
    v0W h2₀ (by v0r) (by v0r)
  refine v0CutBAllUse 14 (.var vF) u raw (raw.substNumRaw 14 u)
    (sameShapeRaw_clean hno hB hu) h2 (v0W (.ax (.lt u (.var vF))) (by v0r) (by v0r)) ?_
  let pairsU : List SigmaB0Form := pktKindPairs.map fun q => .neg (.and (.mem u q.1) (.mem u q.2))
  let kindsU : SigmaB0Form := orListForm
    [.mem u sKindVar, .mem u sKindC0, .mem u sKindC1,
     .mem u sKindNeg, .mem u sKindAnd, .mem u sKindOr, .mem u sKindTh]
  have heq : raw.substNumRaw 14 u = .and kindsU (andListForm pairsU) := by
    dsimp only [raw, kinds, pairs, pairsU, kindsU, pktKindPairs, SigmaB0Form.substNumRaw,
      SigmaB0Form.neg, orListForm, andListForm, NumTerm.substNum]
    rfl
  have hmap : pairsU.getD idx (.const true) = .neg (.and (.mem u p.1) (.mem u p.2)) := by
    simp only [pairsU, p, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hidx, Option.map_some, Option.getD_some]
  have hand : V0ExtProof [raw.substNumRaw 14 u] [.neg (.and (.mem u p.1) (.mem u p.2))] := by
    rw [heq]
    have handR : V0ExtProof [.and kindsU (andListForm pairsU)] [andListForm pairsU] :=
      v0AndL kindsU (andListForm pairsU) (v0W (.ax (andListForm pairsU)) (by v0r) (by v0r))
    have hget : V0ExtProof [andListForm pairsU] [.neg (.and (.mem u p.1) (.mem u p.2))] := by
      have hg := v0AndListAt pairsU idx
      rw [hmap] at hg
      exact hg
    exact v0Cut1 (andListForm pairsU) handR (v0W hget (by v0r) (by v0r))
  exact v0Cut1 (.neg (.and (.mem u p.1) (.mem u p.2))) (v0W hand (by v0r) (by v0r))
    (v0W (buildV0ExtTT (v0EnvOf [.mem u p.1, .mem u p.2]) 2
      [.neg (.and (.atom 0) (.atom 1)), .atom 0, .atom 1] [] rfl) (by v0r) (by v0r))

/-- Negation-channel existence (`u ∈ sKindNeg → ∃ c < vF, sNegCh(u, c)`). -/
def v0_pkt_neg_ch (d : Nat) (u : NumTerm) (hu : cleanTerm u) :
    V0ExtProof [pktValidCode d, .lt u (.var vF), .mem u sKindNeg]
      [.bEx 18 (.var vF) (mem2D sNegCh (.var vF) u (.var 18))] := by
  let raw : SigmaB0Form := SigmaB0Form.imp (.mem (.var 15) sKindNeg)
    (.bEx 18 (.var vF) (mem2D sNegCh (.var vF) (.var 15) (.var 18)))
  have h5₀ : V0ExtProof [pktValidCode d] [.bAll 15 (.var vF) raw] := by
    dsimp only [pktValidCode]; exact v0AndListAt _ 5
  have h5 : V0ExtProof [pktValidCode d, .lt u (.var vF), .mem u sKindNeg]
      [.bAll 15 (.var vF) raw] :=
    v0W h5₀ (by v0r) (by v0r)
  refine v0CutBAllUse 15 (.var vF) u raw (raw.substNumRaw 15 u)
    (sameShapeRaw_clean (by decide) (by decide) hu) h5
    (v0W (.ax (.lt u (.var vF))) (by v0r) (by v0r)) ?_
  have heq : raw.substNumRaw 15 u =
      SigmaB0Form.imp (.mem u sKindNeg) (.bEx 18 (.var vF) (mem2D sNegCh (.var vF) u (.var 18))) := by
    simp [raw, SigmaB0Form.substNumRaw, SigmaB0Form.imp, mem2D, NumTerm.substNum, vF]
  rw [heq]
  exact v0ImpElim (.mem u sKindNeg) (.bEx 18 (.var vF) (mem2D sNegCh (.var vF) u (.var 18)))
    (v0W (.ax (SigmaB0Form.imp (.mem u sKindNeg) (.bEx 18 (.var vF) (mem2D sNegCh (.var vF) u (.var 18)))))
      (by v0r) (by v0r))
    (v0W (.ax (.mem u sKindNeg)) (by v0r) (by v0r))

/-- Base-node existence (`∃ b < vF, sBase(u, b) ∧ ¬ b ∈ sKindNeg`). -/
def v0_pkt_base_ex (d : Nat) (u : NumTerm) (hu : cleanTerm u) :
    V0ExtProof [pktValidCode d, .lt u (.var vF)]
      [.bEx 15 (.var vF) (.and (mem2D sBase (.var vF) u (.var 15)) (.neg (.mem (.var 15) sKindNeg)))] := by
  let raw : SigmaB0Form := SigmaB0Form.bEx 15 (.var vF)
    (.and (mem2D sBase (.var vF) (.var 14) (.var 15)) (.neg (.mem (.var 15) sKindNeg)))
  have h6₀ : V0ExtProof [pktValidCode d] [.bAll 14 (.var vF) raw] := by
    dsimp only [pktValidCode]; exact v0AndListAt _ 6
  have h6 : V0ExtProof [pktValidCode d, .lt u (.var vF)] [.bAll 14 (.var vF) raw] :=
    v0W h6₀ (by v0r) (by v0r)
  refine v0CutBAllUse 14 (.var vF) u raw (raw.substNumRaw 14 u)
    (sameShapeRaw_clean (by decide) (by decide) hu) h6
    (v0W (.ax (.lt u (.var vF))) (by v0r) (by v0r)) ?_
  have heq : raw.substNumRaw 14 u = .bEx 15 (.var vF)
      (.and (mem2D sBase (.var vF) u (.var 15)) (.neg (.mem (.var 15) sKindNeg))) := by
    simp [raw, SigmaB0Form.substNumRaw, mem2D, NumTerm.substNum, vF]
  rw [heq]
  exact v0W (.ax (.bEx 15 (.var vF)
    (.and (mem2D sBase (.var vF) u (.var 15)) (.neg (.mem (.var 15) sKindNeg))))) (by v0r) (by v0r)

/-- If variable `x` does not occur in `t`, `t.substNum x s = t`. -/
private theorem numTerm_substNum_unused (x : Nat) (s : NumTerm) :
    ∀ t : NumTerm, numTermHasVar x t = false → t.substNum x s = t
  | .var y, h => by
      dsimp only [numTermHasVar] at h
      have hne : y ≠ x := decide_eq_false_iff_not.mp h
      dsimp only [NumTerm.substNum]; simp [hne]
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add a b, h => by
      dsimp only [numTermHasVar] at h; have hp := or_eq_false_pair h
      dsimp only [NumTerm.substNum]
      rw [numTerm_substNum_unused x s a hp.1, numTerm_substNum_unused x s b hp.2]
  | .mul a b, h => by
      dsimp only [numTermHasVar] at h; have hp := or_eq_false_pair h
      dsimp only [NumTerm.substNum]
      rw [numTerm_substNum_unused x s a hp.1, numTerm_substNum_unused x s b hp.2]

/-- Base-node uniqueness (`sBase(u, b₁) ∧ sBase(u, b₂) → b₁ = b₂`). -/
def v0_pkt_base_uniq (d : Nat) (u b₁ b₂ : NumTerm)
    (hu : cleanTerm u) (hb1 : cleanTerm b₁) (hb2 : cleanTerm b₂) :
    V0ExtProof [pktValidCode d, .lt u (.var vF), .lt b₁ (.var vF), .lt b₂ (.var vF),
        mem2D sBase (.var vF) u b₁, mem2D sBase (.var vF) u b₂]
      [.eq b₁ b₂] := by
  let b2f : SigmaB0Form := SigmaB0Form.imp (.and (mem2D sBase (.var vF) (.var 14) (.var 24))
    (mem2D sBase (.var vF) (.var 14) (.var 25))) (.eq (.var 24) (.var 25))
  let f2 : SigmaB0Form := SigmaB0Form.bAll 24 (.var vF) (.bAll 25 (.var vF) b2f)
  let g2 : SigmaB0Form := SigmaB0Form.bAll 25 (.var vF)
    (.imp (.and (mem2D sBase (.var vF) u (.var 24)) (mem2D sBase (.var vF) u (.var 25)))
      (.eq (.var 24) (.var 25)))
  let h2 : SigmaB0Form := SigmaB0Form.imp
    (.and (mem2D sBase (.var vF) u b₁) (mem2D sBase (.var vF) u (.var 25))) (.eq b₁ (.var 25))
  have h7₀ : V0ExtProof [pktValidCode d] [.bAll 14 (.var vF) f2] := by
    dsimp only [pktValidCode]; exact v0AndListAt _ 7
  have h7 : V0ExtProof [pktValidCode d, .lt u (.var vF), .lt b₁ (.var vF), .lt b₂ (.var vF),
      mem2D sBase (.var vF) u b₁, mem2D sBase (.var vF) u b₂] [.bAll 14 (.var vF) f2] :=
    v0W h7₀ (by v0r) (by v0r)
  refine v0CutBAllUse 14 (.var vF) u f2 (f2.substNumRaw 14 u)
    (sameShapeRaw_clean (by decide) (by decide) hu) h7
    (v0W (.ax (.lt u (.var vF))) (by v0r) (by v0r)) ?_
  have heq1 : f2.substNumRaw 14 u = .bAll 24 (.var vF) g2 := by
    simp [f2, g2, b2f, SigmaB0Form.substNumRaw, SigmaB0Form.imp, mem2D, NumTerm.substNum, vF]
  rw [heq1]
  have hno24 : bindersAvoid (fun y => decide (y = 24)) g2 = true := by
    simp [g2, bindersAvoid, SigmaB0Form.imp, mem2D]
  have hB24 : bindersIn10_30 g2 = true := by
    simp [g2, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D]
  refine v0CutBAllUse 24 (.var vF) b₁ g2 (g2.substNumRaw 24 b₁)
    (sameShapeRaw_clean hno24 hB24 hb1)
    (v0W (.ax (.bAll 24 (.var vF) g2)) (by v0r) (by v0r))
    (v0W (.ax (.lt b₁ (.var vF))) (by v0r) (by v0r)) ?_
  have hu24 : u.substNum 24 b₁ = u := numTerm_substNum_unused 24 b₁ u (hu 24 (by decide) (by decide))
  have heq2 : g2.substNumRaw 24 b₁ = .bAll 25 (.var vF) h2 := by
    simp [g2, h2, SigmaB0Form.substNumRaw, SigmaB0Form.imp, mem2D, NumTerm.substNum, hu24, vF]
  rw [heq2]
  have hno25 : bindersAvoid (fun y => decide (y = 25)) h2 = true := by
    simp [h2, bindersAvoid, SigmaB0Form.imp, mem2D]
  have hB25 : bindersIn10_30 h2 = true := by
    simp [h2, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D]
  refine v0CutBAllUse 25 (.var vF) b₂ h2 (h2.substNumRaw 25 b₂)
    (sameShapeRaw_clean hno25 hB25 hb2)
    (v0W (.ax (.bAll 25 (.var vF) h2)) (by v0r) (by v0r))
    (v0W (.ax (.lt b₂ (.var vF))) (by v0r) (by v0r)) ?_
  have hu25 : u.substNum 25 b₂ = u := numTerm_substNum_unused 25 b₂ u (hu 25 (by decide) (by decide))
  have hb125 : b₁.substNum 25 b₂ = b₁ :=
    numTerm_substNum_unused 25 b₂ b₁ (hb1 25 (by decide) (by decide))
  let hyp : SigmaB0Form := .and (mem2D sBase (.var vF) u b₁) (mem2D sBase (.var vF) u b₂)
  have heq3 : h2.substNumRaw 25 b₂ = .imp hyp (.eq b₁ b₂) := by
    simp [h2, hyp, SigmaB0Form.substNumRaw, SigmaB0Form.imp, mem2D, NumTerm.substNum, hu25, hb125, vF]
  rw [heq3]
  exact v0ImpElim hyp (.eq b₁ b₂)
    (v0W (.ax (.imp hyp (.eq b₁ b₂))) (by v0r) (by v0r))
    (.andR (mem2D sBase (.var vF) u b₁) (mem2D sBase (.var vF) u b₂)
      (v0W (.ax (mem2D sBase (.var vF) u b₁)) (by v0r) (by v0r))
      (v0W (.ax (mem2D sBase (.var vF) u b₂)) (by v0r) (by v0r)))

/-- Helper: `numConst k` contains no numeric variables. -/
theorem numConst_hasVar (y k : Nat) : numTermHasVar y (numConst k) = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
      cases k with
      | zero => rfl
      | succ m =>
          dsimp only [numConst, numTermHasVar]
          rw [ih]
          rfl

/-- Helper: substituting into `numConst k` leaves it unchanged. -/
theorem numConst_substNum (x : Nat) (s : NumTerm) (k : Nat) : (numConst k).substNum x s = numConst k :=
  numTerm_substNum_unused x s (numConst k) (numConst_hasVar x k)

/-- `cleanTerm` holds for `.zero`. -/
theorem cleanTerm_zero : cleanTerm .zero := fun _ _ _ => rfl

/-- `cleanTerm` holds for `.one`. -/
theorem cleanTerm_one : cleanTerm .one := fun _ _ _ => rfl

/-- `cleanTerm` holds for `numConst k`. -/
theorem cleanTerm_numConst (k : Nat) : cleanTerm (numConst k) :=
  fun y _ _ => numConst_hasVar y k

/-- `cleanTerm` is closed under `.add`. -/
theorem cleanTerm_add {a b : NumTerm} (ha : cleanTerm a) (hb : cleanTerm b) : cleanTerm (.add a b) :=
  fun y h1 h2 => by dsimp only [numTermHasVar]; rw [ha y h1 h2, hb y h1 h2]; rfl

/-- `cleanTerm` is closed under `.mul`. -/
theorem cleanTerm_mul {a b : NumTerm} (ha : cleanTerm a) (hb : cleanTerm b) : cleanTerm (.mul a b) :=
  fun y h1 h2 => by dsimp only [numTermHasVar]; rw [ha y h1 h2, hb y h1 h2]; rfl

/-- `cleanTerm` holds for `pktStride`. -/
theorem cleanTerm_pktStride : cleanTerm pktStride :=
  cleanTerm_add (cleanTerm_var (Or.inl (by decide))) cleanTerm_one

/-- `cleanTerm` holds for `pktCELen`. -/
theorem cleanTerm_pktCELen : cleanTerm pktCELen :=
  cleanTerm_mul (cleanTerm_var (Or.inl (by decide))) cleanTerm_pktStride

/-- `cleanTerm` holds for `pktWTerm`. -/
theorem cleanTerm_pktWTerm : cleanTerm pktWTerm :=
  cleanTerm_add cleanTerm_pktCELen (cleanTerm_numConst 4)

/-- List max-var helper: any member's `maxVar` is at most `listMaxVar Γ`. -/
theorem listMaxVar_mem : ∀ (Γ : List SigmaB0Form) (φ : SigmaB0Form),
    φ ∈ Γ → φ.maxVar ≤ listMaxVar Γ
  | _ :: _, _, .head _ => le_max_left _ _
  | _ :: Γ, φ, .tail _ h => le_trans (listMaxVar_mem Γ φ h) (le_max_right _ _)

/-- Positional `maxVar` lower bound across `orListForm`. -/
theorem orListForm_getD_maxVar : ∀ (fs : List SigmaB0Form) (i : Nat),
    i < fs.length → (fs.getD i (.const false)).maxVar ≤ (orListForm fs).maxVar
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | [_], 0, _ => le_refl _
  | [_], _ + 1, h => absurd h (by simp)
  | f :: g :: fs, 0, _ => le_max_left _ _
  | f :: g :: fs, i + 1, h =>
      le_trans (orListForm_getD_maxVar (g :: fs) i (Nat.succ_lt_succ_iff.mp h)) (le_max_right _ _)

private theorem le_maxVar_andList_at19 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 :
    SigmaB0Form) :
    c19.maxVar ≤ (andListForm [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9,
      c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20]).maxVar := by
  dsimp only [andListForm, SigmaB0Form.maxVar]
  iterate 19 apply le_max_of_le_right
  exact le_max_left _ _

private theorem le_maxVar_orList_at5 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : SigmaB0Form) :
    c5.maxVar ≤ (orListForm [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]).maxVar := by
  dsimp only [orListForm, SigmaB0Form.maxVar]
  iterate 5 apply le_max_of_le_right
  exact le_max_left _ _

/-- Lower bound `29 ≤ (pktValidCode d).maxVar`, so fresh eigenvariables over `pktValidCode d` are `≥ 30`. -/
theorem pktValidCode_maxVar_ge_29 (d : Nat) : 29 ≤ (pktValidCode d).maxVar := by
  have hcut : 29 ≤ (pktStepValidAt (.var 10)).maxVar := by
    dsimp only [pktStepValidAt]
    exact le_trans (by decide) (le_maxVar_orList_at5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  have hle : (SigmaB0Form.bAll 10 (.var vM) (pktStepValidAt (.var 10))).maxVar ≤ (pktValidCode d).maxVar := by
    dsimp only [pktValidCode]
    exact le_maxVar_andList_at19 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  dsimp only [SigmaB0Form.maxVar] at hle
  omega

/-- Freshness corollary: any variable exceeding `listMaxVar Γ` when `pktValidCode d ∈ Γ` is `cleanTerm`. -/
theorem cleanTerm_fresh_of_valid {d z : Nat} {Γ : List SigmaB0Form}
    (hmem : pktValidCode d ∈ Γ) (hz : listMaxVar Γ < z) : cleanTerm (.var z) := by
  have h29 := pktValidCode_maxVar_ge_29 d
  have hle : (pktValidCode d).maxVar ≤ listMaxVar Γ := listMaxVar_mem Γ (pktValidCode d) hmem
  exact cleanTerm_var (Or.inr (by omega))

/-- Unpacks the second context item (`A.and B`) cleanly without reordering manually. -/
def v0AndL1 {H A B : SigmaB0Form} {Γ Δ : List SigmaB0Form}
    (h : V0ExtProof (A :: B :: H :: Γ) Δ) : V0ExtProof (H :: A.and B :: Γ) Δ :=
  v0W (v0AndL A B (Γ := H :: Γ) (v0W h (by v0r) (by v0r))) (by v0r) (by v0r)

/-- Existential elimination with automatic `cleanTerm (.var z)` witness from `pktValidCode d ∈ Γ`. -/
def v0BExElimClean (d : Nat) {Γ Δ : List SigmaB0Form} (x : Nat) (b : NumTerm) (φ : SigmaB0Form)
    (hnoX : bindersAvoid (fun y => decide (y = x)) φ = true)
    (hmem : pktValidCode d ∈ Γ)
    (hbody : ∀ z, cleanTerm (.var z) →
      max b.maxVar (max φ.maxVar (max (listMaxVar Γ) (listMaxVar Δ))) < z →
      V0ExtProof (.lt (.var z) b :: φ.substNumRaw x (.var z) :: Γ) Δ) :
    V0ExtProof (.bEx x b φ :: Γ) Δ :=
  v0BExElimRaw x b φ hnoX fun z hz =>
    hbody z (cleanTerm_fresh_of_valid hmem
      (lt_of_le_of_lt (le_max_left _ _) (lt_of_le_of_lt (le_max_right _ _) (lt_of_le_of_lt (le_max_right _ _) hz)))) hz

/-- Existential elimination on the second context item (`H :: .bEx x b φ :: Γ`), yielding `cleanTerm (.var z)`. -/
def v0BExElimClean1 (d : Nat) {H : SigmaB0Form} {Γ Δ : List SigmaB0Form}
    (x : Nat) (b : NumTerm) (φ : SigmaB0Form)
    (hnoX : bindersAvoid (fun y => decide (y = x)) φ = true)
    (hmem : pktValidCode d ∈ Γ)
    (hbody : ∀ z, cleanTerm (.var z) →
      max b.maxVar (max φ.maxVar (max (listMaxVar (H :: Γ)) (listMaxVar Δ))) < z →
      V0ExtProof (.lt (.var z) b :: φ.substNumRaw x (.var z) :: H :: Γ) Δ) :
    V0ExtProof (H :: .bEx x b φ :: Γ) Δ :=
  v0W (v0BExElimClean d x b φ hnoX (List.mem_cons_of_mem H hmem) fun z hzc hz =>
      v0W (hbody z hzc hz) (by v0r) (by v0r)) (by v0r) (by v0r)

/-- Bounded-universal introduction with automatic `cleanTerm (.var z)` witness from `pktValidCode d ∈ Γ`. -/
def v0BAllIntroClean (d : Nat) {Γ Δ : List SigmaB0Form} (x : Nat) (b : NumTerm) (φ : SigmaB0Form)
    (hnoX : bindersAvoid (fun y => decide (y = x)) φ = true)
    (hmem : pktValidCode d ∈ Γ)
    (hbody : ∀ z, cleanTerm (.var z) →
      max b.maxVar (max φ.maxVar (max (listMaxVar Γ) (listMaxVar Δ))) < z →
      V0ExtProof (.lt (.var z) b :: Γ) (φ.substNumRaw x (.var z) :: Δ)) :
    V0ExtProof Γ (.bAll x b φ :: Δ) :=
  v0BAllIntroRaw x b φ hnoX fun z hz =>
    hbody z (cleanTerm_fresh_of_valid hmem
      (lt_of_le_of_lt (le_max_left _ _) (lt_of_le_of_lt (le_max_right _ _) (lt_of_le_of_lt (le_max_right _ _) hz)))) hz

/-- Disjointness between distinct node kinds `(k₁, k₂) ∈ pktKindPairs`. -/
def v0_pkt_kind_disj_sym (d : Nat) (u : NumTerm) (hu : cleanTerm u) (idx : Nat)
    (hidx : idx < pktKindPairs.length) :
    V0ExtProof
      [pktValidCode d, .lt u (.var vF),
       .mem u (pktKindPairs.getD idx (sKindVar, sKindC0)).2,
       .mem u (pktKindPairs.getD idx (sKindVar, sKindC0)).1] [] :=
  v0W (v0_pkt_kind_pair_disj d u hu idx hidx) (by v0r) (by v0r)

/-- Helper eliminating two incompatible node-kind bits `(K₁, K₂)` given an index in `pktKindPairs`. -/
def v0_pkt_two_kinds_bot (d K₁ K₂ : Nat) (u : NumTerm) (hu : cleanTerm u)
    (idx : Nat) (hidx : idx < pktKindPairs.length) (rev : Bool)
    (heq : pktKindPairs.getD idx (sKindVar, sKindC0) = if rev then (K₂, K₁) else (K₁, K₂)) :
    V0ExtProof [pktValidCode d, .lt u (.var vF), .mem u K₁, .mem u K₂] [] :=
  match rev, heq with
  | false, hp => by
      have h := v0_pkt_kind_pair_disj d u hu idx hidx
      rw [hp] at h; exact h
  | true, hp => by
      have h := v0_pkt_kind_disj_sym d u hu idx hidx
      rw [hp] at h; exact h

/-- Any non-negated kind bit (`Var, C0, C1, And, Or, Th`) excludes `sKindNeg`. -/
def v0_pkt_nonNeg_of_posKind (d K : Nat) (u : NumTerm) (hu : cleanTerm u)
    (hK : K = sKindVar ∨ K = sKindC0 ∨ K = sKindC1 ∨ K = sKindAnd ∨ K = sKindOr ∨ K = sKindTh) :
    V0ExtProof [pktValidCode d, .lt u (.var vF), .mem u K] [.neg (.mem u sKindNeg)] :=
  .negR (.mem u sKindNeg)
    (if h0 : K = sKindVar then by
      subst h0; exact v0W (v0_pkt_two_kinds_bot d sKindVar sKindNeg u hu 2 (by decide) false rfl) (by v0r) (by v0r)
    else if h1 : K = sKindC0 then by
      subst h1; exact v0W (v0_pkt_two_kinds_bot d sKindC0 sKindNeg u hu 7 (by decide) false rfl) (by v0r) (by v0r)
    else if h2 : K = sKindC1 then by
      subst h2; exact v0W (v0_pkt_two_kinds_bot d sKindC1 sKindNeg u hu 11 (by decide) false rfl) (by v0r) (by v0r)
    else if h3 : K = sKindAnd then by
      subst h3; exact v0W (v0_pkt_two_kinds_bot d sKindAnd sKindNeg u hu 15 (by decide) true rfl) (by v0r) (by v0r)
    else if h4 : K = sKindOr then by
      subst h4; exact v0W (v0_pkt_two_kinds_bot d sKindOr sKindNeg u hu 16 (by decide) true rfl) (by v0r) (by v0r)
    else if h5 : K = sKindTh then by
      subst h5; exact v0W (v0_pkt_two_kinds_bot d sKindTh sKindNeg u hu 17 (by decide) true rfl) (by v0r) (by v0r)
    else False.elim (by rcases hK with rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction))

/-- Variable-literal existence (`u ∈ sKindVar → ∃ v < vN, sVarLit(u, v)`). -/
def v0_pkt_varLit (d : Nat) (u : NumTerm) (hu : cleanTerm u) :
    V0ExtProof [pktValidCode d, .lt u (.var vF), .mem u sKindVar]
      [.bEx 19 (.var vN) (mem2D sVarLit (.var vN) u (.var 19))] := by
  let raw : SigmaB0Form := SigmaB0Form.imp (.mem (.var 15) sKindVar)
    (.bEx 19 (.var vN) (mem2D sVarLit (.var vN) (.var 15) (.var 19)))
  have h3₀ : V0ExtProof [pktValidCode d] [.bAll 15 (.var vF) raw] := by
    dsimp only [pktValidCode]; exact v0AndListAt _ 3
  have h3 : V0ExtProof [pktValidCode d, .lt u (.var vF), .mem u sKindVar]
      [.bAll 15 (.var vF) raw] :=
    v0W h3₀ (by v0r) (by v0r)
  refine v0CutBAllUse 15 (.var vF) u raw (raw.substNumRaw 15 u)
    (sameShapeRaw_clean (by decide) (by decide) hu) h3
    (v0W (.ax (.lt u (.var vF))) (by v0r) (by v0r)) ?_
  have heq : raw.substNumRaw 15 u =
      SigmaB0Form.imp (.mem u sKindVar) (.bEx 19 (.var vN) (mem2D sVarLit (.var vN) u (.var 19))) := by
    simp [raw, SigmaB0Form.substNumRaw, SigmaB0Form.imp, mem2D, NumTerm.substNum, vN]
  rw [heq]
  exact v0ImpElim (.mem u sKindVar) (.bEx 19 (.var vN) (mem2D sVarLit (.var vN) u (.var 19)))
    (v0W (.ax (SigmaB0Form.imp (.mem u sKindVar) (.bEx 19 (.var vN) (mem2D sVarLit (.var vN) u (.var 19)))))
      (by v0r) (by v0r))
    (v0W (.ax (.mem u sKindVar)) (by v0r) (by v0r))

/-- Variable-literal uniqueness (`sVarLit(u, v₁) ∧ sVarLit(u, v₂) → v₁ = v₂`). -/
def v0_pkt_varLit_uniq (d : Nat) (u v₁ v₂ : NumTerm)
    (hu : cleanTerm u) (hv1 : cleanTerm v₁) (hv2 : cleanTerm v₂) :
    V0ExtProof [pktValidCode d, .lt u (.var vF), .lt v₁ (.var vN), .lt v₂ (.var vN),
        mem2D sVarLit (.var vN) u v₁, mem2D sVarLit (.var vN) u v₂]
      [.eq v₁ v₂] := by
  let b2f : SigmaB0Form := SigmaB0Form.imp (.and (mem2D sVarLit (.var vN) (.var 15) (.var 24))
    (mem2D sVarLit (.var vN) (.var 15) (.var 25))) (.eq (.var 24) (.var 25))
  let f2 : SigmaB0Form := SigmaB0Form.bAll 24 (.var vN) (.bAll 25 (.var vN) b2f)
  let g2 : SigmaB0Form := SigmaB0Form.bAll 25 (.var vN)
    (.imp (.and (mem2D sVarLit (.var vN) u (.var 24)) (mem2D sVarLit (.var vN) u (.var 25)))
      (.eq (.var 24) (.var 25)))
  let h2 : SigmaB0Form := SigmaB0Form.imp
    (.and (mem2D sVarLit (.var vN) u v₁) (mem2D sVarLit (.var vN) u (.var 25))) (.eq v₁ (.var 25))
  have h4₀ : V0ExtProof [pktValidCode d] [.bAll 15 (.var vF) f2] := by
    dsimp only [pktValidCode]; exact v0AndListAt _ 4
  have h4 : V0ExtProof [pktValidCode d, .lt u (.var vF), .lt v₁ (.var vN), .lt v₂ (.var vN),
      mem2D sVarLit (.var vN) u v₁, mem2D sVarLit (.var vN) u v₂] [.bAll 15 (.var vF) f2] :=
    v0W h4₀ (by v0r) (by v0r)
  refine v0CutBAllUse 15 (.var vF) u f2 (f2.substNumRaw 15 u)
    (sameShapeRaw_clean (by decide) (by decide) hu) h4
    (v0W (.ax (.lt u (.var vF))) (by v0r) (by v0r)) ?_
  have heq1 : f2.substNumRaw 15 u = .bAll 24 (.var vN) g2 := by
    simp [f2, g2, b2f, SigmaB0Form.substNumRaw, SigmaB0Form.imp, mem2D, NumTerm.substNum, vN]
  rw [heq1]
  have hno24 : bindersAvoid (fun y => decide (y = 24)) g2 = true := by
    simp [g2, bindersAvoid, SigmaB0Form.imp, mem2D]
  have hB24 : bindersIn10_30 g2 = true := by
    simp [g2, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D]
  refine v0CutBAllUse 24 (.var vN) v₁ g2 (g2.substNumRaw 24 v₁)
    (sameShapeRaw_clean hno24 hB24 hv1)
    (v0W (.ax (.bAll 24 (.var vN) g2)) (by v0r) (by v0r))
    (v0W (.ax (.lt v₁ (.var vN))) (by v0r) (by v0r)) ?_
  have hu24 : u.substNum 24 v₁ = u := numTerm_substNum_unused 24 v₁ u (hu 24 (by decide) (by decide))
  have heq2 : g2.substNumRaw 24 v₁ = .bAll 25 (.var vN) h2 := by
    simp [g2, h2, SigmaB0Form.substNumRaw, SigmaB0Form.imp, mem2D, NumTerm.substNum, hu24, vN]
  rw [heq2]
  have hno25 : bindersAvoid (fun y => decide (y = 25)) h2 = true := by
    simp [h2, bindersAvoid, SigmaB0Form.imp, mem2D]
  have hB25 : bindersIn10_30 h2 = true := by
    simp [h2, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D]
  refine v0CutBAllUse 25 (.var vN) v₂ h2 (h2.substNumRaw 25 v₂)
    (sameShapeRaw_clean hno25 hB25 hv2)
    (v0W (.ax (.bAll 25 (.var vN) h2)) (by v0r) (by v0r))
    (v0W (.ax (.lt v₂ (.var vN))) (by v0r) (by v0r)) ?_
  have hu25 : u.substNum 25 v₂ = u := numTerm_substNum_unused 25 v₂ u (hu 25 (by decide) (by decide))
  have hv125 : v₁.substNum 25 v₂ = v₁ :=
    numTerm_substNum_unused 25 v₂ v₁ (hv1 25 (by decide) (by decide))
  let hyp : SigmaB0Form := .and (mem2D sVarLit (.var vN) u v₁) (mem2D sVarLit (.var vN) u v₂)
  have heq3 : h2.substNumRaw 25 v₂ = .imp hyp (.eq v₁ v₂) := by
    simp [h2, hyp, SigmaB0Form.substNumRaw, SigmaB0Form.imp, mem2D, NumTerm.substNum, hu25, hv125, vN]
  rw [heq3]
  exact v0ImpElim hyp (.eq v₁ v₂)
    (v0W (.ax (.imp hyp (.eq v₁ v₂))) (by v0r) (by v0r))
    (.andR (mem2D sVarLit (.var vN) u v₁) (mem2D sVarLit (.var vN) u v₂)
      (v0W (.ax (mem2D sVarLit (.var vN) u v₁)) (by v0r) (by v0r))
      (v0W (.ax (mem2D sVarLit (.var vN) u v₂)) (by v0r) (by v0r)))

/-- Negation-channel invariant linking `sBase` and flipping `sPar` across `(u, c)`. -/
def v0_pkt_neg_base_par (d : Nat) (u c : NumTerm) (hu : cleanTerm u) (hc : cleanTerm c) :
    V0ExtProof [pktValidCode d, .lt u (.var vF), .lt c (.var vF), .mem u sKindNeg, mem2D sNegCh (.var vF) u c]
      [.and
        (.bAll 15 (.var vF) (.iff (mem2D sBase (.var vF) u (.var 15)) (mem2D sBase (.var vF) c (.var 15))))
        (.iff (.mem u sPar) (.neg (.mem c sPar)))] := by
  let in18 (uu cc : NumTerm) : SigmaB0Form :=
    .and
      (.bAll 15 (.var vF) (.iff (mem2D sBase (.var vF) uu (.var 15)) (mem2D sBase (.var vF) cc (.var 15))))
      (.iff (.mem uu sPar) (.neg (.mem cc sPar)))
  let mid (uu : NumTerm) : SigmaB0Form :=
    .bAll 18 (.var vF) (.imp (mem2D sNegCh (.var vF) uu (.var 18)) (in18 uu (.var 18)))
  let raw : SigmaB0Form := .imp (.mem (.var 14) sKindNeg) (mid (.var 14))
  have h8₀ : V0ExtProof [pktValidCode d] [.bAll 14 (.var vF) raw] := by
    dsimp only [pktValidCode]; exact v0AndListAt _ 8
  have h8 : V0ExtProof [pktValidCode d, .lt u (.var vF), .lt c (.var vF), .mem u sKindNeg,
      mem2D sNegCh (.var vF) u c] [.bAll 14 (.var vF) raw] := v0W h8₀ (by v0r) (by v0r)
  refine v0CutBAllUse 14 (.var vF) u raw (raw.substNumRaw 14 u)
    (sameShapeRaw_clean (by decide) (by decide) hu) h8
    (v0W (.ax (.lt u (.var vF))) (by v0r) (by v0r)) ?_
  have heq1 : raw.substNumRaw 14 u = .imp (.mem u sKindNeg) (mid u) := by
    simp [raw, mid, in18, SigmaB0Form.substNumRaw, SigmaB0Form.imp, SigmaB0Form.iff,
      mem2D, NumTerm.substNum, vF]
  rw [heq1]
  have hmid : V0ExtProof [.imp (.mem u sKindNeg) (mid u), .mem u sKindNeg] [mid u] :=
    v0ImpElim (.mem u sKindNeg) (mid u)
      (v0W (.ax (.imp (.mem u sKindNeg) (mid u))) (by v0r) (by v0r))
      (v0W (.ax (.mem u sKindNeg)) (by v0r) (by v0r))
  refine v0Cut1 (mid u) (v0W hmid (by v0r) (by v0r)) ?_
  have hno18 : bindersAvoid (fun y => decide (y = 18)) (.imp (mem2D sNegCh (.var vF) u (.var 18))
      (in18 u (.var 18))) = true := by
    simp [in18, bindersAvoid, SigmaB0Form.imp, SigmaB0Form.iff, mem2D]
  have hB18 : bindersIn10_30 (.imp (mem2D sNegCh (.var vF) u (.var 18)) (in18 u (.var 18))) = true := by
    simp [in18, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, SigmaB0Form.iff, mem2D]
  refine v0CutBAllUse 18 (.var vF) c
    (SigmaB0Form.imp (mem2D sNegCh (.var vF) u (.var 18)) (in18 u (.var 18)))
    ((SigmaB0Form.imp (mem2D sNegCh (.var vF) u (.var 18)) (in18 u (.var 18))).substNumRaw 18 c)
    (sameShapeRaw_clean hno18 hB18 hc)
    (v0W (.ax (mid u)) (by v0r) (by v0r)) (v0W (.ax (.lt c (.var vF))) (by v0r) (by v0r)) ?_
  have hu18 : u.substNum 18 c = u := numTerm_substNum_unused 18 c u (hu 18 (by decide) (by decide))
  have heq2 : (SigmaB0Form.imp (mem2D sNegCh (.var vF) u (.var 18)) (in18 u (.var 18))).substNumRaw 18 c =
      .imp (mem2D sNegCh (.var vF) u c) (in18 u c) := by
    simp [in18, SigmaB0Form.substNumRaw, SigmaB0Form.imp, SigmaB0Form.iff,
      mem2D, NumTerm.substNum, hu18, vF]
  rw [heq2]
  exact v0ImpElim (mem2D sNegCh (.var vF) u c) (in18 u c)
    (v0W (.ax (.imp (mem2D sNegCh (.var vF) u c) (in18 u c))) (by v0r) (by v0r))
    (v0W (.ax (mem2D sNegCh (.var vF) u c)) (by v0r) (by v0r))

/-- Base-node invariant for non-negated nodes (`sBase(u, u) ∧ ¬ u ∈ sPar`). -/
def v0_pkt_nonNeg_base_par (d : Nat) (u : NumTerm) (hu : cleanTerm u) :
    V0ExtProof [pktValidCode d, .lt u (.var vF), .neg (.mem u sKindNeg)]
      [.and (mem2D sBase (.var vF) u u) (.neg (.mem u sPar))] := by
  let raw : SigmaB0Form := SigmaB0Form.imp (.neg (.mem (.var 14) sKindNeg))
    (.and (mem2D sBase (.var vF) (.var 14) (.var 14)) (.neg (.mem (.var 14) sPar)))
  have h9₀ : V0ExtProof [pktValidCode d] [.bAll 14 (.var vF) raw] := by
    dsimp only [pktValidCode]; exact v0AndListAt _ 9
  have h9 : V0ExtProof [pktValidCode d, .lt u (.var vF), .neg (.mem u sKindNeg)]
      [.bAll 14 (.var vF) raw] :=
    v0W h9₀ (by v0r) (by v0r)
  refine v0CutBAllUse 14 (.var vF) u raw (raw.substNumRaw 14 u)
    (sameShapeRaw_clean (by decide) (by decide) hu) h9
    (v0W (.ax (.lt u (.var vF))) (by v0r) (by v0r)) ?_
  have heq : raw.substNumRaw 14 u =
      SigmaB0Form.imp (.neg (.mem u sKindNeg)) (.and (mem2D sBase (.var vF) u u) (.neg (.mem u sPar))) := by
    simp [raw, SigmaB0Form.substNumRaw, SigmaB0Form.imp, mem2D, NumTerm.substNum, vF]
  rw [heq]
  exact v0ImpElim (.neg (.mem u sKindNeg)) (.and (mem2D sBase (.var vF) u u) (.neg (.mem u sPar)))
    (v0W (.ax (SigmaB0Form.imp (.neg (.mem u sKindNeg))
      (.and (mem2D sBase (.var vF) u u) (.neg (.mem u sPar))))) (by v0r) (by v0r))
    (v0W (.ax (.neg (.mem u sKindNeg))) (by v0r) (by v0r))

/-- Helper: `nodeVal V u ↔ ¬ (u ∈ sPar ↔ b ∈ V)` whenever `sBase(u, b)`. -/
def v0_pkt_base_nodeVal_iff (d V : Nat) (u b : NumTerm) (hu : cleanTerm u) (hb : cleanTerm b) :
    V0ExtProof [pktValidCode d, .lt u (.var vF), .lt b (.var vF), mem2D sBase (.var vF) u b]
      [.iff (nodeVal V u) (.neg (.iff (.mem u sPar) (.mem b V)))] := by
  let bv := max u.maxVar vF + 1
  let body (t : NumTerm) : SigmaB0Form :=
    .and (mem2D sBase (.var vF) u t) (.neg (.iff (.mem u sPar) (.mem t V)))
  have hsh : ∀ t : NumTerm, SameArithShapeEnv [] (updateEnv NumTerm.var bv t) NumTerm.var
      (body (.var bv)) (body t) := fun t => by
    let s1 := updateEnv NumTerm.var bv t
    have hu' : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L u = evalSub NumTerm.var ρ L u :=
      fun ρ L _ => by rw [evalSub_upd_fresh_maxVar bv u t (by dsimp only [bv]; omega), evalSub_id]
    have hF' : ∀ ρ L, satArithList [] ρ L →
        evalSub s1 ρ L (.var vF) = evalSub NumTerm.var ρ L (.var vF) := fun ρ L _ => by
      change (updateEnv NumTerm.var bv t vF).evalLen ρ L = ρ vF
      rw [updateEnv_ne _ _ (by dsimp only [bv]; omega)]
      rfl
    have ht' : ∀ ρ L, satArithList [] ρ L → evalSub s1 ρ L (.var bv) = evalSub NumTerm.var ρ L t :=
      fun _ _ _ => by dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]
    exact ⟨mem2D_shape sBase hF' hu' ht', ⟨⟨⟨rfl, hu'⟩, ⟨rfl, ht'⟩⟩, ⟨⟨rfl, ht'⟩, ⟨rfl, hu'⟩⟩⟩⟩
  have h1 : V0ExtProof [nodeVal V u, pktValidCode d, .lt u (.var vF), .lt b (.var vF),
      mem2D sBase (.var vF) u b] [.neg (.iff (.mem u sPar) (.mem b V))] := by
    refine v0BExElim bv (.var vF) (body (.var bv)) (fun z => body (.var z))
      (fun z _ => hsh (.var z)) ?_
    intro z hz
    have hmem : pktValidCode d ∈ [pktValidCode d, .lt u (.var vF), .lt b (.var vF),
        mem2D sBase (.var vF) u b] := by v0r
    have hzc : cleanTerm (.var z) := cleanTerm_fresh_of_valid hmem
      (lt_of_le_of_lt (le_max_left _ _) (lt_of_le_of_lt (le_max_right _ _)
        (lt_of_le_of_lt (le_max_right _ _) hz)))
    have htr : V0ExtProof [.eq (.var z) b, .neg (.iff (.mem u sPar) (.mem (.var z) V))]
        [.neg (.iff (.mem u sPar) (.mem b V))] :=
      (v0ShapeEqCond [.eq (.var z) b] (fun _ h => by rcases List.mem_singleton.mp h with rfl; rfl)
        (.neg (.iff (.mem u sPar) (.mem (.var z) V)))
        (.neg (.iff (.mem u sPar) (.mem b V)))
        ⟨⟨⟨rfl, fun _ _ _ => rfl⟩, ⟨rfl, fun ρ L h => of_decide_eq_true (h _ List.mem_cons_self)⟩⟩,
         ⟨⟨rfl, fun ρ L h => of_decide_eq_true (h _ List.mem_cons_self)⟩, ⟨rfl, fun _ _ _ => rfl⟩⟩⟩).1
    refine v0AndL1 ?_
    exact v0Cut1 (.eq (.var z) b) (v0W (v0_pkt_base_uniq d u (.var z) b hu hzc hb) (by v0r) (by v0r))
      (v0W htr (by v0r) (by v0r))
  have h2 : V0ExtProof [.neg (.iff (.mem u sPar) (.mem b V)), pktValidCode d,
      .lt u (.var vF), .lt b (.var vF), mem2D sBase (.var vF) u b] [nodeVal V u] :=
    v0BExWit bv (.var vF) b (body (.var bv)) (body b) (hsh b)
      (v0W (.ax (.lt b (.var vF))) (by v0r) (by v0r))
      (.andR (mem2D sBase (.var vF) u b) (.neg (.iff (.mem u sPar) (.mem b V)))
        (v0W (.ax (mem2D sBase (.var vF) u b)) (by v0r) (by v0r))
        (v0W (.ax (.neg (.iff (.mem u sPar) (.mem b V)))) (by v0r) (by v0r)))
  exact v0IffR (nodeVal V u) (.neg (.iff (.mem u sPar) (.mem b V))) h1 h2

/-- Evaluation of `nodeVal V u` at non-negated nodes (`nodeVal V u ↔ u ∈ V`). -/
def v0_pkt_nonNeg_nodeVal_iff (d V : Nat) (u : NumTerm) (hu : cleanTerm u) :
    V0ExtProof [pktValidCode d, .lt u (.var vF), .neg (.mem u sKindNeg)]
      [.iff (nodeVal V u) (.mem u V)] := by
  have hbp := v0_pkt_nonNeg_base_par d u hu
  refine v0Cut1 (.and (mem2D sBase (.var vF) u u) (.neg (.mem u sPar))) hbp ?_
  refine v0AndL (mem2D sBase (.var vF) u u) (.neg (.mem u sPar)) ?_
  have hbv := v0_pkt_base_nodeVal_iff d V u u hu hu
  refine v0Cut1 (.iff (nodeVal V u) (.neg (.iff (.mem u sPar) (.mem u V))))
    (v0W hbv (by v0r) (by v0r)) ?_
  exact v0W (buildV0ExtTT (v0EnvOf [nodeVal V u, .mem u sPar, .mem u V]) 3
    [.iff (.atom 0) (.neg (.iff (.atom 1) (.atom 2))), .neg (.atom 1)]
    [.iff (.atom 0) (.atom 2)] rfl) (by v0r) (by v0r)

/-- Negation-channel polarity flip (`nodeVal V u ↔ ¬ nodeVal V c`). -/
def v0_pkt_neg_nodeVal_iff (d V : Nat) (u c : NumTerm) (hu : cleanTerm u) (hc : cleanTerm c) :
    V0ExtProof [pktValidCode d, .lt u (.var vF), .lt c (.var vF), .mem u sKindNeg, mem2D sNegCh (.var vF) u c]
      [.iff (nodeVal V u) (.neg (nodeVal V c))] := by
  let exBase : SigmaB0Form :=
    .bEx 15 (.var vF) (.and (mem2D sBase (.var vF) u (.var 15)) (.neg (.mem (.var 15) sKindNeg)))
  have hex := v0_pkt_base_ex d u hu
  refine v0Cut1 exBase (v0W hex (by v0r) (by v0r)) ?_
  refine v0BExElimClean d 15 (.var vF) (.and (mem2D sBase (.var vF) u (.var 15)) (.neg (.mem (.var 15) sKindNeg)))
    (by simp [bindersAvoid, mem2D]) ?_ ?_
  · v0r
  intro b hbc _
  have hu15b : u.substNum 15 (.var b) = u := numTerm_substNum_unused 15 (.var b) u (hu 15 (by decide) (by decide))
  have hsub : (SigmaB0Form.and (mem2D sBase (.var vF) u (.var 15))
      (.neg (.mem (.var 15) sKindNeg))).substNumRaw 15 (.var b) =
      .and (mem2D sBase (.var vF) u (.var b)) (.neg (.mem (.var b) sKindNeg)) := by
    simp [SigmaB0Form.substNumRaw, mem2D, NumTerm.substNum, hu15b, vF]
  rw [hsub]
  refine v0AndL1 ?_
  let nbForm : SigmaB0Form :=
    .and
      (.bAll 15 (.var vF) (.iff (mem2D sBase (.var vF) u (.var 15)) (mem2D sBase (.var vF) c (.var 15))))
      (.iff (.mem u sPar) (.neg (.mem c sPar)))
  have hnb := v0_pkt_neg_base_par d u c hu hc
  refine v0Cut1 nbForm (v0W hnb (by v0r) (by v0r)) ?_
  refine v0AndL
    (.bAll 15 (.var vF) (.iff (mem2D sBase (.var vF) u (.var 15)) (mem2D sBase (.var vF) c (.var 15))))
    (.iff (.mem u sPar) (.neg (.mem c sPar))) ?_
  have hbBase : V0ExtProof
      [pktValidCode d, .lt u (.var vF), .lt c (.var vF), .lt (.var b) (.var vF),
       mem2D sBase (.var vF) u (.var b),
       .bAll 15 (.var vF) (.iff (mem2D sBase (.var vF) u (.var 15)) (mem2D sBase (.var vF) c (.var 15)))]
      [mem2D sBase (.var vF) c (.var b)] := by
    let raw := SigmaB0Form.iff (mem2D sBase (.var vF) u (.var 15)) (mem2D sBase (.var vF) c (.var 15))
    refine v0CutBAllUse 15 (.var vF) (.var b) raw (raw.substNumRaw 15 (.var b))
      (sameShapeRaw_clean (by simp [raw, bindersAvoid, SigmaB0Form.iff, SigmaB0Form.imp, mem2D])
        (by simp [raw, bindersIn10_30, bindersAvoid, SigmaB0Form.iff, SigmaB0Form.imp, mem2D]) hbc)
      (v0W (.ax (.bAll 15 (.var vF) raw)) (by v0r) (by v0r))
      (v0W (.ax (.lt (.var b) (.var vF))) (by v0r) (by v0r)) ?_
    have hu15 := numTerm_substNum_unused 15 (.var b) u (hu 15 (by decide) (by decide))
    have hc15 := numTerm_substNum_unused 15 (.var b) c (hc 15 (by decide) (by decide))
    have heq : raw.substNumRaw 15 (.var b) =
        .iff (mem2D sBase (.var vF) u (.var b)) (mem2D sBase (.var vF) c (.var b)) := by
      simp [raw, SigmaB0Form.substNumRaw, SigmaB0Form.iff, SigmaB0Form.imp,
        mem2D, NumTerm.substNum, hu15, hc15, vF]
    rw [heq]
    exact v0W (buildV0ExtTT (v0EnvOf [mem2D sBase (.var vF) u (.var b), mem2D sBase (.var vF) c (.var b)]) 2
      [.iff (.atom 0) (.atom 1), .atom 0] [.atom 1] rfl) (by v0r) (by v0r)
  refine v0Cut1 (mem2D sBase (.var vF) c (.var b)) (v0W hbBase (by v0r) (by v0r)) ?_
  have hnu := v0_pkt_base_nodeVal_iff d V u (.var b) hu hbc
  have hnc := v0_pkt_base_nodeVal_iff d V c (.var b) hc hbc
  refine v0Cut1 (.iff (nodeVal V u) (.neg (.iff (.mem u sPar) (.mem (.var b) V)))) (v0W hnu (by v0r) (by v0r)) ?_
  refine v0Cut1 (.iff (nodeVal V c) (.neg (.iff (.mem c sPar) (.mem (.var b) V)))) (v0W hnc (by v0r) (by v0r)) ?_
  exact v0W (buildV0ExtTT (v0EnvOf [nodeVal V u, nodeVal V c, .mem u sPar, .mem c sPar, .mem (.var b) V]) 5
    [.iff (.atom 0) (.neg (.iff (.atom 2) (.atom 4))),
     .iff (.atom 1) (.neg (.iff (.atom 3) (.atom 4))),
     .iff (.atom 2) (.neg (.atom 3))]
    [.iff (.atom 0) (.neg (.atom 1))] rfl) (by v0r) (by v0r)

/-- Child existence (`sChAct(u, k) → ∃ c < vF, sChId(u, k, c)`). -/
def v0_pkt_chAct_id (d : Nat) (u k : NumTerm) (hu : cleanTerm u) (hk : cleanTerm k) :
    V0ExtProof [pktValidCode d, .lt u (.var vF), .lt k pktStride, mem2D sChAct pktStride u k]
      [.bEx 16 (.var vF) (mem3D sChId pktStride (.var vF) u k (.var 16))] := by
  let in12 (uu kk : NumTerm) : SigmaB0Form :=
    .imp (mem2D sChAct pktStride uu kk) (.bEx 16 (.var vF) (mem3D sChId pktStride (.var vF) uu kk (.var 16)))
  let mid (uu : NumTerm) : SigmaB0Form := .bAll 12 pktStride (in12 uu (.var 12))
  have h10₀ : V0ExtProof [pktValidCode d] [.bAll 15 (.var vF) (mid (.var 15))] := by
    dsimp only [pktValidCode]; exact v0AndListAt _ 10
  have h10 : V0ExtProof [pktValidCode d, .lt u (.var vF), .lt k pktStride, mem2D sChAct pktStride u k]
      [.bAll 15 (.var vF) (mid (.var 15))] := v0W h10₀ (by v0r) (by v0r)
  refine v0CutBAllUse 15 (.var vF) u (mid (.var 15)) ((mid (.var 15)).substNumRaw 15 u)
    (sameShapeRaw_clean (by decide) (by decide) hu) h10 (v0W (.ax (.lt u (.var vF))) (by v0r) (by v0r)) ?_
  have heq1 : (mid (.var 15)).substNumRaw 15 u = mid u := by
    simp [mid, in12, SigmaB0Form.substNumRaw, SigmaB0Form.imp, mem2D, mem3D,
      pktStride, NumTerm.substNum, vF, vSm1]
  rw [heq1]
  refine v0CutBAllUse 12 pktStride k (in12 u (.var 12)) ((in12 u (.var 12)).substNumRaw 12 k)
    (sameShapeRaw_clean (by simp [in12, bindersAvoid, mem2D, mem3D, SigmaB0Form.imp])
      (by simp [in12, bindersIn10_30, bindersAvoid, mem2D, mem3D, SigmaB0Form.imp]) hk)
    (v0W (.ax (mid u)) (by v0r) (by v0r)) (v0W (.ax (.lt k pktStride)) (by v0r) (by v0r)) ?_
  have hu12 := numTerm_substNum_unused 12 k u (hu 12 (by decide) (by decide))
  have heq2 : (in12 u (.var 12)).substNumRaw 12 k = in12 u k := by
    simp [in12, SigmaB0Form.substNumRaw, SigmaB0Form.imp, mem2D, mem3D,
      pktStride, NumTerm.substNum, hu12, vF, vSm1]
  rw [heq2]
  exact v0ImpElim (mem2D sChAct pktStride u k)
    (.bEx 16 (.var vF) (mem3D sChId pktStride (.var vF) u k (.var 16)))
    (v0W (.ax (in12 u k)) (by v0r) (by v0r))
    (v0W (.ax (mem2D sChAct pktStride u k)) (by v0r) (by v0r))

/-- Child-wire uniqueness (`sChId(u, k, c₁) ∧ sChId(u, k, c₂) → c₁ = c₂`). -/
def v0_pkt_chId_uniq (d : Nat) (u k c₁ c₂ : NumTerm)
    (hu : cleanTerm u) (hk : cleanTerm k) (hc1 : cleanTerm c₁) (hc2 : cleanTerm c₂) :
    V0ExtProof [pktValidCode d, .lt u (.var vF), .lt k pktStride, .lt c₁ (.var vF), .lt c₂ (.var vF),
        mem3D sChId pktStride (.var vF) u k c₁, mem3D sChId pktStride (.var vF) u k c₂]
      [.eq c₁ c₂] := by
  let b2f (uu kk a1 a2 : NumTerm) : SigmaB0Form :=
    SigmaB0Form.imp (.and (mem3D sChId pktStride (.var vF) uu kk a1) (mem3D sChId pktStride (.var vF) uu kk a2))
      (.eq a1 a2)
  let f2 : SigmaB0Form := .bAll 12 pktStride (.bAll 24 (.var vF) (.bAll 25 (.var vF)
    (b2f (.var 15) (.var 12) (.var 24) (.var 25))))
  let g2 : SigmaB0Form := .bAll 24 (.var vF) (.bAll 25 (.var vF) (b2f u (.var 12) (.var 24) (.var 25)))
  let h2 : SigmaB0Form := .bAll 25 (.var vF) (b2f u k (.var 24) (.var 25))
  have h11₀ : V0ExtProof [pktValidCode d] [.bAll 15 (.var vF) f2] := by
    dsimp only [pktValidCode]; exact v0AndListAt _ 11
  have h11 : V0ExtProof [pktValidCode d, .lt u (.var vF), .lt k pktStride, .lt c₁ (.var vF), .lt c₂ (.var vF),
      mem3D sChId pktStride (.var vF) u k c₁, mem3D sChId pktStride (.var vF) u k c₂]
      [.bAll 15 (.var vF) f2] := v0W h11₀ (by v0r) (by v0r)
  refine v0CutBAllUse 15 (.var vF) u f2 (f2.substNumRaw 15 u)
    (sameShapeRaw_clean (by decide) (by decide) hu) h11 (v0W (.ax (.lt u (.var vF))) (by v0r) (by v0r)) ?_
  have heq1 : f2.substNumRaw 15 u = .bAll 12 pktStride g2 := by
    simp [f2, g2, b2f, SigmaB0Form.substNumRaw, SigmaB0Form.imp, mem3D, pktStride, NumTerm.substNum, vF, vSm1]
  rw [heq1]
  refine v0CutBAllUse 12 pktStride k g2 (g2.substNumRaw 12 k)
    (sameShapeRaw_clean (by simp [g2, b2f, bindersAvoid, SigmaB0Form.imp, mem3D])
      (by simp [g2, b2f, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem3D]) hk)
    (v0W (.ax (.bAll 12 pktStride g2)) (by v0r) (by v0r)) (v0W (.ax (.lt k pktStride)) (by v0r) (by v0r)) ?_
  have hu12 := numTerm_substNum_unused 12 k u (hu 12 (by decide) (by decide))
  have heq2 : g2.substNumRaw 12 k = .bAll 24 (.var vF) h2 := by
    simp [g2, h2, b2f, SigmaB0Form.substNumRaw, SigmaB0Form.imp, mem3D, pktStride,
      NumTerm.substNum, hu12, vF, vSm1]
  rw [heq2]
  refine v0CutBAllUse 24 (.var vF) c₁ h2 (h2.substNumRaw 24 c₁)
    (sameShapeRaw_clean (by simp [h2, b2f, bindersAvoid, SigmaB0Form.imp, mem3D])
      (by simp [h2, b2f, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem3D]) hc1)
    (v0W (.ax (.bAll 24 (.var vF) h2)) (by v0r) (by v0r)) (v0W (.ax (.lt c₁ (.var vF))) (by v0r) (by v0r)) ?_
  have hu24 := numTerm_substNum_unused 24 c₁ u (hu 24 (by decide) (by decide))
  have hk24 := numTerm_substNum_unused 24 c₁ k (hk 24 (by decide) (by decide))
  have heq3 : h2.substNumRaw 24 c₁ = .bAll 25 (.var vF) (b2f u k c₁ (.var 25)) := by
    simp [h2, b2f, SigmaB0Form.substNumRaw, SigmaB0Form.imp, mem3D, pktStride,
      NumTerm.substNum, hu24, hk24, vF, vSm1]
  rw [heq3]
  refine v0CutBAllUse 25 (.var vF) c₂ (b2f u k c₁ (.var 25)) ((b2f u k c₁ (.var 25)).substNumRaw 25 c₂)
    (sameShapeRaw_clean (by simp [b2f, bindersAvoid, SigmaB0Form.imp, mem3D])
      (by simp [b2f, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem3D]) hc2)
    (v0W (.ax (.bAll 25 (.var vF) (b2f u k c₁ (.var 25)))) (by v0r) (by v0r))
    (v0W (.ax (.lt c₂ (.var vF))) (by v0r) (by v0r)) ?_
  have hu25 := numTerm_substNum_unused 25 c₂ u (hu 25 (by decide) (by decide))
  have hk25 := numTerm_substNum_unused 25 c₂ k (hk 25 (by decide) (by decide))
  have hc125 := numTerm_substNum_unused 25 c₂ c₁ (hc1 25 (by decide) (by decide))
  have heq4 : (b2f u k c₁ (.var 25)).substNumRaw 25 c₂ = b2f u k c₁ c₂ := by
    simp [b2f, SigmaB0Form.substNumRaw, SigmaB0Form.imp, mem3D, pktStride,
      NumTerm.substNum, hu25, hk25, hc125, vF, vSm1]
  rw [heq4]
  exact v0ImpElim
    (.and (mem3D sChId pktStride (.var vF) u k c₁) (mem3D sChId pktStride (.var vF) u k c₂))
    (.eq c₁ c₂)
    (v0W (.ax (b2f u k c₁ c₂)) (by v0r) (by v0r))
    (.andR (mem3D sChId pktStride (.var vF) u k c₁) (mem3D sChId pktStride (.var vF) u k c₂)
      (v0W (.ax (mem3D sChId pktStride (.var vF) u k c₁)) (by v0r) (by v0r))
      (v0W (.ax (mem3D sChId pktStride (.var vF) u k c₂)) (by v0r) (by v0r)))

/-- Final padding column `vSm1` is inactive in `sChAct` (`¬ sChAct(u, vSm1)`). -/
def v0_pkt_chAct_last_false (d : Nat) (u : NumTerm) (hu : cleanTerm u) :
    V0ExtProof [pktValidCode d, .lt u (.var vF)] [.neg (mem2D sChAct pktStride u (.var vSm1))] := by
  let raw := SigmaB0Form.neg (mem2D sChAct pktStride (.var 15) (.var vSm1))
  have h12₀ : V0ExtProof [pktValidCode d] [.bAll 15 (.var vF) raw] := by
    dsimp only [pktValidCode]; exact v0AndListAt _ 12
  refine v0CutBAllUse 15 (.var vF) u raw (raw.substNumRaw 15 u)
    (sameShapeRaw_clean (by decide) (by decide) hu)
    (v0W h12₀ (by v0r) (by v0r)) (v0W (.ax (.lt u (.var vF))) (by v0r) (by v0r)) ?_
  have heq : raw.substNumRaw 15 u = .neg (mem2D sChAct pktStride u (.var vSm1)) := by
    simp [raw, SigmaB0Form.substNumRaw, mem2D, pktStride, NumTerm.substNum, vSm1]
  rw [heq]; exact v0W (.ax (.neg (mem2D sChAct pktStride u (.var vSm1)))) (by v0r) (by v0r)

/-- Final padding column `vSm1` is inactive in `sThK` (`¬ sThK(u, vSm1)`). -/
def v0_pkt_thK_last_false (d : Nat) (u : NumTerm) (hu : cleanTerm u) :
    V0ExtProof [pktValidCode d, .lt u (.var vF)] [.neg (mem2D sThK pktStride u (.var vSm1))] := by
  let raw := SigmaB0Form.neg (mem2D sThK pktStride (.var 15) (.var vSm1))
  have h13₀ : V0ExtProof [pktValidCode d] [.bAll 15 (.var vF) raw] := by
    dsimp only [pktValidCode]; exact v0AndListAt _ 13
  refine v0CutBAllUse 15 (.var vF) u raw (raw.substNumRaw 15 u)
    (sameShapeRaw_clean (by decide) (by decide) hu)
    (v0W h13₀ (by v0r) (by v0r)) (v0W (.ax (.lt u (.var vF))) (by v0r) (by v0r)) ?_
  have heq : raw.substNumRaw 15 u = .neg (mem2D sThK pktStride u (.var vSm1)) := by
    simp [raw, SigmaB0Form.substNumRaw, mem2D, pktStride, NumTerm.substNum, vSm1]
  rw [heq]; exact v0W (.ax (.neg (mem2D sThK pktStride u (.var vSm1)))) (by v0r) (by v0r)

/-- Downward prefix monotonicity for `sChAct` (`sChAct(u, k + 1) → sChAct(u, k)`). -/
def v0_pkt_chAct_down (d : Nat) (u k : NumTerm) (hu : cleanTerm u) (hk : cleanTerm k) :
    V0ExtProof [pktValidCode d, .lt u (.var vF), .lt k (.var vSm1), mem2D sChAct pktStride u (.add k .one)]
      [mem2D sChAct pktStride u k] := by
  let in12 (uu kk : NumTerm) :=
    SigmaB0Form.imp (mem2D sChAct pktStride uu (.add kk .one)) (mem2D sChAct pktStride uu kk)
  let mid (uu : NumTerm) := SigmaB0Form.bAll 12 (.var vSm1) (in12 uu (.var 12))
  have h14₀ : V0ExtProof [pktValidCode d] [.bAll 15 (.var vF) (mid (.var 15))] := by
    dsimp only [pktValidCode]; exact v0AndListAt _ 14
  refine v0CutBAllUse 15 (.var vF) u (mid (.var 15)) ((mid (.var 15)).substNumRaw 15 u)
    (sameShapeRaw_clean (by decide) (by decide) hu)
    (v0W h14₀ (by v0r) (by v0r)) (v0W (.ax (.lt u (.var vF))) (by v0r) (by v0r)) ?_
  have heq1 : (mid (.var 15)).substNumRaw 15 u = mid u := by
    simp [mid, in12, SigmaB0Form.substNumRaw, SigmaB0Form.imp, mem2D, pktStride, NumTerm.substNum, vSm1]
  rw [heq1]
  refine v0CutBAllUse 12 (.var vSm1) k (in12 u (.var 12)) ((in12 u (.var 12)).substNumRaw 12 k)
    (sameShapeRaw_clean (by simp [in12, bindersAvoid, SigmaB0Form.imp, mem2D])
      (by simp [in12, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D]) hk)
    (v0W (.ax (mid u)) (by v0r) (by v0r)) (v0W (.ax (.lt k (.var vSm1))) (by v0r) (by v0r)) ?_
  have hu12 := numTerm_substNum_unused 12 k u (hu 12 (by decide) (by decide))
  have heq2 : (in12 u (.var 12)).substNumRaw 12 k = in12 u k := by
    simp [in12, SigmaB0Form.substNumRaw, SigmaB0Form.imp, mem2D, pktStride, NumTerm.substNum, hu12, vSm1]
  rw [heq2]
  exact v0ImpElim (mem2D sChAct pktStride u (.add k .one)) (mem2D sChAct pktStride u k)
    (v0W (.ax (in12 u k)) (by v0r) (by v0r))
    (v0W (.ax (mem2D sChAct pktStride u (.add k .one))) (by v0r) (by v0r))

/-- Downward prefix monotonicity for `sThK` (`sThK(u, k + 1) → sThK(u, k)`). -/
def v0_pkt_thK_down (d : Nat) (u k : NumTerm) (hu : cleanTerm u) (hk : cleanTerm k) :
    V0ExtProof [pktValidCode d, .lt u (.var vF), .lt k (.var vSm1), mem2D sThK pktStride u (.add k .one)]
      [mem2D sThK pktStride u k] := by
  let in12 (uu kk : NumTerm) :=
    SigmaB0Form.imp (mem2D sThK pktStride uu (.add kk .one)) (mem2D sThK pktStride uu kk)
  let mid (uu : NumTerm) := SigmaB0Form.bAll 12 (.var vSm1) (in12 uu (.var 12))
  have h15₀ : V0ExtProof [pktValidCode d] [.bAll 15 (.var vF) (mid (.var 15))] := by
    dsimp only [pktValidCode]; exact v0AndListAt _ 15
  refine v0CutBAllUse 15 (.var vF) u (mid (.var 15)) ((mid (.var 15)).substNumRaw 15 u)
    (sameShapeRaw_clean (by decide) (by decide) hu)
    (v0W h15₀ (by v0r) (by v0r)) (v0W (.ax (.lt u (.var vF))) (by v0r) (by v0r)) ?_
  have heq1 : (mid (.var 15)).substNumRaw 15 u = mid u := by
    simp [mid, in12, SigmaB0Form.substNumRaw, SigmaB0Form.imp, mem2D, pktStride, NumTerm.substNum, vSm1]
  rw [heq1]
  refine v0CutBAllUse 12 (.var vSm1) k (in12 u (.var 12)) ((in12 u (.var 12)).substNumRaw 12 k)
    (sameShapeRaw_clean (by simp [in12, bindersAvoid, SigmaB0Form.imp, mem2D])
      (by simp [in12, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, mem2D]) hk)
    (v0W (.ax (mid u)) (by v0r) (by v0r)) (v0W (.ax (.lt k (.var vSm1))) (by v0r) (by v0r)) ?_
  have hu12 := numTerm_substNum_unused 12 k u (hu 12 (by decide) (by decide))
  have heq2 : (in12 u (.var 12)).substNumRaw 12 k = in12 u k := by
    simp [in12, SigmaB0Form.substNumRaw, SigmaB0Form.imp, mem2D, pktStride, NumTerm.substNum, hu12, vSm1]
  rw [heq2]
  exact v0ImpElim (mem2D sThK pktStride u (.add k .one)) (mem2D sThK pktStride u k)
    (v0W (.ax (in12 u k)) (by v0r) (by v0r))
    (v0W (.ax (mem2D sThK pktStride u (.add k .one))) (by v0r) (by v0r))

/-- Base-depth equivalence (`sDepthLe(u, 0) ↔ u ∈ Var ∨ u ∈ C0 ∨ u ∈ C1`). -/
def v0_pkt_depth0_iff (d : Nat) (u : NumTerm) (hu : cleanTerm u) :
    V0ExtProof [pktValidCode d, .lt u (.var vF)]
      [.iff (mem2D sDepthLe (numConst (d + 1)) u .zero)
        (orListForm [.mem u sKindVar, .mem u sKindC0, .mem u sKindC1])] := by
  let raw : SigmaB0Form := SigmaB0Form.iff (mem2D sDepthLe (numConst (d + 1)) (.var 15) .zero)
    (orListForm [.mem (.var 15) sKindVar, .mem (.var 15) sKindC0, .mem (.var 15) sKindC1])
  have h16₀ : V0ExtProof [pktValidCode d] [.bAll 15 (.var vF) raw] := by
    dsimp only [pktValidCode]; exact v0AndListAt _ 16
  refine v0CutBAllUse 15 (.var vF) u raw (raw.substNumRaw 15 u)
    (sameShapeRaw_clean (by simp [raw, bindersAvoid, SigmaB0Form.iff, SigmaB0Form.imp, orListForm, mem2D])
      (by simp [raw, bindersIn10_30, bindersAvoid, SigmaB0Form.iff, SigmaB0Form.imp, orListForm, mem2D]) hu)
    (v0W h16₀ (by v0r) (by v0r)) (v0W (.ax (.lt u (.var vF))) (by v0r) (by v0r)) ?_
  have heq : raw.substNumRaw 15 u =
      SigmaB0Form.iff (mem2D sDepthLe (numConst (d + 1)) u .zero)
        (orListForm [.mem u sKindVar, .mem u sKindC0, .mem u sKindC1]) := by
    simp [raw, SigmaB0Form.substNumRaw, SigmaB0Form.iff, SigmaB0Form.imp, orListForm,
      mem2D, NumTerm.substNum, numConst_substNum]
  rw [heq]
  exact v0W (.ax (SigmaB0Form.iff (mem2D sDepthLe (numConst (d + 1)) u .zero)
    (orListForm [.mem u sKindVar, .mem u sKindC0, .mem u sKindC1]))) (by v0r) (by v0r)

/-- Inductive depth-step equivalence instantiated at `u < vF` for `ℓ < d`. -/
def v0_pkt_depthStep_iff (d ℓ : Nat) (hℓ : ℓ < d) (u : NumTerm) (hu : cleanTerm u) :
    V0ExtProof [pktValidCode d, .lt u (.var vF)]
      [.iff (mem2D sDepthLe (numConst (d + 1)) u (numConst (ℓ + 1)))
        (.or (mem2D sDepthLe (numConst (d + 1)) u (numConst ℓ))
          (.and (.neg (.mem u sKindNeg))
            (.bAll 12 pktStride
              (.imp (mem2D sChAct pktStride u (.var 12))
                (.bEx 16 (.var vF) (.bEx 17 (.var vF)
                  (andListForm
                    [ mem3D sChId pktStride (.var vF) u (.var 12) (.var 16)
                    , mem2D sBase (.var vF) (.var 16) (.var 17)
                    , mem2D sDepthLe (numConst (d + 1)) (.var 17) (numConst ℓ) ])))))))] := by
  have h17₀ : V0ExtProof [pktValidCode d] [andListForm ((List.range d).map (pktDepthStepForm d))] := by
    dsimp only [pktValidCode]; exact v0AndListAt _ 17
  have hget : ((List.range d).map (pktDepthStepForm d)).getD ℓ (.const true) = pktDepthStepForm d ℓ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hℓ, Option.map_some, Option.getD_some]
  have hstep : V0ExtProof [pktValidCode d, .lt u (.var vF)] [pktDepthStepForm d ℓ] := by
    refine v0Cut1 (andListForm ((List.range d).map (pktDepthStepForm d))) (v0W h17₀ (by v0r) (by v0r)) ?_
    have hg := v0AndListAt ((List.range d).map (pktDepthStepForm d)) ℓ
    rw [hget] at hg
    exact v0W hg (by v0r) (by v0r)
  let raw : SigmaB0Form :=
    .iff (mem2D sDepthLe (numConst (d + 1)) (.var 15) (numConst (ℓ + 1)))
      (.or (mem2D sDepthLe (numConst (d + 1)) (.var 15) (numConst ℓ))
        (.and (.neg (.mem (.var 15) sKindNeg))
          (.bAll 12 pktStride
            (.imp (mem2D sChAct pktStride (.var 15) (.var 12))
              (.bEx 16 (.var vF) (.bEx 17 (.var vF)
                (andListForm
                  [ mem3D sChId pktStride (.var vF) (.var 15) (.var 12) (.var 16)
                  , mem2D sBase (.var vF) (.var 16) (.var 17)
                  , mem2D sDepthLe (numConst (d + 1)) (.var 17) (numConst ℓ) ])))))))
  change V0ExtProof [pktValidCode d, .lt u (.var vF)] [.bAll 15 (.var vF) raw] at hstep
  refine v0CutBAllUse 15 (.var vF) u raw (raw.substNumRaw 15 u)
    (sameShapeRaw_clean
      (by simp [raw, bindersAvoid, SigmaB0Form.iff, SigmaB0Form.imp, andListForm, mem2D, mem3D])
      (by simp [raw, bindersIn10_30, bindersAvoid, SigmaB0Form.iff, SigmaB0Form.imp, andListForm, mem2D, mem3D]) hu)
    hstep (v0W (.ax (.lt u (.var vF))) (by v0r) (by v0r)) ?_
  have heq : raw.substNumRaw 15 u =
      .iff (mem2D sDepthLe (numConst (d + 1)) u (numConst (ℓ + 1)))
        (.or (mem2D sDepthLe (numConst (d + 1)) u (numConst ℓ))
          (.and (.neg (.mem u sKindNeg))
            (.bAll 12 pktStride
              (.imp (mem2D sChAct pktStride u (.var 12))
                (.bEx 16 (.var vF) (.bEx 17 (.var vF)
                  (andListForm
                    [ mem3D sChId pktStride (.var vF) u (.var 12) (.var 16)
                    , mem2D sBase (.var vF) (.var 16) (.var 17)
                    , mem2D sDepthLe (numConst (d + 1)) (.var 17) (numConst ℓ) ]))))))) := by
    simp [raw, SigmaB0Form.substNumRaw, SigmaB0Form.iff, SigmaB0Form.imp, andListForm,
      mem2D, mem3D, pktStride, NumTerm.substNum, numConst_substNum, vF, vSm1]
  rw [heq]
  exact v0W (.ax (.iff (mem2D sDepthLe (numConst (d + 1)) u (numConst (ℓ + 1)))
    (.or (mem2D sDepthLe (numConst (d + 1)) u (numConst ℓ))
      (.and (.neg (.mem u sKindNeg))
        (.bAll 12 pktStride
          (.imp (mem2D sChAct pktStride u (.var 12))
            (.bEx 16 (.var vF) (.bEx 17 (.var vF)
              (andListForm
                [ mem3D sChId pktStride (.var vF) u (.var 12) (.var 16)
                , mem2D sBase (.var vF) (.var 16) (.var 17)
                , mem2D sDepthLe (numConst (d + 1)) (.var 17) (numConst ℓ) ]))))))))) (by v0r) (by v0r)

/-- Every node `u < vF` has a base node `b < vF` at depth `≤ d`. -/
def v0_pkt_node_base_depth_d (d : Nat) (u : NumTerm) (hu : cleanTerm u) :
    V0ExtProof [pktValidCode d, .lt u (.var vF)]
      [.bEx 15 (.var vF)
        (.and (mem2D sBase (.var vF) u (.var 15)) (mem2D sDepthLe (numConst (d + 1)) (.var 15) (numConst d)))] := by
  let raw : SigmaB0Form := .bEx 15 (.var vF)
    (.and (mem2D sBase (.var vF) (.var 14) (.var 15))
      (mem2D sDepthLe (numConst (d + 1)) (.var 15) (numConst d)))
  have h18₀ : V0ExtProof [pktValidCode d] [.bAll 14 (.var vF) raw] := by
    dsimp only [pktValidCode]; exact v0AndListAt _ 18
  refine v0CutBAllUse 14 (.var vF) u raw (raw.substNumRaw 14 u)
    (sameShapeRaw_clean
      (by simp [raw, bindersAvoid, mem2D])
      (by simp [raw, bindersIn10_30, bindersAvoid, mem2D]) hu)
    (v0W h18₀ (by v0r) (by v0r)) (v0W (.ax (.lt u (.var vF))) (by v0r) (by v0r)) ?_
  have heq : raw.substNumRaw 14 u = .bEx 15 (.var vF)
      (.and (mem2D sBase (.var vF) u (.var 15)) (mem2D sDepthLe (numConst (d + 1)) (.var 15) (numConst d))) := by
    simp [raw, SigmaB0Form.substNumRaw, mem2D, NumTerm.substNum, numConst_substNum, vF]
  rw [heq]
  exact v0W (.ax (.bEx 15 (.var vF)
    (.and (mem2D sBase (.var vF) u (.var 15)) (mem2D sDepthLe (numConst (d + 1)) (.var 15) (numConst d)))))
    (by v0r) (by v0r)

/-- Final step `t + 1 = vM` derives the empty sequent (`¬ L(t, u) ∧ ¬ R(t, u)` for all `u < vF`). -/
def v0_pkt_final_empty (d : Nat) (t u : NumTerm) (ht : cleanTerm t) (hu : cleanTerm u) :
    V0ExtProof [pktValidCode d, .lt t (.var vM), .eq (.add t .one) (.var vM), .lt u (.var vF)]
      [.and (.neg (mem2D sL (.var vF) t u)) (.neg (mem2D sR (.var vF) t u))] := by
  let in14 (tt uu : NumTerm) : SigmaB0Form :=
    .and (.neg (mem2D sL (.var vF) tt uu)) (.neg (mem2D sR (.var vF) tt uu))
  let raw : SigmaB0Form := .imp (.eq (.add (.var 10) .one) (.var vM))
    (.bAll 14 (.var vF) (in14 (.var 10) (.var 14)))
  have h20₀ : V0ExtProof [pktValidCode d] [.bAll 10 (.var vM) raw] := by
    dsimp only [pktValidCode]; exact v0AndListAt _ 20
  refine v0CutBAllUse 10 (.var vM) t raw (raw.substNumRaw 10 t)
    (sameShapeRaw_clean (by decide) (by decide) ht)
    (v0W h20₀ (by v0r) (by v0r)) (v0W (.ax (.lt t (.var vM))) (by v0r) (by v0r)) ?_
  have heq1 : raw.substNumRaw 10 t =
      .imp (.eq (.add t .one) (.var vM)) (.bAll 14 (.var vF) (in14 t (.var 14))) := by
    simp [raw, in14, SigmaB0Form.substNumRaw, SigmaB0Form.imp, mem2D, NumTerm.substNum, vM, vF]
  rw [heq1]
  refine v0Cut1 (.bAll 14 (.var vF) (in14 t (.var 14)))
    (v0ImpElim (.eq (.add t .one) (.var vM)) (.bAll 14 (.var vF) (in14 t (.var 14)))
      (v0W (.ax (.imp (.eq (.add t .one) (.var vM)) (.bAll 14 (.var vF) (in14 t (.var 14))))) (by v0r) (by v0r))
      (v0W (.ax (.eq (.add t .one) (.var vM))) (by v0r) (by v0r))) ?_
  refine v0CutBAllUse 14 (.var vF) u (in14 t (.var 14)) ((in14 t (.var 14)).substNumRaw 14 u)
    (sameShapeRaw_clean
      (by simp [in14, bindersAvoid, mem2D])
      (by simp [in14, bindersIn10_30, bindersAvoid, mem2D]) hu)
    (v0W (.ax (.bAll 14 (.var vF) (in14 t (.var 14)))) (by v0r) (by v0r))
    (v0W (.ax (.lt u (.var vF))) (by v0r) (by v0r)) ?_
  have ht14 := numTerm_substNum_unused 14 u t (ht 14 (by decide) (by decide))
  have heq2 : (in14 t (.var 14)).substNumRaw 14 u = in14 t u := by
    simp [in14, SigmaB0Form.substNumRaw, mem2D, NumTerm.substNum, ht14, vF]
  rw [heq2]; exact v0W (.ax (in14 t u)) (by v0r) (by v0r)

/-- Single-step upward monotonicity of `sDepthLe` (`ℓ < d`). -/
def v0_pkt_depth_mono_succ (d ℓ : Nat) (hℓ : ℓ < d) (u : NumTerm) (hu : cleanTerm u) :
    V0ExtProof [pktValidCode d, .lt u (.var vF), mem2D sDepthLe (numConst (d + 1)) u (numConst ℓ)]
      [mem2D sDepthLe (numConst (d + 1)) u (numConst (ℓ + 1))] := by
  have hs := v0_pkt_depthStep_iff d ℓ hℓ u hu
  refine v0Cut1 _ (v0W hs (by v0r) (by v0r)) ?_
  exact v0W (buildV0ExtTT (v0EnvOf
      [ mem2D sDepthLe (numConst (d + 1)) u (numConst (ℓ + 1))
      , mem2D sDepthLe (numConst (d + 1)) u (numConst ℓ)
      , .and (.neg (.mem u sKindNeg))
          (.bAll 12 pktStride
            (.imp (mem2D sChAct pktStride u (.var 12))
              (.bEx 16 (.var vF) (.bEx 17 (.var vF)
                (andListForm
                  [ mem3D sChId pktStride (.var vF) u (.var 12) (.var 16)
                  , mem2D sBase (.var vF) (.var 16) (.var 17)
                  , mem2D sDepthLe (numConst (d + 1)) (.var 17) (numConst ℓ) ]))))) ]) 3
    [.iff (.atom 0) (.or (.atom 1) (.atom 2)), .atom 1] [.atom 0] rfl) (by v0r) (by v0r)

/-- Multi-step upward monotonicity of `sDepthLe` (`ℓ₁ ≤ ℓ₂ ≤ d`). -/
def v0_pkt_depth_mono (d ℓ₁ ℓ₂ : Nat) (h12 : ℓ₁ ≤ ℓ₂) (h2d : ℓ₂ ≤ d) (u : NumTerm) (hu : cleanTerm u) :
    V0ExtProof [pktValidCode d, .lt u (.var vF), mem2D sDepthLe (numConst (d + 1)) u (numConst ℓ₁)]
      [mem2D sDepthLe (numConst (d + 1)) u (numConst ℓ₂)] :=
  if hlt : ℓ₁ < ℓ₂ then by
    cases ℓ₂ with
    | zero => exact False.elim (Nat.not_lt_zero _ hlt)
    | succ m =>
        have hm1 : ℓ₁ ≤ m := Nat.lt_succ_iff.mp hlt
        have hmd : m < d := h2d
        exact v0Cut1 (mem2D sDepthLe (numConst (d + 1)) u (numConst m))
          (v0_pkt_depth_mono d ℓ₁ m hm1 (Nat.le_of_lt hmd) u hu)
          (v0W (v0_pkt_depth_mono_succ d m hmd u hu) (by v0r) (by v0r))
  else by
    have heq : ℓ₁ = ℓ₂ := Nat.le_antisymm h12 (Nat.not_lt.mp hlt)
    subst heq; exact v0W (.ax (mem2D sDepthLe (numConst (d + 1)) u (numConst ℓ₁))) (by v0r) (by v0r)

/-- Non-leaf kinds (`And`, `Or`, `Th`) cannot satisfy `sDepthLe(u, 0)`. -/
def v0_pkt_nonbase_not_depth0 (d K : Nat) (u : NumTerm) (hu : cleanTerm u)
    (hK : K = sKindAnd ∨ K = sKindOr ∨ K = sKindTh) :
    V0ExtProof [pktValidCode d, .lt u (.var vF), .mem u K, mem2D sDepthLe (numConst (d + 1)) u .zero] [] := by
  have hd0 := v0_pkt_depth0_iff d u hu
  refine v0Cut1 (.iff (mem2D sDepthLe (numConst (d + 1)) u .zero)
      (orListForm [.mem u sKindVar, .mem u sKindC0, .mem u sKindC1]))
    (v0W hd0 (by v0r) (by v0r)) ?_
  refine v0Cut1 (orListForm [.mem u sKindVar, .mem u sKindC0, .mem u sKindC1])
    (v0W (buildV0ExtTT (v0EnvOf
        [ mem2D sDepthLe (numConst (d + 1)) u .zero
        , orListForm [.mem u sKindVar, .mem u sKindC0, .mem u sKindC1] ]) 2
      [.iff (.atom 0) (.atom 1), .atom 0] [.atom 1] rfl) (by v0r) (by v0r)) ?_
  refine v0OrListElim [.mem u sKindVar, .mem u sKindC0, .mem u sKindC1] fun idx hidx => ?_
  have hit : idx = 0 ∨ idx = 1 ∨ idx = 2 := by
    change idx < 3 at hidx; omega
  exact
    (if h0 : idx = 0 then by
      subst h0
      exact if ha : K = sKindAnd then by
        subst ha; exact v0W (v0_pkt_two_kinds_bot d sKindVar sKindAnd u hu 3 (by decide) false rfl) (by v0r) (by v0r)
      else if ho : K = sKindOr then by
        subst ho; exact v0W (v0_pkt_two_kinds_bot d sKindVar sKindOr u hu 4 (by decide) false rfl) (by v0r) (by v0r)
      else if ht : K = sKindTh then by
        subst ht; exact v0W (v0_pkt_two_kinds_bot d sKindVar sKindTh u hu 5 (by decide) false rfl) (by v0r) (by v0r)
      else False.elim (by rcases hK with rfl | rfl | rfl <;> contradiction)
    else if h1 : idx = 1 then by
      subst h1
      exact if ha : K = sKindAnd then by
        subst ha; exact v0W (v0_pkt_two_kinds_bot d sKindC0 sKindAnd u hu 8 (by decide) false rfl) (by v0r) (by v0r)
      else if ho : K = sKindOr then by
        subst ho; exact v0W (v0_pkt_two_kinds_bot d sKindC0 sKindOr u hu 9 (by decide) false rfl) (by v0r) (by v0r)
      else if ht : K = sKindTh then by
        subst ht; exact v0W (v0_pkt_two_kinds_bot d sKindC0 sKindTh u hu 10 (by decide) false rfl) (by v0r) (by v0r)
      else False.elim (by rcases hK with rfl | rfl | rfl <;> contradiction)
    else if h2 : idx = 2 then by
      subst h2
      exact if ha : K = sKindAnd then by
        subst ha; exact v0W (v0_pkt_two_kinds_bot d sKindC1 sKindAnd u hu 12 (by decide) false rfl) (by v0r) (by v0r)
      else if ho : K = sKindOr then by
        subst ho; exact v0W (v0_pkt_two_kinds_bot d sKindC1 sKindOr u hu 13 (by decide) false rfl) (by v0r) (by v0r)
      else if ht : K = sKindTh then by
        subst ht; exact v0W (v0_pkt_two_kinds_bot d sKindC1 sKindTh u hu 14 (by decide) false rfl) (by v0r) (by v0r)
      else False.elim (by rcases hK with rfl | rfl | rfl <;> contradiction)
    else False.elim (by omega))

/-- Every active child `c` of a depth-`(ℓ + 1)` non-negated gate `u` has base node `b` at depth `≤ ℓ`. -/
def v0_pkt_nonbase_child_depth (d ℓ K : Nat) (hℓ : ℓ < d)
    (u k c b : NumTerm) (hu : cleanTerm u) (hk : cleanTerm k) (hc : cleanTerm c) (hb : cleanTerm b)
    (hK : K = sKindAnd ∨ K = sKindOr ∨ K = sKindTh) :
    V0ExtProof
      [ pktValidCode d, .lt u (.var vF), .lt k pktStride, .lt c (.var vF), .lt b (.var vF)
      , .mem u K, mem2D sDepthLe (numConst (d + 1)) u (numConst (ℓ + 1))
      , mem2D sChAct pktStride u k, mem3D sChId pktStride (.var vF) u k c, mem2D sBase (.var vF) c b ]
      [ mem2D sDepthLe (numConst (d + 1)) b (numConst ℓ) ] := by
  have hstep := v0_pkt_depthStep_iff d ℓ hℓ u hu
  let allCh : SigmaB0Form := .bAll 12 pktStride
    (.imp (mem2D sChAct pktStride u (.var 12))
      (.bEx 16 (.var vF) (.bEx 17 (.var vF)
        (andListForm
          [ mem3D sChId pktStride (.var vF) u (.var 12) (.var 16)
          , mem2D sBase (.var vF) (.var 16) (.var 17)
          , mem2D sDepthLe (numConst (d + 1)) (.var 17) (numConst ℓ) ]))))
  refine v0Cut1 (.or (mem2D sDepthLe (numConst (d + 1)) u (numConst ℓ)) (.and (.neg (.mem u sKindNeg)) allCh))
    (v0Cut1 _ (v0W hstep (by v0r) (by v0r))
      (v0W (buildV0ExtTT (v0EnvOf
          [ mem2D sDepthLe (numConst (d + 1)) u (numConst (ℓ + 1))
          , .or (mem2D sDepthLe (numConst (d + 1)) u (numConst ℓ)) (.and (.neg (.mem u sKindNeg)) allCh) ]) 2
        [.iff (.atom 0) (.atom 1), .atom 0] [.atom 1] rfl) (by v0r) (by v0r))) ?_
  refine .orL (mem2D sDepthLe (numConst (d + 1)) u (numConst ℓ)) (.and (.neg (.mem u sKindNeg)) allCh) ?_ ?_
  · cases ℓ with
    | zero =>
        dsimp only [numConst] at *
        exact v0W (v0_pkt_nonbase_not_depth0 d K u hu hK) (by v0r) (by v0r)
    | succ m =>
        have hm : m < d := Nat.lt_of_succ_lt hℓ
        exact v0Cut1 (mem2D sDepthLe (numConst (d + 1)) b (numConst m))
          (v0W (v0_pkt_nonbase_child_depth d m K hm u k c b hu hk hc hb hK) (by v0r) (by v0r))
          (v0W (v0_pkt_depth_mono_succ d m hm b hb) (by v0r) (by v0r))
  · refine v0AndL (.neg (.mem u sKindNeg)) allCh ?_
    let raw12 : SigmaB0Form := .imp (mem2D sChAct pktStride u (.var 12))
      (.bEx 16 (.var vF) (.bEx 17 (.var vF)
        (andListForm
          [ mem3D sChId pktStride (.var vF) u (.var 12) (.var 16)
          , mem2D sBase (.var vF) (.var 16) (.var 17)
          , mem2D sDepthLe (numConst (d + 1)) (.var 17) (numConst ℓ) ])))
    refine v0CutBAllUse 12 pktStride k raw12 (raw12.substNumRaw 12 k)
      (sameShapeRaw_clean
        (by simp [raw12, bindersAvoid, SigmaB0Form.imp, andListForm, mem2D, mem3D])
        (by simp [raw12, bindersIn10_30, bindersAvoid, SigmaB0Form.imp, andListForm, mem2D, mem3D]) hk)
      (v0W (.ax allCh) (by v0r) (by v0r)) (v0W (.ax (.lt k pktStride)) (by v0r) (by v0r)) ?_
    have hu12 := numTerm_substNum_unused 12 k u (hu 12 (by decide) (by decide))
    let ex16 : SigmaB0Form := .bEx 16 (.var vF) (.bEx 17 (.var vF)
      (andListForm
        [ mem3D sChId pktStride (.var vF) u k (.var 16)
        , mem2D sBase (.var vF) (.var 16) (.var 17)
        , mem2D sDepthLe (numConst (d + 1)) (.var 17) (numConst ℓ) ]))
    have heq12 : raw12.substNumRaw 12 k = .imp (mem2D sChAct pktStride u k) ex16 := by
      simp [raw12, ex16, SigmaB0Form.substNumRaw, SigmaB0Form.imp, andListForm,
        mem2D, mem3D, pktStride, NumTerm.substNum, hu12, numConst_substNum, vF, vSm1]
    rw [heq12]
    refine v0Cut1 ex16 (v0ImpElim (mem2D sChAct pktStride u k) ex16
        (v0W (.ax (.imp (mem2D sChAct pktStride u k) ex16)) (by v0r) (by v0r))
        (v0W (.ax (mem2D sChAct pktStride u k)) (by v0r) (by v0r))) ?_
    let body16 := SigmaB0Form.bEx 17 (.var vF)
      (andListForm
        [ mem3D sChId pktStride (.var vF) u k (.var 16)
        , mem2D sBase (.var vF) (.var 16) (.var 17)
        , mem2D sDepthLe (numConst (d + 1)) (.var 17) (numConst ℓ) ])
    refine v0BExElimClean d 16 (.var vF) body16
      (by simp [body16, bindersAvoid, andListForm, mem2D, mem3D]) ?_ ?_
    · v0r
    intro c' hc'c _
    have hu16 := numTerm_substNum_unused 16 (.var c') u (hu 16 (by decide) (by decide))
    have hk16 := numTerm_substNum_unused 16 (.var c') k (hk 16 (by decide) (by decide))
    let body17 := andListForm
      [ mem3D sChId pktStride (.var vF) u k (.var c')
      , mem2D sBase (.var vF) (.var c') (.var 17)
      , mem2D sDepthLe (numConst (d + 1)) (.var 17) (numConst ℓ) ]
    have heq16 : body16.substNumRaw 16 (.var c') = .bEx 17 (.var vF) body17 := by
      simp [body16, body17, SigmaB0Form.substNumRaw, andListForm, mem2D, mem3D,
        pktStride, NumTerm.substNum, hu16, hk16, numConst_substNum, vF, vSm1]
    rw [heq16]
    refine v0BExElimClean1 d 17 (.var vF) body17
      (by simp [body17, bindersAvoid, andListForm, mem2D, mem3D]) ?_ ?_
    · v0r
    intro b' hb'c _
    have hu17 := numTerm_substNum_unused 17 (.var b') u (hu 17 (by decide) (by decide))
    have hk17 := numTerm_substNum_unused 17 (.var b') k (hk 17 (by decide) (by decide))
    have hc'ne : c' ≠ 17 := decide_eq_false_iff_not.mp (hc'c 17 (by decide) (by decide))
    have heq17 : body17.substNumRaw 17 (.var b') = andListForm
        [ mem3D sChId pktStride (.var vF) u k (.var c')
        , mem2D sBase (.var vF) (.var c') (.var b')
        , mem2D sDepthLe (numConst (d + 1)) (.var b') (numConst ℓ) ] := by
      simp [body17, SigmaB0Form.substNumRaw, andListForm, mem2D, mem3D,
        pktStride, NumTerm.substNum, hu17, hk17, hc'ne, numConst_substNum, vF, vSm1]
    rw [heq17]
    dsimp only [andListForm]
    refine v0AndL1 ?_
    refine v0AndL1 ?_
    refine v0Cut1 (.eq (.var c') c)
      (v0W (v0_pkt_chId_uniq d u k (.var c') c hu hk hc'c hc) (by v0r) (by v0r)) ?_
    have hsb : V0ExtProof [.eq (.var c') c, mem2D sBase (.var vF) (.var c') (.var b')]
        [mem2D sBase (.var vF) c (.var b')] :=
      (v0ShapeEqCond [.eq (.var c') c] (fun _ h => by rcases List.mem_singleton.mp h with rfl; rfl)
        (mem2D sBase (.var vF) (.var c') (.var b')) (mem2D sBase (.var vF) c (.var b'))
        (mem2D_shape sBase (fun _ _ _ => rfl)
          (fun ρ L h => of_decide_eq_true (h _ List.mem_cons_self)) (fun _ _ _ => rfl))).1
    refine v0Cut1 (mem2D sBase (.var vF) c (.var b')) (v0W hsb (by v0r) (by v0r)) ?_
    refine v0Cut1 (.eq (.var b') b)
      (v0W (v0_pkt_base_uniq d c (.var b') b hc hb'c hb) (by v0r) (by v0r)) ?_
    exact v0W ((v0ShapeEqCond [.eq (.var b') b] (fun _ h => by rcases List.mem_singleton.mp h with rfl; rfl)
      (mem2D sDepthLe (numConst (d + 1)) (.var b') (numConst ℓ))
      (mem2D sDepthLe (numConst (d + 1)) b (numConst ℓ))
      (mem2D_shape sDepthLe (fun _ _ _ => rfl)
        (fun ρ L h => of_decide_eq_true (h _ List.mem_cons_self)) (fun _ _ _ => rfl))).1) (by v0r) (by v0r)

/-! ### Section 3B-3: Prefix Monotonicity, `ceGridAx`, `NUMONES` Threshold Algebra & Level Evaluation -/

/-- Fresh `evalSub` helper using `evalSub_upd1_fresh` when variable `y ≤ M < x`. -/
private theorem evalSub_agree_le {M : Nat} {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm}
    (h : ∀ y ≤ M, ∀ ρ L, satArithList C ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L)
    (t : NumTerm) (ht : t.maxVar ≤ M) (ρ L : Nat → Nat) (hC : satArithList C ρ L) :
    evalSub s₁ ρ L t = evalSub s₂ ρ L t :=
  evalSub_congr s₁ s₂ ρ L t fun y hy => h y (le_trans hy ht) ρ L hC

/-- Explicit unary arithmetic atom wrapper without cross-module macro leakage. -/
def v0A1' (a b : SigmaB0Form) (ha : a.isArithAtom = true) (hb : b.isArithAtom = true)
    (h : ∀ ρ L, satArithAtomP ρ L a → satArithAtomP ρ L b)
    {Γ Δ : List SigmaB0Form} (hma : a ∈ Γ) (hmb : b ∈ Δ) : V0ExtProof Γ Δ :=
  v0Arith1 a b ha hb h hma hmb

/-- Explicit binary arithmetic atom wrapper without cross-module macro leakage. -/
def v0A2' (a b c : SigmaB0Form) (ha : a.isArithAtom = true) (hb : b.isArithAtom = true)
    (hc : c.isArithAtom = true)
    (h : ∀ ρ L, satArithAtomP ρ L a → satArithAtomP ρ L b → satArithAtomP ρ L c)
    {Γ Δ : List SigmaB0Form} (hma : a ∈ Γ) (hmb : b ∈ Γ) (hmc : c ∈ Δ) : V0ExtProof Γ Δ :=
  v0Arith2 a b c ha hb hc h hma hmb hmc

/-- Explicit ternary arithmetic atom wrapper without cross-module macro leakage. -/
def v0A3' (a b c d : SigmaB0Form) (ha : a.isArithAtom = true) (hb : b.isArithAtom = true)
    (hc : c.isArithAtom = true) (hd : d.isArithAtom = true)
    (h : ∀ ρ L, satArithAtomP ρ L a → satArithAtomP ρ L b → satArithAtomP ρ L c → satArithAtomP ρ L d)
    {Γ Δ : List SigmaB0Form} (hma : a ∈ Γ) (hmb : b ∈ Γ) (hmc : c ∈ Γ) (hmd : d ∈ Δ) : V0ExtProof Γ Δ :=
  v0Arith3 a b c d ha hb hc hd h hma hmb hmc hmd

/-- General propositional contradiction from `φ ∈ Γ` and `.neg φ ∈ Γ`. -/
def v0NegBot {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form) (h1 : φ ∈ Γ) (h2 : .neg φ ∈ Γ) :
    V0ExtProof Γ Δ :=
  v0W (buildV0ExtTT (v0EnvOf [φ, .neg φ]) 2 [.atom 0, .neg (.atom 0)] [] rfl)
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h1
      · rcases List.mem_singleton.mp hx with rfl; exact h2)
    (fun _ h => (List.not_mem_nil h).elim)

/-- `TermPredForm` for `a ≤ t`. -/
def tpfLeLeft (a : NumTerm) : TermPredForm where
  boundVar := a.maxVar
  pred t := .le a t
  pred_maxVar t := by dsimp only [SigmaB0Form.maxVar]; omega
  pred_shape C s₁ s₂ t₁ t₂ hf ht ρ L hC := by
    rw [evalSub_agree_le hf a (le_refl _) ρ L hC, ht ρ L hC]

/-- `TermPredForm` for `t < b`. -/
def tpfLtRight (b : NumTerm) : TermPredForm where
  boundVar := b.maxVar
  pred t := .lt t b
  pred_maxVar t := by dsimp only [SigmaB0Form.maxVar]; omega
  pred_shape C s₁ s₂ t₁ t₂ hf ht ρ L hC := by
    rw [evalSub_agree_le hf b (le_refl _) ρ L hC, ht ρ L hC]

/-- `TermPredForm` for `mem2D X stride i t`. -/
def tpfMem2DRow (X : Nat) (stride i : NumTerm) : TermPredForm where
  boundVar := max stride.maxVar i.maxVar
  pred t := mem2D X stride i t
  pred_maxVar t := by dsimp only [mem2D, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
  pred_shape C s₁ s₂ t₁ t₂ hf ht :=
    mem2D_shape X
      (fun ρ L hC => evalSub_agree_le hf stride (le_max_left _ _) ρ L hC)
      (fun ρ L hC => evalSub_agree_le hf i (le_max_right _ _) ρ L hC) ht

/-- `TermPredForm` for `mem (.add a t) X`. -/
def tpfMemAdd (X : Nat) (a : NumTerm) : TermPredForm where
  boundVar := a.maxVar
  pred t := .mem (.add a t) X
  pred_maxVar t := by dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar]; omega
  pred_shape C s₁ s₂ t₁ t₂ hf ht :=
    ⟨rfl, fun ρ L hC => by
      change evalSub s₁ ρ L a + evalSub s₁ ρ L t₁ = evalSub s₂ ρ L a + evalSub s₂ ρ L t₂
      rw [evalSub_agree_le hf a (le_refl _) ρ L hC, ht ρ L hC]⟩

/-- `TermPredForm` for `binEqForm (rowBV U (.add a t) wTerm) (rowBV U a wTerm) wTerm`. -/
def tpfRowAddEq (U : Nat) (a wTerm : NumTerm) : TermPredForm where
  boundVar := max a.maxVar wTerm.maxVar + 2
  pred t := binEqForm (rowBV U (.add a t) wTerm) (rowBV U a wTerm) wTerm
  pred_maxVar t := by
    dsimp only [binEqForm, rowBV, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar]
    omega
  pred_shape C s₁ s₂ t₁ t₂ hf ht := by
    have ha : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L a = evalSub s₂ ρ L a :=
      fun ρ L hC => evalSub_agree_le hf a (le_trans (le_max_left _ _) (Nat.le_add_right _ 2)) ρ L hC
    have hw : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L wTerm = evalSub s₂ ρ L wTerm :=
      fun ρ L hC => evalSub_agree_le hf wTerm (le_trans (le_max_right _ _) (Nat.le_add_right _ 2)) ρ L hC
    have hadd : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.add a t₁) = evalSub s₂ ρ L (.add a t₂) :=
      fun ρ L hC => by
        change evalSub s₁ ρ L a + evalSub s₁ ρ L t₁ = evalSub s₂ ρ L a + evalSub s₂ ρ L t₂
        rw [ha ρ L hC, ht ρ L hC]
    exact sameArithShapeEnv_binEq2 (sameBVEnv_rowBV U (.add a t₁) (.add a t₂) wTerm wTerm hadd hw)
      (sameBVEnv_rowBV U a a wTerm wTerm ha hw) hw

/-- Upward falsehood propagation for `sChAct`: `k ≤ j < pktStride ∧ ¬ sChAct(u, k) → ¬ sChAct(u, j)`. -/
def v0_pkt_chAct_le_false (d : Nat) (u k j : NumTerm) (hu : cleanTerm u) (hk : cleanTerm k) :
    V0ExtProof
      [ pktValidCode d, .lt u (.var vF), .lt k pktStride, .lt j pktStride
      , .le k j, .neg (mem2D sChAct pktStride u k) ]
      [ .neg (mem2D sChAct pktStride u j) ] := by
  let P : TermPredForm :=
    { boundVar := max pktStride.maxVar (max u.maxVar k.maxVar)
      pred := fun t => .imp (.and (.le k t) (.lt t pktStride)) (.neg (mem2D sChAct pktStride u t))
      pred_maxVar := fun t => by
        dsimp only [SigmaB0Form.imp, SigmaB0Form.maxVar, mem2D, pktStride, NumTerm.maxVar]
        omega
      pred_shape := fun C s₁ s₂ t₁ t₂ hf ht => by
        have hk' : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L k = evalSub s₂ ρ L k :=
          fun ρ L hC => evalSub_agree_le hf k (le_trans (le_max_right _ _) (le_max_right _ _)) ρ L hC
        have hu' : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L u = evalSub s₂ ρ L u :=
          fun ρ L hC => evalSub_agree_le hf u (le_trans (le_max_left _ _) (le_max_right _ _)) ρ L hC
        have hs' : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L pktStride = evalSub s₂ ρ L pktStride :=
          fun ρ L hC => evalSub_agree_le hf pktStride
            (by dsimp only [pktStride, NumTerm.maxVar]; omega) ρ L hC
        exact ⟨⟨fun ρ L hC => by rw [hk' ρ L hC, ht ρ L hC],
          fun ρ L hC => by rw [ht ρ L hC, hs' ρ L hC]⟩, mem2D_shape sChAct hs' hu' ht⟩ }
  let Γ₀ : List SigmaB0Form :=
    [pktValidCode d, .lt u (.var vF), .lt k pktStride, .neg (mem2D sChAct pktStride u k)]
  have hBase : V0ExtProof Γ₀ (P.pred .zero :: []) := by
    refine v0ImpR (.and (.le k .zero) (.lt .zero pktStride)) (.neg (mem2D sChAct pktStride u .zero)) ?_
    refine v0AndL (.le k .zero) (.lt .zero pktStride) ?_
    refine v0Cut1 (.eq k .zero)
      (v0A1' (.le k .zero) (.eq k .zero) rfl rfl
        (fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega) (by v0r) (by v0r)) ?_
    have hflip : V0ExtProof [.eq k .zero, mem2D sChAct pktStride u .zero] [mem2D sChAct pktStride u k] :=
      (v0ShapeEqCond [.eq k .zero] (fun _ h => by rcases List.mem_singleton.mp h with rfl; rfl)
        (mem2D sChAct pktStride u k) (mem2D sChAct pktStride u .zero)
        (mem2D_shape sChAct (fun _ _ _ => rfl) (fun _ _ _ => rfl)
          (fun ρ L h => of_decide_eq_true (h _ List.mem_cons_self)))).2
    refine .negR (mem2D sChAct pktStride u .zero) ?_
    refine v0Cut1 (mem2D sChAct pktStride u k) (v0W hflip (by v0r) (by v0r)) ?_
    exact v0NegBot (mem2D sChAct pktStride u k) (by v0r) (by v0r)
  have hStep : ∀ z : Nat, max P.boundVar (max (listMaxVar Γ₀) (listMaxVar [])) < z →
      V0ExtProof (P.pred (.var z) :: Γ₀) (P.pred (.add (.var z) .one) :: []) := by
    intro z hz
    have hzc : cleanTerm (.var z) := cleanTerm_fresh_of_valid (show pktValidCode d ∈ Γ₀ by v0r)
      (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hz)
    refine v0ImpR (.and (.le k (.add (.var z) .one)) (.lt (.add (.var z) .one) pktStride))
      (.neg (mem2D sChAct pktStride u (.add (.var z) .one))) ?_
    refine v0AndL (.le k (.add (.var z) .one)) (.lt (.add (.var z) .one) pktStride) ?_
    refine v0ArithOr (.le (.add (.var z) .one) k) (.le k (.var z)) rfl rfl
      (fun ρ L => by
        dsimp only [satArithAtom, NumTerm.evalLen]
        by_cases h : ρ z + 1 ≤ k.evalLen ρ L
        · left; exact decide_eq_true h
        · right; exact decide_eq_true (by omega)) ?_ ?_
    · refine v0Cut1 (.eq k (.add (.var z) .one))
        (v0A2' (.le k (.add (.var z) .one)) (.le (.add (.var z) .one) k) (.eq k (.add (.var z) .one)) rfl rfl rfl
          (fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
          (by v0r) (by v0r) (by v0r)) ?_
      have hflip : V0ExtProof [.eq k (.add (.var z) .one), mem2D sChAct pktStride u (.add (.var z) .one)]
          [mem2D sChAct pktStride u k] :=
        (v0ShapeEqCond [.eq k (.add (.var z) .one)]
          (fun _ h => by rcases List.mem_singleton.mp h with rfl; rfl)
          (mem2D sChAct pktStride u k) (mem2D sChAct pktStride u (.add (.var z) .one))
          (mem2D_shape sChAct (fun _ _ _ => rfl) (fun _ _ _ => rfl)
            (fun ρ L h => of_decide_eq_true (h _ List.mem_cons_self)))).2
      refine .negR (mem2D sChAct pktStride u (.add (.var z) .one)) ?_
      refine v0Cut1 (mem2D sChAct pktStride u k) (v0W hflip (by v0r) (by v0r)) ?_
      exact v0NegBot (mem2D sChAct pktStride u k) (by v0r) (by v0r)
    · refine v0Cut1 (.lt (.var z) pktStride)
        (v0A1' (.lt (.add (.var z) .one) pktStride) (.lt (.var z) pktStride) rfl rfl
          (fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega) (by v0r) (by v0r)) ?_
      refine v0Cut1 (.lt (.var z) (.var vSm1))
        (v0A1' (.lt (.add (.var z) .one) pktStride) (.lt (.var z) (.var vSm1)) rfl rfl
          (fun ρ L h1 => by
            dsimp only [satArithAtomP, pktStride, NumTerm.evalLen] at h1 ⊢; omega) (by v0r) (by v0r)) ?_
      have hPz : V0ExtProof [P.pred (.var z), .le k (.var z), .lt (.var z) pktStride]
          [.neg (mem2D sChAct pktStride u (.var z))] := by
        dsimp only [P]
        exact v0W (buildV0ExtTT (v0EnvOf [
            .imp (.and (.le k (.var z)) (.lt (.var z) pktStride))
              (.neg (mem2D sChAct pktStride u (.var z))),
            .le k (.var z), .lt (.var z) pktStride,
            .neg (mem2D sChAct pktStride u (.var z))]) 4
          [.imp (.and (.atom 1) (.atom 2)) (.atom 3), .atom 1, .atom 2] [.atom 3] rfl) (by v0r) (by v0r)
      refine v0Cut1 (.neg (mem2D sChAct pktStride u (.var z))) (v0W hPz (by v0r) (by v0r)) ?_
      refine .negR (mem2D sChAct pktStride u (.add (.var z) .one)) ?_
      refine v0Cut1 (mem2D sChAct pktStride u (.var z))
        (v0W (v0_pkt_chAct_down d u (.var z) hu hzc) (by v0r) (by v0r)) ?_
      exact v0NegBot (mem2D sChAct pktStride u (.var z)) (by v0r) (by v0r)
  have _ := hk
  refine v0Cut1 (P.pred j) (v0W (v0IndPred P Γ₀ [] j hBase hStep) (by v0r) (by v0r)) ?_
  dsimp only [P]
  exact v0W (buildV0ExtTT (v0EnvOf [
      .imp (.and (.le k j) (.lt j pktStride)) (.neg (mem2D sChAct pktStride u j)),
      .le k j, .lt j pktStride, .neg (mem2D sChAct pktStride u j)]) 4
    [.imp (.and (.atom 1) (.atom 2)) (.atom 3), .atom 1, .atom 2] [.atom 3] rfl) (by v0r) (by v0r)

/-- Downward truth propagation for `sThK`: `j ≤ k < pktStride ∧ sThK(u, k) → sThK(u, j)`. -/
def v0_pkt_thK_le_true (d : Nat) (u j k : NumTerm) (hu : cleanTerm u) :
    V0ExtProof
      [ pktValidCode d, .lt u (.var vF), .lt k pktStride, .le j k, mem2D sThK pktStride u k ]
      [ mem2D sThK pktStride u j ] := by
  let P : TermPredForm :=
    { boundVar := max pktStride.maxVar (max u.maxVar j.maxVar)
      pred := fun t => .imp (.and (.le j t) (.and (.lt t pktStride) (mem2D sThK pktStride u t)))
        (mem2D sThK pktStride u j)
      pred_maxVar := fun t => by
        dsimp only [SigmaB0Form.imp, SigmaB0Form.maxVar, mem2D, pktStride, NumTerm.maxVar]
        omega
      pred_shape := fun C s₁ s₂ t₁ t₂ hf ht => by
        have hj : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L j = evalSub s₂ ρ L j :=
          fun ρ L hC => evalSub_agree_le hf j (le_trans (le_max_right _ _) (le_max_right _ _)) ρ L hC
        have hu' : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L u = evalSub s₂ ρ L u :=
          fun ρ L hC => evalSub_agree_le hf u (le_trans (le_max_left _ _) (le_max_right _ _)) ρ L hC
        have hs' : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L pktStride = evalSub s₂ ρ L pktStride :=
          fun ρ L hC => evalSub_agree_le hf pktStride
            (by dsimp only [pktStride, NumTerm.maxVar]; omega) ρ L hC
        exact ⟨⟨fun ρ L hC => by rw [hj ρ L hC, ht ρ L hC],
          ⟨fun ρ L hC => by rw [ht ρ L hC, hs' ρ L hC], mem2D_shape sThK hs' hu' ht⟩⟩,
          mem2D_shape sThK hs' hu' hj⟩ }
  let Γ₀ : List SigmaB0Form := [pktValidCode d, .lt u (.var vF)]
  have hBase : V0ExtProof Γ₀ (P.pred .zero :: []) := by
    refine v0ImpR (.and (.le j .zero) (.and (.lt .zero pktStride) (mem2D sThK pktStride u .zero)))
      (mem2D sThK pktStride u j) ?_
    refine v0AndL (.le j .zero) (.and (.lt .zero pktStride) (mem2D sThK pktStride u .zero)) ?_
    refine v0W (v0AndL (.lt .zero pktStride) (mem2D sThK pktStride u .zero)
        (Γ := [.le j .zero, pktValidCode d, .lt u (.var vF)]) (Δ := [mem2D sThK pktStride u j])
      (v0Cut1 (.eq j .zero)
        (v0A1' (.le j .zero) (.eq j .zero) rfl rfl
          (fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega) (by v0r) (by v0r))
        (v0W ((v0ShapeEqCond [.eq j .zero] (fun _ h => by rcases List.mem_singleton.mp h with rfl; rfl)
          (mem2D sThK pktStride u .zero) (mem2D sThK pktStride u j)
          (mem2D_shape sThK (fun _ _ _ => rfl) (fun _ _ _ => rfl)
            (fun ρ L h => (of_decide_eq_true (h _ List.mem_cons_self)).symm))).1) (by v0r) (by v0r))))
      (by v0r) (by v0r)
  have hStep : ∀ z : Nat, max P.boundVar (max (listMaxVar Γ₀) (listMaxVar [])) < z →
      V0ExtProof (P.pred (.var z) :: Γ₀) (P.pred (.add (.var z) .one) :: []) := by
    intro z hz
    have hzc : cleanTerm (.var z) := cleanTerm_fresh_of_valid (show pktValidCode d ∈ Γ₀ by v0r)
      (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hz)
    refine v0ImpR (.and (.le j (.add (.var z) .one))
        (.and (.lt (.add (.var z) .one) pktStride) (mem2D sThK pktStride u (.add (.var z) .one))))
      (mem2D sThK pktStride u j) ?_
    refine v0AndL (.le j (.add (.var z) .one))
      (.and (.lt (.add (.var z) .one) pktStride) (mem2D sThK pktStride u (.add (.var z) .one))) ?_
    refine v0W (v0AndL (.lt (.add (.var z) .one) pktStride) (mem2D sThK pktStride u (.add (.var z) .one))
        (Γ := [.le j (.add (.var z) .one), P.pred (.var z), pktValidCode d, .lt u (.var vF)])
        (Δ := [mem2D sThK pktStride u j]) ?_)
      (by v0r) (by v0r)
    refine v0ArithOr (.le (.add (.var z) .one) j) (.le j (.var z)) rfl rfl
      (fun ρ L => by
        dsimp only [satArithAtom, NumTerm.evalLen]
        by_cases h : ρ z + 1 ≤ j.evalLen ρ L
        · left; exact decide_eq_true h
        · right; exact decide_eq_true (by omega)) ?_ ?_
    · refine v0Cut1 (.eq j (.add (.var z) .one))
        (v0A2' (.le j (.add (.var z) .one)) (.le (.add (.var z) .one) j) (.eq j (.add (.var z) .one)) rfl rfl rfl
          (fun ρ L h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2 ⊢; omega)
          (by v0r) (by v0r) (by v0r)) ?_
      exact v0W ((v0ShapeEqCond [.eq j (.add (.var z) .one)]
        (fun _ h => by rcases List.mem_singleton.mp h with rfl; rfl)
        (mem2D sThK pktStride u (.add (.var z) .one)) (mem2D sThK pktStride u j)
        (mem2D_shape sThK (fun _ _ _ => rfl) (fun _ _ _ => rfl)
          (fun ρ L h => (of_decide_eq_true (h _ List.mem_cons_self)).symm))).1) (by v0r) (by v0r)
    · refine v0Cut1 (.lt (.var z) pktStride)
        (v0A1' (.lt (.add (.var z) .one) pktStride) (.lt (.var z) pktStride) rfl rfl
          (fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega) (by v0r) (by v0r)) ?_
      refine v0Cut1 (.lt (.var z) (.var vSm1))
        (v0A1' (.lt (.add (.var z) .one) pktStride) (.lt (.var z) (.var vSm1)) rfl rfl
          (fun ρ L h1 => by
            dsimp only [satArithAtomP, pktStride, NumTerm.evalLen] at h1 ⊢; omega) (by v0r) (by v0r)) ?_
      refine v0Cut1 (mem2D sThK pktStride u (.var z))
        (v0W (v0_pkt_thK_down d u (.var z) hu hzc) (by v0r) (by v0r)) ?_
      have hPz : V0ExtProof [P.pred (.var z), .le j (.var z), .lt (.var z) pktStride,
          mem2D sThK pktStride u (.var z)] [mem2D sThK pktStride u j] := by
        dsimp only [P]
        exact v0W (buildV0ExtTT (v0EnvOf [.imp (.and (.le j (.var z))
              (.and (.lt (.var z) pktStride) (mem2D sThK pktStride u (.var z)))) (mem2D sThK pktStride u j),
            .le j (.var z), .lt (.var z) pktStride, mem2D sThK pktStride u (.var z),
            mem2D sThK pktStride u j]) 5
          [.imp (.and (.atom 1) (.and (.atom 2) (.atom 3))) (.atom 4), .atom 1, .atom 2, .atom 3]
          [.atom 4] rfl) (by v0r) (by v0r)
      exact v0W hPz (by v0r) (by v0r)
  refine v0Cut1 (P.pred k) (v0W (v0IndPred P Γ₀ [] k hBase hStep) (by v0r) (by v0r)) ?_
  dsimp only [P]
  exact v0W (buildV0ExtTT (v0EnvOf [.imp (.and (.le j k)
        (.and (.lt k pktStride) (mem2D sThK pktStride u k))) (mem2D sThK pktStride u j),
      .le j k, .lt k pktStride, mem2D sThK pktStride u k, mem2D sThK pktStride u j]) 5
    [.imp (.and (.atom 1) (.and (.atom 2) (.atom 3))) (.atom 4), .atom 1, .atom 2, .atom 3]
    [.atom 4] rfl) (by v0r) (by v0r)

/-- Existential elimination on second context item (`H :: .bEx x b φ :: Γ`), keeping goal `Δ`. -/
def v0BExElimAt1 {H : SigmaB0Form} {Γ Δ : List SigmaB0Form} (x : Nat) (b : NumTerm) (φ : SigmaB0Form)
    (g : Nat → SigmaB0Form)
    (hsh : ∀ z, max b.maxVar (max φ.maxVar (max (listMaxVar (H :: Γ)) (listMaxVar Δ))) < z →
      SameArithShapeEnv [] (updateEnv NumTerm.var x (.var z)) NumTerm.var φ (g z))
    (hbody : ∀ z, max b.maxVar (max φ.maxVar (max (listMaxVar (H :: Γ)) (listMaxVar Δ))) < z →
      V0ExtProof (.lt (.var z) b :: g z :: H :: Γ) Δ) :
    V0ExtProof (H :: .bEx x b φ :: Γ) Δ :=
  v0W (v0BExElim x b φ g (fun z hz => hsh z hz) fun z hz => v0W (hbody z hz) (by v0r) (by v0r))
    (by v0r) (by v0r)

/-- Unused-variable update invariance for `evalSub`. -/
theorem evalSub_upd_unused (x : Nat) (t s : NumTerm) (hx : numTermHasVar x t = false)
    (s₁ : Nat → NumTerm) (ρ L : Nat → Nat) :
    evalSub (updateEnv s₁ x s) ρ L t = evalSub s₁ ρ L t := by
  induction t with
  | var y =>
      dsimp only [numTermHasVar] at hx
      have hne : y ≠ x := decide_eq_false_iff_not.mp hx
      dsimp only [evalSub, NumTerm.evalLen]
      rw [updateEnv_ne s₁ s hne]
  | zero | one | len _ => rfl
  | add a b iha ihb | mul a b iha ihb =>
      dsimp only [numTermHasVar] at hx
      have hp := or_eq_false_pair hx
      first
        | (show evalSub (updateEnv s₁ x s) ρ L a + evalSub (updateEnv s₁ x s) ρ L b =
            evalSub s₁ ρ L a + evalSub s₁ ρ L b; rw [iha hp.1, ihb hp.2])
        | (show evalSub (updateEnv s₁ x s) ρ L a * evalSub (updateEnv s₁ x s) ρ L b =
            evalSub s₁ ρ L a * evalSub s₁ ρ L b; rw [iha hp.1, ihb hp.2])

/-- Structural `SameArithShapeEnv` invariance for `mem3D X s₁ s₂ i j k`. -/
private theorem mem3D_shape' {C : List SigmaB0Form} {r₁ r₂ : Nat → NumTerm} (X : Nat)
    {s₁ s₂ t₁ t₂ i₁ i₂ j₁ j₂ k₁ k₂ : NumTerm}
    (hs1 : ∀ ρ L, satArithList C ρ L → evalSub r₁ ρ L s₁ = evalSub r₂ ρ L t₁)
    (hs2 : ∀ ρ L, satArithList C ρ L → evalSub r₁ ρ L s₂ = evalSub r₂ ρ L t₂)
    (hi : ∀ ρ L, satArithList C ρ L → evalSub r₁ ρ L i₁ = evalSub r₂ ρ L i₂)
    (hj : ∀ ρ L, satArithList C ρ L → evalSub r₁ ρ L j₁ = evalSub r₂ ρ L j₂)
    (hk : ∀ ρ L, satArithList C ρ L → evalSub r₁ ρ L k₁ = evalSub r₂ ρ L k₂) :
    SameArithShapeEnv C r₁ r₂ (mem3D X s₁ s₂ i₁ j₁ k₁) (mem3D X t₁ t₂ i₂ j₂ k₂) := by
  refine ⟨rfl, fun ρ L hC => ?_⟩
  change (evalSub r₁ ρ L i₁ * evalSub r₁ ρ L s₁ + evalSub r₁ ρ L j₁) * evalSub r₁ ρ L s₂ +
      evalSub r₁ ρ L k₁ =
    (evalSub r₂ ρ L i₂ * evalSub r₂ ρ L t₁ + evalSub r₂ ρ L j₂) * evalSub r₂ ρ L t₂ +
      evalSub r₂ ρ L k₂
  rw [hs1 ρ L hC, hs2 ρ L hC, hi ρ L hC, hj ρ L hC, hk ρ L hC]

/-- Structural `SameArithShapeEnv` invariance for `ceGridAx V CE` body. -/
private theorem sameShape_ceGridBody {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} (V CE : Nat)
    {u₁ u₂ k₁ k₂ : NumTerm}
    (hu43₁ : numTermHasVar 43 u₁ = false) (hu43₂ : numTermHasVar 43 u₂ = false)
    (hk43₁ : numTermHasVar 43 k₁ = false) (hk43₂ : numTermHasVar 43 k₂ = false)
    (hF : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.var vF) = evalSub s₂ ρ L (.var vF))
    (hs : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L pktStride = evalSub s₂ ρ L pktStride)
    (hu : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L u₁ = evalSub s₂ ρ L u₂)
    (hk : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L k₁ = evalSub s₂ ρ L k₂) :
    SameArithShapeEnv C s₁ s₂
      (.iff (mem2D CE pktStride u₁ k₁)
        (.and (mem2D sChAct pktStride u₁ k₁)
          (.bEx 43 (.var vF) (.and (mem3D sChId pktStride (.var vF) u₁ k₁ (.var 43)) (nodeVal V (.var 43))))))
      (.iff (mem2D CE pktStride u₂ k₂)
        (.and (mem2D sChAct pktStride u₂ k₂)
          (.bEx 43 (.var vF) (.and (mem3D sChId pktStride (.var vF) u₂ k₂ (.var 43)) (nodeVal V (.var 43)))))) := by
  have hc : ∀ sc ρ L, satArithList C ρ L →
      evalSub (updateEnv s₁ 43 sc) ρ L (.var 43) = evalSub (updateEnv s₂ 43 sc) ρ L (.var 43) :=
    fun _ _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
  have hF' : ∀ sc ρ L, satArithList C ρ L →
      evalSub (updateEnv s₁ 43 sc) ρ L (.var vF) = evalSub (updateEnv s₂ 43 sc) ρ L (.var vF) :=
    fun sc ρ L hC => by
      rw [evalSub_upd_unused 43 (.var vF) sc (by decide), evalSub_upd_unused 43 (.var vF) sc (by decide)]
      exact hF ρ L hC
  have hs' : ∀ sc ρ L, satArithList C ρ L →
      evalSub (updateEnv s₁ 43 sc) ρ L pktStride = evalSub (updateEnv s₂ 43 sc) ρ L pktStride :=
    fun sc ρ L hC => by
      rw [evalSub_upd_unused 43 pktStride sc (by decide), evalSub_upd_unused 43 pktStride sc (by decide)]
      exact hs ρ L hC
  have hu' : ∀ sc ρ L, satArithList C ρ L →
      evalSub (updateEnv s₁ 43 sc) ρ L u₁ = evalSub (updateEnv s₂ 43 sc) ρ L u₂ :=
    fun sc ρ L hC => by
      rw [evalSub_upd_unused 43 u₁ sc hu43₁, evalSub_upd_unused 43 u₂ sc hu43₂]
      exact hu ρ L hC
  have hk' : ∀ sc ρ L, satArithList C ρ L →
      evalSub (updateEnv s₁ 43 sc) ρ L k₁ = evalSub (updateEnv s₂ 43 sc) ρ L k₂ :=
    fun sc ρ L hC => by
      rw [evalSub_upd_unused 43 k₁ sc hk43₁, evalSub_upd_unused 43 k₂ sc hk43₂]
      exact hk ρ L hC
  have hL := mem2D_shape CE hs hu hk
  have hR : SameArithShapeEnv C s₁ s₂
      (.and (mem2D sChAct pktStride u₁ k₁)
        (.bEx 43 (.var vF) (.and (mem3D sChId pktStride (.var vF) u₁ k₁ (.var 43)) (nodeVal V (.var 43)))))
      (.and (mem2D sChAct pktStride u₂ k₂)
        (.bEx 43 (.var vF) (.and (mem3D sChId pktStride (.var vF) u₂ k₂ (.var 43)) (nodeVal V (.var 43))))) :=
    ⟨mem2D_shape sChAct hs hu hk, ⟨hF, fun sc =>
      ⟨mem3D_shape' sChId (hs' sc) (hF' sc) (hu' sc) (hk' sc) (hc sc),
        sameArithShapeEnv_nodeVal V (hc sc) (hF' sc)⟩⟩⟩
  exact ⟨⟨hL, hR⟩, ⟨hR, hL⟩⟩

/-- Structural `SameArithShapeEnv` invariance for `ceEntryForm V p`. -/
private theorem sameShape_ceEntryForm {C : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} (V : Nat)
    {p₁ p₂ : NumTerm}
    (hp1 : numTermHasVar 55 p₁ = false ∧ numTermHasVar 56 p₁ = false)
    (hp2 : numTermHasVar 55 p₂ = false ∧ numTermHasVar 56 p₂ = false)
    (hF : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L (.var vF) = evalSub s₂ ρ L (.var vF))
    (hs : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L pktStride = evalSub s₂ ρ L pktStride)
    (hp : ∀ ρ L, satArithList C ρ L → evalSub s₁ ρ L p₁ = evalSub s₂ ρ L p₂) :
    SameArithShapeEnv C s₁ s₂ (ceEntryForm V p₁) (ceEntryForm V p₂) := by
  refine ⟨hF, fun su => ⟨?_, fun sk => ?_⟩⟩
  · intro ρ L hC
    rw [evalSub_upd_unused 55 pktStride su (by decide), evalSub_upd_unused 55 pktStride su (by decide)]
    exact hs ρ L hC
  · have hF2 : ∀ ρ L, satArithList C ρ L →
        evalSub (updateEnv (updateEnv s₁ 55 su) 56 sk) ρ L (.var vF) =
        evalSub (updateEnv (updateEnv s₂ 55 su) 56 sk) ρ L (.var vF) := fun ρ L hC => by
      rw [evalSub_upd_unused 56 (.var vF) sk (by decide), evalSub_upd_unused 55 (.var vF) su (by decide),
          evalSub_upd_unused 56 (.var vF) sk (by decide), evalSub_upd_unused 55 (.var vF) su (by decide)]
      exact hF ρ L hC
    have hs2 : ∀ ρ L, satArithList C ρ L →
        evalSub (updateEnv (updateEnv s₁ 55 su) 56 sk) ρ L pktStride =
        evalSub (updateEnv (updateEnv s₂ 55 su) 56 sk) ρ L pktStride := fun ρ L hC => by
      rw [evalSub_upd_unused 56 pktStride sk (by decide), evalSub_upd_unused 55 pktStride su (by decide),
          evalSub_upd_unused 56 pktStride sk (by decide), evalSub_upd_unused 55 pktStride su (by decide)]
      exact hs ρ L hC
    have hp2' : ∀ ρ L, satArithList C ρ L →
        evalSub (updateEnv (updateEnv s₁ 55 su) 56 sk) ρ L p₁ =
        evalSub (updateEnv (updateEnv s₂ 55 su) 56 sk) ρ L p₂ := fun ρ L hC => by
      rw [evalSub_upd_unused 56 p₁ sk hp1.2, evalSub_upd_unused 55 p₁ su hp1.1,
          evalSub_upd_unused 56 p₂ sk hp2.2, evalSub_upd_unused 55 p₂ su hp2.1]
      exact hp ρ L hC
    have hu2 : ∀ ρ L, satArithList C ρ L →
        evalSub (updateEnv (updateEnv s₁ 55 su) 56 sk) ρ L (.var 55) =
        evalSub (updateEnv (updateEnv s₂ 55 su) 56 sk) ρ L (.var 55) := fun _ _ _ => by
      rw [evalSub_upd_unused 56 (.var 55) sk (by decide), evalSub_upd_unused 56 (.var 55) sk (by decide)]
      dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
    have hk2 : ∀ ρ L, satArithList C ρ L →
        evalSub (updateEnv (updateEnv s₁ 55 su) 56 sk) ρ L (.var 56) =
        evalSub (updateEnv (updateEnv s₂ 55 su) 56 sk) ρ L (.var 56) := fun _ _ _ => by
      dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
    refine ⟨fun ρ L hC => by
      change (evalSub _ ρ L p₁ = evalSub _ ρ L (.var 55) * evalSub _ ρ L pktStride + evalSub _ ρ L (.var 56) ↔
        evalSub _ ρ L p₂ = evalSub _ ρ L (.var 55) * evalSub _ ρ L pktStride + evalSub _ ρ L (.var 56))
      rw [hp2' ρ L hC, hu2 ρ L hC, hs2 ρ L hC, hk2 ρ L hC], ⟨mem2D_shape sChAct hs2 hu2 hk2, ⟨hF2, fun sc => ?_⟩⟩⟩
    have hc3 : ∀ ρ L, satArithList C ρ L →
        evalSub (updateEnv (updateEnv (updateEnv s₁ 55 su) 56 sk) 57 sc) ρ L (.var 57) =
        evalSub (updateEnv (updateEnv (updateEnv s₂ 55 su) 56 sk) 57 sc) ρ L (.var 57) :=
      fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
    have hF3 : ∀ ρ L, satArithList C ρ L →
        evalSub (updateEnv (updateEnv (updateEnv s₁ 55 su) 56 sk) 57 sc) ρ L (.var vF) =
        evalSub (updateEnv (updateEnv (updateEnv s₂ 55 su) 56 sk) 57 sc) ρ L (.var vF) := fun ρ L hC => by
      rw [evalSub_upd_unused 57 (.var vF) sc (by decide), evalSub_upd_unused 57 (.var vF) sc (by decide)]
      exact hF2 ρ L hC
    have hs3 : ∀ ρ L, satArithList C ρ L →
        evalSub (updateEnv (updateEnv (updateEnv s₁ 55 su) 56 sk) 57 sc) ρ L pktStride =
        evalSub (updateEnv (updateEnv (updateEnv s₂ 55 su) 56 sk) 57 sc) ρ L pktStride := fun ρ L hC => by
      rw [evalSub_upd_unused 57 pktStride sc (by decide), evalSub_upd_unused 57 pktStride sc (by decide)]
      exact hs2 ρ L hC
    have hu3 : ∀ ρ L, satArithList C ρ L →
        evalSub (updateEnv (updateEnv (updateEnv s₁ 55 su) 56 sk) 57 sc) ρ L (.var 55) =
        evalSub (updateEnv (updateEnv (updateEnv s₂ 55 su) 56 sk) 57 sc) ρ L (.var 55) := fun ρ L hC => by
      rw [evalSub_upd_unused 57 (.var 55) sc (by decide), evalSub_upd_unused 57 (.var 55) sc (by decide)]
      exact hu2 ρ L hC
    have hk3 : ∀ ρ L, satArithList C ρ L →
        evalSub (updateEnv (updateEnv (updateEnv s₁ 55 su) 56 sk) 57 sc) ρ L (.var 56) =
        evalSub (updateEnv (updateEnv (updateEnv s₂ 55 su) 56 sk) 57 sc) ρ L (.var 56) := fun ρ L hC => by
      rw [evalSub_upd_unused 57 (.var 56) sc (by decide), evalSub_upd_unused 57 (.var 56) sc (by decide)]
      exact hk2 ρ L hC
    exact ⟨mem3D_shape' sChId hs3 hF3 hu3 hk3 hc3, sameArithShapeEnv_nodeVal V hc3 hF3⟩

/-- Variable freshness for `flatP = u * pktStride + k`. -/
private theorem numTermHasVar_flatP (u k x : Nat) (hxu : x ≠ u) (hxk : x ≠ k) (hxs : x ≠ vSm1) :
    numTermHasVar x (.add (.mul (.var u) pktStride) (.var k)) = false := by
  dsimp only [numTermHasVar, pktStride]
  rw [decide_eq_false hxu.symm, decide_eq_false hxs.symm, decide_eq_false hxk.symm]
  rfl

/-- Unfold `mem2D X pktStride u k` to eliminate `.iff (.mem (u * pktStride + k) X) A`. -/
private def v0IffFlatElim (A : SigmaB0Form) (X : Nat) (u k : NumTerm) :
    V0ExtProof [mem2D X pktStride u k, .iff (.mem (.add (.mul u pktStride) k) X) A] [A] := by
  dsimp only [mem2D]
  exact buildV0ExtTT (v0EnvOf [.mem (.add (.mul u pktStride) k) X, A]) 2
    [.atom 0, .iff (.atom 0) (.atom 1)] [.atom 1] rfl

/-- Reverse direction: from `A` and `.iff (.mem (u * pktStride + k) X) A`, derive `mem2D X pktStride u k`. -/
private def v0IffFlatElimRev (A : SigmaB0Form) (X : Nat) (u k : NumTerm) :
    V0ExtProof [A, .iff (.mem (.add (.mul u pktStride) k) X) A] [mem2D X pktStride u k] := by
  dsimp only [mem2D]
  exact buildV0ExtTT (v0EnvOf [.mem (.add (.mul u pktStride) k) X, A]) 2
    [.atom 1, .iff (.atom 0) (.atom 1)] [.atom 0] rfl

/-- Conjunction elimination for an arbitrary `.and A B ∈ Γ`. -/
def v0AndLMem {Γ Δ : List SigmaB0Form} (A B : SigmaB0Form) (hmem : .and A B ∈ Γ)
    (hbody : V0ExtProof (A :: B :: Γ) Δ) : V0ExtProof Γ Δ :=
  v0Cut1 (.and A B)
    (v0W (.ax (.and A B)) (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact hmem) (by v0r))
    (v0AndL A B (v0W hbody (by v0r) (by v0r)))

/-- Existential elimination for an arbitrary `.bEx x b φ ∈ Γ`. -/
def v0BExElimMem {Γ Δ : List SigmaB0Form} (x : Nat) (b : NumTerm) (φ : SigmaB0Form)
    (hmem : .bEx x b φ ∈ Γ) (g : Nat → SigmaB0Form)
    (hsh : ∀ z, max b.maxVar (max φ.maxVar (max (listMaxVar Γ) (listMaxVar Δ))) < z →
      SameArithShapeEnv [] (updateEnv NumTerm.var x (.var z)) NumTerm.var φ (g z))
    (hbody : ∀ z, max b.maxVar (max φ.maxVar (max (listMaxVar Γ) (listMaxVar Δ))) < z →
      V0ExtProof (.lt (.var z) b :: g z :: Γ) Δ) :
    V0ExtProof Γ Δ := by
  have hle : listMaxVar (.bEx x b φ :: Γ) ≤
      max b.maxVar (max φ.maxVar (max (listMaxVar Γ) (listMaxVar Δ))) := by
    have h1 := listMaxVar_mem Γ (.bEx x b φ) hmem
    dsimp only [listMaxVar] at *
    omega
  refine v0Cut1 (.bEx x b φ)
    (v0W (.ax (.bEx x b φ)) (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact hmem) (by v0r)) ?_
  refine v0BExElim x b φ g (fun z hz => hsh z (lt_of_le_of_lt (by omega) hz))
    (fun z hz => v0W (hbody z (lt_of_le_of_lt (by omega) hz)) (by v0r) (by v0r))

/-- Structural `SameArithShapeEnv` invariance for channel existential body `.and (mem3D ...) (nodeVal ...)`. -/
private theorem sameShape_ceCh_env (V : Nat) {s₁ s₂ : Nat → NumTerm}
    {u₁ u₂ k₁ k₂ c₁ c₂ : NumTerm}
    (hF : ∀ ρ L, evalSub s₁ ρ L (.var vF) = evalSub s₂ ρ L (.var vF))
    (hs : ∀ ρ L, evalSub s₁ ρ L pktStride = evalSub s₂ ρ L pktStride)
    (hu : ∀ ρ L, evalSub s₁ ρ L u₁ = evalSub s₂ ρ L u₂)
    (hk : ∀ ρ L, evalSub s₁ ρ L k₁ = evalSub s₂ ρ L k₂)
    (hc : ∀ ρ L, evalSub s₁ ρ L c₁ = evalSub s₂ ρ L c₂) :
    SameArithShapeEnv [] s₁ s₂
      (.and (mem3D sChId pktStride (.var vF) u₁ k₁ c₁) (nodeVal V c₁))
      (.and (mem3D sChId pktStride (.var vF) u₂ k₂ c₂) (nodeVal V c₂)) :=
  ⟨mem3D_shape' sChId (fun ρ L _ => hs ρ L) (fun ρ L _ => hF ρ L)
      (fun ρ L _ => hu ρ L) (fun ρ L _ => hk ρ L) (fun ρ L _ => hc ρ L),
    sameArithShapeEnv_nodeVal V (fun ρ L _ => hc ρ L) (fun ρ L _ => hF ρ L)⟩

/-- Structural `SameArithShapeEnv` invariance for the `bEx 56 pktStride` body inside `ceEntryForm`. -/
private theorem sameShape_ce56Body_env (V : Nat) {s₁ s₂ : Nat → NumTerm}
    {p₁ p₂ u₁ u₂ k₁ k₂ : NumTerm}
    (hu57₁ : numTermHasVar 57 u₁ = false) (hu57₂ : numTermHasVar 57 u₂ = false)
    (hk57₁ : numTermHasVar 57 k₁ = false) (hk57₂ : numTermHasVar 57 k₂ = false)
    (hF : ∀ ρ L, evalSub s₁ ρ L (.var vF) = evalSub s₂ ρ L (.var vF))
    (hs : ∀ ρ L, evalSub s₁ ρ L pktStride = evalSub s₂ ρ L pktStride)
    (hp : ∀ ρ L, evalSub s₁ ρ L p₁ = evalSub s₂ ρ L p₂)
    (hu : ∀ ρ L, evalSub s₁ ρ L u₁ = evalSub s₂ ρ L u₂)
    (hk : ∀ ρ L, evalSub s₁ ρ L k₁ = evalSub s₂ ρ L k₂) :
    SameArithShapeEnv [] s₁ s₂
      (.and (.eq p₁ (.add (.mul u₁ pktStride) k₁))
        (.and (mem2D sChAct pktStride u₁ k₁)
          (.bEx 57 (.var vF) (.and (mem3D sChId pktStride (.var vF) u₁ k₁ (.var 57)) (nodeVal V (.var 57))))))
      (.and (.eq p₂ (.add (.mul u₂ pktStride) k₂))
        (.and (mem2D sChAct pktStride u₂ k₂)
          (.bEx 57 (.var vF) (.and (mem3D sChId pktStride (.var vF) u₂ k₂ (.var 57)) (nodeVal V (.var 57)))))) := by
  refine ⟨fun ρ L _ => by
      change (evalSub s₁ ρ L p₁ = evalSub s₁ ρ L u₁ * evalSub s₁ ρ L pktStride + evalSub s₁ ρ L k₁ ↔
        evalSub s₂ ρ L p₂ = evalSub s₂ ρ L u₂ * evalSub s₂ ρ L pktStride + evalSub s₂ ρ L k₂)
      rw [hp ρ L, hu ρ L, hs ρ L, hk ρ L],
    ⟨mem2D_shape sChAct (fun ρ L _ => hs ρ L) (fun ρ L _ => hu ρ L) (fun ρ L _ => hk ρ L),
      ⟨fun ρ L _ => hF ρ L, fun sc => sameShape_ceCh_env V
        (fun ρ L => by
          rw [evalSub_upd_unused 57 (.var vF) sc (by decide),
              evalSub_upd_unused 57 (.var vF) sc (by decide)]
          exact hF ρ L)
        (fun ρ L => by
          rw [evalSub_upd_unused 57 pktStride sc (by decide),
              evalSub_upd_unused 57 pktStride sc (by decide)]
          exact hs ρ L)
        (fun ρ L => by
          rw [evalSub_upd_unused 57 u₁ sc hu57₁, evalSub_upd_unused 57 u₂ sc hu57₂]
          exact hu ρ L)
        (fun ρ L => by
          rw [evalSub_upd_unused 57 k₁ sc hk57₁, evalSub_upd_unused 57 k₂ sc hk57₂]
          exact hk ρ L)
        (fun _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])⟩⟩⟩

/-- Structural `SameArithShapeEnv` invariance for `bEx 56 pktStride ...` inside `ceEntryForm`. -/
private theorem sameShape_ce56_env (V : Nat) {s₁ s₂ : Nat → NumTerm} {p₁ p₂ u₁ u₂ : NumTerm}
    (hp56₁ : numTermHasVar 56 p₁ = false) (hp56₂ : numTermHasVar 56 p₂ = false)
    (hu56₁ : numTermHasVar 56 u₁ = false) (hu56₂ : numTermHasVar 56 u₂ = false)
    (hu57₁ : numTermHasVar 57 u₁ = false) (hu57₂ : numTermHasVar 57 u₂ = false)
    (hF : ∀ ρ L, evalSub s₁ ρ L (.var vF) = evalSub s₂ ρ L (.var vF))
    (hs : ∀ ρ L, evalSub s₁ ρ L pktStride = evalSub s₂ ρ L pktStride)
    (hp : ∀ ρ L, evalSub s₁ ρ L p₁ = evalSub s₂ ρ L p₂)
    (hu : ∀ ρ L, evalSub s₁ ρ L u₁ = evalSub s₂ ρ L u₂) :
    SameArithShapeEnv [] s₁ s₂
      (.bEx 56 pktStride (.and (.eq p₁ (.add (.mul u₁ pktStride) (.var 56)))
        (.and (mem2D sChAct pktStride u₁ (.var 56))
          (.bEx 57 (.var vF)
            (.and (mem3D sChId pktStride (.var vF) u₁ (.var 56) (.var 57)) (nodeVal V (.var 57)))))))
      (.bEx 56 pktStride (.and (.eq p₂ (.add (.mul u₂ pktStride) (.var 56)))
        (.and (mem2D sChAct pktStride u₂ (.var 56))
          (.bEx 57 (.var vF)
            (.and (mem3D sChId pktStride (.var vF) u₂ (.var 56) (.var 57)) (nodeVal V (.var 57))))))) := by
  refine ⟨fun ρ L _ => hs ρ L, fun sk => ?_⟩
  refine sameShape_ce56Body_env V hu57₁ hu57₂ (by decide) (by decide)
    (fun ρ L => by
      rw [evalSub_upd_unused 56 (.var vF) sk (by decide),
          evalSub_upd_unused 56 (.var vF) sk (by decide)]; exact hF ρ L)
    (fun ρ L => by
      rw [evalSub_upd_unused 56 pktStride sk (by decide),
          evalSub_upd_unused 56 pktStride sk (by decide)]; exact hs ρ L)
    (fun ρ L => by
      rw [evalSub_upd_unused 56 p₁ sk hp56₁, evalSub_upd_unused 56 p₂ sk hp56₂]; exact hp ρ L)
    (fun ρ L => by
      rw [evalSub_upd_unused 56 u₁ sk hu56₁, evalSub_upd_unused 56 u₂ sk hu56₂]; exact hu ρ L)
    (fun _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])

/-- Lower bound `58 ≤ (ceEntryForm V (.var 45)).maxVar`. -/
private theorem ceEntryForm_maxVar_ge_58 (V : Nat) : 58 ≤ (ceEntryForm V (.var 45)).maxVar := by
  dsimp only [ceEntryForm, nodeVal, SigmaB0Form.maxVar, NumTerm.maxVar,
    mem2D, mem3D, SigmaB0Form.iff, SigmaB0Form.imp, vF, pktStride, vSm1]
  omega

/-- Lower bound `58 ≤ compAx.maxVar` for `ceGridAx` comprehension axiom. -/
private theorem ceCompAx_maxVar_ge_58 (V CE : Nat) :
    58 ≤ (SigmaB0Form.bAll 45 pktCELen (.iff (.mem (.var 45) CE) (ceEntryForm V (.var 45)))).maxVar := by
  have h := ceEntryForm_maxVar_ge_58 V
  dsimp only [SigmaB0Form.maxVar, SigmaB0Form.iff, SigmaB0Form.imp]
  omega

/-- Derives clean 2D `ceGridAx V CE` from the 1D comprehension formula defining `CE`. -/
def v0_ceGridAx_of_comp (V CE : Nat) :
    V0ExtProof [.bAll 45 pktCELen (.iff (.mem (.var 45) CE) (ceEntryForm V (.var 45)))]
      [ceGridAx V CE] := by
  let compAx : SigmaB0Form := .bAll 45 pktCELen (.iff (.mem (.var 45) CE) (ceEntryForm V (.var 45)))
  let body1 (u k : NumTerm) : SigmaB0Form :=
    .iff (mem2D CE pktStride u k)
      (.and (mem2D sChAct pktStride u k)
        (.bEx 43 (.var vF) (.and (mem3D sChId pktStride (.var vF) u k (.var 43)) (nodeVal V (.var 43)))))
  refine v0BAllIntro 41 (.var vF) (.bAll 42 pktStride (body1 (.var 41) (.var 42)))
    (fun z => .bAll 42 pktStride (body1 (.var z) (.var 42))) ?_ ?_
  · intro z hz
    have hz58 : 58 < z := by
      have hce := ceCompAx_maxVar_ge_58 V CE
      have hle := listMaxVar_mem
        [.bAll 45 pktCELen (.iff (.mem (.var 45) CE) (ceEntryForm V (.var 45)))]
        (.bAll 45 pktCELen (.iff (.mem (.var 45) CE) (ceEntryForm V (.var 45)))) (by simp)
      omega
    refine ⟨fun ρ L _ => by
        change (updateEnv NumTerm.var 41 (.var z) vSm1).evalLen ρ L + 1 = ρ vSm1 + 1
        rw [updateEnv_ne _ _ (by decide)]; rfl, fun sk => ?_⟩
    exact sameShape_ceGridBody V CE (by decide)
      (by dsimp only [numTermHasVar]; exact decide_eq_false (by omega))
      (by decide) (by decide)
      (fun ρ L _ => by
        change (updateEnv (updateEnv NumTerm.var 41 (.var z)) 42 sk vF).evalLen ρ L =
          (updateEnv NumTerm.var 42 sk vF).evalLen ρ L
        rw [updateEnv_ne _ _ (by decide), updateEnv_ne _ _ (by decide), updateEnv_ne _ _ (by decide)])
      (fun ρ L _ => by
        change (updateEnv (updateEnv NumTerm.var 41 (.var z)) 42 sk vSm1).evalLen ρ L + 1 =
          (updateEnv NumTerm.var 42 sk vSm1).evalLen ρ L + 1
        rw [updateEnv_ne _ _ (by decide), updateEnv_ne _ _ (by decide), updateEnv_ne _ _ (by decide)])
      (fun ρ L _ => by
        rw [evalSub_upd_unused 42 (.var 41) sk (by decide), evalSub_upd_unused 42 (.var z) sk
          (by dsimp only [numTermHasVar]; exact decide_eq_false (by omega))]
        dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
      (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])
  · intro u hu
    have hu58 : 58 < u := by
      have hce := ceCompAx_maxVar_ge_58 V CE
      have hle := listMaxVar_mem
        [.bAll 45 pktCELen (.iff (.mem (.var 45) CE) (ceEntryForm V (.var 45)))]
        (.bAll 45 pktCELen (.iff (.mem (.var 45) CE) (ceEntryForm V (.var 45)))) (by simp)
      omega
    refine v0BAllIntro 42 pktStride (body1 (.var u) (.var 42)) (fun k => body1 (.var u) (.var k)) ?_ ?_
    · intro k hk
      have hk58 : 58 < k := by
        have hce := ceCompAx_maxVar_ge_58 V CE
        have hle := listMaxVar_mem
          [.lt (.var u) (.var vF), .bAll 45 pktCELen (.iff (.mem (.var 45) CE) (ceEntryForm V (.var 45)))]
          (.bAll 45 pktCELen (.iff (.mem (.var 45) CE) (ceEntryForm V (.var 45)))) (by simp)
        omega
      exact sameShape_ceGridBody V CE (by dsimp only [numTermHasVar]; exact decide_eq_false (by omega))
        (by dsimp only [numTermHasVar]; exact decide_eq_false (by omega))
        (by decide) (by dsimp only [numTermHasVar]; exact decide_eq_false (by omega))
        (fun ρ L _ => by
          change (updateEnv NumTerm.var 42 (.var k) vF).evalLen ρ L = ρ vF
          rw [updateEnv_ne _ _ (by decide)]; rfl)
        (fun ρ L _ => by
          change (updateEnv NumTerm.var 42 (.var k) vSm1).evalLen ρ L + 1 = ρ vSm1 + 1
          rw [updateEnv_ne _ _ (by decide)]; rfl)
        (fun ρ L _ => by
          change (updateEnv NumTerm.var 42 (.var k) u).evalLen ρ L = ρ u
          rw [updateEnv_ne _ _ (by omega)]; rfl)
        (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
    · intro k hk
      have hk58 : 58 < k := by
        have hce := ceCompAx_maxVar_ge_58 V CE
        have hle := listMaxVar_mem
          [.lt (.var u) (.var vF), .bAll 45 pktCELen (.iff (.mem (.var 45) CE) (ceEntryForm V (.var 45)))]
          (.bAll 45 pktCELen (.iff (.mem (.var 45) CE) (ceEntryForm V (.var 45)))) (by simp)
        omega
      let flatP : NumTerm := .add (.mul (.var u) pktStride) (.var k)
      have hp55 : numTermHasVar 55 flatP = false :=
        numTermHasVar_flatP u k 55 (by omega) (by omega) (by decide)
      have hp56 : numTermHasVar 56 flatP = false :=
        numTermHasVar_flatP u k 56 (by omega) (by omega) (by decide)
      have hflatLt : V0ExtProof [.lt (.var u) (.var vF), .lt (.var k) pktStride] [.lt flatP pktCELen] :=
        v0A2' (.lt (.var u) (.var vF)) (.lt (.var k) pktStride) (.lt flatP pktCELen) rfl rfl rfl
          (fun ρ L h1 h2 => by
            dsimp only [satArithAtomP, flatP, pktCELen, pktStride, NumTerm.evalLen] at h1 h2 ⊢
            nlinarith) (by v0r) (by v0r) (by v0r)
      have hCompSh : SameArithShapeEnv [] (updateEnv NumTerm.var 45 flatP) NumTerm.var
          (.iff (.mem (.var 45) CE) (ceEntryForm V (.var 45)))
          (.iff (.mem flatP CE) (ceEntryForm V flatP)) := by
        have hmemSh : SameArithShapeEnv [] (updateEnv NumTerm.var 45 flatP) NumTerm.var
            (.mem (.var 45) CE) (.mem flatP CE) :=
          ⟨rfl, fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]⟩
        have hceSh : SameArithShapeEnv [] (updateEnv NumTerm.var 45 flatP) NumTerm.var
            (ceEntryForm V (.var 45)) (ceEntryForm V flatP) :=
          sameShape_ceEntryForm V ⟨by decide, by decide⟩ ⟨hp55, hp56⟩
            (fun ρ L _ => by
              change (updateEnv NumTerm.var 45 flatP vF).evalLen ρ L = ρ vF
              rw [updateEnv_ne _ _ (by decide)]; rfl)
            (fun ρ L _ => by
              change (updateEnv NumTerm.var 45 flatP vSm1).evalLen ρ L + 1 = ρ vSm1 + 1
              rw [updateEnv_ne _ _ (by decide)]; rfl)
            (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same])
        exact ⟨⟨hmemSh, hceSh⟩, ⟨hceSh, hmemSh⟩⟩
      refine v0Cut1 (.lt flatP pktCELen) (v0W hflatLt (by v0r) (by v0r)) ?_
      refine v0CutBAllUse 45 pktCELen flatP (.iff (.mem (.var 45) CE) (ceEntryForm V (.var 45)))
        (.iff (.mem flatP CE) (ceEntryForm V flatP)) hCompSh
        (v0W (.ax compAx) (by v0r) (by v0r)) (v0W (.ax (.lt flatP pktCELen)) (by v0r) (by v0r)) ?_
      have hfwd : V0ExtProof [mem2D CE pktStride (.var u) (.var k), .iff (.mem flatP CE) (ceEntryForm V flatP),
          .lt (.var u) (.var vF), .lt (.var k) pktStride]
          [.and (mem2D sChAct pktStride (.var u) (.var k))
            (.bEx 43 (.var vF) (.and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var 43))
              (nodeVal V (.var 43))))] := by
        refine v0Cut1 (ceEntryForm V flatP)
          (v0W (v0IffFlatElim (ceEntryForm V flatP) CE (.var u) (.var k)) (by v0r) (by v0r)) ?_
        dsimp only [ceEntryForm]
        refine v0BExElim 55 (.var vF) _ (fun u' => .bEx 56 pktStride
            (.and (.eq flatP (.add (.mul (.var u') pktStride) (.var 56)))
              (.and (mem2D sChAct pktStride (.var u') (.var 56))
                (.bEx 57 (.var vF) (.and (mem3D sChId pktStride (.var vF) (.var u') (.var 56) (.var 57))
                  (nodeVal V (.var 57))))))) ?_ ?_
        · intro u' hu'
          have hu'58 : 58 < u' := by
            dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar, flatP] at hu'
            omega
          exact sameShape_ce56_env V hp56 hp56 (by decide)
            (by dsimp only [numTermHasVar]; exact decide_eq_false (by omega))
            (by decide)
            (by dsimp only [numTermHasVar]; exact decide_eq_false (by omega))
            (fun ρ L => by
              change (updateEnv NumTerm.var 55 (.var u') vF).evalLen ρ L = ρ vF
              rw [updateEnv_ne _ _ (by decide)]; rfl)
            (fun ρ L => by
              change (updateEnv NumTerm.var 55 (.var u') vSm1).evalLen ρ L + 1 = ρ vSm1 + 1
              rw [updateEnv_ne _ _ (by decide)]; rfl)
            (fun ρ L => by rw [evalSub_upd_unused 55 flatP (.var u') hp55])
            (fun _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
        · intro u' hu'
          have hu'58 : 58 < u' := by
            dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar, flatP] at hu'
            omega
          refine v0BExElimMem 56 pktStride _ (by v0r) (fun k' => .and
              (.eq flatP (.add (.mul (.var u') pktStride) (.var k')))
              (.and (mem2D sChAct pktStride (.var u') (.var k'))
                (.bEx 57 (.var vF) (.and (mem3D sChId pktStride (.var vF) (.var u') (.var k') (.var 57))
                  (nodeVal V (.var 57)))))) ?_ ?_
          · intro k' hk'
            have hk'58 : 58 < k' := by
              dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar, mem3D] at hk'
              omega
            exact sameShape_ce56Body_env V
              (by dsimp only [numTermHasVar]; exact decide_eq_false (by omega))
              (by dsimp only [numTermHasVar]; exact decide_eq_false (by omega))
              (by decide)
              (by dsimp only [numTermHasVar]; exact decide_eq_false (by omega))
              (fun ρ L => by
                change (updateEnv NumTerm.var 56 (.var k') vF).evalLen ρ L = ρ vF
                rw [updateEnv_ne _ _ (by decide)]; rfl)
              (fun ρ L => by
                change (updateEnv NumTerm.var 56 (.var k') vSm1).evalLen ρ L + 1 = ρ vSm1 + 1
                rw [updateEnv_ne _ _ (by decide)]; rfl)
              (fun ρ L => by rw [evalSub_upd_unused 56 flatP (.var k') hp56])
              (fun ρ L => by
                change (updateEnv NumTerm.var 56 (.var k') u').evalLen ρ L = ρ u'
                rw [updateEnv_ne _ _ (by omega)]; rfl)
              (fun _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
          · intro k' hk'
            have hk'58 : 58 < k' := by
              dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar, mem3D] at hk'
              omega
            refine v0AndLMem (.eq flatP (.add (.mul (.var u') pktStride) (.var k')))
              (.and (mem2D sChAct pktStride (.var u') (.var k'))
                (.bEx 57 (.var vF) (.and (mem3D sChId pktStride (.var vF) (.var u') (.var k') (.var 57))
                  (nodeVal V (.var 57))))) (by v0r) ?_
            refine v0AndLMem (mem2D sChAct pktStride (.var u') (.var k'))
              (.bEx 57 (.var vF) (.and (mem3D sChId pktStride (.var vF) (.var u') (.var k') (.var 57))
                (nodeVal V (.var 57)))) (by v0r) ?_
            refine v0Cut1 (.eq (.var u') (.var u))
              (v0A3' (.eq flatP (.add (.mul (.var u') pktStride) (.var k')))
                  (.lt (.var k) pktStride) (.lt (.var k') pktStride) (.eq (.var u') (.var u)) rfl rfl rfl rfl
                (fun ρ L h1 h2 h3 => by
                  dsimp only [satArithAtomP, flatP, pktStride, NumTerm.evalLen] at h1 h2 h3 ⊢
                  rcases Nat.lt_trichotomy (ρ u') (ρ u) with hlt | heq | hgt
                  · nlinarith
                  · exact heq
                  · nlinarith) (by v0r) (by v0r) (by v0r) (by v0r)) ?_
            refine v0Cut1 (.eq (.var k') (.var k))
              (v0A3' (.eq flatP (.add (.mul (.var u') pktStride) (.var k')))
                  (.eq (.var u') (.var u)) (.lt (.var k) pktStride) (.eq (.var k') (.var k)) rfl rfl rfl rfl
                (fun ρ L h1 h2 _ => by
                  dsimp only [satArithAtomP, flatP, pktStride, NumTerm.evalLen] at h1 h2 ⊢
                  rw [h2] at h1; omega) (by v0r) (by v0r) (by v0r) (by v0r)) ?_
            have hactEq : V0ExtProof [.eq (.var u') (.var u), .eq (.var k') (.var k),
                mem2D sChAct pktStride (.var u') (.var k')] [mem2D sChAct pktStride (.var u) (.var k)] :=
              (v0ShapeEqCond [.eq (.var u') (.var u), .eq (.var k') (.var k)]
                (fun _ h => by
                  rcases List.mem_cons.mp h with rfl | hm; rfl
                  rcases List.mem_singleton.mp hm with rfl; rfl)
                (mem2D sChAct pktStride (.var u') (.var k')) (mem2D sChAct pktStride (.var u) (.var k))
                (mem2D_shape sChAct (fun _ _ _ => rfl)
                  (fun ρ L h => of_decide_eq_true (h _ List.mem_cons_self))
                  (fun ρ L h => of_decide_eq_true (h _ (List.mem_cons_of_mem _ List.mem_cons_self))))).1
            refine .andR (mem2D sChAct pktStride (.var u) (.var k))
              (.bEx 43 (.var vF) (.and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var 43))
                (nodeVal V (.var 43))))
              (v0W hactEq (by v0r) (by v0r)) ?_
            refine v0BExElimMem 57 (.var vF) _ (by v0r) (fun c => .and
                (mem3D sChId pktStride (.var vF) (.var u') (.var k') (.var c)) (nodeVal V (.var c))) ?_ ?_
            · intro c _
              exact sameShape_ceCh_env V
                (fun ρ L => by
                  change (updateEnv NumTerm.var 57 (.var c) vF).evalLen ρ L = ρ vF
                  rw [updateEnv_ne _ _ (by decide)]; rfl)
                (fun ρ L => by
                  change (updateEnv NumTerm.var 57 (.var c) vSm1).evalLen ρ L + 1 = ρ vSm1 + 1
                  rw [updateEnv_ne _ _ (by decide)]; rfl)
                (fun ρ L => by
                  change (updateEnv NumTerm.var 57 (.var c) u').evalLen ρ L = ρ u'
                  rw [updateEnv_ne _ _ (by omega)]; rfl)
                (fun ρ L => by
                  change (updateEnv NumTerm.var 57 (.var c) k').evalLen ρ L = ρ k'
                  rw [updateEnv_ne _ _ (by omega)]; rfl)
                (fun _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
            · intro c hc
              refine v0AndLMem (mem3D sChId pktStride (.var vF) (.var u') (.var k') (.var c))
                (nodeVal V (.var c)) (by v0r) ?_
              have hidEq : V0ExtProof [.eq (.var u') (.var u), .eq (.var k') (.var k),
                  mem3D sChId pktStride (.var vF) (.var u') (.var k') (.var c)]
                  [mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var c)] :=
                (v0ShapeEqCond [.eq (.var u') (.var u), .eq (.var k') (.var k)]
                  (fun _ h => by
                    rcases List.mem_cons.mp h with rfl | hm; rfl
                    rcases List.mem_singleton.mp hm with rfl; rfl)
                  (mem3D sChId pktStride (.var vF) (.var u') (.var k') (.var c))
                  (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var c))
                  (mem3D_shape' sChId (fun _ _ _ => rfl) (fun _ _ _ => rfl)
                    (fun ρ L h => of_decide_eq_true (h _ List.mem_cons_self))
                    (fun ρ L h => of_decide_eq_true (h _ (List.mem_cons_of_mem _ List.mem_cons_self)))
                    (fun _ _ _ => rfl))).1
              refine v0BExWit 43 (.var vF) (.var c)
                (.and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var 43)) (nodeVal V (.var 43)))
                (.and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var c)) (nodeVal V (.var c)))
                ?_ (v0W (.ax (.lt (.var c) (.var vF))) (by v0r) (by v0r))
                (.andR (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var c)) (nodeVal V (.var c))
                  (v0W hidEq (by v0r) (by v0r)) (v0W (.ax (nodeVal V (.var c))) (by v0r) (by v0r)))
              exact sameShape_ceCh_env V
                (fun ρ L => by
                  change (updateEnv NumTerm.var 43 (.var c) vF).evalLen ρ L = ρ vF
                  rw [updateEnv_ne _ _ (by decide)]; rfl)
                (fun ρ L => by
                  change (updateEnv NumTerm.var 43 (.var c) vSm1).evalLen ρ L + 1 = ρ vSm1 + 1
                  rw [updateEnv_ne _ _ (by decide)]; rfl)
                (fun ρ L => by
                  change (updateEnv NumTerm.var 43 (.var c) u).evalLen ρ L = ρ u
                  rw [updateEnv_ne _ _ (by omega)]; rfl)
                (fun ρ L => by
                  change (updateEnv NumTerm.var 43 (.var c) k).evalLen ρ L = ρ k
                  rw [updateEnv_ne _ _ (by omega)]; rfl)
                (fun _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
      have hbwd : V0ExtProof
          [.and (mem2D sChAct pktStride (.var u) (.var k))
            (.bEx 43 (.var vF) (.and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var 43))
              (nodeVal V (.var 43)))),
           .iff (.mem flatP CE) (ceEntryForm V flatP),
           .lt (.var u) (.var vF), .lt (.var k) pktStride]
          [mem2D CE pktStride (.var u) (.var k)] := by
        refine v0AndL (mem2D sChAct pktStride (.var u) (.var k)) _ ?_
        refine v0BExElimMem 43 (.var vF) _ (by v0r) (fun c => .and
            (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var c)) (nodeVal V (.var c))) ?_ ?_
        · intro c _
          exact sameShape_ceCh_env V
            (fun ρ L => by
              change (updateEnv NumTerm.var 43 (.var c) vF).evalLen ρ L = ρ vF
              rw [updateEnv_ne _ _ (by decide)]; rfl)
            (fun ρ L => by
              change (updateEnv NumTerm.var 43 (.var c) vSm1).evalLen ρ L + 1 = ρ vSm1 + 1
              rw [updateEnv_ne _ _ (by decide)]; rfl)
            (fun ρ L => by
              change (updateEnv NumTerm.var 43 (.var c) u).evalLen ρ L = ρ u
              rw [updateEnv_ne _ _ (by omega)]; rfl)
            (fun ρ L => by
              change (updateEnv NumTerm.var 43 (.var c) k).evalLen ρ L = ρ k
              rw [updateEnv_ne _ _ (by omega)]; rfl)
            (fun _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
        · intro c hc
          refine v0AndLMem (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var c))
            (nodeVal V (.var c)) (by v0r) ?_
          have hce : V0ExtProof
              [mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var c), nodeVal V (.var c),
               .lt (.var c) (.var vF), mem2D sChAct pktStride (.var u) (.var k),
               .lt (.var u) (.var vF), .lt (.var k) pktStride]
              [ceEntryForm V flatP] := by
            dsimp only [ceEntryForm]
            refine v0BExWit 55 (.var vF) (.var u)
                (.bEx 56 pktStride (.and (.eq flatP (.add (.mul (.var 55) pktStride) (.var 56)))
                  (.and (mem2D sChAct pktStride (.var 55) (.var 56))
                    (.bEx 57 (.var vF) (.and (mem3D sChId pktStride (.var vF) (.var 55) (.var 56) (.var 57))
                      (nodeVal V (.var 57)))))))
                (.bEx 56 pktStride (.and (.eq flatP (.add (.mul (.var u) pktStride) (.var 56)))
                  (.and (mem2D sChAct pktStride (.var u) (.var 56))
                    (.bEx 57 (.var vF) (.and (mem3D sChId pktStride (.var vF) (.var u) (.var 56) (.var 57))
                      (nodeVal V (.var 57)))))))
                ?_ (v0W (.ax (.lt (.var u) (.var vF))) (by v0r) (by v0r)) ?_
            · exact sameShape_ce56_env V hp56 hp56
                (by decide)
                (by dsimp only [numTermHasVar]; exact decide_eq_false (by omega))
                (by decide)
                (by dsimp only [numTermHasVar]; exact decide_eq_false (by omega))
                (fun ρ L => by
                  change (updateEnv NumTerm.var 55 (.var u) vF).evalLen ρ L = ρ vF
                  rw [updateEnv_ne _ _ (by decide)]; rfl)
                (fun ρ L => by
                  change (updateEnv NumTerm.var 55 (.var u) vSm1).evalLen ρ L + 1 = ρ vSm1 + 1
                  rw [updateEnv_ne _ _ (by decide)]; rfl)
                (fun ρ L => by rw [evalSub_upd_unused 55 flatP (.var u) hp55])
                (fun _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
            · refine v0BExWit 56 pktStride (.var k)
                  (.and (.eq flatP (.add (.mul (.var u) pktStride) (.var 56)))
                    (.and (mem2D sChAct pktStride (.var u) (.var 56))
                      (.bEx 57 (.var vF) (.and (mem3D sChId pktStride (.var vF) (.var u) (.var 56) (.var 57))
                        (nodeVal V (.var 57))))))
                  (.and (.eq flatP flatP)
                    (.and (mem2D sChAct pktStride (.var u) (.var k))
                      (.bEx 57 (.var vF) (.and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var 57))
                        (nodeVal V (.var 57))))))
                  ?_ (v0W (.ax (.lt (.var k) pktStride)) (by v0r) (by v0r)) ?_
              · exact sameShape_ce56Body_env V
                  (by dsimp only [numTermHasVar]; exact decide_eq_false (by omega))
                  (by dsimp only [numTermHasVar]; exact decide_eq_false (by omega))
                  (by decide)
                  (by dsimp only [numTermHasVar]; exact decide_eq_false (by omega))
                  (fun ρ L => by
                    change (updateEnv NumTerm.var 56 (.var k) vF).evalLen ρ L = ρ vF
                    rw [updateEnv_ne _ _ (by decide)]; rfl)
                  (fun ρ L => by
                    change (updateEnv NumTerm.var 56 (.var k) vSm1).evalLen ρ L + 1 = ρ vSm1 + 1
                    rw [updateEnv_ne _ _ (by decide)]; rfl)
                  (fun ρ L => by rw [evalSub_upd_unused 56 flatP (.var k) hp56])
                  (fun ρ L => by
                    change (updateEnv NumTerm.var 56 (.var k) u).evalLen ρ L = ρ u
                    rw [updateEnv_ne _ _ (by omega)]; rfl)
                  (fun _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
              · refine .andR (.eq flatP flatP)
                  (.and (mem2D sChAct pktStride (.var u) (.var k))
                    (.bEx 57 (.var vF) (.and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var 57))
                      (nodeVal V (.var 57)))))
                  (v0ATrue (.eq flatP flatP) rfl fun _ _ => by simp [satArithAtom])
                  (.andR (mem2D sChAct pktStride (.var u) (.var k))
                    (.bEx 57 (.var vF) (.and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var 57))
                      (nodeVal V (.var 57))))
                    (v0W (.ax (mem2D sChAct pktStride (.var u) (.var k))) (by v0r) (by v0r)) ?_)
                refine v0BExWit 57 (.var vF) (.var c)
                  (.and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var 57)) (nodeVal V (.var 57)))
                  (.and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var c)) (nodeVal V (.var c)))
                  ?_ (v0W (.ax (.lt (.var c) (.var vF))) (by v0r) (by v0r))
                  (.andR (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var c)) (nodeVal V (.var c))
                    (v0W (.ax (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var c))) (by v0r) (by v0r))
                    (v0W (.ax (nodeVal V (.var c))) (by v0r) (by v0r)))
                exact sameShape_ceCh_env V
                  (fun ρ L => by
                    change (updateEnv NumTerm.var 57 (.var c) vF).evalLen ρ L = ρ vF
                    rw [updateEnv_ne _ _ (by decide)]; rfl)
                  (fun ρ L => by
                    change (updateEnv NumTerm.var 57 (.var c) vSm1).evalLen ρ L + 1 = ρ vSm1 + 1
                    rw [updateEnv_ne _ _ (by decide)]; rfl)
                  (fun ρ L => by
                    change (updateEnv NumTerm.var 57 (.var c) u).evalLen ρ L = ρ u
                    rw [updateEnv_ne _ _ (by omega)]; rfl)
                  (fun ρ L => by
                    change (updateEnv NumTerm.var 57 (.var c) k).evalLen ρ L = ρ k
                    rw [updateEnv_ne _ _ (by omega)]; rfl)
                  (fun _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl)
          exact v0Cut1 (ceEntryForm V flatP) (v0W hce (by v0r) (by v0r))
            (v0W (v0IffFlatElimRev (ceEntryForm V flatP) CE (.var u) (.var k)) (by v0r) (by v0r))
      exact v0IffR (mem2D CE pktStride (.var u) (.var k))
        (.and (mem2D sChAct pktStride (.var u) (.var k))
          (.bEx 43 (.var vF) (.and (mem3D sChId pktStride (.var vF) (.var u) (.var k) (.var 43))
            (nodeVal V (.var 43)))))
        (v0W hfwd (by v0r) (by v0r)) (v0W hbwd (by v0r) (by v0r))

/-- Instantiates 2D comprehension `ceGridAx V CE` at terms `(u, k)` avoiding binders `42, 43`. -/
def v0_ceGridAx_inst (V CE : Nat) (u k : NumTerm)
    (hu42 : numTermHasVar 42 u = false) (hu43 : numTermHasVar 43 u = false)
    (hk43 : numTermHasVar 43 k = false) :
    V0ExtProof [ceGridAx V CE, .lt u (.var vF), .lt k pktStride]
      [.iff (mem2D CE pktStride u k)
        (.and (mem2D sChAct pktStride u k)
          (.bEx 43 (.var vF) (.and (mem3D sChId pktStride (.var vF) u k (.var 43))
            (nodeVal V (.var 43)))))] := by
  dsimp only [ceGridAx]
  let body1 (a b : NumTerm) : SigmaB0Form :=
    .iff (mem2D CE pktStride a b)
      (.and (mem2D sChAct pktStride a b)
        (.bEx 43 (.var vF) (.and (mem3D sChId pktStride (.var vF) a b (.var 43))
          (nodeVal V (.var 43)))))
  have hsh41 : SameArithShapeEnv [] (updateEnv NumTerm.var 41 u) NumTerm.var
      (.bAll 42 pktStride (body1 (.var 41) (.var 42)))
      (.bAll 42 pktStride (body1 u (.var 42))) := by
    refine ⟨fun ρ L _ => by
        change (updateEnv NumTerm.var 41 u vSm1).evalLen ρ L + 1 = ρ vSm1 + 1
        rw [updateEnv_ne _ _ (by decide)]; rfl, fun sk => ?_⟩
    exact sameShape_ceGridBody V CE (by decide) hu43 (by decide) (by decide)
      (fun ρ L _ => by
        rw [evalSub_upd_unused 42 (.var vF) sk (by decide), evalSub_upd_unused 42 (.var vF) sk (by decide)]
        change (updateEnv NumTerm.var 41 u vF).evalLen ρ L = ρ vF
        rw [updateEnv_ne _ _ (by decide)]; rfl)
      (fun ρ L _ => by
        rw [evalSub_upd_unused 42 pktStride sk (by decide), evalSub_upd_unused 42 pktStride sk (by decide)]
        change (updateEnv NumTerm.var 41 u vSm1).evalLen ρ L + 1 = ρ vSm1 + 1
        rw [updateEnv_ne _ _ (by decide)]; rfl)
      (fun ρ L _ => by
        rw [evalSub_upd_unused 42 (.var 41) sk (by decide), evalSub_upd_unused 42 u sk hu42]
        dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same])
      (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])
  have hsh42 : SameArithShapeEnv [] (updateEnv NumTerm.var 42 k) NumTerm.var
      (body1 u (.var 42)) (body1 u k) :=
    sameShape_ceGridBody V CE hu43 hu43 (by decide) hk43
      (fun ρ L _ => by
        change (updateEnv NumTerm.var 42 k vF).evalLen ρ L = ρ vF
        rw [updateEnv_ne _ _ (by decide)]; rfl)
      (fun ρ L _ => by
        change (updateEnv NumTerm.var 42 k vSm1).evalLen ρ L + 1 = ρ vSm1 + 1
        rw [updateEnv_ne _ _ (by decide)]; rfl)
      (fun ρ L _ => evalSub_upd_unused 42 u k hu42 _ ρ L)
      (fun _ _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same])
  refine v0CutBAllUse 41 (.var vF) u (.bAll 42 pktStride (body1 (.var 41) (.var 42)))
    (.bAll 42 pktStride (body1 u (.var 42))) hsh41
    (v0W (.ax (.bAll 41 (.var vF) (.bAll 42 pktStride (body1 (.var 41) (.var 42))))) (by v0r) (by v0r))
    (v0W (.ax (.lt u (.var vF))) (by v0r) (by v0r)) ?_
  exact v0CutBAllUse 42 pktStride k (body1 u (.var 42)) (body1 u k) hsh42
    (v0W (.ax (.bAll 42 pktStride (body1 u (.var 42)))) (by v0r) (by v0r))
    (v0W (.ax (.lt k pktStride)) (by v0r) (by v0r))
    (v0W (.ax (body1 u k)) (by v0r) (by v0r))

/-- Associativity-commutativity swap `(A + B) + C = (A + C) + B`. -/
def v0_binSum_swap23 (A B C : BitVecForm) (wTerm : NumTerm) :
    V0ExtProof [] [binEqForm (binSumBV (binSumBV A B) C) (binSumBV (binSumBV A C) B) wTerm] := by
  refine v0Cut0 (binEqForm (binSumBV (binSumBV A B) C) (binSumBV A (binSumBV B C)) wTerm)
    (v0_binSum_assoc A B C wTerm) ?_
  refine v0Cut0 (binEqForm (binSumBV B C) (binSumBV C B) wTerm) (v0_binSum_comm B C wTerm) ?_
  refine v0Cut1 (binEqForm (binSumBV A (binSumBV B C)) (binSumBV A (binSumBV C B)) wTerm)
    (v0Cut0 (binEqForm A A wTerm) (v0_binEq_refl A wTerm)
      (v0W (v0_binEq_binSum_congr A A (binSumBV B C) (binSumBV C B) wTerm) (by v0r) (by v0r))) ?_
  refine v0Cut0 (binEqForm (binSumBV (binSumBV A C) B) (binSumBV A (binSumBV C B)) wTerm)
    (v0_binSum_assoc A C B wTerm) ?_
  refine v0Cut1 (binEqForm (binSumBV A (binSumBV C B)) (binSumBV (binSumBV A C) B) wTerm)
    (v0W (v0_binEq_symm _ _ wTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (binEqForm (binSumBV (binSumBV A B) C) (binSumBV A (binSumBV C B)) wTerm)
    (v0W (v0_binEq_trans (binSumBV (binSumBV A B) C) (binSumBV A (binSumBV B C))
      (binSumBV A (binSumBV C B)) wTerm) (by v0r) (by v0r)) ?_
  exact v0W (v0_binEq_trans (binSumBV (binSumBV A B) C) (binSumBV A (binSumBV C B))
    (binSumBV (binSumBV A C) B) wTerm) (by v0r) (by v0r)

/-- Two-addition overflow freedom from `zeroAbove` on `rTerm` with `rTerm + 2 < wTerm`. -/
def v0_zeroAbove_noCarry_2 (A B C : BitVecForm) (rTerm wTerm : NumTerm) :
    V0ExtProof [.lt (.add (.add rTerm .one) .one) wTerm,
        zeroAbove A rTerm wTerm, zeroAbove B rTerm wTerm, zeroAbove C rTerm wTerm]
      [.and (.neg (carryForm A B wTerm)) (.neg (carryForm (binSumBV A B) C wTerm))] := by
  refine v0Cut1 (.lt (.add rTerm .one) wTerm)
    (v0A1' (.lt (.add (.add rTerm .one) .one) wTerm) (.lt (.add rTerm .one) wTerm) rfl rfl
      (fun ρ L h1 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 ⊢; omega) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.and (.neg (carryForm A B wTerm)) (zeroAbove (binSumBV A B) (.add rTerm .one) wTerm))
    (v0W (v0_zeroAbove_binSum_noOverflow A B rTerm wTerm) (by v0r) (by v0r)) ?_
  refine v0AndL (.neg (carryForm A B wTerm)) (zeroAbove (binSumBV A B) (.add rTerm .one) wTerm) ?_
  refine v0Cut1 (zeroAbove C (.add rTerm .one) wTerm)
    (v0Cut1 (.le rTerm (.add rTerm .one))
      (v0ATrue (.le rTerm (.add rTerm .one)) rfl fun ρ L => by
        dsimp only [satArithAtom, NumTerm.evalLen]
        exact decide_eq_true (by omega))
      (v0W (v0_zeroAbove_mono C rTerm (.add rTerm .one) wTerm) (by v0r) (by v0r))) ?_
  refine v0Cut1 (.and (.neg (carryForm (binSumBV A B) C wTerm))
      (zeroAbove (binSumBV (binSumBV A B) C) (.add (.add rTerm .one) .one) wTerm))
    (v0W (v0_zeroAbove_binSum_noOverflow (binSumBV A B) C (.add rTerm .one) wTerm) (by v0r) (by v0r)) ?_
  refine v0AndL (.neg (carryForm (binSumBV A B) C wTerm)) _ ?_
  exact .andR (.neg (carryForm A B wTerm)) (.neg (carryForm (binSumBV A B) C wTerm))
    (v0W (.ax (.neg (carryForm A B wTerm))) (by v0r) (by v0r))
    (v0W (.ax (.neg (carryForm (binSumBV A B) C wTerm))) (by v0r) (by v0r))

/-- Single-addition overflow freedom for two `NUMONES` rows bounded by `pktCELen`. -/
def v0_noCarry_row2 (X₁ U₁ X₂ U₂ : Nat) (r₁ r₂ : NumTerm) :
    V0ExtProof
      [ numOnesForm X₁ U₁ pktCELen pktWTerm, numOnesForm X₂ U₂ pktCELen pktWTerm
      , .le r₁ pktCELen, .le r₂ pktCELen ]
      [ .neg (carryForm (rowBV U₁ r₁ pktWTerm) (rowBV U₂ r₂ pktWTerm) pktWTerm) ] := by
  refine v0Cut1 (.lt (.add pktCELen .one) pktWTerm)
    (v0ATrue (.lt (.add pktCELen .one) pktWTerm) rfl fun ρ L => by
      dsimp only [satArithAtom, pktWTerm, pktCELen, pktStride, numConst, NumTerm.evalLen]
      exact decide_eq_true (by omega)) ?_
  refine v0Cut1 (zeroAbove (rowBV U₁ r₁ pktWTerm) r₁ pktWTerm)
    (v0W (v0_numOnes_zeroAbove X₁ U₁ pktCELen pktWTerm r₁) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove (rowBV U₂ r₂ pktWTerm) r₂ pktWTerm)
    (v0W (v0_numOnes_zeroAbove X₂ U₂ pktCELen pktWTerm r₂) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove (rowBV U₁ r₁ pktWTerm) pktCELen pktWTerm)
    (v0W (v0_zeroAbove_mono (rowBV U₁ r₁ pktWTerm) r₁ pktCELen pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove (rowBV U₂ r₂ pktWTerm) pktCELen pktWTerm)
    (v0W (v0_zeroAbove_mono (rowBV U₂ r₂ pktWTerm) r₂ pktCELen pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (.and (.neg (carryForm (rowBV U₁ r₁ pktWTerm) (rowBV U₂ r₂ pktWTerm) pktWTerm))
      (zeroAbove (binSumBV (rowBV U₁ r₁ pktWTerm) (rowBV U₂ r₂ pktWTerm)) (.add pktCELen .one) pktWTerm))
    (v0W (v0_zeroAbove_binSum_noOverflow (rowBV U₁ r₁ pktWTerm) (rowBV U₂ r₂ pktWTerm) pktCELen pktWTerm)
      (by v0r) (by v0r)) ?_
  refine v0AndL (.neg (carryForm (rowBV U₁ r₁ pktWTerm) (rowBV U₂ r₂ pktWTerm) pktWTerm)) _ ?_
  exact v0W (.ax (.neg (carryForm (rowBV U₁ r₁ pktWTerm) (rowBV U₂ r₂ pktWTerm) pktWTerm))) (by v0r) (by v0r)

/-- Two-addition overflow freedom for three `NUMONES` rows bounded by `pktCELen`. -/
def v0_zeroAbove_noCarry_2_row (X₁ U₁ X₂ U₂ X₃ U₃ : Nat) (r₁ r₂ r₃ : NumTerm) :
    V0ExtProof
      [ numOnesForm X₁ U₁ pktCELen pktWTerm, numOnesForm X₂ U₂ pktCELen pktWTerm
      , numOnesForm X₃ U₃ pktCELen pktWTerm
      , .le r₁ pktCELen, .le r₂ pktCELen, .le r₃ pktCELen ]
      [ .and (.neg (carryForm (rowBV U₁ r₁ pktWTerm) (rowBV U₂ r₂ pktWTerm) pktWTerm))
          (.neg (carryForm (binSumBV (rowBV U₁ r₁ pktWTerm) (rowBV U₂ r₂ pktWTerm))
            (rowBV U₃ r₃ pktWTerm) pktWTerm)) ] := by
  refine v0Cut1 (.lt (.add (.add pktCELen .one) .one) pktWTerm)
    (v0ATrue (.lt (.add (.add pktCELen .one) .one) pktWTerm) rfl fun ρ L => by
      dsimp only [satArithAtom, pktWTerm, pktCELen, pktStride, numConst, NumTerm.evalLen]
      exact decide_eq_true (by omega)) ?_
  refine v0Cut1 (zeroAbove (rowBV U₁ r₁ pktWTerm) r₁ pktWTerm)
    (v0W (v0_numOnes_zeroAbove X₁ U₁ pktCELen pktWTerm r₁) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove (rowBV U₂ r₂ pktWTerm) r₂ pktWTerm)
    (v0W (v0_numOnes_zeroAbove X₂ U₂ pktCELen pktWTerm r₂) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove (rowBV U₃ r₃ pktWTerm) r₃ pktWTerm)
    (v0W (v0_numOnes_zeroAbove X₃ U₃ pktCELen pktWTerm r₃) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove (rowBV U₁ r₁ pktWTerm) pktCELen pktWTerm)
    (v0W (v0_zeroAbove_mono (rowBV U₁ r₁ pktWTerm) r₁ pktCELen pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove (rowBV U₂ r₂ pktWTerm) pktCELen pktWTerm)
    (v0W (v0_zeroAbove_mono (rowBV U₂ r₂ pktWTerm) r₂ pktCELen pktWTerm) (by v0r) (by v0r)) ?_
  refine v0Cut1 (zeroAbove (rowBV U₃ r₃ pktWTerm) pktCELen pktWTerm)
    (v0W (v0_zeroAbove_mono (rowBV U₃ r₃ pktWTerm) r₃ pktCELen pktWTerm) (by v0r) (by v0r)) ?_
  exact v0W (v0_zeroAbove_noCarry_2 (rowBV U₁ r₁ pktWTerm) (rowBV U₂ r₂ pktWTerm) (rowBV U₃ r₃ pktWTerm)
    pktCELen pktWTerm) (by v0r) (by v0r)

end PNP.VTC0PKTReflection
