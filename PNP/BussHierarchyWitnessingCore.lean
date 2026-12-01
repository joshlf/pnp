/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 / MIT license; see LICENSE-APACHE and LICENSE-MIT.
-/
import PNP.BussHierarchyArbitraryLevelFreeCut
import PNP.BussHierarchyOracleAlgebra

/-!
# Arbitrary-Level Relativized Buss Witnessing (`Sⁱ₂(α) ↔ FP^{Σᵖ_{i-1}(α)}`, `∀ i ≥ 1`)

This module establishes **Buss's (1986) Arbitrary-Level `Σ^b_i(α)` Witnessing Theorem** across
every level `i ≥ 1` simultaneously over arbitrary unary natural-number oracles `α : Nat → Nat`:

1. **Mutually Recursive Level-`lvl` Oracle Checkers & Witness Finders:**
   - Defines `relWitnessCheckOPV1_i`, `relSigmaKbDecider`, `relPiKbDecider`,
     `relLowerKbDecider`, `relSigma0bWitnessFinder`, `relPiKbWitnessFinder`, and
     `relLowerKbWitnessFinder`, proving simultaneous correctness across all oracles `α`.
2. **Buss Arbitrary-Level `Σ^b_i(α)` Witnessing (`s2i_witnessing_fp_sigma_pred`,
   `fullS2i_witnessing_fp_sigma_pred`):**
   - Extracts a constructive `RelOraclePV1Func_i (i - 1) (ctx + 1)` disjunction-witness
     transformer (`s2i_witness_extract`) from every `S2iProof i Γ Δ` (`i ≥ 1`) uniformly over
     all oracles `α : Oracle`, and lifts witnessing to unrestricted `FullS2iProof` via
     `s2i_free_cut_elim`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BussHierarchyWitnessing

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.RelativizedBoundedArithmetic hiding consEnv_succ
open PNP.BoundedArithmeticCollapseCore
open PNP.BoundedArithmeticCollapseWitnessing
open PNP.BoundedArithHierarchyCore
open PNP.RelativizedS22AndT22Calculi
open PNP.BussHierarchyArbitraryLevel
open PNP.BussHierarchyOracleAlgebra

mutual
  /-- Level-`lvl` `FP^{Σ^p_{lvl}(α)}` witness verifier `relWitnessCheckOPV1_i lvl φ` computing
  `if relWitnessBoolK α ρ w φ then 1 else 0` for every `φ ∈ Σ^b_{lvl+1}(α)`. -/
  def relWitnessCheckOPV1_i : (lvl : Nat) → {ctx : Nat} → RelBussForm ctx →
      RelOraclePV1Func_i lvl (ctx + 1)
    | 0, ctx, .bot => .zero (ctx + 1)
    | 0, ctx, .top => relOneOPV1_i (ctx + 1)
    | 0, _, .eq t₁ t₂ =>
        .comp .eqB (vec2 (.comp (.ofRelPV1 0 t₁.toFunc) (fun i => .proj i.succ))
          (.comp (.ofRelPV1 0 t₂.toFunc) (fun i => .proj i.succ)))
    | 0, _, .le t₁ t₂ =>
        .comp .leB (vec2 (.comp (.ofRelPV1 0 t₁.toFunc) (fun i => .proj i.succ))
          (.comp (.ofRelPV1 0 t₂.toFunc) (fun i => .proj i.succ)))
    | 0, _, .neg φ =>
        relNotBoolOPV1_i (.comp (.ofRelPV1 0 (relSigma0bFunc φ)) (fun i => .proj i.succ))
    | 0, _, .conj φ ψ =>
        relAndBoolOPV1_i
          (.comp (relWitnessCheckOPV1_i 0 φ) (Fin.cases (relFstOPV1_i (.proj 0)) (fun i => .proj i.succ)))
          (.comp (relWitnessCheckOPV1_i 0 ψ) (Fin.cases (relSndOPV1_i (.proj 0)) (fun i => .proj i.succ)))
    | 0, _, .disj φ ψ =>
        relOrBoolOPV1_i
          (.comp (relWitnessCheckOPV1_i 0 φ) (Fin.cases (relFstOPV1_i (.proj 0)) (fun i => .proj i.succ)))
          (.comp (relWitnessCheckOPV1_i 0 ψ) (Fin.cases (relSndOPV1_i (.proj 0)) (fun i => .proj i.succ)))
    | 0, _, .impl φ ψ =>
        relOrBoolOPV1_i
          (relNotBoolOPV1_i (.comp (.ofRelPV1 0 (relSigma0bFunc φ)) (fun i => .proj i.succ)))
          (relWitnessCheckOPV1_i 0 ψ)
    | 0, _, .exB t φ =>
        let yFn := relFstOPV1_i (.proj 0)
        let vFn := relSndOPV1_i (.proj 0)
        let tFn := .comp (.ofRelPV1 0 t.toFunc) (fun i => .proj i.succ)
        relAndBoolOPV1_i (.comp .leB (vec2 yFn tFn))
          (.comp (relWitnessCheckOPV1_i 0 φ) (Fin.cases vFn (Fin.cases yFn (fun i => .proj i.succ))))
    | 0, ctx, .allB _ _ => .zero (ctx + 1)
    | 0, _, .exSharp t φ =>
        let yFn := relFstOPV1_i (.proj 0)
        let vFn := relSndOPV1_i (.proj 0)
        let tLen := .comp (.ofPV1 0 bitLenFunc)
          (fun _ => .comp (.ofRelPV1 0 t.toFunc) (fun i => .proj i.succ))
        relAndBoolOPV1_i (.comp .leB (vec2 yFn tLen))
          (.comp (relWitnessCheckOPV1_i 0 φ) (Fin.cases vFn (Fin.cases yFn (fun i => .proj i.succ))))
    | 0, _, .allSharp t φ => relAllSharpCheckOPV1_i t (relWitnessCheckOPV1_i 0 φ)
    | lvl + 1, ctx, .bot => .zero (ctx + 1)
    | lvl + 1, ctx, .top => relOneOPV1_i (ctx + 1)
    | lvl + 1, _, .eq t₁ t₂ =>
        .comp .eqB (vec2 (.comp (.ofRelPV1 (lvl + 1) t₁.toFunc) (fun i => .proj i.succ))
          (.comp (.ofRelPV1 (lvl + 1) t₂.toFunc) (fun i => .proj i.succ)))
    | lvl + 1, _, .le t₁ t₂ =>
        .comp .leB (vec2 (.comp (.ofRelPV1 (lvl + 1) t₁.toFunc) (fun i => .proj i.succ))
          (.comp (.ofRelPV1 (lvl + 1) t₂.toFunc) (fun i => .proj i.succ)))
    | lvl + 1, _, .neg φ =>
        relNotBoolOPV1_i (.comp (relLowerKbDecider (lvl + 1) φ) (fun i => .proj i.succ))
    | lvl + 1, _, .conj φ ψ =>
        relAndBoolOPV1_i
          (.comp (relWitnessCheckOPV1_i (lvl + 1) φ)
            (Fin.cases (relFstOPV1_i (.proj 0)) (fun i => .proj i.succ)))
          (.comp (relWitnessCheckOPV1_i (lvl + 1) ψ)
            (Fin.cases (relSndOPV1_i (.proj 0)) (fun i => .proj i.succ)))
    | lvl + 1, _, .disj φ ψ =>
        relOrBoolOPV1_i
          (.comp (relWitnessCheckOPV1_i (lvl + 1) φ)
            (Fin.cases (relFstOPV1_i (.proj 0)) (fun i => .proj i.succ)))
          (.comp (relWitnessCheckOPV1_i (lvl + 1) ψ)
            (Fin.cases (relSndOPV1_i (.proj 0)) (fun i => .proj i.succ)))
    | lvl + 1, _, .impl φ ψ =>
        relOrBoolOPV1_i
          (relNotBoolOPV1_i (.comp (relLowerKbDecider (lvl + 1) φ) (fun i => .proj i.succ)))
          (relWitnessCheckOPV1_i (lvl + 1) ψ)
    | lvl + 1, _, .exB t φ =>
        let yFn := relFstOPV1_i (.proj 0)
        let vFn := relSndOPV1_i (.proj 0)
        let tFn := .comp (.ofRelPV1 (lvl + 1) t.toFunc) (fun i => .proj i.succ)
        relAndBoolOPV1_i (.comp .leB (vec2 yFn tFn))
          (.comp (relWitnessCheckOPV1_i (lvl + 1) φ)
            (Fin.cases vFn (Fin.cases yFn (fun i => .proj i.succ))))
    | lvl + 1, _, .allB t φ =>
        .comp (relPiKbDecider (lvl + 1) (.allB t φ)) (fun i => .proj i.succ)
    | lvl + 1, _, .exSharp t φ =>
        let yFn := relFstOPV1_i (.proj 0)
        let vFn := relSndOPV1_i (.proj 0)
        let tLen := .comp (.ofPV1 (lvl + 1) bitLenFunc)
          (fun _ => .comp (.ofRelPV1 (lvl + 1) t.toFunc) (fun i => .proj i.succ))
        relAndBoolOPV1_i (.comp .leB (vec2 yFn tLen))
          (.comp (relWitnessCheckOPV1_i (lvl + 1) φ)
            (Fin.cases vFn (Fin.cases yFn (fun i => .proj i.succ))))
    | lvl + 1, _, .allSharp t φ => relAllSharpCheckOPV1_i t (relWitnessCheckOPV1_i (lvl + 1) φ)

  /-- Level-`lvl` `FP^{Σ^p_{lvl}(α)}` decider for any `Σ^b_{lvl}(α)` formula. -/
  def relSigmaKbDecider : (lvl : Nat) → {ctx : Nat} → RelBussForm ctx → RelOraclePV1Func_i lvl ctx
    | 0, _, φ => .ofRelPV1 0 (relSigma0bFunc φ)
    | lvl + 1, ctx, φ =>
        .sigmaOracle (.ofRelPV1 (lvl + 1) (relPolyBoundFn ctx (relWitBoundPoly2 φ)))
          (relWitnessCheckOPV1_i lvl φ)

  /-- Level-`lvl` `FP^{Σ^p_{lvl}(α)}` decider for any `Π^b_{lvl}(α)` formula via `relDualNegK`. -/
  def relPiKbDecider : (lvl : Nat) → {ctx : Nat} → RelBussForm ctx → RelOraclePV1Func_i lvl ctx
    | 0, _, φ => .ofRelPV1 0 (relSigma0bFunc φ)
    | lvl + 1, _, φ => relNotBoolOPV1_i (relSigmaKbDecider (lvl + 1) (relDualNegK φ))

  /-- Level-`lvl` `FP^{Σ^p_{lvl}(α)}` decider for any `IsRelLowerKb (lvl + 1)`
  (`Σ^b_{lvl}(α) ∪ Π^b_{lvl}(α)`) formula. -/
  def relLowerKbDecider : (lvl : Nat) → {ctx : Nat} → RelBussForm ctx → RelOraclePV1Func_i lvl ctx
    | 0, _, φ => .ofRelPV1 0 (relSigma0bFunc φ)
    | lvl + 1, _, φ =>
        if IsRelSigmaKb (lvl + 1) φ then relSigmaKbDecider (lvl + 1) φ
        else relPiKbDecider (lvl + 1) φ
end

private theorem ite_bool_not' (b : Bool) :
    (if (if b then 1 else 0) = 0 then 1 else 0) = if (!b) then 1 else 0 := by
  cases b <;> rfl

private theorem ite_bool_and' (a b : Bool) :
    (if (if a then 1 else 0) = 0 then 0 else if (if b then 1 else 0) = 0 then 0 else 1) =
      if (a && b) then 1 else 0 := by
  cases a <;> cases b <;> rfl

private theorem ite_bool_or' (a b : Bool) :
    (if (if a then 1 else 0) = 0 then (if (if b then 1 else 0) = 0 then 0 else 1) else 1) =
      if (a || b) then 1 else 0 := by
  cases a <;> cases b <;> rfl

private theorem ite_prop_bool_and' (P : Prop) [Decidable P] (b : Bool) :
    (if (if P then 1 else 0) = 0 then 0 else if (if b then 1 else 0) = 0 then 0 else 1) =
      if (decide P && b) then 1 else 0 := by
  by_cases h : P <;> cases b <;> simp [h]

private theorem relEvalFormBool_eq_relSigma0b (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    {φ : RelBussForm ctx} (h0 : IsRelSigma0b φ = true) :
    evalRelPV1 α (relSigma0bFunc φ) ρ = if relEvalFormBool α ρ φ then 1 else 0 := by
  have h1 := (evalRelPV1_relSigma0bFunc α ρ φ h0).1
  have h2 := (evalRelPV1_relSigma0bFunc α ρ φ h0).2
  have h3 := relEvalFormBool_iff_relSat α ρ φ
  cases hb : relEvalFormBool α ρ φ
  · simp only [Bool.false_eq_true, ↓reduceIte]; simp only [hb, Bool.false_eq_true, false_iff] at h3
    by_contra hne; have heq : evalRelPV1 α (relSigma0bFunc φ) ρ = 1 := by omega
    exact h3 (h2.mp heq)
  · simp only [↓reduceIte]; exact h2.mpr (h3.mp hb)

/-- Simultaneous correctness of `relSigmaKbDecider`, `relPiKbDecider`, `relLowerKbDecider`, and
`relWitnessCheckOPV1_i` across every level `lvl : Nat` and every oracle `α : Oracle`. -/
theorem relOracleCheckers_correct (α : Oracle) : ∀ (lvl : Nat),
    (∀ {ctx : Nat} (φ : RelBussForm ctx) (ρ : Fin ctx → Nat),
      IsRelSigmaKb lvl φ = true →
      evalRelOPV1_i α (relSigmaKbDecider lvl φ) ρ = if relEvalFormBool α ρ φ then 1 else 0) ∧
    (∀ {ctx : Nat} (φ : RelBussForm ctx) (ρ : Fin ctx → Nat),
      IsRelPiKb lvl φ = true →
      evalRelOPV1_i α (relPiKbDecider lvl φ) ρ = if relEvalFormBool α ρ φ then 1 else 0) ∧
    (∀ {ctx : Nat} (φ : RelBussForm ctx) (ρ : Fin ctx → Nat),
      IsRelLowerKb (lvl + 1) φ = true →
      evalRelOPV1_i α (relLowerKbDecider lvl φ) ρ = if relEvalFormBool α ρ φ then 1 else 0) ∧
    (∀ {ctx : Nat} (φ : RelBussForm ctx) (ρ : Fin ctx → Nat) (w : Nat),
      IsRelSigmaKb (lvl + 1) φ = true →
      evalRelOPV1_i α (relWitnessCheckOPV1_i lvl φ) (consEnv w ρ) =
        if relWitnessBoolK α ρ w φ then 1 else 0)
  | 0 => by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro ctx φ ρ h0
        rw [isRelSigmaKb_zero] at h0
        simp only [relSigmaKbDecider, evalRelOPV1_i_ofRelPV1, relEvalFormBool_eq_relSigma0b α ρ h0]
      · intro ctx φ ρ h0
        rw [isRelPiKb_zero] at h0
        simp only [relPiKbDecider, evalRelOPV1_i_ofRelPV1, relEvalFormBool_eq_relSigma0b α ρ h0]
      · intro ctx φ ρ h0
        change IsRelSigma0b φ = true at h0
        simp only [relLowerKbDecider, evalRelOPV1_i_ofRelPV1, relEvalFormBool_eq_relSigma0b α ρ h0]
      · intro ctx φ
        induction φ with
        | bot => intro _ _ _; simp [relWitnessCheckOPV1_i, evalRelOPV1_i, relWitnessBoolK]
        | top => intro _ _ _; simp [relWitnessCheckOPV1_i, evalRelOPV1_i_one, relWitnessBoolK]
        | eq t₁ t₂ =>
            intro ρ w _
            simp only [relWitnessCheckOPV1_i, evalRelOPV1_i, evalRelOPV1_i_ofRelPV1, vec2_zero,
              vec2_one, consEnv_succ, evalRelPV1_termToFunc, relWitnessBoolK]
            by_cases h : evalRelTerm α ρ t₁ = evalRelTerm α ρ t₂ <;> simp [h]
        | le t₁ t₂ =>
            intro ρ w _
            simp only [relWitnessCheckOPV1_i, evalRelOPV1_i, evalRelOPV1_i_ofRelPV1, vec2_zero,
              vec2_one, consEnv_succ, evalRelPV1_termToFunc, relWitnessBoolK]
            by_cases h : evalRelTerm α ρ t₁ ≤ evalRelTerm α ρ t₂ <;> simp [h]
        | neg φ _ =>
            intro ρ w h
            rw [isRelSigmaKb_one] at h; change IsRelSigma0b φ = true at h
            simp only [relWitnessCheckOPV1_i, evalRelOPV1_i_notBool, evalRelOPV1_i,
              evalRelOPV1_i_ofRelPV1, consEnv_succ, relEvalFormBool_eq_relSigma0b α ρ h,
              relWitnessBoolK]
            exact ite_bool_not' (relEvalFormBool α ρ φ)
        | conj φ ψ ih1 ih2 =>
            intro ρ w h
            rw [isRelSigmaKb_conj_eq, Bool.and_eq_true] at h
            simp only [relWitnessCheckOPV1_i, evalRelOPV1_i_andBool, evalRelOPV1_i_comp_fst_shift,
              evalRelOPV1_i_comp_snd_shift, ih1 ρ (fstNat w) h.1, ih2 ρ (sndNat w) h.2,
              relWitnessBoolK]
            exact ite_bool_and' _ _
        | disj φ ψ ih1 ih2 =>
            intro ρ w h
            rw [isRelSigmaKb_disj_eq, Bool.and_eq_true] at h
            simp only [relWitnessCheckOPV1_i, evalRelOPV1_i_orBool, evalRelOPV1_i_comp_fst_shift,
              evalRelOPV1_i_comp_snd_shift, ih1 ρ (fstNat w) h.1, ih2 ρ (sndNat w) h.2,
              relWitnessBoolK]
            exact ite_bool_or' _ _
        | impl φ ψ _ ih2 =>
            intro ρ w h
            rw [isRelSigmaKb_impl_eq, Bool.and_eq_true] at h
            have h0 : IsRelSigma0b φ = true := h.1
            simp only [relWitnessCheckOPV1_i, evalRelOPV1_i_orBool, evalRelOPV1_i_notBool,
              evalRelOPV1_i, evalRelOPV1_i_ofRelPV1, consEnv_succ,
              relEvalFormBool_eq_relSigma0b α ρ h0, ih2 ρ w h.2, relWitnessBoolK]
            rw [ite_bool_not']; exact ite_bool_or' _ _
        | exB t φ ih =>
            intro ρ w h
            rw [isRelSigmaKb_exB_succ_eq] at h
            simp only [relWitnessCheckOPV1_i, evalRelOPV1_i_andBool, relWitnessBoolK]
            have h1 : evalRelOPV1_i α (.comp .leB (vec2 (relFstOPV1_i (.proj 0))
                (.comp (.ofRelPV1 0 t.toFunc) (fun i => .proj i.succ)))) (consEnv w ρ) =
                if fstNat w ≤ evalRelTerm α ρ t then 1 else 0 := by
              simp only [evalRelOPV1_i, evalRelOPV1_i_fst, evalRelOPV1_i_ofRelPV1, vec2_zero,
                vec2_one, consEnv_zero, consEnv_succ, evalRelPV1_termToFunc]
            have h2 : evalRelOPV1_i α (.comp (relWitnessCheckOPV1_i 0 φ)
                (Fin.cases (relSndOPV1_i (.proj 0))
                  (Fin.cases (relFstOPV1_i (.proj 0)) (fun i => .proj i.succ)))) (consEnv w ρ) =
                if relWitnessBoolK α (consEnv (fstNat w) ρ) (sndNat w) φ then 1 else 0 := by
              have ha : (fun j => evalRelOPV1_i α (lvl := 0) (Fin.cases (relSndOPV1_i (.proj 0))
                  (Fin.cases (relFstOPV1_i (.proj 0)) (fun i => .proj i.succ)) j) (consEnv w ρ)) =
                  consEnv (sndNat w) (consEnv (fstNat w) ρ) := by
                funext j; cases j using Fin.cases with
                | zero => simp [evalRelOPV1_i_snd, evalRelOPV1_i]
                | succ q => cases q using Fin.cases with
                  | zero =>
                      simp only [Fin.cases_succ, Fin.cases_zero, evalRelOPV1_i_fst, evalRelOPV1_i,
                        consEnv_zero]; rfl
                  | succ _ => rfl
              simp only [evalRelOPV1_i, ha]; exact ih (consEnv (fstNat w) ρ) (sndNat w) h
            rw [h1, h2]; exact ite_prop_bool_and' _ _
        | allB _ _ _ => intro _ _ h; rw [isRelSigmaKb_one] at h; cases h
        | exSharp t φ ih =>
            intro ρ w h
            rw [isRelSigmaKb_exSharp_eq] at h
            simp only [relWitnessCheckOPV1_i, evalRelOPV1_i_andBool, relWitnessBoolK]
            have h1 : evalRelOPV1_i α (.comp .leB (vec2 (relFstOPV1_i (.proj 0))
                (.comp (.ofPV1 0 bitLenFunc)
                  (fun _ => .comp (.ofRelPV1 0 t.toFunc) (fun i => .proj i.succ))))) (consEnv w ρ) =
                if fstNat w ≤ bitLen (evalRelTerm α ρ t) then 1 else 0 := by
              simp only [evalRelOPV1_i, evalRelOPV1_i_fst, evalRelOPV1_i_ofPV1,
                evalPV1Pure_bitLenFunc, evalRelOPV1_i_ofRelPV1, vec2_zero, vec2_one,
                consEnv_zero, consEnv_succ, evalRelPV1_termToFunc]
            have h2 : evalRelOPV1_i α (.comp (relWitnessCheckOPV1_i 0 φ)
                (Fin.cases (relSndOPV1_i (.proj 0))
                  (Fin.cases (relFstOPV1_i (.proj 0)) (fun i => .proj i.succ)))) (consEnv w ρ) =
                if relWitnessBoolK α (consEnv (fstNat w) ρ) (sndNat w) φ then 1 else 0 := by
              have ha : (fun j => evalRelOPV1_i α (lvl := 0) (Fin.cases (relSndOPV1_i (.proj 0))
                  (Fin.cases (relFstOPV1_i (.proj 0)) (fun i => .proj i.succ)) j) (consEnv w ρ)) =
                  consEnv (sndNat w) (consEnv (fstNat w) ρ) := by
                funext j; cases j using Fin.cases with
                | zero => simp [evalRelOPV1_i_snd, evalRelOPV1_i]
                | succ q => cases q using Fin.cases with
                  | zero =>
                      simp only [Fin.cases_succ, Fin.cases_zero, evalRelOPV1_i_fst, evalRelOPV1_i,
                        consEnv_zero]; rfl
                  | succ _ => rfl
              simp only [evalRelOPV1_i, ha]; exact ih (consEnv (fstNat w) ρ) (sndNat w) h
            rw [h1, h2]; exact ite_prop_bool_and' _ _
        | allSharp t φ ih =>
            intro ρ w h
            rw [isRelSigmaKb_allSharp_eq] at h
            simp only [relWitnessCheckOPV1_i, relWitnessBoolK]
            exact evalRelOPV1_i_allSharpCheckOPV1_i α t (relWitnessCheckOPV1_i 0 φ)
              (fun ρ' y v => relWitnessBoolK α (consEnv y ρ') v φ)
              (fun y v ρ' => ih (consEnv y ρ') v h) w ρ
  | lvl + 1 => by
      have ih := relOracleCheckers_correct α lvl
      have hSig : ∀ {ctx : Nat} (φ : RelBussForm ctx) (ρ : Fin ctx → Nat),
          IsRelSigmaKb (lvl + 1) φ = true →
          evalRelOPV1_i α (relSigmaKbDecider (lvl + 1) φ) ρ =
            if relEvalFormBool α ρ φ then 1 else 0 := by
        intro ctx φ ρ hφ
        simp only [relSigmaKbDecider]
        have hiff : evalRelOPV1_i α (.sigmaOracle (.ofRelPV1 (lvl + 1)
            (relPolyBoundFn ctx (relWitBoundPoly2 φ))) (relWitnessCheckOPV1_i lvl φ)) ρ ≠ 0 ↔
            relEvalFormBool α ρ φ = true := by
          rw [evalRelOPV1_i_sigmaOracle_ne_zero_iff, relEvalFormBool_iff_relSat]
          constructor
          · rintro ⟨w, _, hne⟩
            rw [ih.2.2.2 φ ρ w hφ] at hne
            cases hb : relWitnessBoolK α ρ w φ with
            | false => rw [hb] at hne; exact False.elim (hne rfl)
            | true => exact relWitnessBoolK_implies_relSat α ρ w φ hb
          · intro hsat
            obtain ⟨w, hwlt, hw⟩ := relSat_implies_bounded_witnessBoolK α φ ρ hsat
            refine ⟨w, Nat.le_trans (Nat.le_of_lt hwlt) ?_, ?_⟩
            · simp only [evalRelOPV1_i_ofRelPV1]
              exact two_pow_le_evalRelPV1_polyBoundFn α ctx (relWitBoundPoly2 φ) ρ
            · rw [ih.2.2.2 φ ρ w hφ, hw]; exact Nat.one_ne_zero
        have hle := evalRelOPV1_i_sigmaOracle_le_one α
          (.ofRelPV1 (lvl + 1) (relPolyBoundFn ctx (relWitBoundPoly2 φ)))
          (relWitnessCheckOPV1_i lvl φ) ρ
        cases hb : relEvalFormBool α ρ φ with
        | true => have hne := hiff.mpr hb; simp only [↓reduceIte]; omega
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            by_contra hne
            have ht := hiff.mp hne; rw [hb] at ht; cases ht
      have hPi : ∀ {ctx : Nat} (φ : RelBussForm ctx) (ρ : Fin ctx → Nat),
          IsRelPiKb (lvl + 1) φ = true →
          evalRelOPV1_i α (relPiKbDecider (lvl + 1) φ) ρ =
            if relEvalFormBool α ρ φ then 1 else 0 := by
        intro ctx φ ρ hp
        simp only [relPiKbDecider, evalRelOPV1_i_notBool,
          hSig (relDualNegK φ) ρ (isRelSigmaKb_relDualNegK hp)]
        cases hb : relEvalFormBool α ρ φ with
        | true =>
            have hf : relEvalFormBool α ρ (relDualNegK φ) = false :=
              (relEvalFormBool_eq_false_iff_not_sat α ρ (relDualNegK φ)).mpr fun hd =>
                (relSat_relDualNegK_iff α ρ φ).mp hd ((relEvalFormBool_iff_relSat α ρ φ).mp hb)
            simp [hf]
        | false =>
            have ht : relEvalFormBool α ρ (relDualNegK φ) = true :=
              (relEvalFormBool_iff_relSat α ρ (relDualNegK φ)).mpr
                ((relSat_relDualNegK_iff α ρ φ).mpr
                  ((relEvalFormBool_eq_false_iff_not_sat α ρ φ).mp hb))
            simp [ht]
      have hLo : ∀ {ctx : Nat} (φ : RelBussForm ctx) (ρ : Fin ctx → Nat),
          IsRelLowerKb (lvl + 2) φ = true →
          evalRelOPV1_i α (relLowerKbDecider (lvl + 1) φ) ρ =
            if relEvalFormBool α ρ φ then 1 else 0 := by
        intro ctx φ ρ hlo
        unfold relLowerKbDecider
        by_cases hs : IsRelSigmaKb (lvl + 1) φ = true
        · simp only [hs, ↓reduceIte]; exact hSig φ ρ hs
        · simp only [hs, ↓reduceIte]
          have hp : IsRelPiKb (lvl + 1) φ = true := by
            simp only [IsRelLowerKb, Bool.or_eq_true] at hlo
            exact hlo.elim (fun h => False.elim (hs h)) id
          exact hPi φ ρ hp
      refine ⟨hSig, hPi, hLo, ?_⟩
      intro ctx φ
      induction φ with
      | bot => intro _ _ _; simp [relWitnessCheckOPV1_i, evalRelOPV1_i, relWitnessBoolK]
      | top => intro _ _ _; simp [relWitnessCheckOPV1_i, evalRelOPV1_i_one, relWitnessBoolK]
      | eq t₁ t₂ =>
          intro ρ w _
          simp only [relWitnessCheckOPV1_i, evalRelOPV1_i, evalRelOPV1_i_ofRelPV1, vec2_zero,
            vec2_one, consEnv_succ, evalRelPV1_termToFunc, relWitnessBoolK]
          by_cases h : evalRelTerm α ρ t₁ = evalRelTerm α ρ t₂ <;> simp [h]
      | le t₁ t₂ =>
          intro ρ w _
          simp only [relWitnessCheckOPV1_i, evalRelOPV1_i, evalRelOPV1_i_ofRelPV1, vec2_zero,
            vec2_one, consEnv_succ, evalRelPV1_termToFunc, relWitnessBoolK]
          by_cases h : evalRelTerm α ρ t₁ ≤ evalRelTerm α ρ t₂ <;> simp [h]
      | neg φ _ =>
          intro ρ w h
          rw [isRelSigmaKb_neg_eq] at h
          simp only [relWitnessCheckOPV1_i, evalRelOPV1_i_notBool, evalRelOPV1_i, consEnv_succ,
            hLo φ ρ h, relWitnessBoolK]
          exact ite_bool_not' (relEvalFormBool α ρ φ)
      | conj φ ψ ih1 ih2 =>
          intro ρ w h
          rw [isRelSigmaKb_conj_eq, Bool.and_eq_true] at h
          simp only [relWitnessCheckOPV1_i, evalRelOPV1_i_andBool, evalRelOPV1_i_comp_fst_shift,
            evalRelOPV1_i_comp_snd_shift, ih1 ρ (fstNat w) h.1, ih2 ρ (sndNat w) h.2,
            relWitnessBoolK]
          exact ite_bool_and' _ _
      | disj φ ψ ih1 ih2 =>
          intro ρ w h
          rw [isRelSigmaKb_disj_eq, Bool.and_eq_true] at h
          simp only [relWitnessCheckOPV1_i, evalRelOPV1_i_orBool, evalRelOPV1_i_comp_fst_shift,
            evalRelOPV1_i_comp_snd_shift, ih1 ρ (fstNat w) h.1, ih2 ρ (sndNat w) h.2,
            relWitnessBoolK]
          exact ite_bool_or' _ _
      | impl φ ψ _ ih2 =>
          intro ρ w h
          rw [isRelSigmaKb_impl_eq, Bool.and_eq_true] at h
          simp only [relWitnessCheckOPV1_i, evalRelOPV1_i_orBool, evalRelOPV1_i_notBool,
            evalRelOPV1_i, consEnv_succ, hLo φ ρ h.1, ih2 ρ w h.2, relWitnessBoolK]
          rw [ite_bool_not']; exact ite_bool_or' _ _
      | exB t φ ih =>
          intro ρ w h
          rw [isRelSigmaKb_exB_succ_eq] at h
          simp only [relWitnessCheckOPV1_i, evalRelOPV1_i_andBool, relWitnessBoolK]
          have h1 : evalRelOPV1_i α (.comp .leB (vec2 (relFstOPV1_i (.proj 0))
              (.comp (.ofRelPV1 (lvl + 1) t.toFunc) (fun i => .proj i.succ)))) (consEnv w ρ) =
              if fstNat w ≤ evalRelTerm α ρ t then 1 else 0 := by
            simp only [evalRelOPV1_i, evalRelOPV1_i_fst, evalRelOPV1_i_ofRelPV1, vec2_zero,
              vec2_one, consEnv_zero, consEnv_succ, evalRelPV1_termToFunc]
          have h2 : evalRelOPV1_i α (.comp (relWitnessCheckOPV1_i (lvl + 1) φ)
              (Fin.cases (relSndOPV1_i (.proj 0))
                (Fin.cases (relFstOPV1_i (.proj 0)) (fun i => .proj i.succ)))) (consEnv w ρ) =
              if relWitnessBoolK α (consEnv (fstNat w) ρ) (sndNat w) φ then 1 else 0 := by
            have ha : (fun j => evalRelOPV1_i α (lvl := lvl + 1) (Fin.cases (relSndOPV1_i (.proj 0))
                (Fin.cases (relFstOPV1_i (.proj 0)) (fun i => .proj i.succ)) j) (consEnv w ρ)) =
                consEnv (sndNat w) (consEnv (fstNat w) ρ) := by
              funext j; cases j using Fin.cases with
              | zero => simp [evalRelOPV1_i_snd, evalRelOPV1_i]
              | succ q => cases q using Fin.cases with
                | zero =>
                    simp only [Fin.cases_succ, Fin.cases_zero, evalRelOPV1_i_fst, evalRelOPV1_i,
                      consEnv_zero]; rfl
                | succ _ => rfl
            simp only [evalRelOPV1_i, ha]; exact ih (consEnv (fstNat w) ρ) (sndNat w) h
          rw [h1, h2]; exact ite_prop_bool_and' _ _
      | allB t φ _ =>
          intro ρ w h
          rw [isRelSigmaKb_allB_succ2] at h
          have hp : IsRelPiKb (lvl + 1) (.allB t φ) = true := by
            rw [isRelPiKb_allB_succ_eq]; exact h
          simp only [relWitnessCheckOPV1_i, evalRelOPV1_i, consEnv_succ, hPi (.allB t φ) ρ hp,
            relWitnessBoolK]
          rfl
      | exSharp t φ ih =>
          intro ρ w h
          rw [isRelSigmaKb_exSharp_eq] at h
          simp only [relWitnessCheckOPV1_i, evalRelOPV1_i_andBool, relWitnessBoolK]
          have h1 : evalRelOPV1_i α (.comp .leB (vec2 (relFstOPV1_i (.proj 0))
              (.comp (.ofPV1 (lvl + 1) bitLenFunc)
                (fun _ => .comp (.ofRelPV1 (lvl + 1) t.toFunc) (fun i => .proj i.succ)))))
              (consEnv w ρ) =
              if fstNat w ≤ bitLen (evalRelTerm α ρ t) then 1 else 0 := by
            simp only [evalRelOPV1_i, evalRelOPV1_i_fst, evalRelOPV1_i_ofPV1,
              evalPV1Pure_bitLenFunc, evalRelOPV1_i_ofRelPV1, vec2_zero, vec2_one,
              consEnv_zero, consEnv_succ, evalRelPV1_termToFunc]
          have h2 : evalRelOPV1_i α (.comp (relWitnessCheckOPV1_i (lvl + 1) φ)
              (Fin.cases (relSndOPV1_i (.proj 0))
                (Fin.cases (relFstOPV1_i (.proj 0)) (fun i => .proj i.succ)))) (consEnv w ρ) =
              if relWitnessBoolK α (consEnv (fstNat w) ρ) (sndNat w) φ then 1 else 0 := by
            have ha : (fun j => evalRelOPV1_i α (lvl := lvl + 1) (Fin.cases (relSndOPV1_i (.proj 0))
                (Fin.cases (relFstOPV1_i (.proj 0)) (fun i => .proj i.succ)) j) (consEnv w ρ)) =
                consEnv (sndNat w) (consEnv (fstNat w) ρ) := by
              funext j; cases j using Fin.cases with
              | zero => simp [evalRelOPV1_i_snd, evalRelOPV1_i]
              | succ q => cases q using Fin.cases with
                | zero =>
                    simp only [Fin.cases_succ, Fin.cases_zero, evalRelOPV1_i_fst, evalRelOPV1_i,
                      consEnv_zero]; rfl
                | succ _ => rfl
            simp only [evalRelOPV1_i, ha]; exact ih (consEnv (fstNat w) ρ) (sndNat w) h
          rw [h1, h2]; exact ite_prop_bool_and' _ _
      | allSharp t φ ih =>
          intro ρ w h
          rw [isRelSigmaKb_allSharp_eq] at h
          simp only [relWitnessCheckOPV1_i, relWitnessBoolK]
          exact evalRelOPV1_i_allSharpCheckOPV1_i α t (relWitnessCheckOPV1_i (lvl + 1) φ)
            (fun ρ' y v => relWitnessBoolK α (consEnv y ρ') v φ)
            (fun y v ρ' => ih (consEnv y ρ') v h) w ρ

/-- Level-`lvl` `FP^{Σ^p_{lvl}(α)}` (`FP^α` at `lvl = 0`) witness finder for any `Σ₀ᵇ(α)` formula `φ`. -/
def relSigma0bWitnessFinder (lvl : Nat) : {ctx : Nat} → RelBussForm ctx →
    RelOraclePV1Func_i lvl ctx
  | ctx, .bot => .zero ctx
  | ctx, .top => .zero ctx
  | ctx, .eq _ _ => .zero ctx
  | ctx, .le _ _ => .zero ctx
  | ctx, .neg _ => .zero ctx
  | _, .conj φ ψ =>
      relPairOPV1_i (relSigma0bWitnessFinder lvl φ) (relSigma0bWitnessFinder lvl ψ)
  | ctx, .disj φ ψ =>
      relIteOPV1_i (.ofRelPV1 lvl (relSigma0bFunc φ))
        (relPairOPV1_i (relSigma0bWitnessFinder lvl φ) (.zero ctx))
        (relPairOPV1_i (.zero ctx) (relSigma0bWitnessFinder lvl ψ))
  | _, .impl _ ψ => relSigma0bWitnessFinder lvl ψ
  | ctx, .exB _ _ => .zero ctx
  | ctx, .allB _ _ => .zero ctx
  | _, .exSharp t φ =>
      let yFn := relExSharpFindOPV1_i t (.ofRelPV1 lvl (relSigma0bFunc φ))
      relPairOPV1_i yFn
        (.comp (relSigma0bWitnessFinder lvl φ) (Fin.cases yFn (fun i => .proj i)))
  | ctx, .allSharp t φ =>
      let envP := (relLenPoly t.toFunc).max PolyBound.id
      let inner := (relWitBoundPoly2 φ).comp envP
      let wm : RelOraclePV1Func_i lvl ctx := .ofRelPV1 lvl (relPolyBoundFn ctx inner)
      let entryRaw := relSigma0bWitnessFinder lvl φ
      let entryTrim : RelOraclePV1Func_i lvl (ctx + 1) :=
        .comp (.ofRelPV1 lvl (relTrimWitnessFunc2 φ))
          (Fin.cases entryRaw (fun i => .proj i))
      relBuildSeqOPV1_i (.ofRelPV1 lvl t.toFunc) wm entryTrim

/-- Correctness of `relSigma0bWitnessFinder` across every `Σ₀ᵇ(α)` formula and oracle `α`. -/
theorem relWitnessBoolK_sigma0bWitnessFinder (α : Oracle) (lvl : Nat) :
    ∀ {ctx : Nat} (φ : RelBussForm ctx) (ρ : Fin ctx → Nat),
      IsRelSigma0b φ = true → RelSat α ρ φ →
      relWitnessBoolK α ρ (evalRelOPV1_i α (relSigma0bWitnessFinder lvl φ) ρ) φ = true
  | _, .bot, _, _, hsat => False.elim hsat
  | _, .top, _, _, _ => rfl
  | _, .eq _ _, ρ, _, hsat => by simp only [relWitnessBoolK, decide_eq_true_eq]; exact hsat
  | _, .le _ _, ρ, _, hsat => by simp only [relWitnessBoolK, decide_eq_true_eq]; exact hsat
  | _, .neg ψ, ρ, _, hsat => by
      simp only [relWitnessBoolK, (relEvalFormBool_eq_false_iff_not_sat α ρ ψ).mpr hsat,
        Bool.not_false]
  | _, .conj ψ χ, ρ, h0, hsat => by
      simp only [IsRelSigma0b, Bool.and_eq_true] at h0
      simp only [relSigma0bWitnessFinder, evalRelOPV1_i_pair, relWitnessBoolK, fstNat_pairNat,
        sndNat_pairNat, Bool.and_eq_true]
      exact ⟨relWitnessBoolK_sigma0bWitnessFinder α lvl ψ ρ h0.1 hsat.1,
        relWitnessBoolK_sigma0bWitnessFinder α lvl χ ρ h0.2 hsat.2⟩
  | _, .disj ψ χ, ρ, h0, hsat => by
      simp only [IsRelSigma0b, Bool.and_eq_true] at h0
      simp only [relSigma0bWitnessFinder, evalRelOPV1_i_ite, evalRelOPV1_i_ofRelPV1,
        relEvalFormBool_eq_relSigma0b α ρ h0.1]
      cases hb : relEvalFormBool α ρ ψ with
      | true =>
          simp only [↓reduceIte, Nat.one_ne_zero, evalRelOPV1_i_pair, relWitnessBoolK,
            fstNat_pairNat, Bool.or_eq_true]
          exact Or.inl (relWitnessBoolK_sigma0bWitnessFinder α lvl ψ ρ h0.1
            ((relEvalFormBool_iff_relSat α ρ ψ).mp hb))
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, evalRelOPV1_i_pair, relWitnessBoolK,
            sndNat_pairNat, Bool.or_eq_true]
          rcases hsat with h1 | h2
          · exact False.elim ((relEvalFormBool_eq_false_iff_not_sat α ρ ψ).mp hb h1)
          · exact Or.inr (relWitnessBoolK_sigma0bWitnessFinder α lvl χ ρ h0.2 h2)
  | _, .impl ψ χ, ρ, h0, hsat => by
      simp only [IsRelSigma0b, Bool.and_eq_true] at h0
      simp only [relSigma0bWitnessFinder, relWitnessBoolK, Bool.or_eq_true]
      cases hb : relEvalFormBool α ρ ψ with
      | false => simp
      | true =>
          exact Or.inr (relWitnessBoolK_sigma0bWitnessFinder α lvl χ ρ h0.2
            (hsat ((relEvalFormBool_iff_relSat α ρ ψ).mp hb)))
  | _, .exB _ _, _, h0, _ => by cases h0
  | _, .allB _ _, _, h0, _ => by cases h0
  | _, .exSharp t ψ, ρ, h0, hsat => by
      simp only [IsRelSigma0b] at h0
      rcases hsat with ⟨y, hy, hψ⟩
      have hex : ∃ y' ≤ bitLen (evalRelTerm α ρ t),
          evalRelOPV1_i α (.ofRelPV1 lvl (relSigma0bFunc ψ)) (consEnv y' ρ) ≠ 0 := by
        refine ⟨y, hy, ?_⟩
        rw [evalRelOPV1_i_ofRelPV1, relEvalFormBool_eq_relSigma0b α (consEnv y ρ) h0,
          (relEvalFormBool_iff_relSat α (consEnv y ρ) ψ).mpr hψ]
        exact Nat.one_ne_zero
      have hf := evalRelOPV1_i_exSharpFindOPV1_i α t (.ofRelPV1 lvl (relSigma0bFunc ψ)) ρ hex
      set y0 := evalRelOPV1_i α (relExSharpFindOPV1_i t (.ofRelPV1 lvl (relSigma0bFunc ψ))) ρ
      have hy0_sat : RelSat α (consEnv y0 ρ) ψ := by
        have hne := hf.2
        rw [evalRelOPV1_i_ofRelPV1, relEvalFormBool_eq_relSigma0b α (consEnv y0 ρ) h0] at hne
        cases hb : relEvalFormBool α (consEnv y0 ρ) ψ with
        | true => exact (relEvalFormBool_iff_relSat α (consEnv y0 ρ) ψ).mp hb
        | false => rw [hb] at hne; exact False.elim (hne rfl)
      simp only [relSigma0bWitnessFinder, evalRelOPV1_i_pair, relWitnessBoolK, fstNat_pairNat,
        sndNat_pairNat, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hf.1, ?_⟩
      have harg : (fun i => evalRelOPV1_i α
          (Fin.cases (relExSharpFindOPV1_i t (.ofRelPV1 lvl (relSigma0bFunc ψ)))
            (fun j => .proj j) i) ρ) = consEnv y0 ρ := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [evalRelOPV1_i, harg]
      exact relWitnessBoolK_sigma0bWitnessFinder α lvl ψ (consEnv y0 ρ) h0 hy0_sat
  | c', .allSharp t ψ, ρ, h0, hsat => by
      simp only [IsRelSigma0b] at h0
      let envP := (relLenPoly t.toFunc).max PolyBound.id
      let inner := (relWitBoundPoly2 ψ).comp envP
      let wm : RelOraclePV1Func_i lvl c' := .ofRelPV1 lvl (relPolyBoundFn c' inner)
      let entryRaw := relSigma0bWitnessFinder lvl ψ
      let entryTrim : RelOraclePV1Func_i lvl (c' + 1) :=
        .comp (.ofRelPV1 lvl (relTrimWitnessFunc2 ψ))
          (Fin.cases entryRaw (fun i => .proj i))
      have hent_eq : ∀ y : Nat, evalRelOPV1_i α entryTrim (consEnv y ρ) =
          evalRelPV1 α (relTrimWitnessFunc2 ψ)
            (consEnv (evalRelOPV1_i α entryRaw (consEnv y ρ)) (consEnv y ρ)) := by
        intro y; simp only [entryTrim, evalRelOPV1_i, evalRelOPV1_i_ofRelPV1]
        congr 1; funext i; cases i using Fin.cases <;> rfl
      have hfit : ∀ y ≤ bitLen (evalRelOPV1_i α (.ofRelPV1 lvl t.toFunc) ρ),
          bitLen (evalRelOPV1_i α entryTrim (consEnv y ρ)) ≤ bitLen (evalRelOPV1_i α wm ρ) := by
        intro y hy
        rw [hent_eq y]
        have hy' : y ≤ bitLen (evalRelTerm α ρ t) := by
          simpa only [evalRelOPV1_i_ofRelPV1, evalRelPV1_termToFunc] using hy
        have hmb : maxBitLen (consEnv y ρ) ≤ envP.eval (maxBitLen ρ) := by
          rw [maxBitLen_consEnv]
          exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_trans (bitLen_le_self y) hy')
              (Nat.le_trans (by rw [← evalRelPV1_termToFunc]; exact relPV1_poly_bitLen α _ ρ)
                (PolyBound.le_eval_max_left _ _ _)),
            Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _)
              (PolyBound.le_eval_max_right _ _ _)⟩
        simp only [wm, evalRelOPV1_i_ofRelPV1]
        exact bitLen_mono (le_evalRelPV1_polyBoundFn_of_bitLen α _
          (Nat.le_trans (relTrimWitnessFunc2_spec_K α ψ (consEnv y ρ) _).1
            (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))))
      have hbs := evalRelOPV1_i_buildSeqOPV1_i α (.ofRelPV1 lvl t.toFunc) wm entryTrim ρ hfit
      simp only [relSigma0bWitnessFinder, relWitnessBoolK, List.all_eq_true, List.mem_range]
      intro y hy
      have hy' : y ≤ bitLen (evalRelOPV1_i α (.ofRelPV1 lvl t.toFunc) ρ) := by
        simp only [evalRelOPV1_i_ofRelPV1, evalRelPV1_termToFunc]; omega
      rw [hbs y hy', hent_eq y]
      exact (relTrimWitnessFunc2_spec_K α ψ (consEnv y ρ) _).2
        (relWitnessBoolK_sigma0bWitnessFinder α lvl ψ (consEnv y ρ) h0 (hsat y (by omega)))

/-- Level-`lvl` `FP^{Σ^p_{lvl}(α)}` witness finder for any `Π^b_{lvl}(α)` formula `φ`. -/
def relPiKbWitnessFinder : (lvl : Nat) → {ctx : Nat} → RelBussForm ctx →
    RelOraclePV1Func_i lvl ctx
  | 0, _, φ => relSigma0bWitnessFinder 0 φ
  | _ + 1, ctx, .bot => .zero ctx
  | _ + 1, ctx, .top => .zero ctx
  | _ + 1, ctx, .eq _ _ => .zero ctx
  | _ + 1, ctx, .le _ _ => .zero ctx
  | _ + 1, ctx, .neg _ => .zero ctx
  | lvl + 1, _, .conj φ ψ =>
      relPairOPV1_i (relPiKbWitnessFinder (lvl + 1) φ) (relPiKbWitnessFinder (lvl + 1) ψ)
  | lvl + 1, ctx, .disj φ ψ =>
      relIteOPV1_i (relPiKbDecider (lvl + 1) φ)
        (relPairOPV1_i (relPiKbWitnessFinder (lvl + 1) φ) (.zero ctx))
        (relPairOPV1_i (.zero ctx) (relPiKbWitnessFinder (lvl + 1) ψ))
  | lvl + 1, _, .impl _ ψ => relPiKbWitnessFinder (lvl + 1) ψ
  | lvl + 1, ctx, .exB t φ =>
      match lvl with
      | 0 => .zero ctx
      | j + 1 =>
          (relBinSearchMax_i (.ofRelPV1 (j + 1) (relPolyBoundFn ctx (relWitBoundPoly2 (.exB t φ))))
            (relWitnessCheckOPV1_i j (.exB t φ))).lift
  | _ + 1, ctx, .allB _ _ => .zero ctx
  | lvl + 1, _, .exSharp t φ =>
      let yFn := relExSharpFindOPV1_i t (relPiKbDecider (lvl + 1) φ)
      relPairOPV1_i yFn
        (.comp (relPiKbWitnessFinder (lvl + 1) φ) (Fin.cases yFn (fun i => .proj i)))
  | lvl + 1, ctx, .allSharp t φ =>
      let envP := (relLenPoly t.toFunc).max PolyBound.id
      let inner := (relWitBoundPoly2 φ).comp envP
      let wm : RelOraclePV1Func_i (lvl + 1) ctx := .ofRelPV1 (lvl + 1) (relPolyBoundFn ctx inner)
      let entryRaw := relPiKbWitnessFinder (lvl + 1) φ
      let entryTrim : RelOraclePV1Func_i (lvl + 1) (ctx + 1) :=
        .comp (.ofRelPV1 (lvl + 1) (relTrimWitnessFunc2 φ))
          (Fin.cases entryRaw (fun i => .proj i))
      relBuildSeqOPV1_i (.ofRelPV1 (lvl + 1) t.toFunc) wm entryTrim

/-- Correctness of `relPiKbWitnessFinder` across every `Π^b_{lvl}(α)` formula and oracle `α`. -/
theorem relWitnessBoolK_piKbWitnessFinder (α : Oracle) :
    ∀ (lvl : Nat) {ctx : Nat} (φ : RelBussForm ctx) (ρ : Fin ctx → Nat),
      IsRelPiKb lvl φ = true → RelSat α ρ φ →
      relWitnessBoolK α ρ (evalRelOPV1_i α (relPiKbWitnessFinder lvl φ) ρ) φ = true
  | 0, _, φ, ρ, h0, hsat => by
      rw [isRelPiKb_zero] at h0
      simp only [relPiKbWitnessFinder]
      exact relWitnessBoolK_sigma0bWitnessFinder α 0 φ ρ h0 hsat
  | lvl + 1, ctx, φ, ρ, hp, hsat => by
      induction φ with
      | bot => exact False.elim hsat
      | top => rfl
      | eq _ _ => simp only [relWitnessBoolK, decide_eq_true_eq]; exact hsat
      | le _ _ => simp only [relWitnessBoolK, decide_eq_true_eq]; exact hsat
      | neg ψ _ =>
          simp only [relWitnessBoolK, (relEvalFormBool_eq_false_iff_not_sat α ρ ψ).mpr hsat,
            Bool.not_false]
      | conj ψ χ ih1 ih2 =>
          rw [isRelPiKb_conj_eq, Bool.and_eq_true] at hp
          simp only [relPiKbWitnessFinder, evalRelOPV1_i_pair, relWitnessBoolK, fstNat_pairNat,
            sndNat_pairNat, Bool.and_eq_true]
          exact ⟨ih1 ρ hp.1 hsat.1, ih2 ρ hp.2 hsat.2⟩
      | disj ψ χ ih1 ih2 =>
          rw [isRelPiKb_disj_eq, Bool.and_eq_true] at hp
          simp only [relPiKbWitnessFinder, evalRelOPV1_i_ite,
            (relOracleCheckers_correct α (lvl + 1)).2.1 ψ ρ hp.1]
          cases hb : relEvalFormBool α ρ ψ with
          | true =>
              simp only [↓reduceIte, Nat.one_ne_zero, evalRelOPV1_i_pair, relWitnessBoolK,
                fstNat_pairNat, Bool.or_eq_true]
              exact Or.inl (ih1 ρ hp.1 ((relEvalFormBool_iff_relSat α ρ ψ).mp hb))
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, evalRelOPV1_i_pair, relWitnessBoolK,
                sndNat_pairNat, Bool.or_eq_true]
              rcases hsat with h1 | h2
              · exact False.elim ((relEvalFormBool_eq_false_iff_not_sat α ρ ψ).mp hb h1)
              · exact Or.inr (ih2 ρ hp.2 h2)
      | impl ψ χ _ ih2 =>
          have hχ : IsRelPiKb (lvl + 1) χ = true := by
            match lvl with
            | 0 =>
                change IsRelPi1b (.impl ψ χ) = true at hp
                simp only [IsRelPi1b, Bool.and_eq_true] at hp; exact hp.2
            | j + 1 =>
                change IsRelPiKb (j + 2) (.impl ψ χ) = true at hp
                simp only [IsRelPiKb, relSigmaPiPair, relPiStep, Bool.and_eq_true] at hp
                exact hp.2
          simp only [relPiKbWitnessFinder, relWitnessBoolK, Bool.or_eq_true]
          cases hb : relEvalFormBool α ρ ψ with
          | true =>
              exact Or.inr (ih2 ρ hχ (hsat ((relEvalFormBool_iff_relSat α ρ ψ).mp hb)))
          | false => exact Or.inl (by simp)
      | @exB c' t ψ _ =>
          match lvl with
          | 0 => change IsRelPi1b (.exB t ψ) = true at hp; cases hp
          | j + 1 =>
              have hsig : IsRelSigmaKb (j + 1) (.exB t ψ) = true := by
                match j with
                | 0 =>
                    change IsRelPiKb 2 (.exB t ψ) = true at hp
                    rw [isRelSigmaKb_one]; exact hp
                | r + 1 =>
                    change IsRelSigmaKb (r + 2) ψ = true at hp
                    rw [isRelSigmaKb_exB_succ2]; exact hp
              simp only [relPiKbWitnessFinder, evalRelOPV1_i_lift]
              obtain ⟨w0, hw0_lt, hw0_ok⟩ := relSat_implies_bounded_witnessBoolK α (.exB t ψ) ρ hsat
              have hex : ∃ w ≤ evalRelOPV1_i α (.ofRelPV1 (j + 1)
                  (relPolyBoundFn c' (relWitBoundPoly2 (.exB t ψ)))) ρ,
                  evalRelOPV1_i α (relWitnessCheckOPV1_i j (.exB t ψ)) (consEnv w ρ) ≠ 0 := by
                refine ⟨w0, Nat.le_trans (Nat.le_of_lt hw0_lt) ?_, ?_⟩
                · simp only [evalRelOPV1_i_ofRelPV1]
                  exact two_pow_le_evalRelPV1_polyBoundFn α c' (relWitBoundPoly2 (.exB t ψ)) ρ
                · rw [(relOracleCheckers_correct α j).2.2.2 (.exB t ψ) ρ w0 hsig, hw0_ok]
                  exact Nat.one_ne_zero
              have hmax := (evalRelOPV1_i_binSearchMax_i α _ _ ρ hex).2.1
              rw [(relOracleCheckers_correct α j).2.2.2 (.exB t ψ) ρ _ hsig] at hmax
              cases hb : relWitnessBoolK α ρ _ (.exB t ψ) with
              | true => rfl
              | false => rw [hb] at hmax; exact False.elim (hmax rfl)
      | allB t ψ _ =>
          simp only [relWitnessBoolK]
          exact (relEvalFormBool_iff_relSat α ρ (.allB t ψ)).mpr hsat
      | exSharp t ψ ih =>
          rw [isRelPiKb_exSharp_eq] at hp
          rcases hsat with ⟨y, hy, hψ⟩
          have hex : ∃ y' ≤ bitLen (evalRelTerm α ρ t),
              evalRelOPV1_i α (relPiKbDecider (lvl + 1) ψ) (consEnv y' ρ) ≠ 0 := by
            refine ⟨y, hy, ?_⟩
            rw [(relOracleCheckers_correct α (lvl + 1)).2.1 ψ (consEnv y ρ) hp,
              (relEvalFormBool_iff_relSat α (consEnv y ρ) ψ).mpr hψ]
            exact Nat.one_ne_zero
          have hf := evalRelOPV1_i_exSharpFindOPV1_i α t (relPiKbDecider (lvl + 1) ψ) ρ hex
          set y0 := evalRelOPV1_i α (relExSharpFindOPV1_i t (relPiKbDecider (lvl + 1) ψ)) ρ
          have hy0_sat : RelSat α (consEnv y0 ρ) ψ := by
            have hne := hf.2
            rw [(relOracleCheckers_correct α (lvl + 1)).2.1 ψ (consEnv y0 ρ) hp] at hne
            cases hb : relEvalFormBool α (consEnv y0 ρ) ψ with
            | true => exact (relEvalFormBool_iff_relSat α (consEnv y0 ρ) ψ).mp hb
            | false => rw [hb] at hne; exact False.elim (hne rfl)
          simp only [relPiKbWitnessFinder, evalRelOPV1_i_pair, relWitnessBoolK, fstNat_pairNat,
            sndNat_pairNat, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨hf.1, ?_⟩
          have harg : (fun i => evalRelOPV1_i α
              (Fin.cases (relExSharpFindOPV1_i t (relPiKbDecider (lvl + 1) ψ))
                (fun j => .proj j) i) ρ) = consEnv y0 ρ := by
            funext i; cases i using Fin.cases <;> rfl
          simp only [evalRelOPV1_i, harg]
          exact ih (consEnv y0 ρ) hp hy0_sat
      | @allSharp c' t ψ ih =>
          rw [isRelPiKb_allSharp_eq] at hp
          let envP := (relLenPoly t.toFunc).max PolyBound.id
          let inner := (relWitBoundPoly2 ψ).comp envP
          let wm : RelOraclePV1Func_i (lvl + 1) c' := .ofRelPV1 (lvl + 1) (relPolyBoundFn c' inner)
          let entryRaw := relPiKbWitnessFinder (lvl + 1) ψ
          let entryTrim : RelOraclePV1Func_i (lvl + 1) (c' + 1) :=
            .comp (.ofRelPV1 (lvl + 1) (relTrimWitnessFunc2 ψ))
              (Fin.cases entryRaw (fun i => .proj i))
          have hent_eq : ∀ y : Nat, evalRelOPV1_i α entryTrim (consEnv y ρ) =
              evalRelPV1 α (relTrimWitnessFunc2 ψ)
                (consEnv (evalRelOPV1_i α entryRaw (consEnv y ρ)) (consEnv y ρ)) := by
            intro y; simp only [entryTrim, evalRelOPV1_i, evalRelOPV1_i_ofRelPV1]
            congr 1; funext i; cases i using Fin.cases <;> rfl
          have hfit : ∀ y ≤ bitLen (evalRelOPV1_i α (.ofRelPV1 (lvl + 1) t.toFunc) ρ),
              bitLen (evalRelOPV1_i α entryTrim (consEnv y ρ)) ≤ bitLen (evalRelOPV1_i α wm ρ) := by
            intro y hy
            rw [hent_eq y]
            have hy' : y ≤ bitLen (evalRelTerm α ρ t) := by
              simpa only [evalRelOPV1_i_ofRelPV1, evalRelPV1_termToFunc] using hy
            have hmb : maxBitLen (consEnv y ρ) ≤ envP.eval (maxBitLen ρ) := by
              rw [maxBitLen_consEnv]
              exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_trans (bitLen_le_self y) hy')
                  (Nat.le_trans (by rw [← evalRelPV1_termToFunc]; exact relPV1_poly_bitLen α _ ρ)
                    (PolyBound.le_eval_max_left _ _ _)),
                Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _)
                  (PolyBound.le_eval_max_right _ _ _)⟩
            simp only [wm, evalRelOPV1_i_ofRelPV1]
            exact bitLen_mono (le_evalRelPV1_polyBoundFn_of_bitLen α _
              (Nat.le_trans (relTrimWitnessFunc2_spec_K α ψ (consEnv y ρ) _).1
                (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))))
          have hbs := evalRelOPV1_i_buildSeqOPV1_i α (.ofRelPV1 (lvl + 1) t.toFunc) wm entryTrim ρ hfit
          simp only [relPiKbWitnessFinder, relWitnessBoolK, List.all_eq_true, List.mem_range]
          intro y hy
          have hy' : y ≤ bitLen (evalRelOPV1_i α (.ofRelPV1 (lvl + 1) t.toFunc) ρ) := by
            simp only [evalRelOPV1_i_ofRelPV1, evalRelPV1_termToFunc]; omega
          rw [hbs y hy', hent_eq y]
          exact (relTrimWitnessFunc2_spec_K α ψ (consEnv y ρ) _).2 (ih (consEnv y ρ) hp (hsat y (by omega)))

/-- Level-`lvl` `FP^{Σ^p_{lvl}(α)}` witness finder for any `IsRelLowerKb (lvl + 1)` formula `φ`. -/
def relLowerKbWitnessFinder : (lvl : Nat) → {ctx : Nat} → RelBussForm ctx →
    RelOraclePV1Func_i lvl ctx
  | 0, _, φ => relSigma0bWitnessFinder 0 φ
  | lvl + 1, ctx, φ =>
      if IsRelSigmaKb (lvl + 1) φ then
        relBinSearchMax_i (.ofRelPV1 (lvl + 1) (relPolyBoundFn ctx (relWitBoundPoly2 φ)))
          (relWitnessCheckOPV1_i lvl φ)
      else relPiKbWitnessFinder (lvl + 1) φ

/-- Correctness of `relLowerKbWitnessFinder` across every `IsRelLowerKb (lvl + 1)` formula and
every oracle `α : Oracle`. -/
theorem relWitnessBoolK_lowerKbWitnessFinder (α : Oracle) (lvl : Nat) {ctx : Nat}
    (φ : RelBussForm ctx) (ρ : Fin ctx → Nat) (hlo : IsRelLowerKb (lvl + 1) φ = true)
    (hsat : RelSat α ρ φ) :
    relWitnessBoolK α ρ (evalRelOPV1_i α (relLowerKbWitnessFinder lvl φ) ρ) φ = true := by
  cases lvl with
  | zero =>
      change IsRelSigma0b φ = true at hlo
      dsimp only [relLowerKbWitnessFinder]
      exact relWitnessBoolK_sigma0bWitnessFinder α 0 φ ρ hlo hsat
  | succ j =>
      dsimp only [relLowerKbWitnessFinder]
      by_cases hs : IsRelSigmaKb (j + 1) φ = true
      · simp only [hs, ↓reduceIte]
        obtain ⟨w0, hw0_lt, hw0_ok⟩ := relSat_implies_bounded_witnessBoolK α φ ρ hsat
        have hex : ∃ w ≤ evalRelOPV1_i α (.ofRelPV1 (j + 1)
            (relPolyBoundFn ctx (relWitBoundPoly2 φ))) ρ,
            evalRelOPV1_i α (relWitnessCheckOPV1_i j φ) (consEnv w ρ) ≠ 0 := by
          refine ⟨w0, Nat.le_trans (Nat.le_of_lt hw0_lt) ?_, ?_⟩
          · simp only [evalRelOPV1_i_ofRelPV1]
            exact two_pow_le_evalRelPV1_polyBoundFn α ctx (relWitBoundPoly2 φ) ρ
          · rw [(relOracleCheckers_correct α j).2.2.2 φ ρ w0 hs, hw0_ok]; exact Nat.one_ne_zero
        have hmax := (evalRelOPV1_i_binSearchMax_i α _ _ ρ hex).2.1
        rw [(relOracleCheckers_correct α j).2.2.2 φ ρ _ hs] at hmax
        cases hb : relWitnessBoolK α ρ _ φ with
        | true => rfl
        | false => rw [hb] at hmax; exact False.elim (hmax rfl)
      · simp only [hs, ↓reduceIte]
        have hp : IsRelPiKb (j + 1) φ = true := by
          simp only [IsRelLowerKb, Bool.or_eq_true] at hlo
          exact hlo.elim (fun h => False.elim (hs h)) id
        exact relWitnessBoolK_piKbWitnessFinder α (j + 1) φ ρ hp hsat

/-- Bit-length polynomial bound for a disjunction witness of a sequent list `Δ`. -/
def relAnyWitBoundPolyK : ∀ {ctx : Nat}, List (RelBussForm ctx) → PolyBound
  | _, [] => PolyBound.const 0
  | _, φ :: Δ =>
      let m := (relWitBoundPoly2 φ).max (relAnyWitBoundPolyK Δ)
      (m.add m).add (PolyBound.const 1)

/-- Pure `RelPV1Func` disjunction-witness trimmer keeping bit-length bounded by
`relAnyWitBoundPolyK Δ` while preserving `relWitnessAnyK`. -/
def relTrimAnyFuncK : ∀ {ctx : Nat}, List (RelBussForm ctx) → RelPV1Func (ctx + 1)
  | ctx, [] => .zero (ctx + 1)
  | _, φ :: Δ =>
      relPairFn
        (.comp (relTrimWitnessFunc2 φ) (Fin.cases (relFstFn (.proj 0)) (fun i => .proj i.succ)))
        (.comp (relTrimAnyFuncK Δ) (Fin.cases (relSndFn (.proj 0)) (fun i => .proj i.succ)))

/-- Exact specification of `relTrimAnyFuncK` across all oracles `α`. -/
theorem relTrimAnyFuncK_spec (α : Oracle) :
    ∀ {ctx : Nat} (Δ : List (RelBussForm ctx)) (ρ : Fin ctx → Nat) (w : Nat),
      bitLen (evalRelPV1 α (relTrimAnyFuncK Δ) (consEnv w ρ)) ≤
        (relAnyWitBoundPolyK Δ).eval (maxBitLen ρ) ∧
      (relWitnessAnyK α ρ w Δ = true →
        relWitnessAnyK α ρ (evalRelPV1 α (relTrimAnyFuncK Δ) (consEnv w ρ)) Δ = true)
  | _, [], _, _ => ⟨by simp [relTrimAnyFuncK, evalRelPV1_zero, bitLen_zero], fun h => by cases h⟩
  | _, φ :: Δ, ρ, w => by
      have h1 := relTrimWitnessFunc2_spec_K α φ ρ (fstNat w)
      have h2 := relTrimAnyFuncK_spec α Δ ρ (sndNat w)
      have hc1 : evalRelPV1 α (.comp (relTrimWitnessFunc2 φ)
          (Fin.cases (relFstFn (.proj 0)) (fun i => .proj i.succ))) (consEnv w ρ) =
          evalRelPV1 α (relTrimWitnessFunc2 φ) (consEnv (fstNat w) ρ) := by
        simp only [evalRelPV1_comp]; congr 1; funext i; cases i using Fin.cases <;>
          simp [evalRelPV1_relFstFn, evalRelPV1_proj]
      have hc2 : evalRelPV1 α (.comp (relTrimAnyFuncK Δ)
          (Fin.cases (relSndFn (.proj 0)) (fun i => .proj i.succ))) (consEnv w ρ) =
          evalRelPV1 α (relTrimAnyFuncK Δ) (consEnv (sndNat w) ρ) := by
        simp only [evalRelPV1_comp]; congr 1; funext i; cases i using Fin.cases <;>
          simp [evalRelPV1_relSndFn, evalRelPV1_proj]
      simp only [relTrimAnyFuncK, relAnyWitBoundPolyK, evalRelPV1_relPairFn, hc1, hc2]
      refine ⟨pair_bitLen_poly_bound' h1.1 h2.1, fun hw => ?_⟩
      simp only [relWitnessAnyK, fstNat_pairNat, sndNat_pairNat, Bool.or_eq_true] at hw ⊢
      exact hw.elim (fun h => Or.inl (h1.2 h)) (fun h => Or.inr (h2.2 h))

/-- Level-`lvl` `FP^{Σ^p_{lvl}(α)}` checker for `relWitnessAnyK α ρ w Δ`. -/
def relWitnessAnyCheckOPV1_i (lvl : Nat) :
    ∀ {ctx : Nat}, List (RelBussForm ctx) → RelOraclePV1Func_i lvl (ctx + 1)
  | ctx, [] => .zero (ctx + 1)
  | _, φ :: Δ =>
      relOrBoolOPV1_i
        (.comp (relWitnessCheckOPV1_i lvl φ)
          (Fin.cases (relFstOPV1_i (.proj 0)) (fun i => .proj i.succ)))
        (.comp (relWitnessAnyCheckOPV1_i lvl Δ)
          (Fin.cases (relSndOPV1_i (.proj 0)) (fun i => .proj i.succ)))

/-- Correctness of `relWitnessAnyCheckOPV1_i` whenever `AllRelSigmaKb (lvl + 1) Δ`. -/
theorem evalRelOPV1_i_witnessAnyCheckOPV1_i (α : Oracle) (lvl : Nat) :
    ∀ {ctx : Nat} {Δ : List (RelBussForm ctx)}, AllRelSigmaKb (lvl + 1) Δ →
      ∀ (ρ : Fin ctx → Nat) (w : Nat),
        evalRelOPV1_i α (relWitnessAnyCheckOPV1_i lvl Δ) (consEnv w ρ) =
          if relWitnessAnyK α ρ w Δ then 1 else 0
  | _, [], _, _, _ => by simp [relWitnessAnyCheckOPV1_i, evalRelOPV1_i, relWitnessAnyK]
  | _, φ :: Δ, hΔ, ρ, w => by
      have hφ : IsRelSigmaKb (lvl + 1) φ = true := hΔ φ List.mem_cons_self
      have hΔ' : AllRelSigmaKb (lvl + 1) Δ := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
      simp only [relWitnessAnyCheckOPV1_i, evalRelOPV1_i_orBool, evalRelOPV1_i_comp_fst_shift,
        evalRelOPV1_i_comp_snd_shift, (relOracleCheckers_correct α lvl).2.2.2 φ ρ (fstNat w) hφ,
        evalRelOPV1_i_witnessAnyCheckOPV1_i α lvl hΔ' ρ (sndNat w), relWitnessAnyK]
      exact ite_bool_or' _ _

private def relProjAllOPV1_i {lvl ctx : Nat} :
    ∀ {Γ : List (RelBussForm ctx)} {γ : RelBussForm ctx}, γ ∈ Γ →
      RelOraclePV1Func_i lvl (ctx + 1)
  | [], _, h => absurd h List.not_mem_nil
  | φ :: _, γ, h =>
      if heq : γ = φ then relFstOPV1_i (.proj 0)
      else .comp (relProjAllOPV1_i (lvl := lvl) ((List.mem_cons.mp h).resolve_left heq))
        (Fin.cases (relSndOPV1_i (.proj 0)) (fun i => .proj i.succ))

private theorem relProjAllOPV1_i_spec (α : Oracle) {lvl ctx : Nat} :
    ∀ {Γ : List (RelBussForm ctx)} {γ : RelBussForm ctx} (h : γ ∈ Γ)
      (ρ : Fin ctx → Nat) (w : Nat),
      relWitnessAllK α ρ w Γ = true →
      relWitnessBoolK α ρ (evalRelOPV1_i α (relProjAllOPV1_i (lvl := lvl) h) (consEnv w ρ)) γ = true
  | [], _, h, _, _, _ => absurd h List.not_mem_nil
  | φ :: Γ, γ, h, ρ, w, hall => by
      simp only [relWitnessAllK, Bool.and_eq_true] at hall
      dsimp only [relProjAllOPV1_i]
      by_cases heq : γ = φ
      · subst heq; simp only [↓reduceDIte, evalRelOPV1_i_fst, evalRelOPV1_i, consEnv_zero]
        exact hall.1
      · simp only [heq, ↓reduceDIte, evalRelOPV1_i_comp_snd_shift]
        exact relProjAllOPV1_i_spec α ((List.mem_cons.mp h).resolve_left heq) ρ (sndNat w) hall.2

private def relInjAnyOPV1_i {lvl k ctx : Nat} :
    ∀ {Δ : List (RelBussForm ctx)} {δ : RelBussForm ctx}, δ ∈ Δ →
      RelOraclePV1Func_i lvl k → RelOraclePV1Func_i lvl k
  | [], _, h, _ => absurd h List.not_mem_nil
  | φ :: _, δ, h, f =>
      if heq : δ = φ then relPairOPV1_i f (.zero k)
      else relPairOPV1_i (.zero k) (relInjAnyOPV1_i ((List.mem_cons.mp h).resolve_left heq) f)

private theorem relInjAnyOPV1_i_spec (α : Oracle) {lvl k ctx : Nat} :
    ∀ {Δ : List (RelBussForm ctx)} {δ : RelBussForm ctx} (h : δ ∈ Δ)
      (f : RelOraclePV1Func_i lvl k) (ρ : Fin ctx → Nat) (xs : Fin k → Nat),
      relWitnessBoolK α ρ (evalRelOPV1_i α f xs) δ = true →
      relWitnessAnyK α ρ (evalRelOPV1_i α (relInjAnyOPV1_i h f) xs) Δ = true
  | [], _, h, _, _, _, _ => absurd h List.not_mem_nil
  | φ :: Δ, δ, h, f, ρ, xs, hf => by
      dsimp only [relInjAnyOPV1_i]
      by_cases heq : δ = φ
      · subst heq; simp only [↓reduceDIte, evalRelOPV1_i_pair, relWitnessAnyK, fstNat_pairNat,
          Bool.or_eq_true]; exact Or.inl hf
      · simp only [heq, ↓reduceDIte, evalRelOPV1_i_pair, relWitnessAnyK, sndNat_pairNat,
          Bool.or_eq_true]
        exact Or.inr (relInjAnyOPV1_i_spec α ((List.mem_cons.mp h).resolve_left heq) f ρ xs hf)

private def relRepackAllOPV1_i {lvl ctx : Nat} :
    ∀ (Γ₁ : List (RelBussForm ctx)) {Γ₂ : List (RelBussForm ctx)},
      (∀ γ ∈ Γ₁, γ ∈ Γ₂) → RelOraclePV1Func_i lvl (ctx + 1)
  | [], _, _ => .zero (ctx + 1)
  | γ :: Γ₁, _, h =>
      relPairOPV1_i (relProjAllOPV1_i (h γ List.mem_cons_self))
        (relRepackAllOPV1_i Γ₁ (fun g hg => h g (List.mem_cons_of_mem _ hg)))

private theorem relRepackAllOPV1_i_spec (α : Oracle) {lvl ctx : Nat} :
    ∀ (Γ₁ : List (RelBussForm ctx)) {Γ₂ : List (RelBussForm ctx)}
      (h : ∀ γ ∈ Γ₁, γ ∈ Γ₂) (ρ : Fin ctx → Nat) (w : Nat),
      relWitnessAllK α ρ w Γ₂ = true →
      relWitnessAllK α ρ (evalRelOPV1_i α (relRepackAllOPV1_i (lvl := lvl) Γ₁ h) (consEnv w ρ)) Γ₁ = true
  | [], _, _, _, _, _ => rfl
  | γ :: Γ₁, _, h, ρ, w, hall => by
      simp only [relRepackAllOPV1_i, evalRelOPV1_i_pair, relWitnessAllK, fstNat_pairNat,
        sndNat_pairNat, Bool.and_eq_true]
      exact ⟨relProjAllOPV1_i_spec α (h γ List.mem_cons_self) ρ w hall,
        relRepackAllOPV1_i_spec α Γ₁ (fun g hg => h g (List.mem_cons_of_mem _ hg)) ρ w hall⟩

private def relRepackAnyOPV1_i (lvl : Nat) :
    ∀ {ctx : Nat} (Δ₁ : List (RelBussForm ctx)) {Δ₂ : List (RelBussForm ctx)},
      (∀ δ ∈ Δ₁, δ ∈ Δ₂) → RelOraclePV1Func_i lvl (ctx + 1)
  | ctx, [], _, _ => .zero (ctx + 1)
  | ctx, δ :: Δ₁, _, h =>
      let g1 := relInjAnyOPV1_i (h δ List.mem_cons_self) (relFstOPV1_i (.proj (k := ctx + 1) 0))
      let g2 := relRepackAnyOPV1_i lvl Δ₁ (fun d hd => h d (List.mem_cons_of_mem _ hd))
      relIteOPV1_i
        (.comp (relWitnessCheckOPV1_i lvl δ)
          (Fin.cases (relFstOPV1_i (.proj 0)) (fun i => .proj i.succ)))
        g1
        (.comp g2 (Fin.cases (relSndOPV1_i (.proj 0)) (fun i => .proj i.succ)))

private theorem relRepackAnyOPV1_i_spec (α : Oracle) (lvl : Nat) :
    ∀ {ctx : Nat} (Δ₁ : List (RelBussForm ctx)) {Δ₂ : List (RelBussForm ctx)}
      (h : ∀ δ ∈ Δ₁, δ ∈ Δ₂), AllRelSigmaKb (lvl + 1) Δ₁ →
      ∀ (ρ : Fin ctx → Nat) (w : Nat),
        relWitnessAnyK α ρ w Δ₁ = true →
        relWitnessAnyK α ρ (evalRelOPV1_i α (relRepackAnyOPV1_i lvl Δ₁ h) (consEnv w ρ)) Δ₂ = true
  | _, [], _, _, _, _, _, hw => by cases hw
  | ctx, δ :: Δ₁, _, h, hΔ₁, ρ, w, hw => by
      have hδ : IsRelSigmaKb (lvl + 1) δ = true := hΔ₁ δ List.mem_cons_self
      have hΔ₁' : AllRelSigmaKb (lvl + 1) Δ₁ := fun d hd => hΔ₁ d (List.mem_cons_of_mem _ hd)
      simp only [relRepackAnyOPV1_i, evalRelOPV1_i_ite, evalRelOPV1_i_comp_fst_shift,
        evalRelOPV1_i_comp_snd_shift, (relOracleCheckers_correct α lvl).2.2.2 δ ρ (fstNat w) hδ]
      cases hb : relWitnessBoolK α ρ (fstNat w) δ with
      | true =>
          simp only [↓reduceIte, Nat.one_ne_zero]
          exact relInjAnyOPV1_i_spec α (h δ List.mem_cons_self) _ ρ (consEnv w ρ)
            (by simpa only [evalRelOPV1_i_fst, evalRelOPV1_i, consEnv_zero] using hb)
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          simp only [relWitnessAnyK, hb, Bool.false_or] at hw
          exact relRepackAnyOPV1_i_spec α lvl Δ₁ (fun d hd => h d (List.mem_cons_of_mem _ hd))
            hΔ₁' ρ (sndNat w) hw

private def relSelectAnyOPV1_i {lvl k ctx : Nat} (Δ : List (RelBussForm ctx))
    (envArgs : Fin ctx → RelOraclePV1Func_i lvl k) (f₁ f₂ : RelOraclePV1Func_i lvl k) :
    RelOraclePV1Func_i lvl k :=
  relIteOPV1_i (.comp (relWitnessAnyCheckOPV1_i lvl Δ) (Fin.cases f₁ envArgs)) f₁ f₂

private theorem evalRelOPV1_i_selectAny (α : Oracle) {lvl k ctx : Nat}
    (Δ : List (RelBussForm ctx)) (hΔ : AllRelSigmaKb (lvl + 1) Δ)
    (envArgs : Fin ctx → RelOraclePV1Func_i lvl k) (f₁ f₂ : RelOraclePV1Func_i lvl k)
    (xs : Fin k → Nat) :
    let ρ' : Fin ctx → Nat := fun i => evalRelOPV1_i α (envArgs i) xs
    (relWitnessAnyK α ρ' (evalRelOPV1_i α f₁ xs) Δ = true ∨
      relWitnessAnyK α ρ' (evalRelOPV1_i α f₂ xs) Δ = true) →
    relWitnessAnyK α ρ' (evalRelOPV1_i α (relSelectAnyOPV1_i Δ envArgs f₁ f₂) xs) Δ = true := by
  intro ρ' hor
  have harg : (fun j => evalRelOPV1_i α (Fin.cases f₁ envArgs j) xs) =
      consEnv (evalRelOPV1_i α f₁ xs) ρ' := by
    funext j; cases j using Fin.cases <;> rfl
  simp only [relSelectAnyOPV1_i, evalRelOPV1_i_ite, evalRelOPV1_i, harg,
    evalRelOPV1_i_witnessAnyCheckOPV1_i α lvl hΔ ρ' (evalRelOPV1_i α f₁ xs)]
  cases hb : relWitnessAnyK α ρ' (evalRelOPV1_i α f₁ xs) Δ with
  | true => simp [hb]
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hor.resolve_left (by simp [hb])

private theorem evalRelOPV1_i_selectAny_shift (α : Oracle) {lvl ctx : Nat}
    {Δ : List (RelBussForm ctx)} (hΔ : AllRelSigmaKb (lvl + 1) Δ)
    (f₁ f₂ : RelOraclePV1Func_i lvl (ctx + 1)) (ρ : Fin ctx → Nat) (w : Nat)
    (hor : relWitnessAnyK α ρ (evalRelOPV1_i α f₁ (consEnv w ρ)) Δ = true ∨
      relWitnessAnyK α ρ (evalRelOPV1_i α f₂ (consEnv w ρ)) Δ = true) :
    relWitnessAnyK α ρ
      (evalRelOPV1_i α (relSelectAnyOPV1_i Δ (fun i => .proj i.succ) f₁ f₂) (consEnv w ρ)) Δ =
      true :=
  evalRelOPV1_i_selectAny α Δ hΔ (fun i => .proj i.succ) f₁ f₂ (consEnv w ρ) hor

private def relPindTrimPair {lvl ctx : Nat} (φ : RelBussForm (ctx + 1)) (Δ : List (RelBussForm ctx)) :
    RelOraclePV1Func_i lvl (ctx + 3) :=
  relPairOPV1_i
    (.comp (.ofRelPV1 lvl (relTrimWitnessFunc2 φ))
      (Fin.cases (relFstOPV1_i (.proj 0)) (Fin.cases (.proj 1) (fun i => .proj i.succ.succ.succ))))
    (.comp (.ofRelPV1 lvl (relTrimAnyFuncK Δ))
      (Fin.cases (relSndOPV1_i (.proj 0)) (fun i => .proj i.succ.succ.succ)))

private def relPindBdPoly {ctx : Nat} (φ : RelBussForm (ctx + 1))
    (Δ : List (RelBussForm ctx)) : PolyBound :=
  let mPoly := (relWitBoundPoly2 φ).max ((relAnyWitBoundPolyK Δ).comp PolyBound.id)
  (mPoly.add mPoly).add (PolyBound.const 1)

/-- Level-`lvl` `PIND` witnessing loop `relPindLoopOPV1_i` executing `fBase` at `c = 0` and
`fStep` along the `|t|` halving chain `0 → ⋯ → t` with polynomial trimming at every step. -/
def relPindLoopOPV1_i {lvl ctx : Nat} (φ : RelBussForm (ctx + 1)) (Δ : List (RelBussForm ctx))
    (fBase : RelOraclePV1Func_i lvl (ctx + 1)) (fStep : RelOraclePV1Func_i lvl (ctx + 2)) :
    RelOraclePV1Func_i lvl (ctx + 2) :=
  let tp := relPindTrimPair (lvl := lvl) φ Δ
  let base : RelOraclePV1Func_i lvl (ctx + 1) :=
    .comp tp (Fin.cases fBase (Fin.cases (.zero (ctx + 1)) (fun i => .proj i)))
  let stepCall : RelOraclePV1Func_i lvl (ctx + 3) :=
    .comp fStep (Fin.cases (relPairOPV1_i (relFstOPV1_i (.proj 1)) (.proj 2))
      (Fin.cases (.proj 0) (fun i => .proj i.succ.succ.succ)))
  let hasΔ : RelOraclePV1Func_i lvl (ctx + 3) :=
    .comp (relWitnessAnyCheckOPV1_i lvl Δ)
      (Fin.cases (relSndOPV1_i (.proj 1)) (fun i => .proj i.succ.succ.succ))
  let stepRaw : RelOraclePV1Func_i lvl (ctx + 3) := relIteOPV1_i hasΔ (.proj 1) stepCall
  let step : RelOraclePV1Func_i lvl (ctx + 3) :=
    .comp tp (Fin.cases stepRaw (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
  let bd : RelOraclePV1Func_i lvl (ctx + 2) :=
    .comp (.ofRelPV1 lvl (relPolyBoundFn (ctx + 1) (relPindBdPoly φ Δ)))
      (Fin.cases (.proj 0) (fun i => .proj i.succ.succ))
  .lrn base step step bd

/-- Exact correctness of `relPindLoopOPV1_i` across all `c : Nat`, all levels `lvl : Nat`, and
every oracle `α : Oracle`. -/
theorem relWitnessAnyK_pindLoopOPV1_i (α : Oracle) {lvl ctx : Nat} (φ : RelBussForm (ctx + 1))
    (Δ : List (RelBussForm ctx)) (hΔ : AllRelSigmaKb (lvl + 1) Δ)
    (fBase : RelOraclePV1Func_i lvl (ctx + 1)) (fStep : RelOraclePV1Func_i lvl (ctx + 2))
    (ρ : Fin ctx → Nat) (wΓ : Nat)
    (hB : relWitnessAnyK α ρ (evalRelOPV1_i α fBase (consEnv wΓ ρ))
      (φ.subst (relSubstOne relZeroTerm) :: Δ) = true)
    (hS : ∀ (c wH : Nat),
      relWitnessBoolK α (consEnv (c / 2) ρ) wH φ = true →
      relWitnessAnyK α (consEnv c ρ)
        (evalRelOPV1_i α fStep (consEnv (pairNat wH wΓ) (consEnv c ρ)))
        (φ :: Δ.map (·.rename Fin.succ)) = true) :
    ∀ c : Nat,
      let out := evalRelOPV1_i α (relPindLoopOPV1_i φ Δ fBase fStep) (consEnv c (consEnv wΓ ρ))
      relWitnessBoolK α (consEnv c ρ) (fstNat out) φ = true ∨
        relWitnessAnyK α ρ (sndNat out) Δ = true := by
  have htrim_spec : ∀ (out c : Nat),
      let tp := evalRelOPV1_i α (relPindTrimPair (lvl := lvl) φ Δ)
        (consEnv out (consEnv c (consEnv wΓ ρ)))
      bitLen tp ≤ (relPindBdPoly φ Δ).eval (maxBitLen (consEnv c ρ)) ∧
      (relWitnessBoolK α (consEnv c ρ) (fstNat out) φ = true →
        relWitnessBoolK α (consEnv c ρ) (fstNat tp) φ = true) ∧
      (relWitnessAnyK α ρ (sndNat out) Δ = true →
        relWitnessAnyK α ρ (sndNat tp) Δ = true) := by
    intro out c
    have htp : evalRelOPV1_i α (relPindTrimPair (lvl := lvl) φ Δ)
          (consEnv out (consEnv c (consEnv wΓ ρ))) =
        pairNat (evalRelPV1 α (relTrimWitnessFunc2 φ) (consEnv (fstNat out) (consEnv c ρ)))
          (evalRelPV1 α (relTrimAnyFuncK Δ) (consEnv (sndNat out) ρ)) := by
      simp only [relPindTrimPair, evalRelOPV1_i_pair, evalRelOPV1_i, evalRelOPV1_i_ofRelPV1]
      congr 1
      · congr 1; funext i; cases i using Fin.cases with
        | zero => simp [evalRelOPV1_i_fst, evalRelOPV1_i]
        | succ q => cases q using Fin.cases <;> rfl
      · congr 1; funext i; cases i using Fin.cases with
        | zero => simp [evalRelOPV1_i_snd, evalRelOPV1_i]
        | succ _ => rfl
    have h1 := relTrimWitnessFunc2_spec_K α φ (consEnv c ρ) (fstNat out)
    have h2 := relTrimAnyFuncK_spec α Δ ρ (sndNat out)
    have h2_bl : bitLen (evalRelPV1 α (relTrimAnyFuncK Δ) (consEnv (sndNat out) ρ)) ≤
        ((relAnyWitBoundPolyK Δ).comp PolyBound.id).eval (maxBitLen (consEnv c ρ)) := by
      have hm : maxBitLen ρ ≤ PolyBound.id.eval (maxBitLen (consEnv c ρ)) := by
        rw [PolyBound.eval_id, maxBitLen_consEnv]
        exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _)
      exact Nat.le_trans h2.1 (Nat.le_trans (PolyBound.eval_mono _ hm) (PolyBound.le_eval_comp _ _ _))
    dsimp only; rw [htp, fstNat_pairNat, sndNat_pairNat]
    exact ⟨pair_bitLen_poly_bound' h1.1 h2_bl, h1.2, h2.2⟩
  let tp := relPindTrimPair (lvl := lvl) φ Δ
  let base : RelOraclePV1Func_i lvl (ctx + 1) :=
    .comp tp (Fin.cases fBase (Fin.cases (.zero (ctx + 1)) (fun i => .proj i)))
  let stepCall : RelOraclePV1Func_i lvl (ctx + 3) :=
    .comp fStep (Fin.cases (relPairOPV1_i (relFstOPV1_i (.proj 1)) (.proj 2))
      (Fin.cases (.proj 0) (fun i => .proj i.succ.succ.succ)))
  let hasΔ : RelOraclePV1Func_i lvl (ctx + 3) :=
    .comp (relWitnessAnyCheckOPV1_i lvl Δ)
      (Fin.cases (relSndOPV1_i (.proj 1)) (fun i => .proj i.succ.succ.succ))
  let stepRaw : RelOraclePV1Func_i lvl (ctx + 3) := relIteOPV1_i hasΔ (.proj 1) stepCall
  let step : RelOraclePV1Func_i lvl (ctx + 3) :=
    .comp tp (Fin.cases stepRaw (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
  let bd : RelOraclePV1Func_i lvl (ctx + 2) :=
    .comp (.ofRelPV1 lvl (relPolyBoundFn (ctx + 1) (relPindBdPoly φ Δ)))
      (Fin.cases (.proj 0) (fun i => .proj i.succ.succ))
  let loop : RelOraclePV1Func_i lvl (ctx + 2) := .lrn base step step bd
  change ∀ c : Nat,
    let out := evalRelOPV1_i α loop (consEnv c (consEnv wΓ ρ))
    relWitnessBoolK α (consEnv c ρ) (fstNat out) φ = true ∨
      relWitnessAnyK α ρ (sndNat out) Δ = true
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
      cases c with
      | zero =>
          have h0 : evalRelOPV1_i α loop (consEnv 0 (consEnv wΓ ρ)) =
              evalRelOPV1_i α tp
                (consEnv (evalRelOPV1_i α fBase (consEnv wΓ ρ)) (consEnv 0 (consEnv wΓ ρ))) := by
            dsimp only [loop]
            rw [evalRelOPV1_i, tailEnv_consEnv, consEnv_zero, evalLRN]
            dsimp only [base]; rw [evalRelOPV1_i]
            congr 1; funext i; cases i using Fin.cases with
            | zero => rfl
            | succ q => cases q using Fin.cases <;> rfl
          dsimp only; rw [h0]
          have ht := htrim_spec (evalRelOPV1_i α fBase (consEnv wΓ ρ)) 0
          simp only [relWitnessAnyK, Bool.or_eq_true] at hB
          rcases hB with hφ0 | hΔ0
          · rw [relWitnessBoolK_subst] at hφ0
            have hce : (fun i => evalRelTerm α ρ (relSubstOne relZeroTerm i)) = consEnv 0 ρ := by
              funext i; cases i using Fin.cases <;> rfl
            rw [hce] at hφ0
            exact Or.inl (ht.2.1 hφ0)
          · exact Or.inr (ht.2.2 hΔ0)
      | succ m =>
          have ih' := ih ((m + 1) / 2) (by omega)
          set prev := evalRelOPV1_i α loop (consEnv ((m + 1) / 2) (consEnv wΓ ρ))
          have hbd_ev : evalRelOPV1_i α bd (consEnv (m + 1) (consEnv wΓ ρ)) =
              evalRelPV1 α (relPolyBoundFn (ctx + 1) (relPindBdPoly φ Δ)) (consEnv (m + 1) ρ) := by
            dsimp only [bd]; rw [evalRelOPV1_i, evalRelOPV1_i_ofRelPV1]
            congr 1; funext i; cases i using Fin.cases <;> rfl
          have hhas : evalRelOPV1_i α hasΔ (consEnv (m + 1) (consEnv prev (consEnv wΓ ρ))) =
              if relWitnessAnyK α ρ (sndNat prev) Δ then 1 else 0 := by
            have ha : (fun j => evalRelOPV1_i α (Fin.cases (relSndOPV1_i (lvl := lvl) (.proj 1))
                (fun i => .proj (lvl := lvl) i.succ.succ.succ) j)
                (consEnv (m + 1) (consEnv prev (consEnv wΓ ρ)))) =
                consEnv (sndNat prev) ρ := by
              funext j; cases j using Fin.cases with
              | zero => simp [evalRelOPV1_i_snd, evalRelOPV1_i]
              | succ _ => rfl
            dsimp only [hasΔ]; rw [evalRelOPV1_i, ha]
            exact evalRelOPV1_i_witnessAnyCheckOPV1_i α lvl hΔ ρ (sndNat prev)
          set rawOut := if (if relWitnessAnyK α ρ (sndNat prev) Δ then 1 else 0) = 0 then
            evalRelOPV1_i α fStep (consEnv (pairNat (fstNat prev) wΓ) (consEnv (m + 1) ρ)) else prev
          have hsc : evalRelOPV1_i α stepCall (consEnv (m + 1) (consEnv prev (consEnv wΓ ρ))) =
              evalRelOPV1_i α fStep (consEnv (pairNat (fstNat prev) wΓ) (consEnv (m + 1) ρ)) := by
            dsimp only [stepCall]
            rw [evalRelOPV1_i]; congr 1; funext j; cases j using Fin.cases with
            | zero => simp [evalRelOPV1_i_pair, evalRelOPV1_i_fst, evalRelOPV1_i]
            | succ q => cases q using Fin.cases <;> rfl
          have hstep_val : evalRelOPV1_i α step (consEnv (m + 1) (consEnv prev (consEnv wΓ ρ))) =
              evalRelOPV1_i α tp (consEnv rawOut (consEnv (m + 1) (consEnv wΓ ρ))) := by
            dsimp only [step]
            rw [evalRelOPV1_i]; congr 1; funext i; cases i using Fin.cases with
            | zero =>
                rw [Fin.cases_zero, consEnv_zero]
                dsimp only [stepRaw]; rw [evalRelOPV1_i_ite, hhas, hsc]; rfl
            | succ q => cases q using Fin.cases <;> rfl
          have hstep_eq : evalRelOPV1_i α loop (consEnv (m + 1) (consEnv wΓ ρ)) =
              min (evalRelOPV1_i α tp (consEnv rawOut (consEnv (m + 1) (consEnv wΓ ρ))))
                (evalRelPV1 α (relPolyBoundFn (ctx + 1) (relPindBdPoly φ Δ)) (consEnv (m + 1) ρ)) := by
            dsimp only [loop]
            rw [evalRelOPV1_i_lrn_same_succ]
            exact congrArg₂ min hstep_val hbd_ev
          have ht := htrim_spec rawOut (m + 1)
          have hle : evalRelOPV1_i α tp (consEnv rawOut (consEnv (m + 1) (consEnv wΓ ρ))) ≤
              evalRelPV1 α (relPolyBoundFn (ctx + 1) (relPindBdPoly φ Δ)) (consEnv (m + 1) ρ) :=
            le_evalRelPV1_polyBoundFn_of_bitLen α (relPindBdPoly φ Δ) ht.1
          dsimp only; rw [hstep_eq, Nat.min_eq_left hle]
          cases hΔp : relWitnessAnyK α ρ (sndNat prev) Δ with
          | true =>
              have hraw : rawOut = prev := by simp [rawOut, hΔp]
              rw [hraw] at ht ⊢
              exact Or.inr (ht.2.2 hΔp)
          | false =>
              have hraw : rawOut = evalRelOPV1_i α fStep
                  (consEnv (pairNat (fstNat prev) wΓ) (consEnv (m + 1) ρ)) := by
                simp [rawOut, hΔp]
              rw [hraw] at ht ⊢
              have hφp : relWitnessBoolK α (consEnv ((m + 1) / 2) ρ) (fstNat prev) φ = true :=
                ih'.elim id (fun h => by rw [hΔp] at h; cases h)
              have hs := hS (m + 1) (fstNat prev) hφp
              simp only [relWitnessAnyK, relWitnessAnyK_map_rename_succ, Bool.or_eq_true] at hs
              exact hs.elim (fun h1 => Or.inl (ht.2.1 h1)) (fun h2 => Or.inr (ht.2.2 h2))

/-! ## Section 3: Buss Arbitrary-Level `Σ^b_i(α)` Witnessing (`Sⁱ₂(α) ↔ FP^{Σ^p_{i-1}(α)}`) -/

private theorem relWitnessBoolK_not_of_true (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    {φ : RelBussForm ctx} {w : Nat} (h : relWitnessBoolK α ρ w φ = true) :
    relEvalFormBool α ρ φ = true :=
  (relEvalFormBool_iff_relSat α ρ φ).mpr (relWitnessBoolK_implies_relSat α ρ w φ h)

/-- Constructive `S^{lvl+1}_2(α)` sequent witness extractor: from every `S2iProof (lvl + 1) Γ Δ`,
computes a `RelOraclePV1Func_i lvl (ctx + 1)` transformer mapping `Γ`-witnesses to `Δ`-witnesses
uniformly across all oracles `α : Oracle`. -/
def s2i_witness_extract (lvl : Nat) :
    ∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
      S2iProof (lvl + 1) Γ Δ →
      { f : RelOraclePV1Func_i lvl (ctx + 1) //
        ∀ (α : Oracle) (ρ : Fin ctx → Nat) (wΓ : Nat),
          relWitnessAllK α ρ wΓ Γ = true →
          relWitnessAnyK α ρ (evalRelOPV1_i α f (consEnv wΓ ρ)) Δ = true }
  | ctx, _, _, .ax hΓ hΔ _ =>
      ⟨relInjAnyOPV1_i hΔ (relProjAllOPV1_i hΓ), fun α ρ wΓ hall =>
        relInjAnyOPV1_i_spec α hΔ _ ρ (consEnv wΓ ρ) (relProjAllOPV1_i_spec α hΓ ρ wΓ hall)⟩
  | ctx, _, _, .basicAx (φ := φ) hax hΔ =>
      ⟨relInjAnyOPV1_i hΔ (.comp (relSigma0bWitnessFinder lvl φ) (fun i => .proj i.succ)),
        fun α ρ wΓ _ =>
        relInjAnyOPV1_i_spec α hΔ _ ρ (consEnv wΓ ρ)
          (by
            have h0 := relHierAx_isRelSigma0b hax
            have hs := relHierAx_sound α ρ hax
            simp only [evalRelOPV1_i, consEnv_succ]
            exact relWitnessBoolK_sigma0bWitnessFinder α lvl φ ρ h0 hs)⟩
  | ctx, _, _, .botL hΓ =>
      ⟨.zero (ctx + 1), fun α ρ wΓ hall => by
        have hbot := relProjAllOPV1_i_spec α (lvl := lvl) hΓ ρ wΓ hall
        cases hbot⟩
  | ctx, _, _, .topR hΔ =>
      ⟨relInjAnyOPV1_i hΔ (.zero (ctx + 1)), fun α ρ wΓ _ =>
        relInjAnyOPV1_i_spec α hΔ (.zero (ctx + 1)) ρ (consEnv wΓ ρ) rfl⟩
  | _, _, _, .weaken hΓ hΔ hΔ₁ d =>
      let ⟨f, hf⟩ := s2i_witness_extract lvl d
      let arg0 : RelOraclePV1Func_i lvl _ :=
        .comp f (Fin.cases (relRepackAllOPV1_i (lvl := lvl) _ hΓ) (fun i => .proj (lvl := lvl) i.succ))
      ⟨.comp (relRepackAnyOPV1_i lvl _ hΔ) (Fin.cases arg0 (fun i => .proj (lvl := lvl) i.succ)),
        fun α ρ wΓ hall => by
          have ha1 : (fun j => evalRelOPV1_i α (Fin.cases (relRepackAllOPV1_i (lvl := lvl) _ hΓ)
              (fun i => .proj (lvl := lvl) i.succ) j) (consEnv wΓ ρ)) =
              consEnv (evalRelOPV1_i α (relRepackAllOPV1_i (lvl := lvl) _ hΓ) (consEnv wΓ ρ)) ρ := by
            funext j; cases j using Fin.cases <;> rfl
          have ha2 : (fun j => evalRelOPV1_i α (Fin.cases arg0 (fun i => .proj (lvl := lvl) i.succ) j)
              (consEnv wΓ ρ)) =
              consEnv (evalRelOPV1_i α f (consEnv (evalRelOPV1_i α
                (relRepackAllOPV1_i (lvl := lvl) _ hΓ) (consEnv wΓ ρ)) ρ)) ρ := by
            funext j; cases j using Fin.cases with
            | zero =>
                simp only [Fin.cases_zero, arg0, evalRelOPV1_i, ha1, consEnv_zero]
            | succ _ => rfl
          simp only [evalRelOPV1_i, ha2]
          exact relRepackAnyOPV1_i_spec α lvl _ hΔ hΔ₁ ρ _
            (hf α ρ _ (relRepackAllOPV1_i_spec α (lvl := lvl) _ hΓ ρ wΓ hall))⟩
  | ctx, _, _, .eqRefl t hΔ =>
      ⟨relInjAnyOPV1_i hΔ (.zero (ctx + 1)), fun α ρ wΓ _ =>
        relInjAnyOPV1_i_spec α hΔ (.zero (ctx + 1)) ρ (consEnv wΓ ρ)
          (by simp [relWitnessBoolK])⟩
  | ctx, _, _, .eqSubst t₁ t₂ φ _ =>
      ⟨relPairOPV1_i (relFstOPV1_i (relSndOPV1_i (.proj 0))) (.zero (ctx + 1)),
        fun α ρ wΓ hall => by
          simp only [relWitnessAllK, relWitnessBoolK, decide_eq_true_eq, Bool.and_eq_true] at hall
          have heq : evalRelTerm α ρ t₁ = evalRelTerm α ρ t₂ := hall.1
          have hφ1 := hall.2.1
          simp only [evalRelOPV1_i_pair, evalRelOPV1_i_fst, evalRelOPV1_i_snd, evalRelOPV1_i,
            consEnv_zero, relWitnessAnyK, fstNat_pairNat, Bool.or_eq_true]
          left
          rw [relWitnessBoolK_subst] at hφ1 ⊢
          have hfn : (fun i => evalRelTerm α ρ (relSubstOne t₁ i)) =
              (fun i => evalRelTerm α ρ (relSubstOne t₂ i)) := by
            funext i; cases i using Fin.cases with
            | zero => exact heq
            | succ _ => rfl
          rwa [← hfn]⟩
  | _, _, _, .negL _ d =>
      let ⟨f, hf⟩ := s2i_witness_extract lvl d
      ⟨relSndOPV1_i (.comp f (Fin.cases (relSndOPV1_i (.proj 0)) (fun i => .proj i.succ))),
        fun α ρ wΓ hall => by
          simp only [relWitnessAllK, relWitnessBoolK, Bool.and_eq_true, Bool.not_eq_true'] at hall
          have hout := hf α ρ (sndNat wΓ) hall.2
          simp only [relWitnessAnyK, Bool.or_eq_true] at hout
          simp only [evalRelOPV1_i_snd, evalRelOPV1_i_comp_snd_shift]
          rcases hout with hφ | hΔ
          · exact False.elim ((relEvalFormBool_eq_false_iff_not_sat α ρ _).mp hall.1
              (relWitnessBoolK_implies_relSat α ρ _ _ hφ))
          · exact hΔ⟩
  | ctx, _, _, .negR (φ := φ) hlo d =>
      let ⟨f, hf⟩ := s2i_witness_extract lvl d
      let dec := RelOraclePV1Func_i.comp (relLowerKbDecider lvl φ) (fun i => .proj i.succ)
      let wφ := RelOraclePV1Func_i.comp (relLowerKbWitnessFinder lvl φ) (fun i => .proj i.succ)
      let call := RelOraclePV1Func_i.comp f
        (Fin.cases (relPairOPV1_i wφ (.proj 0)) (fun i => .proj i.succ))
      ⟨relIteOPV1_i dec (relPairOPV1_i (.zero (ctx + 1)) call)
          (relPairOPV1_i (.zero (ctx + 1)) (.zero (ctx + 1))),
        fun α ρ wΓ hall => by
          have hdec : evalRelOPV1_i α dec (consEnv wΓ ρ) =
              if relEvalFormBool α ρ φ then 1 else 0 := by
            simp only [dec, evalRelOPV1_i, consEnv_succ]
            exact (relOracleCheckers_correct α lvl).2.2.1 φ ρ hlo
          simp only [evalRelOPV1_i_ite, hdec]
          cases hb : relEvalFormBool α ρ φ with
          | false =>
              simp only [↓reduceIte, evalRelOPV1_i_pair, relWitnessAnyK, relWitnessBoolK, hb,
                Bool.not_false, Bool.true_or]
          | true =>
              simp only [↓reduceIte, Nat.one_ne_zero, evalRelOPV1_i_pair, relWitnessAnyK,
                sndNat_pairNat, Bool.or_eq_true]
              right
              have hwφ : relWitnessBoolK α ρ (evalRelOPV1_i α wφ (consEnv wΓ ρ)) φ = true := by
                simp only [wφ, evalRelOPV1_i, consEnv_succ]
                exact relWitnessBoolK_lowerKbWitnessFinder α lvl φ ρ hlo
                  ((relEvalFormBool_iff_relSat α ρ φ).mp hb)
              have ha : (fun j => evalRelOPV1_i α (Fin.cases (relPairOPV1_i wφ (.proj 0))
                  (fun i => .proj i.succ) j) (consEnv wΓ ρ)) =
                  consEnv (pairNat (evalRelOPV1_i α wφ (consEnv wΓ ρ)) wΓ) ρ := by
                funext j; cases j using Fin.cases with
                | zero => simp [evalRelOPV1_i_pair, evalRelOPV1_i]
                | succ _ => rfl
              simp only [call, evalRelOPV1_i, ha]
              exact hf α ρ _ (by simp [relWitnessAllK, hwφ, hall])⟩
  | ctx, _, _, .conjL d =>
      let ⟨f, hf⟩ := s2i_witness_extract lvl d
      let w' : RelOraclePV1Func_i lvl (ctx + 1) :=
        relPairOPV1_i (relFstOPV1_i (relFstOPV1_i (.proj 0)))
          (relPairOPV1_i (relSndOPV1_i (relFstOPV1_i (.proj 0))) (relSndOPV1_i (.proj 0)))
      ⟨.comp f (Fin.cases w' (fun i => .proj i.succ)), fun α ρ wΓ hall => by
        simp only [relWitnessAllK, relWitnessBoolK, Bool.and_eq_true] at hall
        have ha : (fun j => evalRelOPV1_i α (Fin.cases w' (fun i => .proj i.succ) j)
            (consEnv wΓ ρ)) =
            consEnv (pairNat (fstNat (fstNat wΓ)) (pairNat (sndNat (fstNat wΓ)) (sndNat wΓ)))
              ρ := by
          funext j; cases j using Fin.cases with
          | zero => simp [w', evalRelOPV1_i_pair, evalRelOPV1_i_fst, evalRelOPV1_i_snd,
              evalRelOPV1_i]
          | succ _ => rfl
        simp only [evalRelOPV1_i, ha]
        exact hf α ρ _ (by simp [relWitnessAllK, hall.1.1, hall.1.2, hall.2])⟩
  | _, _, _, .conjR (Δ := Δ) hΔ d₁ d₂ =>
      let ⟨f₁, hf₁⟩ := s2i_witness_extract lvl d₁
      let ⟨f₂, hf₂⟩ := s2i_witness_extract lvl d₂
      let dSel := relSelectAnyOPV1_i Δ (fun i => .proj i.succ)
        (relSndOPV1_i f₁) (relSndOPV1_i f₂)
      ⟨relPairOPV1_i (relPairOPV1_i (relFstOPV1_i f₁) (relFstOPV1_i f₂)) dSel,
        fun α ρ wΓ hall => by
          have h1 := hf₁ α ρ wΓ hall; have h2 := hf₂ α ρ wΓ hall
          simp only [relWitnessAnyK, Bool.or_eq_true] at h1 h2
          simp only [evalRelOPV1_i_pair, relWitnessAnyK, relWitnessBoolK, fstNat_pairNat,
            sndNat_pairNat, Bool.or_eq_true, Bool.and_eq_true]
          rcases h1 with hφ | hΔ1
          · rcases h2 with hψ | hΔ2
            · exact Or.inl ⟨by simpa only [evalRelOPV1_i_fst] using hφ,
                by simpa only [evalRelOPV1_i_fst] using hψ⟩
            · exact Or.inr (evalRelOPV1_i_selectAny_shift α hΔ (relSndOPV1_i f₁)
                (relSndOPV1_i f₂) ρ wΓ (Or.inr (by simpa only [evalRelOPV1_i_snd] using hΔ2)))
          · exact Or.inr (evalRelOPV1_i_selectAny_shift α hΔ (relSndOPV1_i f₁)
              (relSndOPV1_i f₂) ρ wΓ (Or.inl (by simpa only [evalRelOPV1_i_snd] using hΔ1)))⟩
  | ctx, _, _, .disjL (φ := φ) hφ _ d₁ d₂ =>
      let ⟨f₁, hf₁⟩ := s2i_witness_extract lvl d₁
      let ⟨f₂, hf₂⟩ := s2i_witness_extract lvl d₂
      let chk : RelOraclePV1Func_i lvl (ctx + 1) :=
        .comp (relWitnessCheckOPV1_i lvl φ)
          (Fin.cases (relFstOPV1_i (relFstOPV1_i (.proj 0))) (fun i => .proj i.succ))
      let w₁ : RelOraclePV1Func_i lvl (ctx + 1) :=
        relPairOPV1_i (relFstOPV1_i (relFstOPV1_i (.proj 0))) (relSndOPV1_i (.proj 0))
      let w₂ : RelOraclePV1Func_i lvl (ctx + 1) :=
        relPairOPV1_i (relSndOPV1_i (relFstOPV1_i (.proj 0))) (relSndOPV1_i (.proj 0))
      ⟨relIteOPV1_i chk (.comp f₁ (Fin.cases w₁ (fun i => .proj i.succ)))
          (.comp f₂ (Fin.cases w₂ (fun i => .proj i.succ))),
        fun α ρ wΓ hall => by
          simp only [relWitnessAllK, relWitnessBoolK, Bool.and_eq_true, Bool.or_eq_true] at hall
          have hchk : evalRelOPV1_i α chk (consEnv wΓ ρ) =
              if relWitnessBoolK α ρ (fstNat (fstNat wΓ)) φ then 1 else 0 := by
            have ha : (fun j => evalRelOPV1_i α (lvl := lvl)
                (Fin.cases (relFstOPV1_i (relFstOPV1_i (.proj 0)))
                  (fun i => .proj i.succ) j) (consEnv wΓ ρ)) =
                consEnv (fstNat (fstNat wΓ)) ρ := by
              funext j; cases j using Fin.cases <;> simp [evalRelOPV1_i_fst, evalRelOPV1_i]
            simp only [chk, evalRelOPV1_i, ha]
            exact (relOracleCheckers_correct α lvl).2.2.2 φ ρ _ hφ
          simp only [evalRelOPV1_i_ite, hchk]
          cases hb : relWitnessBoolK α ρ (fstNat (fstNat wΓ)) φ with
          | true =>
              simp only [↓reduceIte, Nat.one_ne_zero]
              have ha : (fun j => evalRelOPV1_i α (Fin.cases w₁ (fun i => .proj i.succ) j)
                  (consEnv wΓ ρ)) =
                  consEnv (pairNat (fstNat (fstNat wΓ)) (sndNat wΓ)) ρ := by
                funext j; cases j using Fin.cases with
                | zero => simp [w₁, evalRelOPV1_i_pair, evalRelOPV1_i_fst, evalRelOPV1_i_snd,
                    evalRelOPV1_i]
                | succ _ => rfl
              simp only [evalRelOPV1_i, ha]; exact hf₁ α ρ _ (by simp [relWitnessAllK, hb, hall.2])
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hψ : relWitnessBoolK α ρ (sndNat (fstNat wΓ)) _ = true :=
                hall.1.elim (fun h => by rw [hb] at h; cases h) id
              have ha : (fun j => evalRelOPV1_i α (Fin.cases w₂ (fun i => .proj i.succ) j)
                  (consEnv wΓ ρ)) =
                  consEnv (pairNat (sndNat (fstNat wΓ)) (sndNat wΓ)) ρ := by
                funext j; cases j using Fin.cases with
                | zero => simp [w₂, evalRelOPV1_i_pair, evalRelOPV1_i_fst, evalRelOPV1_i_snd,
                    evalRelOPV1_i]
                | succ _ => rfl
              simp only [evalRelOPV1_i, ha]; exact hf₂ α ρ _ (by simp [relWitnessAllK, hψ, hall.2])⟩
  | _, _, _, .disjR d =>
      let ⟨f, hf⟩ := s2i_witness_extract lvl d
      ⟨relPairOPV1_i (relPairOPV1_i (relFstOPV1_i f) (relFstOPV1_i (relSndOPV1_i f)))
          (relSndOPV1_i (relSndOPV1_i f)),
        fun α ρ wΓ hall => by
          have hout := hf α ρ wΓ hall
          simp only [relWitnessAnyK, Bool.or_eq_true] at hout
          simp only [evalRelOPV1_i_pair, evalRelOPV1_i_fst, evalRelOPV1_i_snd, relWitnessAnyK,
            relWitnessBoolK, fstNat_pairNat, sndNat_pairNat, Bool.or_eq_true]
          rcases hout with h1 | (h2 | h3)
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr h2)
          · exact Or.inr h3⟩
  | _, _, _, .implL (φ := φ) hlo d₁ d₂ =>
      let ⟨f₁, hf₁⟩ := s2i_witness_extract lvl d₁
      let ⟨f₂, hf₂⟩ := s2i_witness_extract lvl d₂
      let dec := RelOraclePV1Func_i.comp (relLowerKbDecider lvl φ) (fun i => .proj i.succ)
      let c₁ := relSndOPV1_i (.comp f₁ (Fin.cases (relSndOPV1_i (.proj 0)) (fun i => .proj i.succ)))
      let c₂ := RelOraclePV1Func_i.comp f₂ (Fin.cases
        (relPairOPV1_i (relFstOPV1_i (.proj 0)) (relSndOPV1_i (.proj 0))) (fun i => .proj i.succ))
      ⟨relIteOPV1_i dec c₂ c₁, fun α ρ wΓ hall => by
        simp only [relWitnessAllK, relWitnessBoolK, Bool.and_eq_true, Bool.or_eq_true,
          Bool.not_eq_true'] at hall
        have hdec : evalRelOPV1_i α dec (consEnv wΓ ρ) =
            if relEvalFormBool α ρ φ then 1 else 0 := by
          simp only [dec, evalRelOPV1_i, consEnv_succ]
          exact (relOracleCheckers_correct α lvl).2.2.1 φ ρ hlo
        simp only [evalRelOPV1_i_ite, hdec]
        cases hb : relEvalFormBool α ρ φ with
        | true =>
            simp only [↓reduceIte, Nat.one_ne_zero]
            have hψ : relWitnessBoolK α ρ (fstNat wΓ) _ = true :=
              hall.1.elim (fun hf => by rw [hb] at hf; cases hf) id
            have ha : (fun j => evalRelOPV1_i α (lvl := lvl) (Fin.cases
                (relPairOPV1_i (relFstOPV1_i (.proj 0)) (relSndOPV1_i (.proj 0)))
                (fun i => .proj i.succ) j) (consEnv wΓ ρ)) =
                consEnv (pairNat (fstNat wΓ) (sndNat wΓ)) ρ := by
              funext j; cases j using Fin.cases with
              | zero => simp [evalRelOPV1_i_pair, evalRelOPV1_i_fst, evalRelOPV1_i_snd,
                  evalRelOPV1_i]
              | succ _ => rfl
            simp only [c₂, evalRelOPV1_i, ha]
            exact hf₂ α ρ _ (by simp [relWitnessAllK, hψ, hall.2])
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have h1 := hf₁ α ρ (sndNat wΓ) hall.2
            simp only [relWitnessAnyK, Bool.or_eq_true] at h1
            simp only [c₁, evalRelOPV1_i_snd, evalRelOPV1_i_comp_snd_shift]
            rcases h1 with hφ | hΔ
            · exact False.elim ((relEvalFormBool_eq_false_iff_not_sat α ρ φ).mp hb
                (relWitnessBoolK_implies_relSat α ρ _ φ hφ))
            · exact hΔ⟩
  | ctx, _, _, .implR (φ := φ) hlo d =>
      let ⟨f, hf⟩ := s2i_witness_extract lvl d
      let dec := RelOraclePV1Func_i.comp (relLowerKbDecider lvl φ) (fun i => .proj i.succ)
      let wφ := RelOraclePV1Func_i.comp (relLowerKbWitnessFinder lvl φ) (fun i => .proj i.succ)
      let call := RelOraclePV1Func_i.comp f
        (Fin.cases (relPairOPV1_i wφ (.proj 0)) (fun i => .proj i.succ))
      ⟨relIteOPV1_i dec call (relPairOPV1_i (.zero (ctx + 1)) (.zero (ctx + 1))),
        fun α ρ wΓ hall => by
          have hdec : evalRelOPV1_i α dec (consEnv wΓ ρ) =
              if relEvalFormBool α ρ φ then 1 else 0 := by
            simp only [dec, evalRelOPV1_i, consEnv_succ]
            exact (relOracleCheckers_correct α lvl).2.2.1 φ ρ hlo
          simp only [evalRelOPV1_i_ite, hdec]
          cases hb : relEvalFormBool α ρ φ with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, evalRelOPV1_i_pair, relWitnessAnyK,
                relWitnessBoolK, hb, Bool.not_false, Bool.true_or]
          | true =>
              simp only [↓reduceIte, Nat.one_ne_zero]
              have hwφ : relWitnessBoolK α ρ (evalRelOPV1_i α wφ (consEnv wΓ ρ)) φ = true := by
                simp only [wφ, evalRelOPV1_i, consEnv_succ]
                exact relWitnessBoolK_lowerKbWitnessFinder α lvl φ ρ hlo
                  ((relEvalFormBool_iff_relSat α ρ φ).mp hb)
              have ha : (fun j => evalRelOPV1_i α (Fin.cases (relPairOPV1_i wφ (.proj 0))
                  (fun i => .proj i.succ) j) (consEnv wΓ ρ)) =
                  consEnv (pairNat (evalRelOPV1_i α wφ (consEnv wΓ ρ)) wΓ) ρ := by
                funext j; cases j using Fin.cases with
                | zero => simp [evalRelOPV1_i_pair, evalRelOPV1_i]
                | succ _ => rfl
              have hout := hf α ρ (pairNat (evalRelOPV1_i α wφ (consEnv wΓ ρ)) wΓ)
                (by simp only [relWitnessAllK, fstNat_pairNat, sndNat_pairNat, hwφ, hall,
                  Bool.and_self])
              simp only [call, evalRelOPV1_i, ha]
              simp only [relWitnessAnyK, relWitnessBoolK, Bool.or_eq_true] at hout ⊢
              exact hout.elim (fun hψ => Or.inl (Or.inr hψ)) Or.inr⟩
  | _, _, _, .cut A hA d₁ d₂ =>
      let ⟨f₁, hf₁⟩ := s2i_witness_extract lvl d₁
      let ⟨f₂, hf₂⟩ := s2i_witness_extract lvl d₂
      let chkA := RelOraclePV1Func_i.comp (relWitnessCheckOPV1_i lvl A)
        (Fin.cases (relFstOPV1_i f₁) (fun i => .proj i.succ))
      let call₂ := RelOraclePV1Func_i.comp f₂
        (Fin.cases (relPairOPV1_i (relFstOPV1_i f₁) (.proj 0)) (fun i => .proj i.succ))
      ⟨relIteOPV1_i chkA call₂ (relSndOPV1_i f₁), fun α ρ wΓ hall => by
        have h1 := hf₁ α ρ wΓ hall
        simp only [relWitnessAnyK, Bool.or_eq_true] at h1
        have hchk : evalRelOPV1_i α chkA (consEnv wΓ ρ) =
            if relWitnessBoolK α ρ (fstNat (evalRelOPV1_i α f₁ (consEnv wΓ ρ))) A then 1 else 0 := by
          have ha : (fun j => evalRelOPV1_i α (Fin.cases (relFstOPV1_i f₁)
              (fun i => .proj i.succ) j) (consEnv wΓ ρ)) =
              consEnv (fstNat (evalRelOPV1_i α f₁ (consEnv wΓ ρ))) ρ := by
            funext j; cases j using Fin.cases <;> simp [evalRelOPV1_i_fst, evalRelOPV1_i]
          simp only [chkA, evalRelOPV1_i, ha]
          exact (relOracleCheckers_correct α lvl).2.2.2 A ρ _ hA
        simp only [evalRelOPV1_i_ite, hchk]
        cases hb : relWitnessBoolK α ρ (fstNat (evalRelOPV1_i α f₁ (consEnv wΓ ρ))) A with
        | true =>
            simp only [↓reduceIte, Nat.one_ne_zero]
            have ha : (fun j => evalRelOPV1_i α (Fin.cases (relPairOPV1_i (relFstOPV1_i f₁)
                (.proj 0)) (fun i => .proj i.succ) j) (consEnv wΓ ρ)) =
                consEnv (pairNat (fstNat (evalRelOPV1_i α f₁ (consEnv wΓ ρ))) wΓ) ρ := by
              funext j; cases j using Fin.cases with
              | zero => simp [evalRelOPV1_i_pair, evalRelOPV1_i_fst, evalRelOPV1_i]
              | succ _ => rfl
            simp only [call₂, evalRelOPV1_i, ha]
            exact hf₂ α ρ _ (by simp [relWitnessAllK, hb, hall])
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, evalRelOPV1_i_snd]
            exact h1.elim (fun h => by rw [hb] at h; cases h) id⟩
  | ctx, _, _, .exBL _ d =>
      let ⟨f, hf⟩ := s2i_witness_extract lvl d
      let yFn : RelOraclePV1Func_i lvl (ctx + 1) := relFstOPV1_i (relFstOPV1_i (.proj 0))
      let w' : RelOraclePV1Func_i lvl (ctx + 1) :=
        relPairOPV1_i (.zero (ctx + 1))
          (relPairOPV1_i (relSndOPV1_i (relFstOPV1_i (.proj 0))) (relSndOPV1_i (.proj 0)))
      ⟨.comp f (Fin.cases w' (Fin.cases yFn (fun i => .proj i.succ))), fun α ρ wΓ hall => by
        simp only [relWitnessAllK, relWitnessBoolK, Bool.and_eq_true, decide_eq_true_eq] at hall
        have ha : (fun j => evalRelOPV1_i α (Fin.cases w' (Fin.cases yFn
            (fun i => .proj i.succ)) j) (consEnv wΓ ρ)) =
            consEnv (pairNat 0 (pairNat (sndNat (fstNat wΓ)) (sndNat wΓ)))
              (consEnv (fstNat (fstNat wΓ)) ρ) := by
          funext j; cases j using Fin.cases with
          | zero => simp [w', evalRelOPV1_i_pair, evalRelOPV1_i_fst, evalRelOPV1_i_snd,
              evalRelOPV1_i]
          | succ q => cases q using Fin.cases with
            | zero => simp only [Fin.cases_succ, Fin.cases_zero, yFn, evalRelOPV1_i_fst,
                evalRelOPV1_i, consEnv_zero]; rfl
            | succ _ => rfl
        have hout := hf α (consEnv (fstNat (fstNat wΓ)) ρ)
          (pairNat 0 (pairNat (sndNat (fstNat wΓ)) (sndNat wΓ))) (by
            simp only [relWitnessAllK, relWitnessBoolK, fstNat_pairNat, sndNat_pairNat,
              relWitnessAllK_map_rename_succ, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨?_, hall.1.2, hall.2⟩
            simpa only [evalRelTerm, evalRelTerm_rename, consEnv_zero, consEnv_succ] using hall.1.1)
        rw [relWitnessAnyK_map_rename_succ] at hout
        simpa only [evalRelOPV1_i, ha] using hout⟩
  | _, _, _, .exBR (Δ := Δ) u _ hΔ d₁ d₂ =>
      let ⟨f₁, hf₁⟩ := s2i_witness_extract lvl d₁
      let ⟨f₂, hf₂⟩ := s2i_witness_extract lvl d₂
      let uFn := RelOraclePV1Func_i.comp (.ofRelPV1 lvl u.toFunc) (fun i => .proj i.succ)
      let dSel := relSelectAnyOPV1_i Δ (fun i => .proj i.succ) (relSndOPV1_i f₁) (relSndOPV1_i f₂)
      ⟨relPairOPV1_i (relPairOPV1_i uFn (relFstOPV1_i f₂)) dSel, fun α ρ wΓ hall => by
        have h1 := hf₁ α ρ wΓ hall; have h2 := hf₂ α ρ wΓ hall
        simp only [relWitnessAnyK, relWitnessBoolK, Bool.or_eq_true, decide_eq_true_eq] at h1 h2
        simp only [evalRelOPV1_i_pair, relWitnessAnyK, relWitnessBoolK, fstNat_pairNat,
          sndNat_pairNat, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, uFn,
          evalRelOPV1_i, evalRelOPV1_i_ofRelPV1, consEnv_succ, evalRelPV1_termToFunc]
        rcases h1 with hle | hΔ1
        · rcases h2 with hφ | hΔ2
          · left; refine ⟨hle, ?_⟩
            rw [relWitnessBoolK_subst] at hφ
            have hce : (fun i => evalRelTerm α ρ (relSubstOne u i)) =
                consEnv (evalRelTerm α ρ u) ρ := by
              funext i; cases i using Fin.cases <;> rfl
            rw [hce] at hφ
            simpa only [evalRelOPV1_i_fst] using hφ
          · exact Or.inr (evalRelOPV1_i_selectAny_shift α hΔ (relSndOPV1_i f₁)
              (relSndOPV1_i f₂) ρ wΓ (Or.inr (by simpa only [evalRelOPV1_i_snd] using hΔ2)))
        · exact Or.inr (evalRelOPV1_i_selectAny_shift α hΔ (relSndOPV1_i f₁)
            (relSndOPV1_i f₂) ρ wΓ (Or.inl (by simpa only [evalRelOPV1_i_snd] using hΔ1)))⟩
  | ctx, _, _, .allBL (t := t) (φ := φ) u _ hp _ d₁ d₂ =>
      let ⟨f₁, hf₁⟩ := s2i_witness_extract lvl d₁
      let ⟨f₂, hf₂⟩ := s2i_witness_extract lvl d₂
      let uFn := RelOraclePV1Func_i.comp (.ofRelPV1 lvl u.toFunc) (fun i => .proj i.succ)
      let wφ := RelOraclePV1Func_i.comp (relPiKbWitnessFinder lvl φ)
        (Fin.cases uFn (fun i => .proj i.succ))
      let c₁ := relSndOPV1_i (.comp f₁ (Fin.cases (relSndOPV1_i (.proj 0)) (fun i => .proj i.succ)))
      let c₂ := RelOraclePV1Func_i.comp f₂
        (Fin.cases (relPairOPV1_i wφ (relSndOPV1_i (.proj 0))) (fun i => .proj i.succ))
      let chkLe := RelOraclePV1Func_i.comp .leB
        (vec2 uFn (.comp (.ofRelPV1 lvl t.toFunc) (fun i => .proj i.succ)))
      ⟨relIteOPV1_i chkLe c₂ c₁, fun α ρ wΓ hall => by
        have hp' : IsRelPiKb lvl φ = true := by simpa only [Nat.add_sub_cancel] using hp
        simp only [relWitnessAllK, relWitnessBoolK, Bool.and_eq_true] at hall
        have hle_ev : evalRelOPV1_i α chkLe (consEnv wΓ ρ) =
            if evalRelTerm α ρ u ≤ evalRelTerm α ρ t then 1 else 0 := by
          simp only [chkLe, uFn, evalRelOPV1_i, evalRelOPV1_i_ofRelPV1, vec2_zero, vec2_one,
            consEnv_succ, evalRelPV1_termToFunc]
        simp only [evalRelOPV1_i_ite, hle_ev]
        by_cases hle : evalRelTerm α ρ u ≤ evalRelTerm α ρ t
        · simp only [hle, ↓reduceIte, Nat.one_ne_zero]
          have hsat_u : RelSat α (consEnv (evalRelTerm α ρ u) ρ) φ :=
            ((relEvalFormBool_iff_relSat α ρ (.allB t φ)).mp hall.1) (evalRelTerm α ρ u) hle
          have hwφ_ev : evalRelOPV1_i α wφ (consEnv wΓ ρ) =
              evalRelOPV1_i α (relPiKbWitnessFinder lvl φ) (consEnv (evalRelTerm α ρ u) ρ) := by
            simp only [wφ, evalRelOPV1_i]; congr 1; funext j; cases j using Fin.cases with
            | zero => simp [uFn, evalRelOPV1_i, evalRelOPV1_i_ofRelPV1, evalRelPV1_termToFunc]
            | succ _ => rfl
          have hwφ_ok : relWitnessBoolK α ρ (evalRelOPV1_i α wφ (consEnv wΓ ρ))
              (φ.subst (relSubstOne u)) = true := by
            rw [hwφ_ev, relWitnessBoolK_subst]
            have hce : (fun i => evalRelTerm α ρ (relSubstOne u i)) =
                consEnv (evalRelTerm α ρ u) ρ := by
              funext i; cases i using Fin.cases <;> rfl
            rw [hce]; exact relWitnessBoolK_piKbWitnessFinder α lvl φ _ hp' hsat_u
          have ha : (fun j => evalRelOPV1_i α (Fin.cases (relPairOPV1_i wφ
              (relSndOPV1_i (.proj 0))) (fun i => .proj i.succ) j) (consEnv wΓ ρ)) =
              consEnv (pairNat (evalRelOPV1_i α wφ (consEnv wΓ ρ)) (sndNat wΓ)) ρ := by
            funext j; cases j using Fin.cases with
            | zero => simp [evalRelOPV1_i_pair, evalRelOPV1_i_snd, evalRelOPV1_i]
            | succ _ => rfl
          simp only [c₂, evalRelOPV1_i, ha]
          exact hf₂ α ρ _ (by simp [relWitnessAllK, hwφ_ok, hall.2])
        · simp only [hle, ↓reduceIte]
          have h1 := hf₁ α ρ (sndNat wΓ) hall.2
          simp only [relWitnessAnyK, relWitnessBoolK, Bool.or_eq_true, decide_eq_true_eq] at h1
          simp only [c₁, evalRelOPV1_i_snd, evalRelOPV1_i_comp_snd_shift]
          exact h1.elim (fun h => False.elim (hle h)) id⟩
  | ctx, _, _, .allBR (t := t) (φ := φ) h2 hp _ d =>
      let ⟨f, hf⟩ := s2i_witness_extract lvl d
      match lvl, h2, hp, f, hf with
      | 0, h2, _, _, _ => False.elim (by omega)
      | j + 1, _, hp, f, hf =>
          let exCounter : RelBussForm ctx := .exB t (relDualNegK φ)
          let dec := RelOraclePV1Func_i.comp (relPiKbDecider (j + 1) (.allB t φ))
            (fun i => .proj i.succ)
          let yvFn : RelOraclePV1Func_i (j + 1) (ctx + 1) :=
            .comp (relBinSearchMax_i (.ofRelPV1 (j + 1)
                (relPolyBoundFn ctx (relWitBoundPoly2 exCounter)))
              (relWitnessCheckOPV1_i j exCounter)) (fun i => .proj i.succ)
          let yFn := relFstOPV1_i yvFn
          let call := relSndOPV1_i (.comp f (Fin.cases (relPairOPV1_i (.zero (ctx + 1)) (.proj 0))
            (Fin.cases yFn (fun i => .proj i.succ))))
          ⟨relIteOPV1_i dec (relPairOPV1_i (.zero (ctx + 1)) (.zero (ctx + 1)))
              (relPairOPV1_i (.zero (ctx + 1)) call),
            fun α ρ wΓ hall => by
              have hp' : IsRelPiKb (j + 1) φ = true := by
                simpa only [Nat.add_sub_cancel] using hp
              have hallP : IsRelPiKb (j + 1) (.allB t φ) = true := by
                rw [isRelPiKb_allB_succ_eq]; exact hp'
              have hex_s : IsRelSigmaKb (j + 1) exCounter = true := by
                rw [isRelSigmaKb_exB_succ_eq]
                exact isRelSigmaKb_relDualNegK hp'
              have hdec : evalRelOPV1_i α dec (consEnv wΓ ρ) =
                  if relEvalFormBool α ρ (.allB t φ) then 1 else 0 := by
                simp only [dec, evalRelOPV1_i, consEnv_succ]
                exact (relOracleCheckers_correct α (j + 1)).2.1 (.allB t φ) ρ hallP
              simp only [evalRelOPV1_i_ite, hdec]
              cases hb : relEvalFormBool α ρ (.allB t φ) with
              | true =>
                  simp only [↓reduceIte, Nat.one_ne_zero, evalRelOPV1_i_pair, relWitnessAnyK,
                    relWitnessBoolK, hb, Bool.true_or]
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, evalRelOPV1_i_pair, relWitnessAnyK,
                    sndNat_pairNat, Bool.or_eq_true]
                  right
                  have hnot : ¬ RelSat α ρ (.allB t φ) :=
                    (relEvalFormBool_eq_false_iff_not_sat α ρ _).mp hb
                  have hsat_ex : RelSat α ρ exCounter :=
                    (relSat_relDualNegK_iff α ρ (.allB t φ)).mpr hnot
                  obtain ⟨w0, hw0_lt, hw0_ok⟩ := relSat_implies_bounded_witnessBoolK α exCounter ρ hsat_ex
                  have hex_bs : ∃ p ≤ evalRelOPV1_i α (.ofRelPV1 (j + 1)
                      (relPolyBoundFn ctx (relWitBoundPoly2 exCounter))) ρ,
                      evalRelOPV1_i α (relWitnessCheckOPV1_i j exCounter) (consEnv p ρ) ≠ 0 := by
                    refine ⟨w0, Nat.le_trans (Nat.le_of_lt hw0_lt) ?_, ?_⟩
                    · simp only [evalRelOPV1_i_ofRelPV1]
                      exact two_pow_le_evalRelPV1_polyBoundFn α ctx (relWitBoundPoly2 exCounter) ρ
                    · rw [(relOracleCheckers_correct α j).2.2.2 exCounter ρ w0 hex_s, hw0_ok]
                      exact Nat.one_ne_zero
                  have hmax := (evalRelOPV1_i_binSearchMax_i α _ _ ρ hex_bs).2.1
                  rw [(relOracleCheckers_correct α j).2.2.2 exCounter ρ _ hex_s] at hmax
                  have hyv_ok : relWitnessBoolK α ρ (evalRelOPV1_i α yvFn (consEnv wΓ ρ))
                      exCounter = true := by
                    have hyveq : evalRelOPV1_i α yvFn (consEnv wΓ ρ) =
                        evalRelOPV1_i α (relBinSearchMax_i (.ofRelPV1 (j + 1)
                          (relPolyBoundFn ctx (relWitBoundPoly2 exCounter)))
                          (relWitnessCheckOPV1_i j exCounter)) ρ := by
                      simp only [yvFn, evalRelOPV1_i, consEnv_succ]
                    rw [hyveq]
                    cases hbv : relWitnessBoolK α ρ _ exCounter with
                    | true => rfl
                    | false => rw [hbv] at hmax; exact False.elim (hmax rfl)
                  simp only [exCounter, relWitnessBoolK, Bool.and_eq_true, decide_eq_true_eq] at hyv_ok
                  set y0 := fstNat (evalRelOPV1_i α yvFn (consEnv wΓ ρ))
                  have hny0 : ¬ RelSat α (consEnv y0 ρ) φ :=
                    (relSat_relDualNegK_iff α (consEnv y0 ρ) φ).mp
                      (relWitnessBoolK_implies_relSat α _ _ _ hyv_ok.2)
                  have ha : (fun q => evalRelOPV1_i α (Fin.cases (relPairOPV1_i (.zero (ctx + 1))
                      (.proj 0)) (Fin.cases yFn (fun i => .proj i.succ)) q) (consEnv wΓ ρ)) =
                      consEnv (pairNat 0 wΓ) (consEnv y0 ρ) := by
                    funext q; cases q using Fin.cases with
                    | zero => simp [evalRelOPV1_i_pair, evalRelOPV1_i]
                    | succ r => cases r using Fin.cases with
                      | zero =>
                          simp only [Fin.cases_succ, Fin.cases_zero, yFn, evalRelOPV1_i_fst, y0]
                          rfl
                      | succ _ => rfl
                  have hout := hf α (consEnv y0 ρ) (pairNat 0 wΓ) (by
                    simp only [relWitnessAllK, relWitnessBoolK, fstNat_pairNat, sndNat_pairNat,
                      relWitnessAllK_map_rename_succ, Bool.and_eq_true, decide_eq_true_eq]
                    refine ⟨?_, hall⟩
                    simpa only [evalRelTerm, evalRelTerm_rename, consEnv_zero, consEnv_succ] using
                      hyv_ok.1)
                  simp only [relWitnessAnyK, relWitnessAnyK_map_rename_succ, Bool.or_eq_true] at hout
                  simp only [call, evalRelOPV1_i_snd, evalRelOPV1_i, ha]
                  exact hout.elim (fun hφ => False.elim (hny0
                    (relWitnessBoolK_implies_relSat α _ _ φ hφ))) id⟩
  | ctx, _, _, .exSharpL (t := t) d =>
      let ⟨f, hf⟩ := s2i_witness_extract lvl d
      let yFn : RelOraclePV1Func_i lvl (ctx + 1) := relFstOPV1_i (relFstOPV1_i (.proj 0))
      let w' : RelOraclePV1Func_i lvl (ctx + 1) :=
        relPairOPV1_i (.zero (ctx + 1))
          (relPairOPV1_i (relSndOPV1_i (relFstOPV1_i (.proj 0))) (relSndOPV1_i (.proj 0)))
      ⟨.comp f (Fin.cases w' (Fin.cases yFn (fun i => .proj i.succ))), fun α ρ wΓ hall => by
        simp only [relWitnessAllK, relWitnessBoolK, Bool.and_eq_true, decide_eq_true_eq] at hall
        have ha : (fun j => evalRelOPV1_i α (Fin.cases w' (Fin.cases yFn
            (fun i => .proj i.succ)) j) (consEnv wΓ ρ)) =
            consEnv (pairNat 0 (pairNat (sndNat (fstNat wΓ)) (sndNat wΓ)))
              (consEnv (fstNat (fstNat wΓ)) ρ) := by
          funext j; cases j using Fin.cases with
          | zero => simp [w', evalRelOPV1_i_pair, evalRelOPV1_i_fst, evalRelOPV1_i_snd,
              evalRelOPV1_i]
          | succ q => cases q using Fin.cases with
            | zero => simp only [Fin.cases_succ, Fin.cases_zero, yFn, evalRelOPV1_i_fst,
                evalRelOPV1_i, consEnv_zero]; rfl
            | succ _ => rfl
        have hout := hf α (consEnv (fstNat (fstNat wΓ)) ρ)
          (pairNat 0 (pairNat (sndNat (fstNat wΓ)) (sndNat wΓ))) (by
            simp only [relWitnessAllK, relWitnessBoolK, fstNat_pairNat, sndNat_pairNat,
              relWitnessAllK_map_rename_succ, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨?_, hall.1.2, hall.2⟩
            rw [evalRelTerm_bitLen, evalRelTerm_rename]
            simpa only [evalRelTerm, consEnv_zero, consEnv_succ] using hall.1.1)
        rw [relWitnessAnyK_map_rename_succ] at hout
        simpa only [evalRelOPV1_i, ha] using hout⟩
  | _, _, _, .exSharpR (Δ := Δ) u hΔ d₁ d₂ =>
      let ⟨f₁, hf₁⟩ := s2i_witness_extract lvl d₁
      let ⟨f₂, hf₂⟩ := s2i_witness_extract lvl d₂
      let uFn := RelOraclePV1Func_i.comp (.ofRelPV1 lvl u.toFunc) (fun i => .proj i.succ)
      let dSel := relSelectAnyOPV1_i Δ (fun i => .proj i.succ) (relSndOPV1_i f₁) (relSndOPV1_i f₂)
      ⟨relPairOPV1_i (relPairOPV1_i uFn (relFstOPV1_i f₂)) dSel, fun α ρ wΓ hall => by
        have h1 := hf₁ α ρ wΓ hall; have h2 := hf₂ α ρ wΓ hall
        simp only [relWitnessAnyK, relWitnessBoolK, Bool.or_eq_true, decide_eq_true_eq,
          evalRelTerm_bitLen] at h1 h2
        simp only [evalRelOPV1_i_pair, relWitnessAnyK, relWitnessBoolK, fstNat_pairNat,
          sndNat_pairNat, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, uFn,
          evalRelOPV1_i, evalRelOPV1_i_ofRelPV1, consEnv_succ, evalRelPV1_termToFunc]
        rcases h1 with hle | hΔ1
        · rcases h2 with hφ | hΔ2
          · left; refine ⟨hle, ?_⟩
            rw [relWitnessBoolK_subst] at hφ
            have hce : (fun i => evalRelTerm α ρ (relSubstOne u i)) =
                consEnv (evalRelTerm α ρ u) ρ := by
              funext i; cases i using Fin.cases <;> rfl
            rw [hce] at hφ
            simpa only [evalRelOPV1_i_fst] using hφ
          · exact Or.inr (evalRelOPV1_i_selectAny_shift α hΔ (relSndOPV1_i f₁)
              (relSndOPV1_i f₂) ρ wΓ (Or.inr (by simpa only [evalRelOPV1_i_snd] using hΔ2)))
        · exact Or.inr (evalRelOPV1_i_selectAny_shift α hΔ (relSndOPV1_i f₁)
            (relSndOPV1_i f₂) ρ wΓ (Or.inl (by simpa only [evalRelOPV1_i_snd] using hΔ1)))⟩
  | ctx, _, _, .allSharpL (t := t) (φ := φ) u _ d₁ d₂ =>
      let ⟨f₁, hf₁⟩ := s2i_witness_extract lvl d₁
      let ⟨f₂, hf₂⟩ := s2i_witness_extract lvl d₂
      let uFn := RelOraclePV1Func_i.comp (.ofRelPV1 lvl u.toFunc) (fun i => .proj i.succ)
      let tLen := RelOraclePV1Func_i.comp (.ofPV1 lvl bitLenFunc)
        (fun _ => .comp (.ofRelPV1 lvl t.toFunc) (fun i => .proj i.succ))
      let chkLe := RelOraclePV1Func_i.comp .leB (vec2 uFn tLen)
      let wEntry := RelOraclePV1Func_i.comp (.ofPV1 lvl seqGetPV1Func)
        (vec2 (relFstOPV1_i (.proj 0)) uFn)
      let c₁ := relSndOPV1_i (.comp f₁ (Fin.cases (relSndOPV1_i (.proj 0)) (fun i => .proj i.succ)))
      let c₂ := RelOraclePV1Func_i.comp f₂
        (Fin.cases (relPairOPV1_i wEntry (relSndOPV1_i (.proj 0))) (fun i => .proj i.succ))
      ⟨relIteOPV1_i chkLe c₂ c₁, fun α ρ wΓ hall => by
        simp only [relWitnessAllK, relWitnessBoolK, Bool.and_eq_true, List.all_eq_true,
          List.mem_range] at hall
        have hle_ev : evalRelOPV1_i α chkLe (consEnv wΓ ρ) =
            if evalRelTerm α ρ u ≤ bitLen (evalRelTerm α ρ t) then 1 else 0 := by
          simp only [chkLe, uFn, tLen, evalRelOPV1_i, evalRelOPV1_i_ofPV1, evalPV1Pure_bitLenFunc,
            evalRelOPV1_i_ofRelPV1, vec2_zero, vec2_one, consEnv_succ, evalRelPV1_termToFunc]
        simp only [evalRelOPV1_i_ite, hle_ev]
        by_cases hle : evalRelTerm α ρ u ≤ bitLen (evalRelTerm α ρ t)
        · simp only [hle, ↓reduceIte, Nat.one_ne_zero]
          have hw_ok : relWitnessBoolK α ρ (seqGetNat (fstNat wΓ) (evalRelTerm α ρ u))
              (φ.subst (relSubstOne u)) = true := by
            rw [relWitnessBoolK_subst]
            have hce : (fun i => evalRelTerm α ρ (relSubstOne u i)) =
                consEnv (evalRelTerm α ρ u) ρ := by
              funext i; cases i using Fin.cases <;> rfl
            rw [hce]; exact hall.1 (evalRelTerm α ρ u) (by omega)
          have ha : (fun j => evalRelOPV1_i α (Fin.cases
              (relPairOPV1_i wEntry (relSndOPV1_i (.proj 0))) (fun i => .proj i.succ) j)
              (consEnv wΓ ρ)) =
              consEnv (pairNat (seqGetNat (fstNat wΓ) (evalRelTerm α ρ u)) (sndNat wΓ)) ρ := by
            funext j; cases j using Fin.cases with
            | zero =>
                simp only [Fin.cases_zero, evalRelOPV1_i_pair, evalRelOPV1_i_snd, wEntry, uFn,
                  evalRelOPV1_i, evalRelOPV1_i_ofPV1, evalPV1Pure_seqGetPV1Func, evalRelOPV1_i_fst,
                  evalRelOPV1_i_ofRelPV1, vec2_zero, vec2_one, consEnv_zero, consEnv_succ,
                  evalRelPV1_termToFunc]
            | succ _ => rfl
          simp only [c₂, evalRelOPV1_i, ha]
          exact hf₂ α ρ _ (by simp [relWitnessAllK, hw_ok, hall.2])
        · simp only [hle, ↓reduceIte]
          have h1 := hf₁ α ρ (sndNat wΓ) hall.2
          simp only [relWitnessAnyK, relWitnessBoolK, Bool.or_eq_true, decide_eq_true_eq,
            evalRelTerm_bitLen] at h1
          simp only [c₁, evalRelOPV1_i_snd, evalRelOPV1_i_comp_snd_shift]
          exact h1.elim (fun h => False.elim (hle h)) id⟩
  | ctx, _, _, .allSharpR (t := t) (φ := φ) (Δ := Δ) _ hΔ d =>
      let ⟨f, hf⟩ := s2i_witness_extract lvl d
      let callY : RelOraclePV1Func_i lvl (ctx + 2) :=
        .comp f (Fin.cases (relPairOPV1_i (.zero (ctx + 2)) (.proj 1))
          (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
      let chkΔY : RelOraclePV1Func_i lvl (ctx + 2) :=
        .comp (relWitnessAnyCheckOPV1_i lvl Δ)
          (Fin.cases (relSndOPV1_i callY) (fun i => .proj i.succ.succ))
      let badY : RelOraclePV1Func_i lvl (ctx + 1) :=
        relExSharpFindOPV1_i (t.rename Fin.succ) chkΔY
      let callBadΔ : RelOraclePV1Func_i lvl (ctx + 1) :=
        relSndOPV1_i (.comp callY (Fin.cases badY (fun i => .proj i)))
      let envP := (relLenPoly t.toFunc).max PolyBound.id
      let inner := (relWitBoundPoly2 φ).comp envP
      let wm : RelOraclePV1Func_i lvl (ctx + 1) :=
        .comp (.ofRelPV1 lvl (relPolyBoundFn ctx inner)) (fun i => .proj i.succ)
      let lenFn : RelOraclePV1Func_i lvl (ctx + 1) :=
        .comp (.ofRelPV1 lvl t.toFunc) (fun i => .proj i.succ)
      let entryTrim : RelOraclePV1Func_i lvl (ctx + 2) :=
        .comp (.ofRelPV1 lvl (relTrimWitnessFunc2 φ))
          (Fin.cases (relFstOPV1_i callY) (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
      let seqWit : RelOraclePV1Func_i lvl (ctx + 1) := relBuildSeqOPV1_i lenFn wm entryTrim
      ⟨relPairOPV1_i seqWit callBadΔ, fun α ρ wΓ hall => by
        have hcallY : ∀ y : Nat, evalRelOPV1_i α callY (consEnv y (consEnv wΓ ρ)) =
            evalRelOPV1_i α f (consEnv (pairNat 0 wΓ) (consEnv y ρ)) := by
          intro y; simp only [callY, evalRelOPV1_i]; congr 1; funext j; cases j using Fin.cases with
          | zero => simp [evalRelOPV1_i_pair, evalRelOPV1_i]
          | succ q => cases q using Fin.cases <;> rfl
        have hchkΔ : ∀ y : Nat, evalRelOPV1_i α chkΔY (consEnv y (consEnv wΓ ρ)) =
            if relWitnessAnyK α ρ
                (sndNat (evalRelOPV1_i α f (consEnv (pairNat 0 wΓ) (consEnv y ρ)))) Δ
            then 1 else 0 := by
          intro y
          have ha : (fun j => evalRelOPV1_i α (Fin.cases (relSndOPV1_i callY)
              (fun i => .proj i.succ.succ) j) (consEnv y (consEnv wΓ ρ))) =
              consEnv (sndNat (evalRelOPV1_i α f (consEnv (pairNat 0 wΓ) (consEnv y ρ)))) ρ := by
            funext j; cases j using Fin.cases with
            | zero => simp [evalRelOPV1_i_snd, hcallY]
            | succ _ => rfl
          simp only [chkΔY, evalRelOPV1_i, ha]
          exact evalRelOPV1_i_witnessAnyCheckOPV1_i α lvl hΔ ρ _
        have hallY : ∀ y ≤ bitLen (evalRelTerm α ρ t),
            relWitnessBoolK α (consEnv y ρ)
              (fstNat (evalRelOPV1_i α f (consEnv (pairNat 0 wΓ) (consEnv y ρ)))) φ = true ∨
            relWitnessAnyK α ρ
              (sndNat (evalRelOPV1_i α f (consEnv (pairNat 0 wΓ) (consEnv y ρ)))) Δ = true := by
          intro y hy
          have hout := hf α (consEnv y ρ) (pairNat 0 wΓ) (by
            simp only [relWitnessAllK, relWitnessBoolK, fstNat_pairNat, sndNat_pairNat,
              relWitnessAllK_map_rename_succ, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨?_, hall⟩
            change y ≤ evalRelTerm α (consEnv y ρ) (relBitLenTerm (t.rename Fin.succ))
            rw [evalRelTerm_bitLen]
            simpa only [evalRelTerm_rename, consEnv_succ] using hy)
          simpa only [relWitnessAnyK, relWitnessAnyK_map_rename_succ, Bool.or_eq_true] using hout
        simp only [evalRelOPV1_i_pair, relWitnessAnyK, fstNat_pairNat, sndNat_pairNat,
          Bool.or_eq_true]
        by_cases hexΔ : ∃ y ≤ bitLen (evalRelTerm α ρ t),
            relWitnessAnyK α ρ
              (sndNat (evalRelOPV1_i α f (consEnv (pairNat 0 wΓ) (consEnv y ρ)))) Δ = true
        · right
          have hex' : ∃ y ≤ bitLen (evalRelTerm α (consEnv wΓ ρ) (t.rename Fin.succ)),
              evalRelOPV1_i α chkΔY (consEnv y (consEnv wΓ ρ)) ≠ 0 := by
            rcases hexΔ with ⟨y, hy, hok⟩
            refine ⟨y, ?_, by rw [hchkΔ y, hok]; exact Nat.one_ne_zero⟩
            simpa only [evalRelTerm_rename, consEnv_succ] using hy
          have hfind :=
            (evalRelOPV1_i_exSharpFindOPV1_i α (t.rename Fin.succ) chkΔY (consEnv wΓ ρ) hex').2
          set y0 := evalRelOPV1_i α badY (consEnv wΓ ρ)
          rw [hchkΔ y0] at hfind
          have hbad : evalRelOPV1_i α callBadΔ (consEnv wΓ ρ) =
              sndNat (evalRelOPV1_i α f (consEnv (pairNat 0 wΓ) (consEnv y0 ρ))) := by
            simp only [callBadΔ, evalRelOPV1_i_snd, evalRelOPV1_i]
            have ha : (fun i => evalRelOPV1_i α (Fin.cases badY (fun j => .proj j) i)
                (consEnv wΓ ρ)) = consEnv y0 (consEnv wΓ ρ) := by
              funext i; cases i using Fin.cases <;> rfl
            rw [ha, hcallY]
          rw [hbad]
          cases hb : relWitnessAnyK α ρ
              (sndNat (evalRelOPV1_i α f (consEnv (pairNat 0 wΓ) (consEnv y0 ρ)))) Δ with
          | true => rfl
          | false => rw [hb] at hfind; exact False.elim (hfind rfl)
        · left
          have hfit : ∀ y ≤ bitLen (evalRelOPV1_i α lenFn (consEnv wΓ ρ)),
              bitLen (evalRelOPV1_i α entryTrim (consEnv y (consEnv wΓ ρ))) ≤
                bitLen (evalRelOPV1_i α wm (consEnv wΓ ρ)) := by
            intro y hy
            have hy' : y ≤ bitLen (evalRelTerm α ρ t) := by
              simpa only [lenFn, evalRelOPV1_i, evalRelOPV1_i_ofRelPV1, consEnv_succ,
                evalRelPV1_termToFunc] using hy
            have hent : evalRelOPV1_i α entryTrim (consEnv y (consEnv wΓ ρ)) =
                evalRelPV1 α (relTrimWitnessFunc2 φ)
                  (consEnv (fstNat (evalRelOPV1_i α f (consEnv (pairNat 0 wΓ) (consEnv y ρ))))
                    (consEnv y ρ)) := by
              simp only [entryTrim, evalRelOPV1_i, evalRelOPV1_i_ofRelPV1]
              congr 1; funext i; cases i using Fin.cases with
              | zero => simp [evalRelOPV1_i_fst, hcallY]
              | succ q => cases q using Fin.cases <;> rfl
            rw [hent]
            have hmb : maxBitLen (consEnv y ρ) ≤ envP.eval (maxBitLen ρ) := by
              rw [maxBitLen_consEnv]
              exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_trans (bitLen_le_self y) hy')
                  (Nat.le_trans (by rw [← evalRelPV1_termToFunc]; exact relPV1_poly_bitLen α t.toFunc ρ)
                    (PolyBound.le_eval_max_left _ _ _)),
                Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _)
                  (PolyBound.le_eval_max_right _ _ _)⟩
            simp only [wm, evalRelOPV1_i, evalRelOPV1_i_ofRelPV1, consEnv_succ]
            exact bitLen_mono (le_evalRelPV1_polyBoundFn_of_bitLen α inner
              (Nat.le_trans (relTrimWitnessFunc2_spec_K α φ (consEnv y ρ) _).1
                (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))))
          have hbs := evalRelOPV1_i_buildSeqOPV1_i α lenFn wm entryTrim (consEnv wΓ ρ) hfit
          simp only [relWitnessBoolK, List.all_eq_true, List.mem_range]
          intro y hy
          have hy' : y ≤ bitLen (evalRelOPV1_i α lenFn (consEnv wΓ ρ)) := by
            have hlt : evalRelOPV1_i α lenFn (consEnv wΓ ρ) = evalRelTerm α ρ t := by
              simp only [lenFn, evalRelOPV1_i, evalRelOPV1_i_ofRelPV1, consEnv_succ,
                evalRelPV1_termToFunc]
            rw [hlt]; omega
          rw [hbs y hy']
          have hent : evalRelOPV1_i α entryTrim (consEnv y (consEnv wΓ ρ)) =
              evalRelPV1 α (relTrimWitnessFunc2 φ)
                (consEnv (fstNat (evalRelOPV1_i α f (consEnv (pairNat 0 wΓ) (consEnv y ρ))))
                  (consEnv y ρ)) := by
            simp only [entryTrim, evalRelOPV1_i, evalRelOPV1_i_ofRelPV1]
            congr 1; funext i; cases i using Fin.cases with
            | zero => simp [evalRelOPV1_i_fst, hcallY]
            | succ q => cases q using Fin.cases <;> rfl
          rw [hent]
          have hφy : relWitnessBoolK α (consEnv y ρ)
              (fstNat (evalRelOPV1_i α f (consEnv (pairNat 0 wΓ) (consEnv y ρ)))) φ = true :=
            (hallY y (by omega)).elim id (fun hΔy => False.elim (hexΔ ⟨y, by omega, hΔy⟩))
          exact (relTrimWitnessFunc2_spec_K α φ (consEnv y ρ) _).2 hφy⟩
  | _, _, _, .pind (Δ := Δ) φ t _ _ hΔ dB dS =>
      let ⟨fB, hfB⟩ := s2i_witness_extract lvl dB
      let ⟨fS, hfS⟩ := s2i_witness_extract lvl dS
      let loop := relPindLoopOPV1_i φ Δ fB fS
      ⟨.comp loop (Fin.cases (.comp (.ofRelPV1 lvl t.toFunc) (fun i => .proj i.succ))
          (fun i => .proj i)),
        fun α ρ wΓ hall => by
          have harg : (fun j => evalRelOPV1_i α (Fin.cases
              (.comp (.ofRelPV1 lvl t.toFunc) (fun i => .proj i.succ)) (fun i => .proj i) j)
              (consEnv wΓ ρ)) = consEnv (evalRelTerm α ρ t) (consEnv wΓ ρ) := by
            funext j; cases j using Fin.cases with
            | zero => simp [evalRelOPV1_i, evalRelOPV1_i_ofRelPV1, evalRelPV1_termToFunc]
            | succ _ => rfl
          have hstep_ok : ∀ (c wH : Nat), relWitnessBoolK α (consEnv (c / 2) ρ) wH φ = true →
              relWitnessAnyK α (consEnv c ρ)
                (evalRelOPV1_i α fS (consEnv (pairNat wH wΓ) (consEnv c ρ)))
                (φ :: Δ.map (·.rename Fin.succ)) = true := by
            intro c wH hwH
            apply hfS α (consEnv c ρ) (pairNat wH wΓ)
            simp only [relWitnessAllK, fstNat_pairNat, sndNat_pairNat,
              relWitnessAllK_map_rename_succ, Bool.and_eq_true]
            refine ⟨?_, hall⟩
            rw [relWitnessBoolK_subst]
            have hce : (fun i => evalRelTerm α (consEnv c ρ)
                (relSubstZeroInPlace (relHalfTerm (.var 0)) i)) =
                consEnv (c / 2) ρ := by
              funext i; cases i using Fin.cases with
              | zero => simp [relSubstZeroInPlace, evalRelTerm_half, evalRelTerm]
              | succ _ => rfl
            rwa [hce]
          have hres := relWitnessAnyK_pindLoopOPV1_i α φ Δ hΔ fB fS ρ wΓ
            (hfB α ρ wΓ hall) hstep_ok (evalRelTerm α ρ t)
          simp only [evalRelOPV1_i, harg, relWitnessAnyK, Bool.or_eq_true]
          rcases hres with hφt | hΔt
          · left; rw [relWitnessBoolK_subst]
            have hce : (fun i => evalRelTerm α ρ (relSubstOne t i)) =
                consEnv (evalRelTerm α ρ t) ρ := by
              funext i; cases i using Fin.cases <;> rfl
            rwa [hce]
          · exact Or.inr hΔt⟩
  | _, _, _, .ind _ _ hm _ _ _ _ => nomatch hm

/-- Constructive `Sⁱ₂(α)` `Σ^b_i(α)` witness function extraction (`1 ≤ i`): returns the
explicit `RelOraclePV1Func_i (i - 1) ctx` (`FP^{Σᵖ_{i-1}(α)}`) witness function for any
`S2iProof i [] [.exB t φ]`. -/
def s2i_witness_func : ∀ {i ctx : Nat} (_ : 1 ≤ i) {t : RelPV1Term ctx}
    {φ : RelBussForm (ctx + 1)}, S2iProof i [] [.exB t φ] → RelOraclePV1Func_i (i - 1) ctx
  | 0, _, hi, _, _, _ => False.elim (by omega)
  | lvl + 1, ctx, _, _, _, π =>
      let ⟨g, _⟩ := s2i_witness_extract lvl π
      relFstOPV1_i (relFstOPV1_i (.comp g (Fin.cases (.zero ctx) (fun i => .proj i))))

/-- Correctness of `s2i_witness_func` uniformly over every oracle `α : Oracle`. -/
theorem s2i_witness_func_spec {i ctx : Nat} (hi : 1 ≤ i)
    {t : RelPV1Term ctx} {φ : RelBussForm (ctx + 1)} (π : S2iProof i [] [.exB t φ]) :
    ∀ (α : Oracle) (ρ : Fin ctx → Nat),
      evalRelOPV1_i α (s2i_witness_func hi π) ρ ≤ evalRelTerm α ρ t ∧
      RelSat α (consEnv (evalRelOPV1_i α (s2i_witness_func hi π) ρ) ρ) φ := by
  cases i with
  | zero => omega
  | succ lvl =>
      intro α ρ
      dsimp only [s2i_witness_func]
      have hout := (s2i_witness_extract lvl π).2 α ρ 0 rfl
      simp only [relWitnessAnyK, Bool.or_false, relWitnessBoolK, Bool.and_eq_true,
        decide_eq_true_eq] at hout
      simp only [evalRelOPV1_i_fst, evalRelOPV1_i_comp_zero_shift]
      exact ⟨hout.1, relWitnessBoolK_implies_relSat α _ _ φ hout.2⟩

/-- **Buss (1986) Arbitrary-Level `Σ^b_i(α)` Witnessing (`Sⁱ₂(α) → FP^{Σᵖ_{i-1}(α)}`):**
for EVERY `i ≥ 1`, every `S2iProof i [] [.exB t φ]` is constructively witnessed uniformly over
all oracles `α : Oracle` by a function `f : RelOraclePV1Func_i (i - 1) ctx`. -/
theorem s2i_witnessing_fp_sigma_pred {i ctx : Nat} (hi : 1 ≤ i)
    {t : RelPV1Term ctx} {φ : RelBussForm (ctx + 1)} (π : S2iProof i [] [.exB t φ]) :
    ∃ f : RelOraclePV1Func_i (i - 1) ctx,
      ∀ (α : Oracle) (ρ : Fin ctx → Nat),
        evalRelOPV1_i α f ρ ≤ evalRelTerm α ρ t ∧
        RelSat α (consEnv (evalRelOPV1_i α f ρ) ρ) φ :=
  ⟨s2i_witness_func hi π, s2i_witness_func_spec hi π⟩

/-- **Buss (1986) Arbitrary-Level `Σ^b_i(α)` Witnessing (Unrestricted-Cut `FullS2iProof`):**
for EVERY `i ≥ 1`, any unrestricted-cut `FullS2iProof i [] [.exB t φ]` (`IsRelSigmaKb i φ = true`)
compiles via `s2i_free_cut_elim` into a uniform `FP^{Σᵖ_{i-1}(α)}` witnessing function
`RelOraclePV1Func_i (i - 1) ctx`. -/
theorem fullS2i_witnessing_fp_sigma_pred {i ctx : Nat} (hi : 1 ≤ i)
    {t : RelPV1Term ctx} {φ : RelBussForm (ctx + 1)} (hφ : IsRelSigmaKb i φ = true)
    (π : FullS2iProof i [] [.exB t φ]) :
    ∃ f : RelOraclePV1Func_i (i - 1) ctx,
      ∀ (α : Oracle) (ρ : Fin ctx → Nat),
        evalRelOPV1_i α f ρ ≤ evalRelTerm α ρ t ∧
        RelSat α (consEnv (evalRelOPV1_i α f ρ) ρ) φ := by
  have hex_sig : IsRelSigmaKb i (.exB t φ) = true := by
    cases i with
    | zero => omega
    | succ k => rw [isRelSigmaKb_exB_succ_eq]; exact hφ
  exact s2i_witnessing_fp_sigma_pred hi
    (s2i_free_cut_elim (fun _ h => nomatch h)
      (fun _ hm => by rcases List.mem_singleton.mp hm with rfl; exact hex_sig) π)

end PNP.BussHierarchyWitnessing
