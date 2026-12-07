/-
Copyright (c) 2026 P=NP Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: P=NP Formalization Team
-/
import PNP.ViWitnessingCore

/-!
# `Δ^B_{lvl+1}` Witness Checkers, Slot Predicates, and Oracle Prefix Finder

This module extends `PNP.ViWitnessingCore` with:
1. Mutually exclusive `Δ^B_{lvl+1}`-base witness checkers (`IsDeltaB`, `isStrictSigmaD`,
   `isStrictPiD`, `checkWitD`, `checkWitD_sound`, `checkWitD_poly_len`, `checkWitD_inBM_FP_SigmaP`).
2. Slot-packed witness predicates (`AllWitCheck`, `ExistsWitCheck`), generic `CorePolyTimeFn`
   slot-routing combinators (`packFromMap`), and length-normalizing output sanitization
   (`canonizeOutSlots`).
3. An oracle-guided bit-by-bit witness finder (`prefixFindStr`) in `InBM_FP_SigmaP lvl`
   for any `Σ^B_{lvl}` existential string formula.
-/

namespace PNP.SecondOrderPHHierarchy

open PNP.SecondOrderBoundedArith
open PNP.ParisWilkieAC0FregeIndependence
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.HeytingRefutationLattice hiding Word
open PNP.HeytingFPBinaryBridge

section DeltaLevelCheckers

/-- Shared `CorePolyTimeFn` computing unary `numEnvOf (fstWord p) y`. -/
private theorem core_fstNumEnv (y : Nat) :
    CorePolyTimeFn (fun p => List.replicate (numEnvOf (fstWord p) y) true) :=
  core_comp (g := fun u => List.replicate (numEnvOf u y) true) (f := fstWord)
    (core_numEnvOf y) core_fst

/-- Shared `CorePolyTimeFn` computing `strEnvOf (fstWord p) Y`. -/
private theorem core_fstStrEnv (Y : Nat) :
    CorePolyTimeFn (fun p => strEnvOf (fstWord p) Y) :=
  core_comp (g := fun u => strEnvOf u Y) (f := fstWord)
    (core_strEnvOf Y) core_fst

/-- Shared `InBM_FP_SigmaP` combinator extracting `headD false` of a computable word. -/
private theorem inBM_FP_SigmaP_headBool' {lvl : Nat} {f : Word → Word}
    (hf : InBM_FP_SigmaP lvl f) :
    InBM_FP_SigmaP lvl (fun x => [(f x).headD false]) :=
  (inBM_FP_SigmaP_comp (g := fun w => [w.headD false]) (f := f)
    (corePolyTimeFn_to_inBM_FP_SigmaP (core_headBool core_id)) hf).of_eq fun _ => rfl

/-- `Δ^B_i` predicate: formulas lying simultaneously in `Σ^B_i` and `Π^B_i`. -/
def IsDeltaB (i : Nat) (φ : SOFormula) : Bool :=
  IsSigmaB i φ && IsPiB i φ

/-- Strict `Σ^B_{lvl+1} \ Π^B_{lvl+1}` membership. -/
def isStrictSigmaD (lvl : Nat) (φ : SOFormula) : Bool :=
  IsSigmaB (lvl + 1) φ && !IsPiB (lvl + 1) φ

/-- Strict `Π^B_{lvl+1} \ Σ^B_{lvl+1}` membership. -/
def isStrictPiD (lvl : Nat) (φ : SOFormula) : Bool :=
  IsPiB (lvl + 1) φ && !IsSigmaB (lvl + 1) φ

/-- Input slot extractor for left sequent formulas under `Δ^B_{lvl+1}` base. -/
def inLeftSlotD (lvl : Nat) (φ : SOFormula) : Option (Bool × SOFormula) :=
  if isStrictSigmaD lvl φ then some (true, φ) else none

/-- Input slot extractor for right sequent formulas under `Δ^B_{lvl+1}` base. -/
def inRightSlotD (lvl : Nat) (φ : SOFormula) : Option (Bool × SOFormula) :=
  if isStrictPiD lvl φ then some (false, φ) else none

/-- Output slot extractor for left sequent formulas under `Δ^B_{lvl+1}` base. -/
def outLeftSlotD (lvl : Nat) (φ : SOFormula) : Option (Bool × SOFormula) :=
  if isStrictSigmaD lvl φ then none else some (false, φ)

/-- Output slot extractor for right sequent formulas under `Δ^B_{lvl+1}` base. -/
def outRightSlotD (lvl : Nat) (φ : SOFormula) : Option (Bool × SOFormula) :=
  if isStrictPiD lvl φ then none else some (true, φ)

/-- Packed input slot list for sequent `Γ ⊢ Δ` at witnessing level `lvl`. -/
def inSlotsD (lvl : Nat) (Γ Δ : List SOFormula) : List (Bool × SOFormula) :=
  Γ.filterMap (inLeftSlotD lvl) ++ Δ.filterMap (inRightSlotD lvl)

/-- Packed output slot list for sequent `Γ ⊢ Δ` at witnessing level `lvl`. -/
def outSlotsD (lvl : Nat) (Γ Δ : List SOFormula) : List (Bool × SOFormula) :=
  Δ.filterMap (outRightSlotD lvl) ++ Γ.filterMap (outLeftSlotD lvl)

/-- `isStrictSigmaD` and `isStrictPiD` are mutually exclusive. -/
theorem isStrictSigmaD_not_isStrictPiD {lvl : Nat} {φ : SOFormula} :
    isStrictSigmaD lvl φ = true → isStrictPiD lvl φ = false := by
  simp [isStrictSigmaD, isStrictPiD]
  intro hs hp; simp [hs, hp]

/-- `isStrictPiD` and `isStrictSigmaD` are mutually exclusive. -/
theorem isStrictPiD_not_isStrictSigmaD {lvl : Nat} {φ : SOFormula} :
    isStrictPiD lvl φ = true → isStrictSigmaD lvl φ = false := by
  simp [isStrictSigmaD, isStrictPiD]
  intro hp hs; simp [hp, hs]

/-- If `IsSigmaOrPiB (lvl + 1) φ = true` and `isStrictSigmaD = isStrictPiD = false`, then `IsDeltaB (lvl + 1) φ`. -/
theorem isDeltaB_of_not_strict {lvl : Nat} {φ : SOFormula}
    (hsp : IsSigmaOrPiB (lvl + 1) φ = true)
    (hs : isStrictSigmaD lvl φ = false) (hp : isStrictPiD lvl φ = false) :
    IsDeltaB (lvl + 1) φ = true := by
  simp only [IsSigmaOrPiB, Bool.or_eq_true] at hsp
  simp only [isStrictSigmaD, Bool.and_eq_false_iff, Bool.not_eq_false'] at hs
  simp only [isStrictPiD, Bool.and_eq_false_iff, Bool.not_eq_false'] at hp
  simp only [IsDeltaB, Bool.and_eq_true]
  rcases hsp with h1 | h2
  · exact ⟨h1, by rcases hs with h | h <;> [simp_all; exact h]⟩
  · exact ⟨by rcases hp with h | h <;> [simp_all; exact h], h2⟩

/-- `IsDeltaB` invariance under `neg`. -/
@[simp] theorem isDeltaB_neg (m : Nat) (φ : SOFormula) : IsDeltaB m (.neg φ) = IsDeltaB m φ := by
  simp [IsDeltaB, isSigmaB_neg, isPiB_neg, Bool.and_comm]

/-- `IsDeltaB` invariance under `substNum`. -/
@[simp] theorem isDeltaB_substNum (m x : Nat) (s : NumTerm) (φ : SOFormula) :
    IsDeltaB m (φ.substNum x s) = IsDeltaB m φ := by
  simp [IsDeltaB]

/-- `IsDeltaB` invariance under `renameStr`. -/
@[simp] theorem isDeltaB_renameStr (m Y Z : Nat) (φ : SOFormula) :
    IsDeltaB m (φ.renameStr Y Z) = IsDeltaB m φ := by
  simp [IsDeltaB]

/-- `IsDeltaB` invariance under `substStr`. -/
@[simp] theorem isDeltaB_substStr (m Y : Nat) (F : SigmaB0StrDef) (φ : SOFormula) :
    IsDeltaB m (φ.substStr Y F) = IsDeltaB m φ := by
  simp [IsDeltaB]

/-- Every `IsSigmaOrPiB lvl φ = true` lies in `IsDeltaB (lvl + 1) φ = true`. -/
theorem isSigmaOrPiB_to_isDeltaB_succ {lvl : Nat} {φ : SOFormula}
    (h : IsSigmaOrPiB lvl φ = true) : IsDeltaB (lvl + 1) φ = true := by
  simp only [IsSigmaOrPiB, Bool.or_eq_true] at h
  simp only [IsDeltaB, Bool.and_eq_true]
  rcases h with hs | hp
  · exact ⟨isSigmaB_mono (Nat.le_succ lvl) φ hs, isSigmaB_to_isPiB_succ hs⟩
  · exact ⟨isPiB_to_isSigmaB_succ hp, isPiB_mono (Nat.le_succ lvl) φ hp⟩

/-- Helper step for looping `evalSOBool` over bounded `bAll` / `bEx` under `IsDeltaB`. -/
private def evalBQuantStep (isAll : Bool) (ψ : SOFormula) (x : Nat)
    (ρ : Word → Nat → Nat) (σ : Word → Nat → Word) (p : Word) (t : Nat) (s : Word) : Word :=
  let b := evalSOBool (updateEnv (ρ p) x t) (σ p) ψ
  if isAll then [s.headD false && b] else [s.headD false || b]

private theorem evalBQuantStep_all_foldl (ψ : SOFormula) (x : Nat)
    (ρ : Word → Nat → Nat) (σ : Word → Nat → Word) (p : Word) :
    ∀ (idx rem : Nat) (acc : Bool),
      ((List.range rem).foldl (fun s k => evalBQuantStep true ψ x ρ σ p (idx + k) s) [acc]).headD false =
        (acc && (List.range rem).all fun k => evalSOBool (updateEnv (ρ p) x (idx + k)) (σ p) ψ)
  | _, 0, acc => by simp
  | idx, rem + 1, acc => by
      have hrange : ∀ n, List.range (n + 1) = [0] ++ (List.range n).map (· + 1) := by
        intro n; induction n with
        | zero => rfl
        | succ m ihm =>
            calc List.range (m + 2) = List.range (m + 1) ++ [m + 1] := List.range_succ
              _ = ([0] ++ (List.range m).map (· + 1)) ++ [m + 1] := by rw [ihm]
              _ = [0] ++ ((List.range m).map (· + 1) ++ [m + 1]) := List.append_assoc _ _ _
              _ = [0] ++ ((List.range m ++ [m]).map (· + 1)) := by simp [List.map_append]
              _ = [0] ++ (List.range (m + 1)).map (· + 1) := by rw [← List.range_succ]
      rw [hrange rem, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
      have h0 : evalBQuantStep true ψ x ρ σ p (idx + 0) [acc] =
          [acc && evalSOBool (updateEnv (ρ p) x idx) (σ p) ψ] := by
        simp [evalBQuantStep]
      rw [h0]
      have hcongr (initW : Word) : (List.range rem).foldl (fun s k =>
          evalBQuantStep true ψ x ρ σ p (idx + (k + 1)) s) initW =
          (List.range rem).foldl (fun s k =>
            evalBQuantStep true ψ x ρ σ p ((idx + 1) + k) s) initW := by
        congr 1; funext s k; rw [Nat.add_assoc, Nat.add_comm 1 k]
      rw [hcongr _]
      rw [evalBQuantStep_all_foldl ψ x ρ σ p (idx + 1) rem _]
      rw [List.all_append, List.all_cons, List.all_nil, List.all_map]
      simp only [Nat.add_zero, Bool.and_true, Bool.and_assoc, Function.comp_def]
      have hfn : (fun k => evalSOBool (updateEnv (ρ p) x (idx + (k + 1))) (σ p) ψ) =
          (fun k => evalSOBool (updateEnv (ρ p) x (idx + 1 + k)) (σ p) ψ) := by
        funext k; rw [Nat.add_assoc, Nat.add_comm 1 k]
      rw [hfn]

private theorem evalBQuantStep_ex_foldl (ψ : SOFormula) (x : Nat)
    (ρ : Word → Nat → Nat) (σ : Word → Nat → Word) (p : Word) :
    ∀ (idx rem : Nat) (acc : Bool),
      ((List.range rem).foldl (fun s k => evalBQuantStep false ψ x ρ σ p (idx + k) s) [acc]).headD false =
        (acc || (List.range rem).any fun k => evalSOBool (updateEnv (ρ p) x (idx + k)) (σ p) ψ)
  | _, 0, acc => by simp
  | idx, rem + 1, acc => by
      have hrange : ∀ n, List.range (n + 1) = [0] ++ (List.range n).map (· + 1) := by
        intro n; induction n with
        | zero => rfl
        | succ m ihm =>
            calc List.range (m + 2) = List.range (m + 1) ++ [m + 1] := List.range_succ
              _ = ([0] ++ (List.range m).map (· + 1)) ++ [m + 1] := by rw [ihm]
              _ = [0] ++ ((List.range m).map (· + 1) ++ [m + 1]) := List.append_assoc _ _ _
              _ = [0] ++ ((List.range m ++ [m]).map (· + 1)) := by simp [List.map_append]
              _ = [0] ++ (List.range (m + 1)).map (· + 1) := by rw [← List.range_succ]
      rw [hrange rem, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
      have h0 : evalBQuantStep false ψ x ρ σ p (idx + 0) [acc] =
          [acc || evalSOBool (updateEnv (ρ p) x idx) (σ p) ψ] := by
        simp [evalBQuantStep]
      rw [h0]
      have hcongr (initW : Word) : (List.range rem).foldl (fun s k =>
          evalBQuantStep false ψ x ρ σ p (idx + (k + 1)) s) initW =
          (List.range rem).foldl (fun s k =>
            evalBQuantStep false ψ x ρ σ p ((idx + 1) + k) s) initW := by
        congr 1; funext s k; rw [Nat.add_assoc, Nat.add_comm 1 k]
      rw [hcongr _]
      rw [evalBQuantStep_ex_foldl ψ x ρ σ p (idx + 1) rem _]
      rw [List.any_append, List.any_cons, List.any_nil, List.any_map]
      simp only [Nat.add_zero, Bool.or_false, Bool.or_assoc, Function.comp_def]
      have hfn : (fun k => evalSOBool (updateEnv (ρ p) x (idx + (k + 1))) (σ p) ψ) =
          (fun k => evalSOBool (updateEnv (ρ p) x (idx + 1 + k)) (σ p) ψ) := by
        funext k; rw [Nat.add_assoc, Nat.add_comm 1 k]
      rw [hfn]

/-- Evaluating any `IsDeltaB (lvl + 1) φ = true` formula under `CorePolyTimeFn` environments lies in
`InBM_FP_SigmaP lvl`. -/
theorem isDeltaB_eval_inBM_FP_SigmaP (lvl : Nat) :
    ∀ (φ : SOFormula), IsDeltaB (lvl + 1) φ = true →
      ∀ {ρ : Word → Nat → Nat} {σ : Word → Nat → Word},
        (∀ y, CorePolyTimeFn (fun p => List.replicate (ρ p y) true)) →
        (∀ Y, CorePolyTimeFn (fun p => σ p Y)) →
        InBM_FP_SigmaP lvl (fun p => [evalSOBool (ρ p) (σ p) φ])
  | .s0 b, _, ρ, σ, hρ, hσ =>
      inBM_FP_SigmaP_of_sigmaOrPi_eval (.s0 b) (by simp [IsSigmaOrPiB]) hρ hσ
  | .neg ψ, h, ρ, σ, hρ, hσ => by
      rw [isDeltaB_neg] at h
      exact (inBM_FP_SigmaP_notBool (isDeltaB_eval_inBM_FP_SigmaP lvl ψ h hρ hσ)).of_eq
        fun p => congrArg (fun x => [x]) (by
          by_cases hs : satSO (ρ p) (σ p) ψ
          · have ht : evalSOBool (ρ p) (σ p) ψ = true := (evalSOBool_iff_satSO _ _ _).mpr hs
            have hnt : evalSOBool (ρ p) (σ p) (.neg ψ) = false := by
              by_contra ht2
              have hs2 := (evalSOBool_iff_satSO _ _ _).mp (Bool.eq_true_of_not_eq_false ht2)
              exact hs2 hs
            simp [ht, hnt]
          · have hf : evalSOBool (ρ p) (σ p) ψ = false := by
              by_contra ht2
              exact hs ((evalSOBool_iff_satSO _ _ _).mp (Bool.eq_true_of_not_eq_false ht2))
            have hnt : evalSOBool (ρ p) (σ p) (.neg ψ) = true :=
              (evalSOBool_iff_satSO _ _ _).mpr hs
            simp [hf, hnt])
  | .and a b, h, ρ, σ, hρ, hσ => by
      simp only [IsDeltaB, isSigmaB_succ_and, isPiB_succ_and, Bool.and_eq_true] at h
      have ha : IsDeltaB (lvl + 1) a = true := by simp [IsDeltaB, h.1.1, h.2.1]
      have hb : IsDeltaB (lvl + 1) b = true := by simp [IsDeltaB, h.1.2, h.2.2]
      exact (inBM_FP_SigmaP_andBool (isDeltaB_eval_inBM_FP_SigmaP lvl a ha hρ hσ)
        (isDeltaB_eval_inBM_FP_SigmaP lvl b hb hρ hσ)).of_eq fun p => congrArg (fun x => [x]) (by
          by_cases hsa : satSO (ρ p) (σ p) a <;> by_cases hsb : satSO (ρ p) (σ p) b
          · simp [(evalSOBool_iff_satSO _ _ _).mpr hsa, (evalSOBool_iff_satSO _ _ _).mpr hsb,
              (evalSOBool_iff_satSO (.and a b) _ _).mpr ⟨hsa, hsb⟩]
          · have hfb : evalSOBool (ρ p) (σ p) b = false := by
              by_contra ht; exact hsb ((evalSOBool_iff_satSO _ _ _).mp (Bool.eq_true_of_not_eq_false ht))
            have hfab : evalSOBool (ρ p) (σ p) (.and a b) = false := by
              by_contra ht; exact hsb ((evalSOBool_iff_satSO (.and a b) _ _).mp (Bool.eq_true_of_not_eq_false ht)).2
            simp [hfb, hfab]
          · have hfa : evalSOBool (ρ p) (σ p) a = false := by
              by_contra ht; exact hsa ((evalSOBool_iff_satSO _ _ _).mp (Bool.eq_true_of_not_eq_false ht))
            have hfab : evalSOBool (ρ p) (σ p) (.and a b) = false := by
              by_contra ht; exact hsa ((evalSOBool_iff_satSO (.and a b) _ _).mp (Bool.eq_true_of_not_eq_false ht)).1
            simp [hfa, hfab]
          · have hfa : evalSOBool (ρ p) (σ p) a = false := by
              by_contra ht; exact hsa ((evalSOBool_iff_satSO _ _ _).mp (Bool.eq_true_of_not_eq_false ht))
            have hfab : evalSOBool (ρ p) (σ p) (.and a b) = false := by
              by_contra ht; exact hsa ((evalSOBool_iff_satSO (.and a b) _ _).mp (Bool.eq_true_of_not_eq_false ht)).1
            simp [hfa, hfab])
  | .or a b, h, ρ, σ, hρ, hσ => by
      simp only [IsDeltaB, isSigmaB_succ_or, isPiB_succ_or, Bool.and_eq_true] at h
      have ha : IsDeltaB (lvl + 1) a = true := by simp [IsDeltaB, h.1.1, h.2.1]
      have hb : IsDeltaB (lvl + 1) b = true := by simp [IsDeltaB, h.1.2, h.2.2]
      exact (inBM_FP_SigmaP_orBool (isDeltaB_eval_inBM_FP_SigmaP lvl a ha hρ hσ)
        (isDeltaB_eval_inBM_FP_SigmaP lvl b hb hρ hσ)).of_eq fun p => congrArg (fun x => [x]) (by
          by_cases hsa : satSO (ρ p) (σ p) a <;> by_cases hsb : satSO (ρ p) (σ p) b
          · simp [(evalSOBool_iff_satSO _ _ _).mpr hsa,
              (evalSOBool_iff_satSO (.or a b) _ _).mpr (Or.inl hsa)]
          · simp [(evalSOBool_iff_satSO _ _ _).mpr hsa,
              (evalSOBool_iff_satSO (.or a b) _ _).mpr (Or.inl hsa)]
          · simp [(evalSOBool_iff_satSO _ _ _).mpr hsb,
              (evalSOBool_iff_satSO (.or a b) _ _).mpr (Or.inr hsb)]
          · have hfa : evalSOBool (ρ p) (σ p) a = false := by
              by_contra ht; exact hsa ((evalSOBool_iff_satSO _ _ _).mp (Bool.eq_true_of_not_eq_false ht))
            have hfb : evalSOBool (ρ p) (σ p) b = false := by
              by_contra ht; exact hsb ((evalSOBool_iff_satSO _ _ _).mp (Bool.eq_true_of_not_eq_false ht))
            have hfab : evalSOBool (ρ p) (σ p) (.or a b) = false := by
              by_contra ht
              rcases (evalSOBool_iff_satSO (.or a b) _ _).mp (Bool.eq_true_of_not_eq_false ht) with h1 | h2
              · exact hsa h1
              · exact hsb h2
            simp [hfa, hfb, hfab])
  | .imp a b, h, ρ, σ, hρ, hσ => by
      simp only [IsDeltaB, isSigmaB_succ_imp, isPiB_succ_imp, Bool.and_eq_true] at h
      have ha : IsDeltaB (lvl + 1) a = true := by simp [IsDeltaB, h.1.1, h.2.1]
      have hb : IsDeltaB (lvl + 1) b = true := by simp [IsDeltaB, h.1.2, h.2.2]
      exact (inBM_FP_SigmaP_orBool
        (inBM_FP_SigmaP_notBool (isDeltaB_eval_inBM_FP_SigmaP lvl a ha hρ hσ))
        (isDeltaB_eval_inBM_FP_SigmaP lvl b hb hρ hσ)).of_eq fun p => congrArg (fun x => [x]) (by
          by_cases hsa : satSO (ρ p) (σ p) a <;> by_cases hsb : satSO (ρ p) (σ p) b
          · simp [(evalSOBool_iff_satSO _ _ _).mpr hsb,
              (evalSOBool_iff_satSO (.imp a b) _ _).mpr fun _ => hsb]
          · have hta := (evalSOBool_iff_satSO a (ρ p) (σ p)).mpr hsa
            have hfb : evalSOBool (ρ p) (σ p) b = false := by
              by_contra ht; exact hsb ((evalSOBool_iff_satSO _ _ _).mp (Bool.eq_true_of_not_eq_false ht))
            have hfab : evalSOBool (ρ p) (σ p) (.imp a b) = false := by
              by_contra ht
              exact hsb ((evalSOBool_iff_satSO (.imp a b) _ _).mp (Bool.eq_true_of_not_eq_false ht) hsa)
            simp [hta, hfb, hfab]
          · have hfa : evalSOBool (ρ p) (σ p) a = false := by
              by_contra ht; exact hsa ((evalSOBool_iff_satSO _ _ _).mp (Bool.eq_true_of_not_eq_false ht))
            simp [hfa, (evalSOBool_iff_satSO (.imp a b) _ _).mpr fun ha => absurd ha hsa]
          · have hfa : evalSOBool (ρ p) (σ p) a = false := by
              by_contra ht; exact hsa ((evalSOBool_iff_satSO _ _ _).mp (Bool.eq_true_of_not_eq_false ht))
            simp [hfa, (evalSOBool_iff_satSO (.imp a b) _ _).mpr fun ha => absurd ha hsa])
  | .exStr Y t ψ, h, ρ, σ, hρ, hσ => by
      have hlow : IsSigmaOrPiB lvl (.exStr Y t ψ) = true := by
        have h1 := isStrictPi_exStr_false lvl Y t ψ
        simp only [IsDeltaB, Bool.and_eq_true] at h
        simp only [isStrictPi, h.2, Bool.true_and, Bool.not_eq_false'] at h1
        exact h1
      exact inBM_FP_SigmaP_of_sigmaOrPi_eval (.exStr Y t ψ) hlow hρ hσ
  | .allStr Y t ψ, h, ρ, σ, hρ, hσ => by
      have hlow : IsSigmaOrPiB lvl (.allStr Y t ψ) = true := by
        have h1 := isStrictSigma_allStr_false lvl Y t ψ
        simp only [IsDeltaB, Bool.and_eq_true] at h
        simp only [isStrictSigma, h.1, Bool.true_and, Bool.not_eq_false'] at h1
        exact h1
      exact inBM_FP_SigmaP_of_sigmaOrPi_eval (.allStr Y t ψ) hlow hρ hσ
  | .bAll x b ψ, h, ρ, σ, hρ, hσ => by
      simp only [IsDeltaB, isSigmaB_succ_bAll, isPiB_succ_bAll, Bool.and_eq_true] at h
      have hψ : IsDeltaB (lvl + 1) ψ = true := by simp [IsDeltaB, h.1, h.2]
      have hbCore : CorePolyTimeFn (fun p => List.replicate (b.eval (ρ p) (σ p)) true) :=
        core_numTerm_eval b hρ hσ
      obtain ⟨cb, kb, hkb⟩ := inBM_FP_SigmaP_poly_len (lvl := 0) (corePolyTimeFn_to_inBM_FP_SigmaP hbCore)
      simp only [List.length_replicate] at hkb
      have hinit : InBM_FP_SigmaP lvl (fun _ => [true]) := inBM_FP_SigmaP_const [true]
      have hinitLen : ∀ p : Word, ([true] : Word).length ≤ 1 * (p.length + 1) ^ 0 := fun _ => by simp
      let ρ' : Word → Nat → Nat := fun q =>
        updateEnv (ρ (fstWord (fstWord q))) x (sndWord (fstWord q)).length
      let σ' : Word → Nat → Word := fun q => σ (fstWord (fstWord q))
      have hρ' : ∀ y, CorePolyTimeFn (fun q => List.replicate (ρ' q y) true) := by
        intro y
        by_cases hy : y = x
        · exact (core_toUnary (core_snd_of core_fst)).of_eq fun q => by simp [ρ', hy]
        · exact (core_comp (hρ y) (core_fst_of core_fst)).of_eq fun q => by simp [ρ', hy]
      have hσ' : ∀ Y, CorePolyTimeFn (fun q => σ' q Y) := fun Y =>
        core_comp (hσ Y) (core_fst_of core_fst)
      have hevψ := isDeltaB_eval_inBM_FP_SigmaP lvl ψ hψ hρ' hσ'
      have hacc := inBM_FP_SigmaP_headBool' (inBM_FP_SigmaP_snd (inBM_FP_SigmaP_id (lvl := lvl)))
      have hstep : InBM_FP_SigmaP lvl (fun q =>
          evalBQuantStep true ψ x ρ σ (fstWord (fstWord q)) (sndWord (fstWord q)).length (sndWord q)) :=
        (inBM_FP_SigmaP_andBool hacc hevψ).of_eq fun q => rfl
      have hloop := inBM_FP_SigmaP_loop cb kb 1 0 hbCore hkb hinit hinitLen hstep
        fun _ _ _ _ _ => by dsimp only [evalBQuantStep]; simp
      exact (inBM_FP_SigmaP_headBool' hloop).of_eq fun p => congrArg (fun z => [z]) (by
        have hf := evalBQuantStep_all_foldl ψ x ρ σ p 0 (b.eval (ρ p) (σ p)) true
        simp only [Nat.zero_add, Bool.true_and] at hf
        rw [hf]
        by_cases hsat : satSO (ρ p) (σ p) (.bAll x b ψ)
        · rw [(evalSOBool_iff_satSO (.bAll x b ψ) _ _).mpr hsat]
          rw [List.all_eq_true]
          intro k hk
          exact (evalSOBool_iff_satSO ψ _ _).mpr (hsat k (List.mem_range.mp hk))
        · have hf1 : evalSOBool (ρ p) (σ p) (.bAll x b ψ) = false := by
            by_contra ht; exact hsat ((evalSOBool_iff_satSO (.bAll x b ψ) _ _).mp (Bool.eq_true_of_not_eq_false ht))
          rw [hf1]
          by_contra hallt
          have hallt' := List.all_eq_true.mp (Bool.eq_true_of_not_eq_false hallt)
          exact hsat fun k hk => (evalSOBool_iff_satSO ψ _ _).mp (hallt' k (List.mem_range.mpr hk)))
  | .bEx x b ψ, h, ρ, σ, hρ, hσ => by
      simp only [IsDeltaB, isSigmaB_succ_bEx, isPiB_succ_bEx, Bool.and_eq_true] at h
      have hψ : IsDeltaB (lvl + 1) ψ = true := by simp [IsDeltaB, h.1, h.2]
      have hbCore : CorePolyTimeFn (fun p => List.replicate (b.eval (ρ p) (σ p)) true) :=
        core_numTerm_eval b hρ hσ
      obtain ⟨cb, kb, hkb⟩ := inBM_FP_SigmaP_poly_len (lvl := 0) (corePolyTimeFn_to_inBM_FP_SigmaP hbCore)
      simp only [List.length_replicate] at hkb
      have hinit : InBM_FP_SigmaP lvl (fun _ => [false]) := inBM_FP_SigmaP_const [false]
      have hinitLen : ∀ p : Word, ([false] : Word).length ≤ 1 * (p.length + 1) ^ 0 := fun _ => by simp
      let ρ' : Word → Nat → Nat := fun q =>
        updateEnv (ρ (fstWord (fstWord q))) x (sndWord (fstWord q)).length
      let σ' : Word → Nat → Word := fun q => σ (fstWord (fstWord q))
      have hρ' : ∀ y, CorePolyTimeFn (fun q => List.replicate (ρ' q y) true) := by
        intro y
        by_cases hy : y = x
        · exact (core_toUnary (core_snd_of core_fst)).of_eq fun q => by simp [ρ', hy]
        · exact (core_comp (hρ y) (core_fst_of core_fst)).of_eq fun q => by simp [ρ', hy]
      have hσ' : ∀ Y, CorePolyTimeFn (fun q => σ' q Y) := fun Y =>
        core_comp (hσ Y) (core_fst_of core_fst)
      have hevψ := isDeltaB_eval_inBM_FP_SigmaP lvl ψ hψ hρ' hσ'
      have hacc := inBM_FP_SigmaP_headBool' (inBM_FP_SigmaP_snd (inBM_FP_SigmaP_id (lvl := lvl)))
      have hstep : InBM_FP_SigmaP lvl (fun q =>
          evalBQuantStep false ψ x ρ σ (fstWord (fstWord q)) (sndWord (fstWord q)).length (sndWord q)) :=
        (inBM_FP_SigmaP_orBool hacc hevψ).of_eq fun q => rfl
      have hloop := inBM_FP_SigmaP_loop cb kb 1 0 hbCore hkb hinit hinitLen hstep
        fun _ _ _ _ _ => by dsimp only [evalBQuantStep]; simp
      exact (inBM_FP_SigmaP_headBool' hloop).of_eq fun p => congrArg (fun z => [z]) (by
        have hf := evalBQuantStep_ex_foldl ψ x ρ σ p 0 (b.eval (ρ p) (σ p)) false
        simp only [Nat.zero_add, Bool.false_or] at hf
        rw [hf]
        by_cases hsat : satSO (ρ p) (σ p) (.bEx x b ψ)
        · rw [(evalSOBool_iff_satSO (.bEx x b ψ) _ _).mpr hsat]
          obtain ⟨k, hk, hksat⟩ := hsat
          exact List.any_eq_true.mpr ⟨k, List.mem_range.mpr hk, (evalSOBool_iff_satSO ψ _ _).mpr hksat⟩
        · have hf1 : evalSOBool (ρ p) (σ p) (.bEx x b ψ) = false := by
            by_contra ht; exact hsat ((evalSOBool_iff_satSO (.bEx x b ψ) _ _).mp (Bool.eq_true_of_not_eq_false ht))
          rw [hf1]
          by_contra hanyt
          obtain ⟨k, hk, hkt⟩ := List.any_eq_true.mp (Bool.eq_true_of_not_eq_false hanyt)
          exact hsat ⟨k, List.mem_range.mp hk, (evalSOBool_iff_satSO ψ _ _).mp hkt⟩)

/-- Bounded-range vector witness checker parameterized by a subformula checker callback. -/
def checkWitDVec (x : Nat) (chk : (Nat → Nat) → (Nat → Word) → Word → Bool)
    (ρ : Nat → Nat) (σ : Nat → Word) : Nat → Nat → Word → Bool
  | _, 0, w => decide (w = [])
  | idx, rem + 1, w =>
      decide (w = pairWord (fstWord w) (sndWord w)) &&
      chk (updateEnv ρ x idx) σ (fstWord w) &&
      checkWitDVec x chk ρ σ (idx + 1) rem (sndWord w)

/-- Witness/counterexample checker `checkWitD` treating `IsDeltaB (lvl + 1)` as base leaves. -/
def checkWitD (lvl : Nat) (pol : Bool) (ρ : Nat → Nat) (σ : Nat → Word) (φ : SOFormula) (w : Word) :
    Bool :=
  if IsDeltaB (lvl + 1) φ then
    decide (w = []) && (if pol then evalSOBool ρ σ φ else !(evalSOBool ρ σ φ))
  else
    match φ, pol with
    | .s0 _, _ => false
    | .neg ψ, p => checkWitD lvl (!p) ρ σ ψ w
    | .and a b, true =>
        decide (w = pairWord (fstWord w) (sndWord w)) &&
        checkWitD lvl true ρ σ a (fstWord w) && checkWitD lvl true ρ σ b (sndWord w)
    | .and a b, false =>
        (decide (w = pairWord [false] (sndWord w)) && checkWitD lvl false ρ σ a (sndWord w)) ||
        (decide (w = pairWord [true] (sndWord w)) && checkWitD lvl false ρ σ b (sndWord w))
    | .or a b, true =>
        (decide (w = pairWord [false] (sndWord w)) && checkWitD lvl true ρ σ a (sndWord w)) ||
        (decide (w = pairWord [true] (sndWord w)) && checkWitD lvl true ρ σ b (sndWord w))
    | .or a b, false =>
        decide (w = pairWord (fstWord w) (sndWord w)) &&
        checkWitD lvl false ρ σ a (fstWord w) && checkWitD lvl false ρ σ b (sndWord w)
    | .imp a b, true =>
        (decide (w = pairWord [false] (sndWord w)) && checkWitD lvl false ρ σ a (sndWord w)) ||
        (decide (w = pairWord [true] (sndWord w)) && checkWitD lvl true ρ σ b (sndWord w))
    | .imp a b, false =>
        decide (w = pairWord (fstWord w) (sndWord w)) &&
        checkWitD lvl true ρ σ a (fstWord w) && checkWitD lvl false ρ σ b (sndWord w)
    | .bAll x b ψ, true =>
        checkWitDVec x (checkWitD lvl true · · ψ) ρ σ 0 (b.eval ρ σ) w
    | .bAll x b ψ, false =>
        let m := (fstWord w).length
        decide (w = pairWord (fstWord w) (sndWord w)) &&
        decide (fstWord w = List.replicate m true) &&
        decide (m < b.eval ρ σ) &&
        checkWitD lvl false (updateEnv ρ x m) σ ψ (sndWord w)
    | .bEx x b ψ, true =>
        let m := (fstWord w).length
        decide (w = pairWord (fstWord w) (sndWord w)) &&
        decide (fstWord w = List.replicate m true) &&
        decide (m < b.eval ρ σ) &&
        checkWitD lvl true (updateEnv ρ x m) σ ψ (sndWord w)
    | .bEx x b ψ, false =>
        checkWitDVec x (checkWitD lvl false · · ψ) ρ σ 0 (b.eval ρ σ) w
    | .exStr Y t ψ, true =>
        decide (w = pairWord (fstWord w) (sndWord w)) &&
        decide ((fstWord w).length = t.eval ρ σ) &&
        checkWitD lvl true ρ (updateEnv σ Y (fstWord w)) ψ (sndWord w)
    | .exStr _ _ _, false => false
    | .allStr _ _ _, true => false
    | .allStr Y t ψ, false =>
        decide (w = pairWord (fstWord w) (sndWord w)) &&
        decide ((fstWord w).length = t.eval ρ σ) &&
        checkWitD lvl false ρ (updateEnv σ Y (fstWord w)) ψ (sndWord w)

/-- Soundness of `checkWitDVec`. -/
theorem checkWitDVec_sound (x : Nat) (chk : (Nat → Nat) → (Nat → Word) → Word → Bool)
    (P : (Nat → Nat) → (Nat → Word) → Prop)
    (hchk : ∀ ρ σ w, chk ρ σ w = true → P ρ σ) :
    ∀ (ρ : Nat → Nat) (σ : Nat → Word) (idx rem : Nat) (w : Word),
      checkWitDVec x chk ρ σ idx rem w = true →
      ∀ k, idx ≤ k → k < idx + rem → P (updateEnv ρ x k) σ
  | _, _, _, 0, _, _, k, hk1, hk2 => by omega
  | ρ, σ, idx, rem + 1, w, hc, k, hk1, hk2 => by
      dsimp only [checkWitDVec] at hc
      simp only [Bool.and_eq_true] at hc
      rcases Nat.eq_or_lt_of_le hk1 with rfl | hgt
      · exact hchk _ σ (fstWord w) hc.1.2
      · exact checkWitDVec_sound x chk P hchk ρ σ (idx + 1) rem (sndWord w) hc.2 k hgt (by omega)

/-- Soundness of `checkWitD` against standard-model `satSO`. -/
theorem checkWitD_sound (lvl : Nat) :
    ∀ (φ : SOFormula) (pol : Bool) (ρ : Nat → Nat) (σ : Nat → Word) (w : Word),
      checkWitD lvl pol ρ σ φ w = true → if pol then satSO ρ σ φ else ¬ satSO ρ σ φ
  | φ, pol, ρ, σ, w, hc => by
      by_cases hlow : IsDeltaB (lvl + 1) φ = true
      · rw [checkWitD.eq_def] at hc
        simp only [hlow, ↓reduceIte, Bool.and_eq_true] at hc
        cases pol
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hc
          intro hsat
          have ht := (evalSOBool_iff_satSO φ ρ σ).mpr hsat
          rw [ht] at hc; cases hc.2
        · simp only [↓reduceIte] at hc
          exact (evalSOBool_iff_satSO φ ρ σ).mp hc.2
      · rw [checkWitD.eq_def] at hc
        simp only [hlow, Bool.false_eq_true, ↓reduceIte] at hc
        cases φ with
        | s0 φ₀ =>
            have : IsDeltaB (lvl + 1) (.s0 φ₀) = true := by simp [IsDeltaB]
            exact absurd this hlow
        | neg ψ =>
            have ih := checkWitD_sound lvl ψ (!pol) ρ σ w hc
            cases pol <;> simp_all [satSO]
        | and a b =>
            cases pol
            · simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
              rcases hc with ⟨_, ha⟩ | ⟨_, hb⟩
              · have := checkWitD_sound lvl a false ρ σ (sndWord w) ha
                simp only [Bool.false_eq_true, ↓reduceIte] at this
                intro ⟨h1, _⟩; exact this h1
              · have := checkWitD_sound lvl b false ρ σ (sndWord w) hb
                simp only [Bool.false_eq_true, ↓reduceIte] at this
                intro ⟨_, h2⟩; exact this h2
            · simp only [Bool.and_eq_true] at hc
              exact ⟨checkWitD_sound lvl a true ρ σ (fstWord w) hc.1.2,
                checkWitD_sound lvl b true ρ σ (sndWord w) hc.2⟩
        | or a b =>
            cases pol
            · simp only [Bool.and_eq_true] at hc
              rintro (h1 | h2)
              · exact checkWitD_sound lvl a false ρ σ (fstWord w) hc.1.2 h1
              · exact checkWitD_sound lvl b false ρ σ (sndWord w) hc.2 h2
            · simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
              rcases hc with ⟨_, ha⟩ | ⟨_, hb⟩
              · exact Or.inl (checkWitD_sound lvl a true ρ σ (sndWord w) ha)
              · exact Or.inr (checkWitD_sound lvl b true ρ σ (sndWord w) hb)
        | imp a b =>
            cases pol
            · simp only [Bool.and_eq_true] at hc
              intro himp
              exact checkWitD_sound lvl b false ρ σ (sndWord w) hc.2
                (himp (checkWitD_sound lvl a true ρ σ (fstWord w) hc.1.2))
            · simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
              rcases hc with ⟨_, ha⟩ | ⟨_, hb⟩
              · intro hsa; exact absurd hsa (checkWitD_sound lvl a false ρ σ (sndWord w) ha)
              · intro _; exact checkWitD_sound lvl b true ρ σ (sndWord w) hb
        | bAll x b ψ =>
            cases pol
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              intro hall
              exact checkWitD_sound lvl ψ false (updateEnv ρ x (fstWord w).length) σ (sndWord w) hc.2
                (hall (fstWord w).length hc.1.2)
            · intro k hk
              exact checkWitDVec_sound x (checkWitD lvl true · · ψ) (fun ρ' σ' => satSO ρ' σ' ψ)
                (fun ρ' σ' w' hw => checkWitD_sound lvl ψ true ρ' σ' w' hw)
                ρ σ 0 (b.eval ρ σ) w hc k (Nat.zero_le _) (by omega)
        | bEx x b ψ =>
            cases pol
            · intro ⟨k, hk, hsat⟩
              exact checkWitDVec_sound x (checkWitD lvl false · · ψ) (fun ρ' σ' => ¬ satSO ρ' σ' ψ)
                (fun ρ' σ' w' hw => checkWitD_sound lvl ψ false ρ' σ' w' hw)
                ρ σ 0 (b.eval ρ σ) w hc k (Nat.zero_le _) (by omega) hsat
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              exact ⟨(fstWord w).length, hc.1.2,
                checkWitD_sound lvl ψ true (updateEnv ρ x (fstWord w).length) σ (sndWord w) hc.2⟩
        | exStr Y t ψ =>
            cases pol
            · simp at hc
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              exact ⟨fstWord w, hc.1.2,
                checkWitD_sound lvl ψ true ρ (updateEnv σ Y (fstWord w)) (sndWord w) hc.2⟩
        | allStr Y t ψ =>
            cases pol
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              intro hall
              exact checkWitD_sound lvl ψ false ρ (updateEnv σ Y (fstWord w)) (sndWord w) hc.2
                (hall (fstWord w) hc.1.2)
            · simp at hc
termination_by φ _ _ _ _ _ => sizeOf φ

/-- Word-length upper bound on any witness accepted by `checkWitDVec`. -/
theorem checkWitDVec_len_le (x : Nat) (chk : (Nat → Nat) → (Nat → Word) → Word → Bool)
    (ρ : Nat → Nat) (σ : Nat → Word) (bound : Nat → Nat)
    (hchk : ∀ k w, chk (updateEnv ρ x k) σ w = true → w.length ≤ bound k) :
    ∀ (idx rem : Nat) (w : Word),
      checkWitDVec x chk ρ σ idx rem w = true →
      w.length ≤ rem * (2 * (Finset.sup (Finset.range (idx + rem)) bound) + 2)
  | _, 0, w, hc => by
      dsimp only [checkWitDVec] at hc
      rw [decide_eq_true_eq] at hc
      subst hc; simp
  | idx, rem + 1, w, hc => by
      dsimp only [checkWitDVec] at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hhead : (fstWord w).length ≤ Finset.sup (Finset.range (idx + (rem + 1))) bound :=
        le_trans (hchk idx (fstWord w) hc.1.2)
          (Finset.le_sup (Finset.mem_range.mpr (by omega)))
      have htail := checkWitDVec_len_le x chk ρ σ bound hchk (idx + 1) rem (sndWord w) hc.2
      have hsup : Finset.sup (Finset.range ((idx + 1) + rem)) bound ≤
          Finset.sup (Finset.range (idx + (rem + 1))) bound :=
        Finset.sup_mono (Finset.range_mono (by omega))
      have hpair : w.length = 2 * (fstWord w).length + (sndWord w).length + 1 := by
        conv_lhs => rw [hc.1.1]
        exact pairWord_length _ _
      calc w.length ≤ 2 * Finset.sup (Finset.range (idx + (rem + 1))) bound +
              rem * (2 * Finset.sup (Finset.range (idx + (rem + 1))) bound + 2) + 1 := by
            have := Nat.mul_le_mul_left rem (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hsup) 2)
            omega
        _ ≤ (rem + 1) * (2 * Finset.sup (Finset.range (idx + (rem + 1))) bound + 2) := by
            rw [Nat.add_mul, Nat.one_mul]; omega

/-- Witness length accepted by `checkWitD` is bounded by `witBound`. -/
theorem checkWitD_len_le (lvl : Nat) :
    ∀ (φ : SOFormula) (pol : Bool) (ρ : Nat → Nat) (σ : Nat → Word) (w : Word),
      checkWitD lvl pol ρ σ φ w = true →
      w.length ≤ witBound ρ (fun Y => (σ Y).length) φ
  | φ, pol, ρ, σ, w, hc => by
      by_cases hlow : IsDeltaB (lvl + 1) φ = true
      · rw [checkWitD.eq_def] at hc
        simp only [hlow, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc
        rw [hc.1]; simp
      · rw [checkWitD.eq_def] at hc
        simp only [hlow, Bool.false_eq_true, ↓reduceIte] at hc
        cases φ with
        | s0 φ₀ =>
            have : IsDeltaB (lvl + 1) (.s0 φ₀) = true := by simp [IsDeltaB]
            exact absurd this hlow
        | neg ψ =>
            exact checkWitD_len_le lvl ψ (!pol) ρ σ w hc
        | and a b | or a b | imp a b =>
            cases pol <;> simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc <;>
              dsimp only [witBound] <;>
              first
              | (rcases hc with ⟨hp, hc'⟩ | ⟨hp, hc'⟩
                 · have hs := checkWitD_len_le lvl _ _ ρ σ (sndWord w) hc'
                   conv_lhs => rw [hp]; rw [pairWord_length]
                   simp; omega
                 · have hs := checkWitD_len_le lvl _ _ ρ σ (sndWord w) hc'
                   conv_lhs => rw [hp]; rw [pairWord_length]
                   simp; omega)
              | (have h1 := checkWitD_len_le lvl _ _ ρ σ (fstWord w) hc.1.2
                 have h2 := checkWitD_len_le lvl _ _ ρ σ (sndWord w) hc.2
                 conv_lhs => rw [hc.1.1]; rw [pairWord_length]
                 omega)
        | bAll x b ψ | bEx x b ψ =>
            dsimp only [witBound]
            have hchoice : ∀ p' : Bool,
                (let m := (fstWord w).length
                 decide (w = pairWord (fstWord w) (sndWord w)) &&
                 decide (fstWord w = List.replicate m true) &&
                 decide (m < b.eval ρ σ) &&
                 checkWitD lvl p' (updateEnv ρ x m) σ ψ (sndWord w)) = true →
                w.length ≤ (b.evalLen ρ (fun Y => (σ Y).length) + 1) *
                  (2 * witBound (updateEnv ρ x (b.evalLen ρ (fun Y => (σ Y).length)))
                    (fun Y => (σ Y).length) ψ + 2) + 2 := by
              intro p' hch
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hch
              have hm : (fstWord w).length ≤ b.evalLen ρ (fun Y => (σ Y).length) := by
                have he : b.eval ρ σ = b.evalLen ρ (fun Y => (σ Y).length) := rfl
                omega
              have hsub := checkWitD_len_le lvl ψ p' (updateEnv ρ x (fstWord w).length) σ (sndWord w) hch.2
              have hmono : witBound (updateEnv ρ x (fstWord w).length) (fun Y => (σ Y).length) ψ ≤
                  witBound (updateEnv ρ x (b.evalLen ρ (fun Y => (σ Y).length)))
                    (fun Y => (σ Y).length) ψ :=
                witBound_mono ψ (fun y => by by_cases hy : y = x <;> simp [updateEnv, hy, hm])
                  fun _ => le_rfl
              have hpair : w.length = 2 * (fstWord w).length + (sndWord w).length + 1 := by
                conv_lhs => rw [hch.1.1.1]; exact pairWord_length _ _
              have hmul : 2 * (fstWord w).length +
                  witBound (updateEnv ρ x (b.evalLen ρ (fun Y => (σ Y).length)))
                    (fun Y => (σ Y).length) ψ + 1 ≤
                  1 * (2 * witBound (updateEnv ρ x (b.evalLen ρ (fun Y => (σ Y).length)))
                    (fun Y => (σ Y).length) ψ + 2) +
                    2 * b.evalLen ρ (fun Y => (σ Y).length) := by omega
              have hpos : 1 ≤ b.evalLen ρ (fun Y => (σ Y).length) + 1 := by omega
              calc w.length ≤ 2 * b.evalLen ρ (fun Y => (σ Y).length) +
                      witBound (updateEnv ρ x (b.evalLen ρ (fun Y => (σ Y).length)))
                        (fun Y => (σ Y).length) ψ + 1 := by omega
                _ ≤ (b.evalLen ρ (fun Y => (σ Y).length) + 1) *
                      (2 * witBound (updateEnv ρ x (b.evalLen ρ (fun Y => (σ Y).length)))
                        (fun Y => (σ Y).length) ψ + 2) + 2 := by
                    nlinarith
            have hvec : ∀ p' : Bool,
                checkWitDVec x (checkWitD lvl p' · · ψ) ρ σ 0 (b.eval ρ σ) w = true →
                w.length ≤ (b.evalLen ρ (fun Y => (σ Y).length) + 1) *
                  (2 * witBound (updateEnv ρ x (b.evalLen ρ (fun Y => (σ Y).length)))
                    (fun Y => (σ Y).length) ψ + 2) + 2 := by
              intro p' hv
              have hvlen := checkWitDVec_len_le x (checkWitD lvl p' · · ψ) ρ σ
                (fun k => witBound (updateEnv ρ x k) (fun Y => (σ Y).length) ψ)
                (fun k w' hw => checkWitD_len_le lvl ψ p' (updateEnv ρ x k) σ w' hw)
                0 (b.eval ρ σ) w hv
              have hsup : Finset.sup (Finset.range (0 + b.eval ρ σ))
                  (fun k => witBound (updateEnv ρ x k) (fun Y => (σ Y).length) ψ) ≤
                  witBound (updateEnv ρ x (b.evalLen ρ (fun Y => (σ Y).length)))
                    (fun Y => (σ Y).length) ψ := by
                refine Finset.sup_le fun k hk => ?_
                have hkle : k ≤ b.evalLen ρ (fun Y => (σ Y).length) := by
                  have hlt := Finset.mem_range.mp hk
                  have he : b.eval ρ σ = b.evalLen ρ (fun Y => (σ Y).length) := rfl
                  omega
                exact witBound_mono ψ (fun y => by by_cases hy : y = x <;> simp [updateEnv, hy, hkle])
                  fun _ => le_rfl
              have hmul : b.eval ρ σ * (2 * Finset.sup (Finset.range (0 + b.eval ρ σ))
                  (fun k => witBound (updateEnv ρ x k) (fun Y => (σ Y).length) ψ) + 2) ≤
                  (b.evalLen ρ (fun Y => (σ Y).length) + 1) *
                    (2 * witBound (updateEnv ρ x (b.evalLen ρ (fun Y => (σ Y).length)))
                      (fun Y => (σ Y).length) ψ + 2) := by
                have hbe : b.eval ρ σ ≤ b.evalLen ρ (fun Y => (σ Y).length) + 1 := by
                  have he : b.eval ρ σ = b.evalLen ρ (fun Y => (σ Y).length) := rfl
                  omega
                exact Nat.mul_le_mul hbe (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hsup) 2)
              omega
            cases pol <;> first | exact hchoice _ hc | exact hvec _ hc
        | exStr Y t ψ =>
            cases pol
            · simp at hc
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              dsimp only [witBound]
              have ht : (fstWord w).length = t.evalLen ρ (fun Y => (σ Y).length) := hc.1.2
              have hsub := checkWitD_len_le lvl ψ true ρ (updateEnv σ Y (fstWord w)) (sndWord w) hc.2
              have hupd : (fun Z => (updateEnv σ Y (fstWord w) Z).length) =
                  updateEnv (fun Z => (σ Z).length) Y (t.evalLen ρ (fun Z => (σ Z).length)) := by
                funext Z; by_cases hZ : Z = Y <;> simp [updateEnv, hZ, ht]
              rw [hupd] at hsub
              conv_lhs => rw [hc.1.1]; rw [pairWord_length]
              omega
        | allStr Y t ψ =>
            cases pol
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              dsimp only [witBound]
              have ht : (fstWord w).length = t.evalLen ρ (fun Y => (σ Y).length) := hc.1.2
              have hsub := checkWitD_len_le lvl ψ false ρ (updateEnv σ Y (fstWord w)) (sndWord w) hc.2
              have hupd : (fun Z => (updateEnv σ Y (fstWord w) Z).length) =
                  updateEnv (fun Z => (σ Z).length) Y (t.evalLen ρ (fun Z => (σ Z).length)) := by
                funext Z; by_cases hZ : Z = Y <;> simp [updateEnv, hZ, ht]
              rw [hupd] at hsub
              conv_lhs => rw [hc.1.1]; rw [pairWord_length]
              omega
            · simp at hc
termination_by φ _ _ _ _ => sizeOf φ

/-- Polynomial upper bound on any witness accepted by `checkWitD` in `u.length + 1`. -/
theorem checkWitD_poly_len (lvl : Nat) (φ : SOFormula) :
    ∃ c k : Nat, ∀ (u : Word) (pol : Bool) (w : Word),
      checkWitD lvl pol (numEnvOf u) (strEnvOf u) φ w = true →
      w.length ≤ c * (u.length + 1) ^ k := by
  obtain ⟨c₀, k, hpoly⟩ := witBound_poly_len φ
  refine ⟨c₀ * 2 ^ k, k, fun u pol w hc => ?_⟩
  let B := u.length + 2
  have hlen := checkWitD_len_le lvl φ pol (numEnvOf u) (strEnvOf u) w hc
  have hmono : witBound (numEnvOf u) (fun Y => (strEnvOf u Y).length) φ ≤
      witBound (fun _ => B) (fun _ => B) φ :=
    witBound_mono φ
      (fun y => Nat.le_trans (numEnvOf_le u y) (by omega))
      (fun Y => Nat.le_trans (strEnvOf_len_le u Y) (by omega))
  have hB := Nat.le_trans (Nat.le_trans hlen hmono) (hpoly B (by omega))
  have hB2 : B ^ k ≤ 2 ^ k * (u.length + 1) ^ k := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by omega) k
  calc w.length ≤ c₀ * B ^ k := hB
    _ ≤ c₀ * (2 ^ k * (u.length + 1) ^ k) := Nat.mul_le_mul_left c₀ hB2
    _ = c₀ * 2 ^ k * (u.length + 1) ^ k := by ring

/-- Iterative loop step for `checkWitDVec` over encoded `(u, w)` inputs. -/
private def checkWitDVecStep (lvl : Nat) (pol : Bool) (φ : SOFormula) (x : Nat)
    (p : Word) (t : Nat) (s : Word) : Word :=
  let u := fstWord p
  let ok := (fstWord s).headD false
  let curW := sndWord s
  let u' := updNumEnv x (List.replicate t true) u
  let ok' := ok && decide (curW = pairWord (fstWord curW) (sndWord curW)) &&
    checkWitD lvl pol (numEnvOf u') (strEnvOf u') φ (fstWord curW)
  let out := pairWord [ok'] (sndWord curW)
  if out.length ≤ (sndWord p).length + 3 then out else s

private theorem checkWitDVecStep_eq (lvl : Nat) (pol : Bool) (φ : SOFormula) (x : Nat)
    (p : Word) (idx rem : Nat) :
    ∀ (ok : Bool) (curW : Word), curW.length ≤ (sndWord p).length →
      let res := (List.range rem).foldl (fun s k =>
        checkWitDVecStep lvl pol φ x p (idx + k) s) (pairWord [ok] curW)
      ((fstWord res).headD false && decide (sndWord res = [])) =
        (ok && checkWitDVec x (checkWitD lvl pol · · φ) (numEnvOf (fstWord p))
          (strEnvOf (fstWord p)) idx rem curW) := by
  induction rem generalizing idx with
  | zero =>
      intro ok curW _
      simp only [List.range_zero, List.foldl_nil, fstWord_pairWord, sndWord_pairWord,
        List.headD_cons]
      rw [checkWitDVec.eq_def]
  | succ rem ih =>
      intro ok curW hle
      have hrange : ∀ n, List.range (n + 1) = [0] ++ (List.range n).map (· + 1) := by
        intro n; induction n with
        | zero => rfl
        | succ m ihm =>
            calc List.range (m + 2) = List.range (m + 1) ++ [m + 1] := List.range_succ
              _ = ([0] ++ (List.range m).map (· + 1)) ++ [m + 1] := by rw [ihm]
              _ = [0] ++ ((List.range m).map (· + 1) ++ [m + 1]) := List.append_assoc _ _ _
              _ = [0] ++ ((List.range m ++ [m]).map (· + 1)) := by simp [List.map_append]
              _ = [0] ++ (List.range (m + 1)).map (· + 1) := by rw [← List.range_succ]
      rw [hrange rem, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
      have hstep0 :
          checkWitDVecStep lvl pol φ x p (idx + 0) (pairWord [ok] curW) =
          pairWord [ok && decide (curW = pairWord (fstWord curW) (sndWord curW)) &&
            checkWitD lvl pol (updateEnv (numEnvOf (fstWord p)) x idx)
              (strEnvOf (fstWord p)) φ (fstWord curW)] (sndWord curW) := by
        dsimp only [checkWitDVecStep]
        rw [fstWord_pairWord, sndWord_pairWord, List.headD_cons, Nat.add_zero]
        simp only [numEnvOf_updNumEnv, strEnvOf_updNumEnv, List.length_replicate]
        exact ite_eq_left_iff.mpr fun hnot => absurd (by
          rw [pairWord_length]
          have hs := sndWord_length_le curW
          simp only [List.length_singleton]
          omega) hnot
      rw [hstep0]
      have hcongr (initW : Word) : (List.range rem).foldl (fun s k =>
          checkWitDVecStep lvl pol φ x p (idx + (k + 1)) s) initW =
          (List.range rem).foldl (fun s k =>
            checkWitDVecStep lvl pol φ x p ((idx + 1) + k) s) initW := by
        congr 1; funext s k; rw [Nat.add_assoc, Nat.add_comm 1 k]
      rw [hcongr _]
      have ih_res := ih (idx + 1)
        (ok && decide (curW = pairWord (fstWord curW) (sndWord curW)) &&
          checkWitD lvl pol (updateEnv (numEnvOf (fstWord p)) x idx)
            (strEnvOf (fstWord p)) φ (fstWord curW))
        (sndWord curW) (Nat.le_trans (sndWord_length_le curW) hle)
      dsimp only at ih_res ⊢
      rw [ih_res]
      conv_rhs => rw [checkWitDVec.eq_def]
      simp only [Bool.and_assoc]

/-- Shared `InBM_FP_SigmaP` transducer for `checkWitDVec`. -/
private theorem checkWitDVec_inBM_FP_SigmaP {lvl : Nat} {pol : Bool} {ψ : SOFormula} (x : Nat)
    (b : NumTerm)
    (ih : InBM_FP_SigmaP lvl (fun p =>
      [checkWitD lvl pol (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) ψ (sndWord p)])) :
    InBM_FP_SigmaP lvl (fun p =>
      [checkWitDVec x (checkWitD lvl pol · · ψ) (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) 0
        (b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) (sndWord p)]) := by
  have hbCore : CorePolyTimeFn (fun p =>
      List.replicate (b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) true) :=
    core_numTerm_eval b core_fstNumEnv core_fstStrEnv
  obtain ⟨cb, kb, hkb⟩ := inBM_FP_SigmaP_poly_len (lvl := 0) (corePolyTimeFn_to_inBM_FP_SigmaP hbCore)
  simp only [List.length_replicate] at hkb
  let init : Word → Word := fun p => pairWord [true] (sndWord p)
  have hinit : InBM_FP_SigmaP lvl init :=
    inBM_FP_SigmaP_pair (inBM_FP_SigmaP_const [true]) (inBM_FP_SigmaP_snd (inBM_FP_SigmaP_id (lvl := lvl)))
  have hinitLen : ∀ p : Word, (init p).length ≤ 3 * (p.length + 1) ^ 1 := fun p => by
    dsimp only [init]; rw [pairWord_length]
    have hs := sndWord_length_le p
    simp only [List.length_singleton, Nat.pow_one]
    omega
  have hstep : InBM_FP_SigmaP lvl (fun q =>
      checkWitDVecStep lvl pol ψ x (fstWord (fstWord q)) (sndWord (fstWord q)).length (sndWord q)) := by
    have hsFn : InBM_FP_SigmaP lvl sndWord :=
      inBM_FP_SigmaP_snd (lvl := lvl) (inBM_FP_SigmaP_id (lvl := lvl))
    have hu' : InBM_FP_SigmaP lvl (fun q =>
        updNumEnv x (List.replicate (sndWord (fstWord q)).length true) (fstWord (fstWord (fstWord q)))) :=
      corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl) (core_updNumEnv x
        (core_toUnary (core_snd_of core_fst)) (core_fst_of (core_fst_of core_fst)))
    have hcurW : InBM_FP_SigmaP lvl (fun q => sndWord (sndWord q)) :=
      inBM_FP_SigmaP_snd (lvl := lvl) hsFn
    have hok : InBM_FP_SigmaP lvl (fun q => [(fstWord (sndWord q)).headD false]) :=
      inBM_FP_SigmaP_headBool' (inBM_FP_SigmaP_fst (lvl := lvl) hsFn)
    have hpairW : InBM_FP_SigmaP lvl (fun q =>
        [decide (sndWord (sndWord q) = pairWord (fstWord (sndWord (sndWord q)))
          (sndWord (sndWord (sndWord q))))]) :=
      inBM_FP_SigmaP_wordEq hcurW
        (inBM_FP_SigmaP_pair (inBM_FP_SigmaP_fst hcurW) (inBM_FP_SigmaP_snd hcurW))
    have hsub : InBM_FP_SigmaP lvl (fun q =>
        [checkWitD lvl pol
          (numEnvOf (updNumEnv x (List.replicate (sndWord (fstWord q)).length true)
            (fstWord (fstWord (fstWord q)))))
          (strEnvOf (updNumEnv x (List.replicate (sndWord (fstWord q)).length true)
            (fstWord (fstWord (fstWord q)))))
          ψ (fstWord (sndWord (sndWord q)))]) :=
      (inBM_FP_SigmaP_comp ih
        (inBM_FP_SigmaP_pair hu' (inBM_FP_SigmaP_fst hcurW))).of_eq fun q => by simp
    have hok' := inBM_FP_SigmaP_andBool (inBM_FP_SigmaP_andBool hok hpairW) hsub
    have hout := inBM_FP_SigmaP_pair hok' (inBM_FP_SigmaP_snd hcurW)
    have hcond : InBM_FP_SigmaP lvl (fun q =>
        [decide ((pairWord [((fstWord (sndWord q)).headD false &&
            decide (sndWord (sndWord q) = pairWord (fstWord (sndWord (sndWord q)))
              (sndWord (sndWord (sndWord q)))) &&
            checkWitD lvl pol
              (numEnvOf (updNumEnv x (List.replicate (sndWord (fstWord q)).length true)
                (fstWord (fstWord (fstWord q)))))
              (strEnvOf (updNumEnv x (List.replicate (sndWord (fstWord q)).length true)
                (fstWord (fstWord (fstWord q)))))
              ψ (fstWord (sndWord (sndWord q))))]
            (sndWord (sndWord (sndWord q)))).length ≤
          (sndWord (fstWord (fstWord q))).length + 3)]) :=
      (inBM_FP_SigmaP_lenLe hout
        (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl)
          (core_append (core_snd_of (core_fst_of core_fst))
            (core_const [false, false, false])))).of_eq fun q => by
        simp [List.length_append]
    exact (inBM_FP_SigmaP_ite hcond hout hsFn).of_eq fun q => by
      dsimp only [checkWitDVecStep]
      simp only [decide_eq_true_eq]
  have hloop := inBM_FP_SigmaP_loop cb kb 3 1 hbCore hkb hinit hinitLen hstep
    (fun p t s _ hs => by
      dsimp only [checkWitDVecStep]
      split_ifs with hlen
      · have hsn := sndWord_length_le p
        simp only [Nat.pow_one] at hs ⊢
        omega
      · exact hs)
  have hres := inBM_FP_SigmaP_andBool
    (inBM_FP_SigmaP_headBool' (inBM_FP_SigmaP_fst hloop))
    (inBM_FP_SigmaP_wordEq (inBM_FP_SigmaP_snd hloop) (inBM_FP_SigmaP_const []))
  exact hres.of_eq fun p => by
    have hchk := checkWitDVecStep_eq lvl pol ψ x p 0
      (b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) true (sndWord p) le_rfl
    simp only [Nat.zero_add, Bool.true_and] at hchk
    exact congrArg (fun z => [z]) hchk

/-- Shared `InBM_FP_SigmaP` transducer for single bounded numeric choice in `checkWitD`. -/
private theorem checkWitDNumChoice_inBM_FP_SigmaP {lvl : Nat} {pol : Bool} {ψ : SOFormula} (x : Nat)
    (b : NumTerm)
    (ih : InBM_FP_SigmaP lvl (fun p =>
      [checkWitD lvl pol (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) ψ (sndWord p)])) :
    InBM_FP_SigmaP lvl (fun p =>
      [let m := (fstWord (sndWord p)).length
       decide (sndWord p = pairWord (fstWord (sndWord p)) (sndWord (sndWord p))) &&
       decide (fstWord (sndWord p) = List.replicate m true) &&
       decide (m < b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) &&
       checkWitD lvl pol (updateEnv (numEnvOf (fstWord p)) x m) (strEnvOf (fstWord p)) ψ
         (sndWord (sndWord p))]) := by
  have hbCore : CorePolyTimeFn (fun p =>
      List.replicate (b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) true) :=
    core_numTerm_eval b core_fstNumEnv core_fstStrEnv
  have hpa : InBM_FP_SigmaP lvl (fun p =>
      [decide (sndWord p = pairWord (fstWord (sndWord p)) (sndWord (sndWord p)))]) :=
    inBM_FP_SigmaP_wordEq (inBM_FP_SigmaP_snd (lvl := lvl) (inBM_FP_SigmaP_id (lvl := lvl)))
      (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl) (core_pair (core_fst_of core_snd) (core_snd_of core_snd)))
  have hun : InBM_FP_SigmaP lvl (fun p =>
      [decide (fstWord (sndWord p) = List.replicate (fstWord (sndWord p)).length true)]) :=
    inBM_FP_SigmaP_wordEq
      (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl) (core_fst_of core_snd))
      (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl) (core_toUnary (core_fst_of core_snd)))
  have hlt : InBM_FP_SigmaP lvl (fun p =>
      [decide ((fstWord (sndWord p)).length < b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p)))]) :=
    (inBM_FP_SigmaP_lenLt
      (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl) (core_fst_of core_snd))
      (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl) hbCore)).of_eq fun p => by simp
  have hsub : InBM_FP_SigmaP lvl (fun p =>
      [checkWitD lvl pol (updateEnv (numEnvOf (fstWord p)) x (fstWord (sndWord p)).length)
        (strEnvOf (fstWord p)) ψ (sndWord (sndWord p))]) :=
    (inBM_FP_SigmaP_comp ih
      (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl)
        (core_pair (core_updNumEnv x (core_fst_of core_snd) core_fst)
          (core_snd_of core_snd)))).of_eq fun p => by simp
  exact (inBM_FP_SigmaP_andBool (inBM_FP_SigmaP_andBool (inBM_FP_SigmaP_andBool hpa hun) hlt) hsub).of_eq
    fun p => rfl

/-- Shared `InBM_FP_SigmaP` transducer for bounded string existential/universal checking in `checkWitD`. -/
private theorem checkWitDStr_inBM_FP_SigmaP {lvl : Nat} {pol : Bool} {ψ : SOFormula} (Y : Nat)
    (t : NumTerm)
    (ih : InBM_FP_SigmaP lvl (fun p =>
      [checkWitD lvl pol (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) ψ (sndWord p)])) :
    InBM_FP_SigmaP lvl (fun p =>
      [decide (sndWord p = pairWord (fstWord (sndWord p)) (sndWord (sndWord p))) &&
       decide ((fstWord (sndWord p)).length = t.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) &&
       checkWitD lvl pol (numEnvOf (fstWord p))
         (updateEnv (strEnvOf (fstWord p)) Y (fstWord (sndWord p))) ψ (sndWord (sndWord p))]) := by
  have htCore : CorePolyTimeFn (fun p =>
      List.replicate (t.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) true) :=
    core_numTerm_eval t core_fstNumEnv core_fstStrEnv
  have hpa : InBM_FP_SigmaP lvl (fun p =>
      [decide (sndWord p = pairWord (fstWord (sndWord p)) (sndWord (sndWord p)))]) :=
    inBM_FP_SigmaP_wordEq (inBM_FP_SigmaP_snd (lvl := lvl) (inBM_FP_SigmaP_id (lvl := lvl)))
      (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl) (core_pair (core_fst_of core_snd) (core_snd_of core_snd)))
  have hlen : InBM_FP_SigmaP lvl (fun p =>
      [decide ((fstWord (sndWord p)).length = t.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p)))]) :=
    (inBM_FP_SigmaP_lenEq
      (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl) (core_fst_of core_snd))
      (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl) htCore)).of_eq fun p => by simp
  have hsub : InBM_FP_SigmaP lvl (fun p =>
      [checkWitD lvl pol (numEnvOf (fstWord p))
        (updateEnv (strEnvOf (fstWord p)) Y (fstWord (sndWord p))) ψ (sndWord (sndWord p))]) :=
    (inBM_FP_SigmaP_comp ih
      (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl)
        (core_pair (core_updStrEnv Y (core_fst_of core_snd) core_fst)
          (core_snd_of core_snd)))).of_eq fun p => by simp
  exact (inBM_FP_SigmaP_andBool (inBM_FP_SigmaP_andBool hpa hlen) hsub).of_eq fun p => rfl

/-- Shared `InBM_FP_SigmaP` transducer for `IsDeltaB (lvl + 1) φ = true` leaves in `checkWitD`. -/
private theorem checkWitDLow_inBM_FP_SigmaP {lvl : Nat} {φ : SOFormula}
    (hlow : IsDeltaB (lvl + 1) φ = true) (pol : Bool) :
    InBM_FP_SigmaP lvl (fun p =>
      [decide (sndWord p = []) &&
       (if pol then evalSOBool (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) φ
        else !(evalSOBool (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) φ))]) := by
  have hev : InBM_FP_SigmaP lvl (fun p =>
      [evalSOBool (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) φ]) :=
    isDeltaB_eval_inBM_FP_SigmaP lvl φ hlow core_fstNumEnv core_fstStrEnv
  have hpol : InBM_FP_SigmaP lvl (fun p =>
      [if pol then evalSOBool (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) φ
       else !(evalSOBool (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) φ)]) := by
    cases pol
    · exact inBM_FP_SigmaP_notBool hev
    · exact hev
  exact inBM_FP_SigmaP_andBool
    (inBM_FP_SigmaP_wordEq (inBM_FP_SigmaP_snd (lvl := lvl) (inBM_FP_SigmaP_id (lvl := lvl)))
      (inBM_FP_SigmaP_const []))
    hpol

/-- Shared `InBM_FP_SigmaP` transducer for conjunctive two-subformula checking in `checkWitD`. -/
private theorem checkWitDConj_inBM_FP_SigmaP {lvl : Nat} {pa pb : Bool} {a b : SOFormula}
    (iha : InBM_FP_SigmaP lvl (fun p =>
      [checkWitD lvl pa (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) a (sndWord p)]))
    (ihb : InBM_FP_SigmaP lvl (fun p =>
      [checkWitD lvl pb (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) b (sndWord p)])) :
    InBM_FP_SigmaP lvl (fun p =>
      [decide (sndWord p = pairWord (fstWord (sndWord p)) (sndWord (sndWord p))) &&
       checkWitD lvl pa (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) a (fstWord (sndWord p)) &&
       checkWitD lvl pb (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) b (sndWord (sndWord p))]) := by
  have hpa : InBM_FP_SigmaP lvl (fun p =>
      [decide (sndWord p = pairWord (fstWord (sndWord p)) (sndWord (sndWord p)))]) :=
    inBM_FP_SigmaP_wordEq (inBM_FP_SigmaP_snd (lvl := lvl) (inBM_FP_SigmaP_id (lvl := lvl)))
      (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl) (core_pair (core_fst_of core_snd) (core_snd_of core_snd)))
  have ha : InBM_FP_SigmaP lvl (fun p =>
      [checkWitD lvl pa (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) a (fstWord (sndWord p))]) :=
    (inBM_FP_SigmaP_comp iha
      (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl) (core_pair core_fst (core_fst_of core_snd)))).of_eq
      fun p => by simp
  have hb : InBM_FP_SigmaP lvl (fun p =>
      [checkWitD lvl pb (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) b (sndWord (sndWord p))]) :=
    (inBM_FP_SigmaP_comp ihb
      (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl) (core_pair core_fst (core_snd_of core_snd)))).of_eq
      fun p => by simp
  exact (inBM_FP_SigmaP_andBool (inBM_FP_SigmaP_andBool hpa ha) hb).of_eq fun p => rfl

/-- Shared `InBM_FP_SigmaP` transducer for tagged disjunctive checking in `checkWitD`. -/
private theorem checkWitDDisj_inBM_FP_SigmaP {lvl : Nat} {pa pb : Bool} {a b : SOFormula}
    (iha : InBM_FP_SigmaP lvl (fun p =>
      [checkWitD lvl pa (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) a (sndWord p)]))
    (ihb : InBM_FP_SigmaP lvl (fun p =>
      [checkWitD lvl pb (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) b (sndWord p)])) :
    InBM_FP_SigmaP lvl (fun p =>
      [(decide (sndWord p = pairWord [false] (sndWord (sndWord p))) &&
          checkWitD lvl pa (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) a (sndWord (sndWord p))) ||
       (decide (sndWord p = pairWord [true] (sndWord (sndWord p))) &&
          checkWitD lvl pb (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) b (sndWord (sndWord p)))]) := by
  have ht0 : InBM_FP_SigmaP lvl (fun p =>
      [decide (sndWord p = pairWord [false] (sndWord (sndWord p)))]) :=
    inBM_FP_SigmaP_wordEq (inBM_FP_SigmaP_snd (lvl := lvl) (inBM_FP_SigmaP_id (lvl := lvl)))
      (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl) (core_pair (core_const [false]) (core_snd_of core_snd)))
  have ht1 : InBM_FP_SigmaP lvl (fun p =>
      [decide (sndWord p = pairWord [true] (sndWord (sndWord p)))]) :=
    inBM_FP_SigmaP_wordEq (inBM_FP_SigmaP_snd (lvl := lvl) (inBM_FP_SigmaP_id (lvl := lvl)))
      (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl) (core_pair (core_const [true]) (core_snd_of core_snd)))
  have ha : InBM_FP_SigmaP lvl (fun p =>
      [checkWitD lvl pa (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) a (sndWord (sndWord p))]) :=
    (inBM_FP_SigmaP_comp iha
      (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl) (core_pair core_fst (core_snd_of core_snd)))).of_eq
      fun p => by simp
  have hb : InBM_FP_SigmaP lvl (fun p =>
      [checkWitD lvl pb (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) b (sndWord (sndWord p))]) :=
    (inBM_FP_SigmaP_comp ihb
      (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl) (core_pair core_fst (core_snd_of core_snd)))).of_eq
      fun p => by simp
  exact (inBM_FP_SigmaP_orBool (inBM_FP_SigmaP_andBool ht0 ha)
    (inBM_FP_SigmaP_andBool ht1 hb)).of_eq fun p => rfl

/-- Evaluating `checkWitD lvl pol` on an encoded `(u, w)` pair lies in `InBM_FP_SigmaP lvl`. -/
theorem checkWitD_inBM_FP_SigmaP (lvl : Nat) (φ : SOFormula) :
    ∀ (pol : Bool),
      InBM_FP_SigmaP lvl (fun p => [checkWitD lvl pol (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) φ
        (sndWord p)]) := by
  induction φ with
  | s0 φ₀ =>
      intro pol
      exact (checkWitDLow_inBM_FP_SigmaP (by simp [IsDeltaB] : IsDeltaB (lvl + 1) (.s0 φ₀) = true)
        pol).of_eq fun p => by conv_rhs => rw [checkWitD.eq_def]; simp [IsDeltaB]
  | neg ψ ih =>
      intro pol
      by_cases hlow : IsDeltaB (lvl + 1) (.neg ψ) = true
      · exact (checkWitDLow_inBM_FP_SigmaP hlow pol).of_eq fun p => by
          conv_rhs => rw [checkWitD.eq_def]; simp [hlow]
      · exact (ih (!pol)).of_eq fun p => by conv_rhs => rw [checkWitD.eq_def]; simp [hlow]
  | and a b iha ihb =>
      intro pol
      by_cases hlow : IsDeltaB (lvl + 1) (.and a b) = true
      · exact (checkWitDLow_inBM_FP_SigmaP hlow pol).of_eq fun p => by
          conv_rhs => rw [checkWitD.eq_def]; simp [hlow]
      · cases pol
        · exact (checkWitDDisj_inBM_FP_SigmaP (iha false) (ihb false)).of_eq fun p => by
            conv_rhs => rw [checkWitD.eq_def]; simp [hlow]
        · exact (checkWitDConj_inBM_FP_SigmaP (iha true) (ihb true)).of_eq fun p => by
            conv_rhs => rw [checkWitD.eq_def]; simp [hlow]
  | or a b iha ihb =>
      intro pol
      by_cases hlow : IsDeltaB (lvl + 1) (.or a b) = true
      · exact (checkWitDLow_inBM_FP_SigmaP hlow pol).of_eq fun p => by
          conv_rhs => rw [checkWitD.eq_def]; simp [hlow]
      · cases pol
        · exact (checkWitDConj_inBM_FP_SigmaP (iha false) (ihb false)).of_eq fun p => by
            conv_rhs => rw [checkWitD.eq_def]; simp [hlow]
        · exact (checkWitDDisj_inBM_FP_SigmaP (iha true) (ihb true)).of_eq fun p => by
            conv_rhs => rw [checkWitD.eq_def]; simp [hlow]
  | imp a b iha ihb =>
      intro pol
      by_cases hlow : IsDeltaB (lvl + 1) (.imp a b) = true
      · exact (checkWitDLow_inBM_FP_SigmaP hlow pol).of_eq fun p => by
          conv_rhs => rw [checkWitD.eq_def]; simp [hlow]
      · cases pol
        · exact (checkWitDConj_inBM_FP_SigmaP (iha true) (ihb false)).of_eq fun p => by
            conv_rhs => rw [checkWitD.eq_def]; simp [hlow]
        · exact (checkWitDDisj_inBM_FP_SigmaP (iha false) (ihb true)).of_eq fun p => by
            conv_rhs => rw [checkWitD.eq_def]; simp [hlow]
  | bAll x b ψ ih =>
      intro pol
      by_cases hlow : IsDeltaB (lvl + 1) (.bAll x b ψ) = true
      · exact (checkWitDLow_inBM_FP_SigmaP hlow pol).of_eq fun p => by
          conv_rhs => rw [checkWitD.eq_def]; simp [hlow]
      · cases pol
        · exact (checkWitDNumChoice_inBM_FP_SigmaP x b (ih false)).of_eq fun p => by
            conv_rhs => rw [checkWitD.eq_def]; simp [hlow]
        · exact (checkWitDVec_inBM_FP_SigmaP x b (ih true)).of_eq fun p => by
            conv_rhs => rw [checkWitD.eq_def]; simp [hlow]
  | bEx x b ψ ih =>
      intro pol
      by_cases hlow : IsDeltaB (lvl + 1) (.bEx x b ψ) = true
      · exact (checkWitDLow_inBM_FP_SigmaP hlow pol).of_eq fun p => by
          conv_rhs => rw [checkWitD.eq_def]; simp [hlow]
      · cases pol
        · exact (checkWitDVec_inBM_FP_SigmaP x b (ih false)).of_eq fun p => by
            conv_rhs => rw [checkWitD.eq_def]; simp [hlow]
        · exact (checkWitDNumChoice_inBM_FP_SigmaP x b (ih true)).of_eq fun p => by
            conv_rhs => rw [checkWitD.eq_def]; simp [hlow]
  | exStr Y t ψ ih =>
      intro pol
      by_cases hlow : IsDeltaB (lvl + 1) (.exStr Y t ψ) = true
      · exact (checkWitDLow_inBM_FP_SigmaP hlow pol).of_eq fun p => by
          conv_rhs => rw [checkWitD.eq_def]; simp [hlow]
      · cases pol
        · exact (inBM_FP_SigmaP_const [false]).of_eq fun p => by
            conv_rhs => rw [checkWitD.eq_def]; simp [hlow]
        · exact (checkWitDStr_inBM_FP_SigmaP Y t (ih true)).of_eq fun p => by
            conv_rhs => rw [checkWitD.eq_def]; simp [hlow]
  | allStr Y t ψ ih =>
      intro pol
      by_cases hlow : IsDeltaB (lvl + 1) (.allStr Y t ψ) = true
      · exact (checkWitDLow_inBM_FP_SigmaP hlow pol).of_eq fun p => by
          conv_rhs => rw [checkWitD.eq_def]; simp [hlow]
      · cases pol
        · exact (checkWitDStr_inBM_FP_SigmaP Y t (ih false)).of_eq fun p => by
            conv_rhs => rw [checkWitD.eq_def]; simp [hlow]
        · exact (inBM_FP_SigmaP_const [false]).of_eq fun p => by
            conv_rhs => rw [checkWitD.eq_def]; simp [hlow]

end DeltaLevelCheckers

section SlotWitnessing

/-- Auxiliary indexed conjunction of `checkWitD` over a list of `(pol, φ)` slots starting at slot `k`. -/
def allWitCheckFrom (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word) :
    Nat → List (Bool × SOFormula) → Word → Bool
  | _, [], _ => true
  | k, (pol, φ) :: rest, raw =>
      checkWitD lvl pol ρ σ φ (getSlot k raw) && allWitCheckFrom lvl ρ σ (k + 1) rest raw

/-- Conjunction of `checkWitD` over all `(pol, φ)` slots encoded in `raw`. -/
def AllWitCheck (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    (slots : List (Bool × SOFormula)) (raw : Word) : Bool :=
  allWitCheckFrom lvl ρ σ 0 slots raw

/-- Auxiliary indexed disjunction of `checkWitD` over a list of `(pol, φ)` slots starting at slot `k`. -/
def existsWitCheckFrom (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word) :
    Nat → List (Bool × SOFormula) → Word → Bool
  | _, [], _ => false
  | k, (pol, φ) :: rest, raw =>
      checkWitD lvl pol ρ σ φ (getSlot k raw) || existsWitCheckFrom lvl ρ σ (k + 1) rest raw

/-- Disjunction of `checkWitD` over all `(pol, φ)` slots encoded in `raw`. -/
def ExistsWitCheck (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    (slots : List (Bool × SOFormula)) (raw : Word) : Bool :=
  existsWitCheckFrom lvl ρ σ 0 slots raw

/-- Static slot-routing map reading entries from `w` according to `indices` (`none ↦ []`). -/
def packFromMap (indices : List (Option Nat)) (w : Word) : Word :=
  packWords (indices.map fun
    | none => []
    | some idx => getSlot idx w)

/-- Unfolding `getSlot k (packFromMap indices w)` directly into its mapped entry. -/
@[simp] theorem getSlot_packFromMap (k : Nat) (indices : List (Option Nat)) (w : Word) :
    getSlot k (packFromMap indices w) =
      match indices.getD k none with
      | none => []
      | some idx => getSlot idx w := by
  dsimp only [packFromMap]
  rw [getSlot_packWords]
  induction indices generalizing k with
  | nil => cases k <;> rfl
  | cons o rest ih =>
      cases k with
      | zero => cases o <;> rfl
      | succ m => exact ih m

/-- Every static slot-routing map `packFromMap indices` is polynomial-time computable (`CorePolyTimeFn`). -/
theorem core_packFromMap : ∀ (indices : List (Option Nat)), CorePolyTimeFn (packFromMap indices)
  | [] => (core_const []).of_eq fun _ => rfl
  | none :: rest =>
      (core_pair (core_const []) (core_packFromMap rest)).of_eq fun _ => rfl
  | some idx :: rest =>
      (core_pair (core_getSlot idx core_id) (core_packFromMap rest)).of_eq fun w => by
        simp [packFromMap, packWords]

/-- Output sanitization keeping only `checkWitD`-valid slot entries and zeroing invalid slots to `[]`. -/
def canonizeOutSlots (lvl : Nat) (u : Word) : List (Bool × SOFormula) → Word → Word
  | [], _ => []
  | (pol, ψ) :: rest, w =>
      let headW := fstWord w
      let kept := if checkWitD lvl pol (numEnvOf u) (strEnvOf u) ψ headW then headW else []
      pairWord kept (canonizeOutSlots lvl u rest (sndWord w))

/-- Evaluating `canonizeOutSlots lvl` on `(u, w)` lies in `InBM_FP_SigmaP lvl`. -/
theorem canonizeOutSlots_inBM_FP_SigmaP (lvl : Nat) :
    ∀ (slots : List (Bool × SOFormula)),
      InBM_FP_SigmaP lvl (fun p => canonizeOutSlots lvl (fstWord p) slots (sndWord p))
  | [] => inBM_FP_SigmaP_const []
  | (pol, ψ) :: rest => by
      have ih := canonizeOutSlots_inBM_FP_SigmaP lvl rest
      have hhead : InBM_FP_SigmaP lvl (fun p => fstWord (sndWord p)) :=
        inBM_FP_SigmaP_fst (lvl := lvl) (inBM_FP_SigmaP_snd (lvl := lvl) (inBM_FP_SigmaP_id (lvl := lvl)))
      have hcond : InBM_FP_SigmaP lvl (fun p =>
          [checkWitD lvl pol (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) ψ (fstWord (sndWord p))]) :=
        (inBM_FP_SigmaP_comp (checkWitD_inBM_FP_SigmaP lvl ψ pol)
          (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl)
            (core_pair core_fst (core_fst_of core_snd)))).of_eq fun p => by simp
      have hkept := inBM_FP_SigmaP_ite hcond hhead (inBM_FP_SigmaP_const [])
      have hrest : InBM_FP_SigmaP lvl (fun p =>
          canonizeOutSlots lvl (fstWord p) rest (sndWord (sndWord p))) :=
        (inBM_FP_SigmaP_comp ih
          (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl)
            (core_pair core_fst (core_snd_of core_snd)))).of_eq fun p => by simp
      exact (inBM_FP_SigmaP_pair hkept hrest).of_eq fun p => rfl

/-- Helper lemma linking `getSlot (k + 1) w` to `getSlot k (sndWord w)`. -/
@[simp] theorem getSlot_succ_sndWord (k : Nat) (w : Word) :
    getSlot (k + 1) w = getSlot k (sndWord w) := rfl

/-- Helper lemma linking `getSlot 0 (pairWord a b)` to `a`. -/
@[simp] theorem getSlot_zero_pairWord (a b : Word) :
    getSlot 0 (pairWord a b) = a := by
  simp [getSlot]

/-- Helper lemma linking `getSlot (k + 1) (pairWord a b)` to `getSlot k b`. -/
@[simp] theorem getSlot_succ_pairWord (k : Nat) (a b : Word) :
    getSlot (k + 1) (pairWord a b) = getSlot k b := by
  simp [getSlot]

/-- Shifting `allWitCheckFrom` by `+1` shifts the underlying packed word by `sndWord`. -/
theorem allWitCheckFrom_shift (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (k : Nat) (slots : List (Bool × SOFormula)) (w : Word),
      allWitCheckFrom lvl ρ σ (k + 1) slots w =
        allWitCheckFrom lvl ρ σ k slots (sndWord w)
  | _, [], _ => rfl
  | k, (pol, φ) :: rest, w => by
      simp only [allWitCheckFrom, getSlot_succ_sndWord]
      congr 1
      exact allWitCheckFrom_shift lvl ρ σ (k + 1) rest w

/-- Shifting `existsWitCheckFrom` by `+1` shifts the underlying packed word by `sndWord`. -/
theorem existsWitCheckFrom_shift (lvl : Nat) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (k : Nat) (slots : List (Bool × SOFormula)) (w : Word),
      existsWitCheckFrom lvl ρ σ (k + 1) slots w =
        existsWitCheckFrom lvl ρ σ k slots (sndWord w)
  | _, [], _ => rfl
  | k, (pol, φ) :: rest, w => by
      dsimp only [existsWitCheckFrom]
      rw [getSlot_succ_sndWord, existsWitCheckFrom_shift]

/-- `canonizeOutSlots` preserves any already-valid `ExistsWitCheck` witness tuple. -/
theorem existsWitCheck_canonizeOutSlots_of_true (lvl : Nat) (u : Word) :
    ∀ (slots : List (Bool × SOFormula)) (w : Word),
      ExistsWitCheck lvl (numEnvOf u) (strEnvOf u) slots w = true →
      ExistsWitCheck lvl (numEnvOf u) (strEnvOf u) slots
        (canonizeOutSlots lvl u slots w) = true
  | [], _, h => by simp [ExistsWitCheck, existsWitCheckFrom] at h
  | (pol, ψ) :: rest, w, h => by
      dsimp only [ExistsWitCheck, existsWitCheckFrom] at h ⊢
      dsimp only [canonizeOutSlots]
      simp only [existsWitCheckFrom_shift, getSlot_zero_pairWord, sndWord_pairWord,
        Bool.or_eq_true] at h ⊢
      rcases h with hhead | htail
      · left
        have h0 : getSlot 0 w = fstWord w := rfl
        rw [h0] at hhead
        simp [hhead]
      · right
        exact existsWitCheck_canonizeOutSlots_of_true lvl u rest (sndWord w) htail

/-- Every valid witness extracted from `canonizeOutSlots` is sound for `ExistsWitCheck`. -/
theorem existsWitCheck_canonizeOutSlots_sound (lvl : Nat) (u : Word) :
    ∀ (slots : List (Bool × SOFormula)) (w : Word),
      ExistsWitCheck lvl (numEnvOf u) (strEnvOf u) slots
        (canonizeOutSlots lvl u slots w) = true →
      ∃ e ∈ slots, ∃ wit : Word,
        checkWitD lvl e.1 (numEnvOf u) (strEnvOf u) e.2 wit = true
  | [], _, h => by simp [ExistsWitCheck, existsWitCheckFrom] at h
  | (pol, ψ) :: rest, w, h => by
      dsimp only [ExistsWitCheck, existsWitCheckFrom, canonizeOutSlots] at h
      simp only [existsWitCheckFrom_shift, getSlot_zero_pairWord, sndWord_pairWord,
        Bool.or_eq_true] at h
      rcases h with hhead | htail
      · exact ⟨(pol, ψ), by simp, _, hhead⟩
      · obtain ⟨e, he, wit, hw⟩ := existsWitCheck_canonizeOutSlots_sound lvl u rest (sndWord w) htail
        exact ⟨e, List.mem_cons_of_mem _ he, wit, hw⟩

/-- Fixed polynomial word-length bound on `canonizeOutSlots lvl u slots w`, independent of `w`. -/
theorem canonizeOutSlots_poly_len (lvl : Nat) :
    ∀ (slots : List (Bool × SOFormula)),
      ∃ c k : Nat, ∀ (u w : Word),
        (canonizeOutSlots lvl u slots w).length ≤ c * (u.length + 1) ^ k
  | [] => ⟨0, 0, fun _ _ => Nat.zero_le _⟩
  | (pol, ψ) :: rest => by
      obtain ⟨c₁, k₁, h₁⟩ := checkWitD_poly_len lvl ψ
      obtain ⟨c₂, k₂, h₂⟩ := canonizeOutSlots_poly_len lvl rest
      refine ⟨2 * c₁ + c₂ + 1, max k₁ k₂, fun u w => ?_⟩
      dsimp only [canonizeOutSlots]
      rw [pairWord_length]
      have hpos : 0 < u.length + 1 := Nat.succ_pos _
      have hp1 : (u.length + 1) ^ k₁ ≤ (u.length + 1) ^ max k₁ k₂ :=
        Nat.pow_le_pow_right hpos (Nat.le_max_left _ _)
      have hp2 : (u.length + 1) ^ k₂ ≤ (u.length + 1) ^ max k₁ k₂ :=
        Nat.pow_le_pow_right hpos (Nat.le_max_right _ _)
      have hp0 : 1 ≤ (u.length + 1) ^ max k₁ k₂ := Nat.one_le_pow _ _ hpos
      have hhead : (if checkWitD lvl pol (numEnvOf u) (strEnvOf u) ψ (fstWord w)
          then fstWord w else []).length ≤ c₁ * (u.length + 1) ^ max k₁ k₂ := by
        split_ifs with hc
        · exact Nat.le_trans (h₁ u pol (fstWord w) hc) (Nat.mul_le_mul_left c₁ hp1)
        · simp
      have htail : (canonizeOutSlots lvl u rest (sndWord w)).length ≤
          c₂ * (u.length + 1) ^ max k₁ k₂ :=
        Nat.le_trans (h₂ u (sndWord w)) (Nat.mul_le_mul_left c₂ hp2)
      calc 2 * (if checkWitD lvl pol (numEnvOf u) (strEnvOf u) ψ (fstWord w)
              then fstWord w else []).length +
            (canonizeOutSlots lvl u rest (sndWord w)).length + 1
          ≤ 2 * (c₁ * (u.length + 1) ^ max k₁ k₂) +
              c₂ * (u.length + 1) ^ max k₁ k₂ + (u.length + 1) ^ max k₁ k₂ := by omega
        _ = (2 * c₁ + c₂ + 1) * (u.length + 1) ^ max k₁ k₂ := by ring

end SlotWitnessing

section PrefixStrFinder

/-- Strict upper bound on all string variable indices occurring in a `NumTerm`. -/
private def numTermStrBound : NumTerm → Nat
  | .zero | .one | .var _ => 0
  | .len Y => Y + 1
  | .add a b | .mul a b => max (numTermStrBound a) (numTermStrBound b)

private theorem numTerm_eval_updateStr_ge (t : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word)
    (Y : Nat) (w : Word) (hY : numTermStrBound t ≤ Y) :
    t.eval ρ (updateEnv σ Y w) = t.eval ρ σ := by
  induction t with
  | zero | one | var _ => rfl
  | len Z =>
      dsimp only [numTermStrBound] at hY
      have hZY : Z ≠ Y := by omega
      simp [NumTerm.eval, NumTerm.evalLen, updateEnv, hZY]
  | add a b iha ihb =>
      dsimp only [numTermStrBound] at hY
      dsimp only [NumTerm.eval, NumTerm.evalLen] at iha ihb ⊢
      rw [iha (le_trans (le_max_left _ _) hY), ihb (le_trans (le_max_right _ _) hY)]
  | mul a b iha ihb =>
      dsimp only [numTermStrBound] at hY
      dsimp only [NumTerm.eval, NumTerm.evalLen] at iha ihb ⊢
      rw [iha (le_trans (le_max_left _ _) hY), ihb (le_trans (le_max_right _ _) hY)]

/-- Strict upper bound on all string variable indices occurring in a `SigmaB0Form`. -/
private def s0StrBound : SigmaB0Form → Nat
  | .eq a b | .le a b | .lt a b => max (numTermStrBound a) (numTermStrBound b)
  | .mem t X => max (numTermStrBound t) (X + 1)
  | .const _ => 0
  | .neg a => s0StrBound a
  | .and a b | .or a b => max (s0StrBound a) (s0StrBound b)
  | .bAll _ b a | .bEx _ b a => max (numTermStrBound b) (s0StrBound a)

private theorem satSigmaB0_updateStr_ge : ∀ (φ : SigmaB0Form) (ρ : Nat → Nat) (σ : Nat → Word)
    (Y : Nat) (w : Word), s0StrBound φ ≤ Y →
    satSigmaB0 ρ (updateEnv σ Y w) φ = satSigmaB0 ρ σ φ
  | .eq a b, ρ, σ, Y, w, hY => by
      dsimp only [s0StrBound] at hY
      simp [satSigmaB0, numTerm_eval_updateStr_ge _ _ _ _ _ (le_trans (le_max_left _ _) hY),
        numTerm_eval_updateStr_ge _ _ _ _ _ (le_trans (le_max_right _ _) hY)]
  | .le a b, ρ, σ, Y, w, hY => by
      dsimp only [s0StrBound] at hY
      simp [satSigmaB0, numTerm_eval_updateStr_ge _ _ _ _ _ (le_trans (le_max_left _ _) hY),
        numTerm_eval_updateStr_ge _ _ _ _ _ (le_trans (le_max_right _ _) hY)]
  | .lt a b, ρ, σ, Y, w, hY => by
      dsimp only [s0StrBound] at hY
      simp [satSigmaB0, numTerm_eval_updateStr_ge _ _ _ _ _ (le_trans (le_max_left _ _) hY),
        numTerm_eval_updateStr_ge _ _ _ _ _ (le_trans (le_max_right _ _) hY)]
  | .mem t X, ρ, σ, Y, w, hY => by
      dsimp only [s0StrBound] at hY
      have hX : X ≠ Y := by omega
      simp [satSigmaB0, updateEnv, hX,
        numTerm_eval_updateStr_ge _ _ _ _ _ (le_trans (le_max_left _ _) hY)]
  | .const _, _, _, _, _, _ => rfl
  | .neg a, ρ, σ, Y, w, hY => by
      simp [satSigmaB0, satSigmaB0_updateStr_ge a ρ σ Y w hY]
  | .and a b, ρ, σ, Y, w, hY => by
      dsimp only [s0StrBound] at hY
      simp [satSigmaB0,
        satSigmaB0_updateStr_ge a ρ σ Y w (le_trans (le_max_left _ _) hY),
        satSigmaB0_updateStr_ge b ρ σ Y w (le_trans (le_max_right _ _) hY)]
  | .or a b, ρ, σ, Y, w, hY => by
      dsimp only [s0StrBound] at hY
      simp [satSigmaB0,
        satSigmaB0_updateStr_ge a ρ σ Y w (le_trans (le_max_left _ _) hY),
        satSigmaB0_updateStr_ge b ρ σ Y w (le_trans (le_max_right _ _) hY)]
  | .bAll x b a, ρ, σ, Y, w, hY => by
      dsimp only [s0StrBound] at hY
      simp only [satSigmaB0, numTerm_eval_updateStr_ge b ρ σ Y w (le_trans (le_max_left _ _) hY)]
      congr 1; funext k
      simp [satSigmaB0_updateStr_ge a (updateEnv ρ x k) σ Y w (le_trans (le_max_right _ _) hY)]
  | .bEx x b a, ρ, σ, Y, w, hY => by
      dsimp only [s0StrBound] at hY
      simp only [satSigmaB0, numTerm_eval_updateStr_ge b ρ σ Y w (le_trans (le_max_left _ _) hY)]
      congr 1; funext k
      simp [satSigmaB0_updateStr_ge a (updateEnv ρ x k) σ Y w (le_trans (le_max_right _ _) hY)]

/-- Strict upper bound on all string variable indices occurring in an `SOFormula`. -/
def soStrBound : SOFormula → Nat
  | .s0 φ => s0StrBound φ
  | .neg φ => soStrBound φ
  | .and a b | .or a b | .imp a b => max (soStrBound a) (soStrBound b)
  | .bAll _ b φ | .bEx _ b φ => max (numTermStrBound b) (soStrBound φ)
  | .exStr Y t φ | .allStr Y t φ => max (Y + 1) (max (numTermStrBound t) (soStrBound φ))

/-- Commuting independent `updateEnv` updates at distinct indices. -/
private theorem updateEnv_comm' {α : Type _} (σ : Nat → α) (a b : Nat) (va vb : α) (hab : a ≠ b) :
    updateEnv (updateEnv σ b vb) a va = updateEnv (updateEnv σ a va) b vb := by
  funext z
  by_cases ha : z = a <;> by_cases hb : z = b <;> simp [updateEnv, ha, hb, hab, hab.symm]

/-- Updating a string variable strictly above `soStrBound φ` preserves `satSO`. -/
theorem satSO_updateStr_ge : ∀ (φ : SOFormula) (ρ : Nat → Nat) (σ : Nat → Word)
    (Z : Nat) (w : Word), soStrBound φ ≤ Z →
    (satSO ρ (updateEnv σ Z w) φ ↔ satSO ρ σ φ)
  | .s0 φ, ρ, σ, Z, w, hZ => by
      simp [satSO, satSigmaB0_updateStr_ge φ ρ σ Z w hZ]
  | .neg φ, ρ, σ, Z, w, hZ => by
      simp [satSO, satSO_updateStr_ge φ ρ σ Z w hZ]
  | .and a b, ρ, σ, Z, w, hZ => by
      dsimp only [soStrBound] at hZ
      simp [satSO, satSO_updateStr_ge a ρ σ Z w (le_trans (le_max_left _ _) hZ),
        satSO_updateStr_ge b ρ σ Z w (le_trans (le_max_right _ _) hZ)]
  | .or a b, ρ, σ, Z, w, hZ => by
      dsimp only [soStrBound] at hZ
      simp [satSO, satSO_updateStr_ge a ρ σ Z w (le_trans (le_max_left _ _) hZ),
        satSO_updateStr_ge b ρ σ Z w (le_trans (le_max_right _ _) hZ)]
  | .imp a b, ρ, σ, Z, w, hZ => by
      dsimp only [soStrBound] at hZ
      simp [satSO, satSO_updateStr_ge a ρ σ Z w (le_trans (le_max_left _ _) hZ),
        satSO_updateStr_ge b ρ σ Z w (le_trans (le_max_right _ _) hZ)]
  | .bAll x b φ, ρ, σ, Z, w, hZ => by
      dsimp only [soStrBound] at hZ
      simp only [satSO, numTerm_eval_updateStr_ge b ρ σ Z w (le_trans (le_max_left _ _) hZ)]
      exact forall_congr' fun k => imp_congr_right fun _ =>
        satSO_updateStr_ge φ (updateEnv ρ x k) σ Z w (le_trans (le_max_right _ _) hZ)
  | .bEx x b φ, ρ, σ, Z, w, hZ => by
      dsimp only [soStrBound] at hZ
      simp only [satSO, numTerm_eval_updateStr_ge b ρ σ Z w (le_trans (le_max_left _ _) hZ)]
      exact exists_congr fun k => and_congr_right fun _ =>
        satSO_updateStr_ge φ (updateEnv ρ x k) σ Z w (le_trans (le_max_right _ _) hZ)
  | .exStr Y t φ, ρ, σ, Z, w, hZ => by
      dsimp only [soStrBound] at hZ
      have hYZ : Y ≠ Z := by omega
      simp only [satSO, numTerm_eval_updateStr_ge t ρ σ Z w
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hZ))]
      refine exists_congr fun u => and_congr_right fun _ => ?_
      rw [updateEnv_comm' _ _ _ _ _ hYZ]
      exact satSO_updateStr_ge φ ρ (updateEnv σ Y u) Z w
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hZ))
  | .allStr Y t φ, ρ, σ, Z, w, hZ => by
      dsimp only [soStrBound] at hZ
      have hYZ : Y ≠ Z := by omega
      simp only [satSO, numTerm_eval_updateStr_ge t ρ σ Z w
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hZ))]
      refine forall_congr' fun u => imp_congr_right fun _ => ?_
      rw [updateEnv_comm' _ _ _ _ _ hYZ]
      exact satSO_updateStr_ge φ ρ (updateEnv σ Y u) Z w
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hZ))

/-- `Σ^B_0` formula expressing that string variable `pVar` is a bit-prefix of string variable `Y`. -/
def hasPrefixFormula (Y pVar : Nat) : SigmaB0Form :=
  let mY := SigmaB0Form.mem (.var 0) Y
  let mP := SigmaB0Form.mem (.var 0) pVar
  .and (.neg (.lt (.len Y) (.len pVar)))
    (.bAll 0 (.len pVar) (.and (.neg (.and mY (.neg mP))) (.neg (.and mP (.neg mY)))))

/-- Characterization of `w₁ <+: w₂` via length and bit-lookup equivalence on `< w₁.length`. -/
private theorem isPrefix_iff_len_and_getD :
    ∀ (w₁ w₂ : Word), w₁ <+: w₂ ↔
      w₁.length ≤ w₂.length ∧ ∀ k < w₁.length, w₂[k]?.getD false = w₁[k]?.getD false
  | [], _ => by simp
  | _ :: _, [] => by simp
  | b :: bs, c :: cs => by
      simp only [List.cons_prefix_cons, List.length_cons, Nat.succ_le_succ_iff]
      constructor
      · rintro ⟨rfl, h⟩
        obtain ⟨hl, hg⟩ := (isPrefix_iff_len_and_getD bs cs).mp h
        refine ⟨hl, fun k hk => ?_⟩
        cases k with
        | zero => rfl
        | succ m => exact hg m (by omega)
      · rintro ⟨hl, hg⟩
        have h0 : c = b := by simpa using hg 0 (Nat.zero_lt_succ _)
        exact ⟨h0.symm, (isPrefix_iff_len_and_getD bs cs).mpr ⟨hl, fun m hm => hg (m + 1) (by omega)⟩⟩

/-- Exact prefix semantics of `hasPrefixFormula Y pVar`. -/
theorem satSigmaB0_hasPrefixFormula (ρ : Nat → Nat) (σ : Nat → Word) (Y pVar : Nat) :
    satSigmaB0 ρ σ (hasPrefixFormula Y pVar) = true ↔ (σ pVar) <+: (σ Y) := by
  dsimp only [hasPrefixFormula]
  simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, Bool.and_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, List.all_eq_true, List.mem_range, updateEnv, OracleCircuit.lookup]
  rw [isPrefix_iff_len_and_getD]
  constructor
  · rintro ⟨hle, hall⟩
    refine ⟨?_, fun k hk => ?_⟩
    · by_cases hlt : (σ Y).length < (σ pVar).length
      · have hd : decide ((σ Y).length < (σ pVar).length) = true := decide_eq_true hlt
        exact False.elim (Bool.false_ne_true (hle.symm.trans hd))
      · omega
    · have hk' := hall k hk
      simp only [ite_true] at hk'
      let wY := σ Y
      let wP := σ pVar
      change wY[k]?.getD false = wP[k]?.getD false
      change (wY[k]?.getD false = false ∨ (!wP[k]?.getD false) = false) ∧
        (wP[k]?.getD false = false ∨ (!wY[k]?.getD false) = false) at hk'
      by_cases hb1 : wY[k]?.getD false = true <;>
        by_cases hb2 : wP[k]?.getD false = true <;> simp_all
  · rintro ⟨hlen, hget⟩
    refine ⟨decide_eq_false (by omega), fun k hk => ?_⟩
    let wP := σ pVar
    let wY := σ Y
    have hk' : wY[k]?.getD false = wP[k]?.getD false := hget k hk
    change (wY[k]?.getD false = false ∨ (!wP[k]?.getD false) = false) ∧
      (wP[k]?.getD false = false ∨ (!wY[k]?.getD false) = false)
    rw [hk']
    by_cases hb2 : wP[k]?.getD false = true <;> simp [hb2]

/-- `IsSigmaB` invariance under conjoining a `Σ^B_0` formula on the left. -/
theorem isSigmaB_and_s0 : ∀ (m : Nat) (b : SigmaB0Form) (φ : SOFormula),
    IsSigmaB m (.and (.s0 b) φ) = IsSigmaB m φ
  | 0, b, φ => by simp [isSigmaB_zero, hasNoStrQuant]
  | m + 1, b, φ => by simp [isSigmaB_succ_and, isSigmaB_s0]

/-- `IsPiB` invariance under conjoining a `Σ^B_0` formula on the left. -/
theorem isPiB_and_s0 : ∀ (m : Nat) (b : SigmaB0Form) (φ : SOFormula),
    IsPiB m (.and (.s0 b) φ) = IsPiB m φ
  | 0, b, φ => by simp [isPiB_zero, hasNoStrQuant]
  | m + 1, b, φ => by simp [isPiB_succ_and, isPiB_s0]

/-- `IsSigmaB` invariance of `exStr` under conjoining a `Σ^B_0` prefix constraint. -/
theorem isSigmaB_exStr_and_s0 : ∀ (m Y : Nat) (t : NumTerm) (b : SigmaB0Form) (ψ : SOFormula),
    IsSigmaB m (.exStr Y t (.and (.s0 b) ψ)) = IsSigmaB m (.exStr Y t ψ)
  | 0, Y, t, b, ψ => by simp [isSigmaB_zero, hasNoStrQuant]
  | m + 1, Y, t, b, ψ => by simp [isSigmaB_succ_exStr]

/-- `IsPiB` invariance of `exStr` under conjoining a `Σ^B_0` prefix constraint. -/
theorem isPiB_exStr_and_s0 : ∀ (m Y : Nat) (t : NumTerm) (b : SigmaB0Form) (ψ : SOFormula),
    IsPiB m (.exStr Y t (.and (.s0 b) ψ)) = IsPiB m (.exStr Y t ψ)
  | 0, Y, t, b, ψ => by simp [isPiB_zero, hasNoStrQuant]
  | m + 1, Y, t, b, ψ => by
      have ih1 := isSigmaB_exStr_and_s0 m Y t b ψ
      simp [isPiB_succ_exStr, ih1]

/-- `IsSigmaOrPiB` invariance of `exStr` under conjoining a `Σ^B_0` prefix constraint. -/
theorem isSigmaOrPiB_exStr_and_s0 (m Y : Nat) (t : NumTerm) (b : SigmaB0Form) (ψ : SOFormula) :
    IsSigmaOrPiB m (.exStr Y t (.and (.s0 b) ψ)) = IsSigmaOrPiB m (.exStr Y t ψ) := by
  simp [IsSigmaOrPiB, isSigmaB_exStr_and_s0, isPiB_exStr_and_s0]

/-- Canonical prefix-extension formula used by `prefixFindStr`. -/
def prefixExtFormula (Y : Nat) (t : NumTerm) (ψ : SOFormula) : SOFormula :=
  let pVar := soStrBound (.exStr Y t ψ)
  .exStr Y t (.and (.s0 (hasPrefixFormula Y pVar)) ψ)

/-- Oracle test whether prefix `cur` extends to a witness of `exStr Y t ψ`. -/
def prefixTestFn (Y : Nat) (t : NumTerm) (ψ : SOFormula) (u cur : Word) : Bool :=
  let pVar := soStrBound (.exStr Y t ψ)
  evalSOBool (numEnvOf u) (updateEnv (strEnvOf u) pVar cur) (prefixExtFormula Y t ψ)

/-- Exact satisfaction equivalence for `prefixTestFn`. -/
theorem prefixTestFn_eq_true_iff (Y : Nat) (t : NumTerm) (ψ : SOFormula) (u cur : Word) :
    prefixTestFn Y t ψ u cur = true ↔
      ∃ W : Word, W.length = t.eval (numEnvOf u) (strEnvOf u) ∧
        cur <+: W ∧ satSO (numEnvOf u) (updateEnv (strEnvOf u) Y W) ψ := by
  dsimp only [prefixTestFn, prefixExtFormula]
  rw [evalSOBool_iff_satSO]
  let pVar := soStrBound (.exStr Y t ψ)
  have hYp : Y ≠ pVar := by dsimp [pVar, soStrBound]; omega
  have htp : numTermStrBound t ≤ pVar := by
    dsimp [pVar, soStrBound]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hψp : soStrBound ψ ≤ pVar := by
    dsimp [pVar, soStrBound]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  simp only [satSO, satSigmaB0_hasPrefixFormula]
  rw [numTerm_eval_updateStr_ge t _ _ pVar cur htp]
  refine exists_congr fun W => and_congr_right fun _ => ?_
  rw [updateEnv_comm' _ _ _ _ _ hYp]
  have hpref : updateEnv (updateEnv (strEnvOf u) Y W) pVar cur pVar = cur := by
    simp [updateEnv]
  have hYval : updateEnv (updateEnv (strEnvOf u) Y W) pVar cur Y = W := by
    simp [updateEnv, hYp]
  rw [hpref, hYval, satSO_updateStr_ge ψ _ _ pVar cur hψp]

/-- Computability of `prefixTestFn` in `InBM_FP_SigmaP lvl` when `IsSigmaOrPiB lvl (.exStr Y t ψ) = true`. -/
theorem prefixTestFn_inBM_FP_SigmaP (lvl Y : Nat) (t : NumTerm) (ψ : SOFormula)
    (hlow : IsSigmaOrPiB lvl (.exStr Y t ψ) = true) :
    InBM_FP_SigmaP lvl (fun p => [prefixTestFn Y t ψ (fstWord p) (sndWord p)]) := by
  have hlow' : IsSigmaOrPiB lvl (prefixExtFormula Y t ψ) = true := by
    dsimp only [prefixExtFormula]
    rw [isSigmaOrPiB_exStr_and_s0]
    exact hlow
  let pVar := soStrBound (.exStr Y t ψ)
  have hρ : ∀ y, CorePolyTimeFn (fun p => List.replicate (numEnvOf (fstWord p) y) true) :=
    core_fstNumEnv
  have hσ : ∀ Z, CorePolyTimeFn (fun p => updateEnv (strEnvOf (fstWord p)) pVar (sndWord p) Z) := by
    intro Z
    by_cases hZ : Z = pVar
    · exact core_snd.of_eq fun p => by simp [updateEnv, hZ]
    · exact (core_fstStrEnv Z).of_eq fun p => by simp [updateEnv, hZ]
  exact (inBM_FP_SigmaP_of_sigmaOrPi_eval (prefixExtFormula Y t ψ) hlow' hρ hσ).of_eq
    fun _ => rfl

/-- Single bit-extension step of `prefixFindStr`. -/
def prefixFindStep (Y : Nat) (t : NumTerm) (ψ : SOFormula) (u : Word) (cur : Word) (_j : Nat) : Word :=
  if cur.length < t.eval (numEnvOf u) (strEnvOf u) then
    if prefixTestFn Y t ψ u (cur ++ [true]) then cur ++ [true] else cur ++ [false]
  else cur

/-- Oracle-guided bit-by-bit string witness finder in `InBM_FP_SigmaP lvl`. -/
def prefixFindStr (Y : Nat) (t : NumTerm) (ψ : SOFormula) (u : Word) : Word :=
  (List.range (t.eval (numEnvOf u) (strEnvOf u))).foldl (prefixFindStep Y t ψ u) []

/-- `prefixFindStr` belongs to `InBM_FP_SigmaP lvl` whenever `IsSigmaOrPiB lvl (.exStr Y t ψ) = true`. -/
theorem prefixFindStr_inBM_FP_SigmaP (lvl Y : Nat) (t : NumTerm) (ψ : SOFormula)
    (hlow : IsSigmaOrPiB lvl (.exStr Y t ψ) = true) :
    InBM_FP_SigmaP lvl (prefixFindStr Y t ψ) := by
  have htCore : CorePolyTimeFn (fun u =>
      List.replicate (t.eval (numEnvOf u) (strEnvOf u)) true) :=
    core_numTerm_eval t core_numEnvOf core_strEnvOf
  obtain ⟨c, k, hc⟩ := inBM_FP_SigmaP_poly_len (lvl := 0) (corePolyTimeFn_to_inBM_FP_SigmaP htCore)
  simp only [List.length_replicate] at hc
  have hinit : InBM_FP_SigmaP lvl (fun _ => ([] : Word)) := inBM_FP_SigmaP_const []
  have hinitLen : ∀ u : Word, (([] : Word)).length ≤ c * (u.length + 1) ^ k := fun _ => Nat.zero_le _
  have hstep : InBM_FP_SigmaP lvl (fun q =>
      prefixFindStep Y t ψ (fstWord (fstWord q)) (sndWord q) (sndWord (fstWord q)).length) := by
    have hcur : InBM_FP_SigmaP lvl sndWord := inBM_FP_SigmaP_snd (lvl := lvl) (inBM_FP_SigmaP_id (lvl := lvl))
    have hu : InBM_FP_SigmaP lvl (fun q => fstWord (fstWord q)) :=
      corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl) (core_fst_of core_fst)
    have hn : InBM_FP_SigmaP lvl (fun q =>
        List.replicate (t.eval (numEnvOf (fstWord (fstWord q))) (strEnvOf (fstWord (fstWord q)))) true) :=
      corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl) (core_comp htCore (core_fst_of core_fst))
    have hlt : InBM_FP_SigmaP lvl (fun q =>
        [decide ((sndWord q).length < t.eval (numEnvOf (fstWord (fstWord q)))
          (strEnvOf (fstWord (fstWord q))))]) :=
      (inBM_FP_SigmaP_lenLt hcur hn).of_eq fun q => by simp
    have happT : InBM_FP_SigmaP lvl (fun q => sndWord q ++ [true]) :=
      corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl) (core_append core_snd (core_const [true]))
    have happF : InBM_FP_SigmaP lvl (fun q => sndWord q ++ [false]) :=
      corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl) (core_append core_snd (core_const [false]))
    have htest : InBM_FP_SigmaP lvl (fun q =>
        [prefixTestFn Y t ψ (fstWord (fstWord q)) (sndWord q ++ [true])]) :=
      (inBM_FP_SigmaP_comp (prefixTestFn_inBM_FP_SigmaP lvl Y t ψ hlow)
        (inBM_FP_SigmaP_pair hu happT)).of_eq fun q => by simp
    exact (inBM_FP_SigmaP_ite hlt (inBM_FP_SigmaP_ite htest happT happF) hcur).of_eq fun q => by
      dsimp only [prefixFindStep]
      split_ifs <;> simp_all
  exact inBM_FP_SigmaP_loop c k c k htCore hc hinit hinitLen hstep fun u _ s _ hs => by
    dsimp only [prefixFindStep]
    split_ifs <;> [ (have hc0 := hc u; simp only [List.length_append, List.length_singleton]; omega);
      (have hc0 := hc u; simp only [List.length_append, List.length_singleton]; omega);
      exact hs ]

/-- Soundness of `prefixFindStr`: whenever `exStr Y t ψ` holds at `u`, `prefixFindStr` returns a witness. -/
theorem prefixFindStr_sound (Y : Nat) (t : NumTerm) (ψ : SOFormula) (u : Word)
    (hsat : satSO (numEnvOf u) (strEnvOf u) (.exStr Y t ψ)) :
    (prefixFindStr Y t ψ u).length = t.eval (numEnvOf u) (strEnvOf u) ∧
      satSO (numEnvOf u) (updateEnv (strEnvOf u) Y (prefixFindStr Y t ψ u)) ψ := by
  let n := t.eval (numEnvOf u) (strEnvOf u)
  have hinv : ∀ m : Nat, m ≤ n →
      let cur := (List.range m).foldl (prefixFindStep Y t ψ u) []
      cur.length = m ∧ ∃ W : Word, W.length = n ∧ cur <+: W ∧
        satSO (numEnvOf u) (updateEnv (strEnvOf u) Y W) ψ := by
    intro m hm
    induction m with
    | zero =>
        obtain ⟨W, hWlen, hWsat⟩ := hsat
        exact ⟨rfl, W, hWlen, List.nil_prefix, hWsat⟩
    | succ m ih =>
        obtain ⟨hlenm, W, hWlen, hpref, hWsat⟩ := ih (Nat.le_of_succ_le hm)
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set cur := (List.range m).foldl (prefixFindStep Y t ψ u) []
        dsimp only [prefixFindStep]
        have hlt : cur.length < t.eval (numEnvOf u) (strEnvOf u) := by omega
        simp only [hlt, ↓reduceIte]
        by_cases htest : prefixTestFn Y t ψ u (cur ++ [true]) = true
        · simp only [htest, ↓reduceIte, List.length_append, List.length_singleton]
          obtain ⟨W', hW'len, hW'pref, hW'sat⟩ :=
            (prefixTestFn_eq_true_iff Y t ψ u (cur ++ [true])).mp htest
          exact ⟨by omega, W', hW'len, hW'pref, hW'sat⟩
        · simp only [htest, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_singleton]
          refine ⟨by omega, W, hWlen, ?_, hWsat⟩
          obtain ⟨tail, htail⟩ := hpref
          cases tail with
          | nil =>
              have : cur.length = W.length := by rw [← htail, List.append_nil]
              omega
          | cons b rest =>
              have hb : b = false := by
                cases b
                · rfl
                · exfalso
                  apply htest
                  exact (prefixTestFn_eq_true_iff Y t ψ u (cur ++ [true])).mpr
                    ⟨W, hWlen, ⟨rest, by simpa [List.append_assoc] using htail⟩, hWsat⟩
              subst hb
              exact ⟨rest, by simpa [List.append_assoc] using htail⟩
  obtain ⟨hlenn, W, hWlen, hpref, hWsat⟩ := hinv n le_rfl
  dsimp only [prefixFindStr]
  have heq : (List.range n).foldl (prefixFindStep Y t ψ u) [] = W := by
    obtain ⟨tail, htail⟩ := hpref
    have htn : tail.length = 0 := by
      have := congrArg List.length htail
      rw [List.length_append, hlenn, hWlen] at this
      omega
    rw [List.eq_nil_of_length_eq_zero htn, List.append_nil] at htail
    exact htail
  rw [heq]
  exact ⟨hWlen, hWsat⟩


/-- `prefixFindStr` unconditionally returns a word of length `t.eval (numEnvOf u) (strEnvOf u)`. -/
theorem prefixFindStr_length (Y : Nat) (t : NumTerm) (ψ : SOFormula) (u : Word) :
    (prefixFindStr Y t ψ u).length = t.eval (numEnvOf u) (strEnvOf u) := by
  let n := t.eval (numEnvOf u) (strEnvOf u)
  have hinv : ∀ m : Nat, m ≤ n →
      ((List.range m).foldl (prefixFindStep Y t ψ u) []).length = m := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set cur := (List.range m).foldl (prefixFindStep Y t ψ u) []
        have hlt : cur.length < t.eval (numEnvOf u) (strEnvOf u) := by
          have := ih (Nat.le_of_succ_le hm)
          dsimp only [n] at hm
          omega
        dsimp only [prefixFindStep]
        simp only [hlt, ↓reduceIte]
        split_ifs <;> simp [ih (Nat.le_of_succ_le hm)]
  exact hinv n le_rfl

end PrefixStrFinder

end PNP.SecondOrderPHHierarchy
