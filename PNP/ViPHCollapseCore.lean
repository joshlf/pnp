/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ViEqSubstCong

/-!
# Arbitrary-Level KPT Collapse Core: Witnessing, `Σ^B_i-MAX`, and `BatchTruth_i`

This module constructs the core proof-theoretic and complexity-theoretic bridge needed for the
arbitrary-level Krajíček–Pudlák–Takeuti (`1991`) Polynomial Hierarchy collapse (`V^i = V^{i+1} ⇒ PH`
collapse):

1. **Unified Buss–KPT Witnessing (`vi_sigmaB_succ_witnessing`):** re-exports `V^i` `Σ^B_i →
   FP^{Σ^p_{i-1}}` witnessing alongside both the general `Π^B_i` (`P.Wins`) and `Δ^B_i`
   (`P.WinsDelta`) `O(1)`-round `SOKPTProtocol (i - 1) r` extractors from `PNP.ViKPTWitnessing`.
2. **Syntactic `ViProof (i + 1)` Derivations via `Σ^B_{i+1}-IND` (`Section 2`):**
   - Structural sequent combinators (`viStructL`, `viStructR`, `viCut1`, `viExStrEM`) and
     extensionality congruence (`vi_strExtCong`) over `boundsGe`-fresh `SOFormula`s.
   - `vi_succ_proves_sigmaB_i_max`: totality of `Σ^B_i-MAX` in `ViProof (i + 1)`.
   - `vi_succ_proves_maxPrefix`: totality of `MaxPrefix_i` in `ViProof (i + 1)`.
   - `vi_succ_proves_batchTruth`: totality of `BatchTruth_i` (`∃Y ≤ t₁, ∀Z ≤ t₂, ψ` with
     `IsDeltaB i ψ = true`) in `ViProof (i + 1)` for any `Π^B_{i-1}` predicate.
3. **Downstream use.** The batch-truth layouts (`PNP.ViPHBatchCollapse`, `PNP.ViPHBatchTruth`), the
   slot-game covering argument (`PNP.ViPHKPTCoveringGame`, `PNP.ViPHKPTSemantics`,
   `PNP.ViPHKPTDeltaAdvice`) and the Karp–Lipton-style step (`PNP.ViPHKarpLiptonCollapse`) build on
   these derivations to prove `Π^p_{i+1} ⊆ Σ^p_{i+1}` whenever `V^i` proves `BatchTruth_i`.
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

/-! ## Section 1: Witnessing Bridges & `ViProof` Structural / Congruence Combinators -/

/-- Unified Buss–KPT (`1991`) witnessing theorem for `V^i` (`1 ≤ i`):
1. Every `V^i`-provable `Σ^B_i` sentence `∃Y ≤ t, ψ` is witnessed by an `InBM_FP_SigmaP (i - 1)`
   (`FP^{Σ^p_{i-1}}`) function.
2. Every `V^i`-provable `Σ^B_{i+1}` sentence `∃Y ≤ t₁, ∀Z ≤ t₂, ψ` (`ψ ∈ Π^B_i`) is witnessed by
   an `O(1)`-round `SOKPTProtocol (i - 1) r` (`P.Wins`).
3. When `ψ ∈ Δ^B_i`, the extracted `SOKPTProtocol (i - 1) r` satisfies bare-word Teacher winning
   semantics (`P.WinsDelta`). -/
theorem vi_sigmaB_succ_witnessing {i : Nat} (hi : 1 ≤ i) :
    (∀ (Y : Nat) (t : NumTerm) (ψ : SOFormula), IsSigmaB i ψ = true →
      ViProof i [] [] [.exStr Y t ψ] →
      ∃ f : Word → Word, InBM_FP_SigmaP (i - 1) f ∧
        ∀ u : Word,
          (f u).length = t.eval (numEnvOf u) (strEnvOf u) ∧
          satSO (numEnvOf u) (updateEnv (strEnvOf u) Y (f u)) ψ) ∧
    (∀ (Y : Nat) (t₁ : NumTerm) (Z : Nat) (t₂ : NumTerm) (ψ : SOFormula),
      IsPiB i ψ = true →
      ViProof i [] [] [.exStr Y t₁ (.allStr Z t₂ ψ)] →
      ∃ r : Nat, 1 ≤ r ∧ ∃ P : SOKPTProtocol (i - 1) r,
        ∀ u₀ : Word, P.Wins (i - 1) Y t₁ Z t₂ ψ u₀) ∧
    (∀ (Y : Nat) (t₁ : NumTerm) (Z : Nat) (t₂ : NumTerm) (ψ : SOFormula),
      IsDeltaB i ψ = true →
      ViProof i [] [] [.exStr Y t₁ (.allStr Z t₂ ψ)] →
      ∃ r : Nat, 1 ≤ r ∧ ∃ P : SOKPTProtocol (i - 1) r,
        ∀ u₀ : Word, P.WinsDelta (i - 1) Y t₁ Z t₂ ψ u₀) :=
  ⟨fun Y t ψ hψ pf => vi_sigmaB_i_witnessing hi Y t ψ hψ pf,
   fun Y t₁ Z t₂ ψ hψ pf => vi_sigmaB_succ_kpt_witnessing hi Y t₁ Z t₂ ψ hψ pf,
   fun Y t₁ Z t₂ ψ hD pf => vi_sigmaB_succ_kpt_witnessing_delta hi Y t₁ Z t₂ ψ hD pf⟩

/-! ## Section 2: Syntactic `ViProof (i + 1)` Derivations (`Σ^B_i-MAX`, `MaxPrefix_i`, `BatchTruth_i`) -/

section ViSuccDerivations

/-- Freshness lemma for `IsSigmaB i (.bAll ...)` and `IsSigmaB i (.bEx ...)`: bounded numeric
quantifiers preserve `IsSigmaB i` for every `i : Nat`. -/
theorem isSigmaB_bAll_iff (i x : Nat) (b : NumTerm) (φ : SOFormula) :
    IsSigmaB i (.bAll x b φ) = IsSigmaB i φ := by
  cases i with
  | zero => rfl
  | succ k => rfl

/-- Bounded existential numeric quantifiers preserve `IsSigmaB i` for every `i : Nat`. -/
theorem isSigmaB_bEx_iff (i x : Nat) (b : NumTerm) (φ : SOFormula) :
    IsSigmaB i (.bEx x b φ) = IsSigmaB i φ := by
  cases i with
  | zero => rfl
  | succ k => rfl

/-- Bounded universal numeric quantifiers preserve `IsPiB i` for every `i : Nat`. -/
theorem isPiB_bAll_iff (i x : Nat) (b : NumTerm) (φ : SOFormula) :
    IsPiB i (.bAll x b φ) = IsPiB i φ := by
  cases i with
  | zero => rfl
  | succ k => rfl

/-- Bounded existential numeric quantifiers preserve `IsPiB i` for every `i : Nat`. -/
theorem isPiB_bEx_iff (i x : Nat) (b : NumTerm) (φ : SOFormula) :
    IsPiB i (.bEx x b φ) = IsPiB i φ := by
  cases i with
  | zero => rfl
  | succ k => rfl

/-- Conjunction preserves `IsSigmaB i` for every `i : Nat`. -/
theorem isSigmaB_and_iff (i : Nat) (φ ψ : SOFormula) :
    IsSigmaB i (.and φ ψ) = (IsSigmaB i φ && IsSigmaB i ψ) := by
  cases i with
  | zero => rfl
  | succ k => rfl

/-- Disjunction preserves `IsSigmaB i` for every `i : Nat`. -/
theorem isSigmaB_or_iff (i : Nat) (φ ψ : SOFormula) :
    IsSigmaB i (.or φ ψ) = (IsSigmaB i φ && IsSigmaB i ψ) := by
  cases i with
  | zero => rfl
  | succ k => rfl

/-- Implication flips `IsPiB` to `IsSigmaB` at every level `i : Nat`. -/
theorem isSigmaB_imp_iff (i : Nat) (φ ψ : SOFormula) :
    IsSigmaB i (.imp φ ψ) = (IsPiB i φ && IsSigmaB i ψ) := by
  cases i with
  | zero => rfl
  | succ k => rfl

/-- Conjunction preserves `IsPiB i` for every `i : Nat`. -/
theorem isPiB_and_iff (i : Nat) (φ ψ : SOFormula) :
    IsPiB i (.and φ ψ) = (IsPiB i φ && IsPiB i ψ) := by
  cases i with
  | zero => rfl
  | succ k => rfl

/-- Implication flips `IsSigmaB` to `IsPiB` at every level `i : Nat`. -/
theorem isPiB_imp_iff (i : Nat) (φ ψ : SOFormula) :
    IsPiB i (.imp φ ψ) = (IsSigmaB i φ && IsPiB i ψ) := by
  cases i with
  | zero => rfl
  | succ k => rfl

/-- Every `PiB (i - 1)` formula (`1 ≤ i`) satisfies `IsDeltaB i`. -/
theorem isDeltaB_of_isPiB_pred {i : Nat} (hi : 1 ≤ i) {φ : SOFormula}
    (hφ : IsPiB (i - 1) φ = true) : IsDeltaB i φ = true := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  simp only [Nat.succ_sub_one] at hφ
  simp only [IsDeltaB, Bool.and_eq_true]
  exact ⟨isPiB_to_isSigmaB_succ hφ, isPiB_mono (Nat.le_succ k) φ hφ⟩

/-- Every `SigmaB (i - 1)` formula (`1 ≤ i`) satisfies `IsDeltaB i`. -/
theorem isDeltaB_of_isSigmaB_pred {i : Nat} (hi : 1 ≤ i) {φ : SOFormula}
    (hφ : IsSigmaB (i - 1) φ = true) : IsDeltaB i φ = true := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  simp only [Nat.succ_sub_one] at hφ
  simp only [IsDeltaB, Bool.and_eq_true]
  exact ⟨isSigmaB_mono (Nat.le_succ k) φ hφ, isSigmaB_to_isPiB_succ hφ⟩

/-- Pure excluded middle `⊢ ∃W ≤ t, ψ, ∀W ≤ t, ¬ψ` derived first in empty `L`, then weakened to `L`. -/
def viStrEMClosed {i : Nat} (L : List (Nat × NumTerm)) (W : Nat) (t : NumTerm) (ψ : SOFormula) :
    ViProof i L [] [.exStr W t ψ, .allStr W t (.neg ψ)] := by
  let Z := max W (max (numTermMaxStrVar t) ψ.maxStrVar) + 1
  have base : ViProof i [] [] [.exStr W t ψ, .allStr W t (.neg ψ)] :=
    viExStrEM W Z t ψ (numTerm_hasStrVar_of_gt t (by dsimp [Z]; omega))
      (Or.inr (SOFormula.hasStrVar_of_gt ψ (by dsimp [Z]; omega)))
  induction L with
  | nil => exact base
  | cons p ps ih => exact .weakLen p ih

private theorem soHasFreeNum_substNumRaw_unused_helper (x : Nat) (s : NumTerm) :
    ∀ t : NumTerm, numHasNumVar x t = false → t.substNum x s = t
  | .var u, h => by
      simp only [numHasNumVar, beq_eq_false_iff_ne] at h
      simp [NumTerm.substNum, h]
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add a b, h => by
      simp only [numHasNumVar, Bool.or_eq_false_iff] at h
      dsimp only [NumTerm.substNum]
      rw [soHasFreeNum_substNumRaw_unused_helper x s a h.1,
        soHasFreeNum_substNumRaw_unused_helper x s b h.2]
  | .mul a b, h => by
      simp only [numHasNumVar, Bool.or_eq_false_iff] at h
      dsimp only [NumTerm.substNum]
      rw [soHasFreeNum_substNumRaw_unused_helper x s a h.1,
        soHasFreeNum_substNumRaw_unused_helper x s b h.2]

private theorem toSOCanonSO_substNumRaw_unused_loc :
    ∀ (φ : SOFormula) (x : Nat) (s : NumTerm) (envN envS : Nat → Option Nat),
      soHasFreeNum x φ = false →
      toSOCanonSO envN envS (φ.substNumRaw x s) = toSOCanonSO envN envS φ
  | .s0 φ, x, s, envN, envS, h => by
      dsimp only [SOFormula.substNumRaw, toSOCanonSO]
      exact congrArg SOCanon.s0 (toSOCanonB0_substNum_unused φ x s envN envS h)
  | .neg φ, x, s, envN, envS, h =>
      congrArg SOCanon.neg (toSOCanonSO_substNumRaw_unused_loc φ x s envN envS h)
  | .and φ ψ, x, s, envN, envS, h
  | .or φ ψ, x, s, envN, envS, h
  | .imp φ ψ, x, s, envN, envS, h => by
      simp only [soHasFreeNum, Bool.or_eq_false_iff] at h
      dsimp only [SOFormula.substNumRaw, toSOCanonSO]
      rw [toSOCanonSO_substNumRaw_unused_loc φ x s envN envS h.1,
        toSOCanonSO_substNumRaw_unused_loc ψ x s envN envS h.2]
  | .bAll y b φ, x, s, envN, envS, h | .bEx y b φ, x, s, envN, envS, h => by
      simp only [soHasFreeNum, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        Bool.not_eq_false', beq_iff_eq] at h
      dsimp only [SOFormula.substNumRaw]
      rw [soHasFreeNum_substNumRaw_unused_helper x s b h.1]
      by_cases hyx : y = x
      · simp [hyx]
      · simp only [hyx, ↓reduceIte, toSOCanonSO]
        rcases h.2 with hyx' | hf
        · exact absurd hyx' hyx
        · rw [toSOCanonSO_substNumRaw_unused_loc φ x s (pushDBEnv y envN) envS hf]
  | .exStr W t φ, x, s, envN, envS, h | .allStr W t φ, x, s, envN, envS, h => by
      simp only [soHasFreeNum, Bool.or_eq_false_iff] at h
      dsimp only [SOFormula.substNumRaw, toSOCanonSO]
      rw [soHasFreeNum_substNumRaw_unused_helper x s t h.1,
        toSOCanonSO_substNumRaw_unused_loc φ x s envN (pushDBEnv W envS) h.2]

/-- Canonical (alpha-equivalent) substitution of `s` for the bound variable `z` of
`.bAll y (.var z) φ` when `z` is not free in `φ` and `y ≠ z`. -/
theorem toSOCanonSO_bAll_var_substNum (y z : Nat) (hyz : y ≠ z) (s : NumTerm) (φ : SOFormula)
    (hunused : soHasFreeNum z φ = false) (envN envS : Nat → Option Nat) :
    toSOCanonSO envN envS ((SOFormula.bAll y (.var z) φ).substNum z s) =
      toSOCanonSO envN envS (.bAll y s φ) := by
  dsimp only [SOFormula.substNum]
  simp only [hyz, ↓reduceIte]
  by_cases hys : y ≤ s.maxVar
  · simp only [hys, ↓reduceIte, toSOCanonSO, NumTerm.substNum]
    congr 1
    let nextN := max φ.maxNumVar (max z (max y s.maxVar)) + 1
    let nextS := max φ.maxStrVar (numTermMaxStrVar s) + 1
    let p := φ.freshen (updateEnv id y nextN) id (nextN + 1) nextS
    have hxf : soHasFreeNum z p.1 = false := by
      cases hfx : soHasFreeNum z p.1
      · rfl
      · obtain ⟨u, _, heq, hu⟩ := soHasFreeNum_freshen φ (updateEnv id y nextN) id
          (nextN + 1) nextS z (fun u _ => by
            by_cases huy : u = y
            · subst huy; simp [updateEnv_same]
            · simp only [updateEnv_ne _ _ huy, id]; dsimp [nextN]; omega) hfx
        by_cases huy : u = y
        · subst huy; simp only [updateEnv_same] at heq; dsimp [nextN] at heq; omega
        · simp only [updateEnv_ne _ _ huy, id] at heq; subst heq; rw [hunused] at hu; cases hu
    rw [toSOCanonSO_substNumRaw_unused_loc p.1 z s (pushDBEnv nextN envN) envS hxf]
    let eN : Nat → Option Nat := fun u => if u < nextN then envN u else none
    let eS : Nat → Option Nat := fun U => if U < nextS then envS U else none
    have hcongr1 : toSOCanonSO (pushDBEnv nextN envN) envS p.1 =
        toSOCanonSO (pushDBEnv nextN eN) eS p.1 :=
      toSOCanonSO_congr_free p.1 _ _ _ _
        (fun u hu => by
          by_cases hun : u = nextN
          · subst hun; simp [pushDBEnv]
          · obtain ⟨v, _, heq, _⟩ := soHasFreeNum_freshen φ (updateEnv id y nextN) id
              (nextN + 1) nextS u (fun w _ => by
                by_cases hwy : w = y
                · subst hwy; simp [updateEnv_same]
                · simp only [updateEnv_ne _ _ hwy, id]; dsimp [nextN]; omega) hu
            by_cases hvy : v = y
            · subst hvy; simp only [updateEnv_same] at heq; exact absurd heq.symm hun
            · simp only [updateEnv_ne _ _ hvy, id] at heq; subst heq
              have hlt : v < nextN :=
                Nat.lt_of_le_of_lt (soHasFreeNum_le_max φ v (by
                  obtain ⟨w, _, heq2, hw⟩ := soHasFreeNum_freshen φ (updateEnv id y nextN) id
                    (nextN + 1) nextS v (fun w _ => by
                      by_cases hwy : w = y
                      · subst hwy; simp [updateEnv_same]
                      · simp only [updateEnv_ne _ _ hwy, id]; dsimp [nextN]; omega) hu
                  by_cases hwy : w = y
                  · subst hwy; simp only [updateEnv_same] at heq2; dsimp [nextN] at heq2; omega
                  · simp only [updateEnv_ne _ _ hwy, id] at heq2; subst heq2; exact hw))
                  (by dsimp [nextN]; omega)
              simp [pushDBEnv, hun, eN, hlt])
        (fun U hU => by
          obtain ⟨V, _, heq, _⟩ := soHasFreeStr_freshen φ (updateEnv id y nextN) id
            (nextN + 1) nextS U (fun _ _ => by dsimp [id, nextS]; omega) hU
          dsimp only [id] at heq; subst heq
          have hlt : V < nextS := by dsimp [nextS]; omega
          simp [eS, hlt])
    have hfreshen : toSOCanonSO (pushDBEnv nextN eN) eS p.1 =
        toSOCanonSO (pushDBEnv y eN) eS φ :=
      toSOCanonSO_freshen φ (updateEnv id y nextN) id (nextN + 1) nextS
        (pushDBEnv nextN eN) (pushDBEnv y eN) eS eS
        (fun u _ => by
          by_cases huy : u = y
          · subst huy; simp [updateEnv_same]
          · simp only [updateEnv_ne _ _ huy, id]; dsimp [nextN]; omega)
        (fun u _ => by
          by_cases huy : u = y
          · subst huy; simp [updateEnv_same, pushDBEnv]
          · have hun : u ≠ nextN := by dsimp [nextN]; omega
            simp [updateEnv_ne _ _ huy, id, pushDBEnv, hun, huy])
        (fun u k hu => by
          by_cases hun : u = nextN
          · subst hun; omega
          · simp only [pushDBEnv, hun, ↓reduceIte, Option.map_eq_some_iff] at hu
            rcases hu with ⟨k₀, hku, _⟩
            by_cases hlt : u < nextN
            · omega
            · simp [eN, hlt] at hku)
        (fun _ _ => by dsimp [id, nextS]; omega)
        (fun _ _ => ⟨rfl, fun _ => rfl⟩)
        (fun U _ hU => by by_cases hlt : U < nextS; exact hlt; simp [eS, hlt] at hU)
    have hcongr2 : toSOCanonSO (pushDBEnv y eN) eS φ = toSOCanonSO (pushDBEnv y envN) envS φ :=
      toSOCanonSO_congr_free φ _ _ _ _
        (fun u hu => by
          by_cases huy : u = y
          · subst huy; simp [pushDBEnv]
          · have hlt : u < nextN :=
              Nat.lt_of_le_of_lt (soHasFreeNum_le_max φ u hu) (by dsimp [nextN]; omega)
            simp [pushDBEnv, huy, eN, hlt])
        (fun U hU => by
          have hlt : U < nextS :=
            Nat.lt_of_le_of_lt (soHasFreeStr_le_max φ U hU) (by dsimp [nextS]; omega)
          simp [eS, hlt])
    rw [hcongr1, hfreshen, hcongr2]
  · simp only [hys, ↓reduceIte, toSOCanonSO, NumTerm.substNum]
    rw [toSOCanonSO_substNum_unused φ z s (pushDBEnv y envN) envS hunused]

private theorem toSOCanonSO_bEx_var_substNum (y z : Nat) (hyz : y ≠ z) (s : NumTerm) (φ : SOFormula)
    (hunused : soHasFreeNum z φ = false) (envN envS : Nat → Option Nat) :
    toSOCanonSO envN envS ((SOFormula.bEx y (.var z) φ).substNum z s) =
      toSOCanonSO envN envS (.bEx y s φ) := by
  dsimp only [SOFormula.substNum]
  simp only [hyz, ↓reduceIte]
  by_cases hys : y ≤ s.maxVar
  · simp only [hys, ↓reduceIte, toSOCanonSO, NumTerm.substNum]
    congr 1
    let nextN := max φ.maxNumVar (max z (max y s.maxVar)) + 1
    let nextS := max φ.maxStrVar (numTermMaxStrVar s) + 1
    let p := φ.freshen (updateEnv id y nextN) id (nextN + 1) nextS
    have hxf : soHasFreeNum z p.1 = false := by
      cases hfx : soHasFreeNum z p.1
      · rfl
      · obtain ⟨u, _, heq, hu⟩ := soHasFreeNum_freshen φ (updateEnv id y nextN) id
          (nextN + 1) nextS z (fun u _ => by
            by_cases huy : u = y
            · subst huy; simp [updateEnv_same]
            · simp only [updateEnv_ne _ _ huy, id]; dsimp [nextN]; omega) hfx
        by_cases huy : u = y
        · subst huy; simp only [updateEnv_same] at heq; dsimp [nextN] at heq; omega
        · simp only [updateEnv_ne _ _ huy, id] at heq; subst heq; rw [hunused] at hu; cases hu
    rw [toSOCanonSO_substNumRaw_unused_loc p.1 z s (pushDBEnv nextN envN) envS hxf]
    let eN : Nat → Option Nat := fun u => if u < nextN then envN u else none
    let eS : Nat → Option Nat := fun U => if U < nextS then envS U else none
    have hcongr1 : toSOCanonSO (pushDBEnv nextN envN) envS p.1 =
        toSOCanonSO (pushDBEnv nextN eN) eS p.1 :=
      toSOCanonSO_congr_free p.1 _ _ _ _
        (fun u hu => by
          by_cases hun : u = nextN
          · subst hun; simp [pushDBEnv]
          · obtain ⟨v, _, heq, _⟩ := soHasFreeNum_freshen φ (updateEnv id y nextN) id
              (nextN + 1) nextS u (fun w _ => by
                by_cases hwy : w = y
                · subst hwy; simp [updateEnv_same]
                · simp only [updateEnv_ne _ _ hwy, id]; dsimp [nextN]; omega) hu
            by_cases hvy : v = y
            · subst hvy; simp only [updateEnv_same] at heq; exact absurd heq.symm hun
            · simp only [updateEnv_ne _ _ hvy, id] at heq; subst heq
              have hlt : v < nextN :=
                Nat.lt_of_le_of_lt (soHasFreeNum_le_max φ v (by
                  obtain ⟨w, _, heq2, hw⟩ := soHasFreeNum_freshen φ (updateEnv id y nextN) id
                    (nextN + 1) nextS v (fun w _ => by
                      by_cases hwy : w = y
                      · subst hwy; simp [updateEnv_same]
                      · simp only [updateEnv_ne _ _ hwy, id]; dsimp [nextN]; omega) hu
                  by_cases hwy : w = y
                  · subst hwy; simp only [updateEnv_same] at heq2; dsimp [nextN] at heq2; omega
                  · simp only [updateEnv_ne _ _ hwy, id] at heq2; subst heq2; exact hw))
                  (by dsimp [nextN]; omega)
              simp [pushDBEnv, hun, eN, hlt])
        (fun U hU => by
          obtain ⟨V, _, heq, _⟩ := soHasFreeStr_freshen φ (updateEnv id y nextN) id
            (nextN + 1) nextS U (fun _ _ => by dsimp [id, nextS]; omega) hU
          dsimp only [id] at heq; subst heq
          have hlt : V < nextS := by dsimp [nextS]; omega
          simp [eS, hlt])
    have hfreshen : toSOCanonSO (pushDBEnv nextN eN) eS p.1 =
        toSOCanonSO (pushDBEnv y eN) eS φ :=
      toSOCanonSO_freshen φ (updateEnv id y nextN) id (nextN + 1) nextS
        (pushDBEnv nextN eN) (pushDBEnv y eN) eS eS
        (fun u _ => by
          by_cases huy : u = y
          · subst huy; simp [updateEnv_same]
          · simp only [updateEnv_ne _ _ huy, id]; dsimp [nextN]; omega)
        (fun u _ => by
          by_cases huy : u = y
          · subst huy; simp [updateEnv_same, pushDBEnv]
          · have hun : u ≠ nextN := by dsimp [nextN]; omega
            simp [updateEnv_ne _ _ huy, id, pushDBEnv, hun, huy])
        (fun u k hu => by
          by_cases hun : u = nextN
          · subst hun; omega
          · simp only [pushDBEnv, hun, ↓reduceIte, Option.map_eq_some_iff] at hu
            rcases hu with ⟨k₀, hku, _⟩
            by_cases hlt : u < nextN
            · omega
            · simp [eN, hlt] at hku)
        (fun _ _ => by dsimp [id, nextS]; omega)
        (fun _ _ => ⟨rfl, fun _ => rfl⟩)
        (fun U _ hU => by by_cases hlt : U < nextS; exact hlt; simp [eS, hlt] at hU)
    have hcongr2 : toSOCanonSO (pushDBEnv y eN) eS φ = toSOCanonSO (pushDBEnv y envN) envS φ :=
      toSOCanonSO_congr_free φ _ _ _ _
        (fun u hu => by
          by_cases huy : u = y
          · subst huy; simp [pushDBEnv]
          · have hlt : u < nextN :=
              Nat.lt_of_le_of_lt (soHasFreeNum_le_max φ u hu) (by dsimp [nextN]; omega)
            simp [pushDBEnv, huy, eN, hlt])
        (fun U hU => by
          have hlt : U < nextS :=
            Nat.lt_of_le_of_lt (soHasFreeStr_le_max φ U hU) (by dsimp [nextS]; omega)
          simp [eS, hlt])
    rw [hcongr1, hfreshen, hcongr2]
  · simp only [hys, ↓reduceIte, toSOCanonSO, NumTerm.substNum]
    rw [toSOCanonSO_substNum_unused φ z s (pushDBEnv y envN) envS hunused]

private def cSubstNum (x z : Nat) : SOCanonNum → SOCanonNum
  | .nfvar u => if u = x then .nfvar z else .nfvar u
  | .nbvar k => .nbvar k
  | .zero => .zero
  | .one => .one
  | .sfvar X => .sfvar X
  | .sbvar k => .sbvar k
  | .add a b => .add (cSubstNum x z a) (cSubstNum x z b)
  | .mul a b => .mul (cSubstNum x z a) (cSubstNum x z b)

private def cSubstB0 (x z : Nat) : SOCanonB0 → SOCanonB0
  | .eq a b => .eq (cSubstNum x z a) (cSubstNum x z b)
  | .le a b => .le (cSubstNum x z a) (cSubstNum x z b)
  | .lt a b => .lt (cSubstNum x z a) (cSubstNum x z b)
  | .mem t k r => .mem (cSubstNum x z t) k r
  | .const b => .const b
  | .neg φ => .neg (cSubstB0 x z φ)
  | .and φ ψ => .and (cSubstB0 x z φ) (cSubstB0 x z ψ)
  | .or φ ψ => .or (cSubstB0 x z φ) (cSubstB0 x z ψ)
  | .bAll b φ => .bAll (cSubstNum x z b) (cSubstB0 x z φ)
  | .bEx b φ => .bEx (cSubstNum x z b) (cSubstB0 x z φ)

private def cSubstSO (x z : Nat) : SOCanon → SOCanon
  | .s0 φ => .s0 (cSubstB0 x z φ)
  | .neg φ => .neg (cSubstSO x z φ)
  | .and φ ψ => .and (cSubstSO x z φ) (cSubstSO x z ψ)
  | .or φ ψ => .or (cSubstSO x z φ) (cSubstSO x z ψ)
  | .imp φ ψ => .imp (cSubstSO x z φ) (cSubstSO x z ψ)
  | .bAll b φ => .bAll (cSubstNum x z b) (cSubstSO x z φ)
  | .bEx b φ => .bEx (cSubstNum x z b) (cSubstSO x z φ)
  | .exStr t φ => .exStr (cSubstNum x z t) (cSubstSO x z φ)
  | .allStr t φ => .allStr (cSubstNum x z t) (cSubstSO x z φ)

private theorem cSubstNum_self_of_bound (x z : Nat) :
    ∀ (t : NumTerm) (envN envS : Nat → Option Nat), (∃ k, envN x = some k) →
      cSubstNum x z (toSOCanonNum envN envS t) = toSOCanonNum envN envS t
  | .var u, envN, _, ⟨k, hx⟩ => by
      dsimp only [toSOCanonNum]
      by_cases hux : u = x
      · subst hux; rw [hx]; rfl
      · cases envN u <;> simp [cSubstNum, hux]
  | .zero, _, _, _ | .one, _, _, _ => rfl
  | .len X, _, envS, _ => by dsimp only [toSOCanonNum]; cases envS X <;> rfl
  | .add a b, envN, envS, h | .mul a b, envN, envS, h => by
      dsimp only [toSOCanonNum, cSubstNum]
      rw [cSubstNum_self_of_bound x z a envN envS h, cSubstNum_self_of_bound x z b envN envS h]

private theorem cSubstB0_self_of_bound (x z : Nat) :
    ∀ (φ : SigmaB0Form) (envN envS : Nat → Option Nat), (∃ k, envN x = some k) →
      cSubstB0 x z (toSOCanonB0 envN envS φ) = toSOCanonB0 envN envS φ
  | .eq a b, envN, envS, h | .le a b, envN, envS, h | .lt a b, envN, envS, h => by
      dsimp only [toSOCanonB0, cSubstB0]
      rw [cSubstNum_self_of_bound x z a envN envS h, cSubstNum_self_of_bound x z b envN envS h]
  | .mem t X, envN, envS, h => by
      dsimp only [toSOCanonB0]
      cases envS X <;> simp only [cSubstB0, cSubstNum_self_of_bound x z t envN envS h]
  | .const _, _, _, _ => rfl
  | .neg φ, envN, envS, h => congrArg SOCanonB0.neg (cSubstB0_self_of_bound x z φ envN envS h)
  | .and φ ψ, envN, envS, h | .or φ ψ, envN, envS, h => by
      dsimp only [toSOCanonB0, cSubstB0]
      rw [cSubstB0_self_of_bound x z φ envN envS h, cSubstB0_self_of_bound x z ψ envN envS h]
  | .bAll y b φ, envN, envS, ⟨k, hx⟩ | .bEx y b φ, envN, envS, ⟨k, hx⟩ => by
      dsimp only [toSOCanonB0, cSubstB0]
      rw [cSubstNum_self_of_bound x z b envN envS ⟨k, hx⟩]
      congr 1
      refine cSubstB0_self_of_bound x z φ (pushDBEnv y envN) envS ?_
      by_cases hyx : y = x
      · exact ⟨0, by simp [pushDBEnv, hyx]⟩
      · exact ⟨k + 1, by simp [pushDBEnv, Ne.symm hyx, hx]⟩

private theorem cSubstSO_self_of_bound (x z : Nat) :
    ∀ (φ : SOFormula) (envN envS : Nat → Option Nat), (∃ k, envN x = some k) →
      cSubstSO x z (toSOCanonSO envN envS φ) = toSOCanonSO envN envS φ
  | .s0 φ, envN, envS, h => congrArg SOCanon.s0 (cSubstB0_self_of_bound x z φ envN envS h)
  | .neg φ, envN, envS, h => congrArg SOCanon.neg (cSubstSO_self_of_bound x z φ envN envS h)
  | .and φ ψ, envN, envS, h | .or φ ψ, envN, envS, h | .imp φ ψ, envN, envS, h => by
      dsimp only [toSOCanonSO, cSubstSO]
      rw [cSubstSO_self_of_bound x z φ envN envS h, cSubstSO_self_of_bound x z ψ envN envS h]
  | .bAll y b φ, envN, envS, ⟨k, hx⟩ | .bEx y b φ, envN, envS, ⟨k, hx⟩ => by
      dsimp only [toSOCanonSO, cSubstSO]
      rw [cSubstNum_self_of_bound x z b envN envS ⟨k, hx⟩]
      congr 1
      refine cSubstSO_self_of_bound x z φ (pushDBEnv y envN) envS ?_
      by_cases hyx : y = x
      · exact ⟨0, by simp [pushDBEnv, hyx]⟩
      · exact ⟨k + 1, by simp [pushDBEnv, Ne.symm hyx, hx]⟩
  | .exStr W t φ, envN, envS, h | .allStr W t φ, envN, envS, h => by
      dsimp only [toSOCanonSO, cSubstSO]
      rw [cSubstNum_self_of_bound x z t envN envS h,
        cSubstSO_self_of_bound x z φ envN (pushDBEnv W envS) h]

private theorem cSubstNum_unused (x z : Nat) :
    ∀ (t : NumTerm) (envN envS : Nat → Option Nat),
      (envN x ≠ none ∨ numHasNumVar x t = false) →
      cSubstNum x z (toSOCanonNum envN envS t) = toSOCanonNum envN envS t
  | .var u, envN, _, h => by
      dsimp only [toSOCanonNum]
      by_cases hux : u = x
      · subst hux
        cases hx : envN u with
        | none => rcases h with hne | hf; exact absurd hx hne; simp [numHasNumVar] at hf
        | some _ => rfl
      · cases envN u <;> simp [cSubstNum, hux]
  | .zero, _, _, _ | .one, _, _, _ => rfl
  | .len X, _, envS, _ => by dsimp only [toSOCanonNum]; cases envS X <;> rfl
  | .add a b, envN, envS, h | .mul a b, envN, envS, h => by
      simp only [numHasNumVar, Bool.or_eq_false_iff] at h
      dsimp only [toSOCanonNum, cSubstNum]
      rw [cSubstNum_unused x z a envN envS (h.imp id And.left),
        cSubstNum_unused x z b envN envS (h.imp id And.right)]

private theorem cSubstB0_unused (x z : Nat) :
    ∀ (φ : SigmaB0Form) (envN envS : Nat → Option Nat),
      (envN x ≠ none ∨ b0HasFreeNum x φ = false) →
      cSubstB0 x z (toSOCanonB0 envN envS φ) = toSOCanonB0 envN envS φ
  | .eq a b, envN, envS, h | .le a b, envN, envS, h | .lt a b, envN, envS, h => by
      simp only [b0HasFreeNum, Bool.or_eq_false_iff] at h
      dsimp only [toSOCanonB0, cSubstB0]
      rw [cSubstNum_unused x z a envN envS (h.imp id And.left),
        cSubstNum_unused x z b envN envS (h.imp id And.right)]
  | .mem t X, envN, envS, h => by
      dsimp only [b0HasFreeNum] at h; dsimp only [toSOCanonB0]
      cases envS X <;> simp only [cSubstB0, cSubstNum_unused x z t envN envS h]
  | .const _, _, _, _ => rfl
  | .neg φ, envN, envS, h => congrArg SOCanonB0.neg (cSubstB0_unused x z φ envN envS h)
  | .and φ ψ, envN, envS, h | .or φ ψ, envN, envS, h => by
      simp only [b0HasFreeNum, Bool.or_eq_false_iff] at h
      dsimp only [toSOCanonB0, cSubstB0]
      rw [cSubstB0_unused x z φ envN envS (h.imp id And.left),
        cSubstB0_unused x z ψ envN envS (h.imp id And.right)]
  | .bAll y b φ, envN, envS, h | .bEx y b φ, envN, envS, h => by
      simp only [b0HasFreeNum, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        Bool.not_eq_false', beq_iff_eq] at h
      dsimp only [toSOCanonB0, cSubstB0]
      rw [cSubstNum_unused x z b envN envS (h.imp id And.left)]
      congr 1
      refine cSubstB0_unused x z φ (pushDBEnv y envN) envS ?_
      by_cases hyx : y = x
      · left; simp [pushDBEnv, hyx]
      · rcases h with hne | ⟨_, hb⟩
        · left; simp [pushDBEnv, Ne.symm hyx, hne]
        · exact Or.inr (hb.resolve_left hyx)

private theorem cSubstSO_unused (x z : Nat) :
    ∀ (φ : SOFormula) (envN envS : Nat → Option Nat),
      (envN x ≠ none ∨ soHasFreeNum x φ = false) →
      cSubstSO x z (toSOCanonSO envN envS φ) = toSOCanonSO envN envS φ
  | .s0 φ, envN, envS, h => congrArg SOCanon.s0 (cSubstB0_unused x z φ envN envS h)
  | .neg φ, envN, envS, h => congrArg SOCanon.neg (cSubstSO_unused x z φ envN envS h)
  | .and φ ψ, envN, envS, h | .or φ ψ, envN, envS, h | .imp φ ψ, envN, envS, h => by
      simp only [soHasFreeNum, Bool.or_eq_false_iff] at h
      dsimp only [toSOCanonSO, cSubstSO]
      rw [cSubstSO_unused x z φ envN envS (h.imp id And.left),
        cSubstSO_unused x z ψ envN envS (h.imp id And.right)]
  | .bAll y b φ, envN, envS, h | .bEx y b φ, envN, envS, h => by
      simp only [soHasFreeNum, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        Bool.not_eq_false', beq_iff_eq] at h
      dsimp only [toSOCanonSO, cSubstSO]
      rw [cSubstNum_unused x z b envN envS (h.imp id And.left)]
      congr 1
      refine cSubstSO_unused x z φ (pushDBEnv y envN) envS ?_
      by_cases hyx : y = x
      · left; simp [pushDBEnv, hyx]
      · rcases h with hne | ⟨_, hb⟩
        · left; simp [pushDBEnv, Ne.symm hyx, hne]
        · exact Or.inr (hb.resolve_left hyx)
  | .exStr W t φ, envN, envS, h | .allStr W t φ, envN, envS, h => by
      simp only [soHasFreeNum, Bool.or_eq_false_iff] at h
      dsimp only [toSOCanonSO, cSubstSO]
      rw [cSubstNum_unused x z t envN envS (h.imp id And.left),
        cSubstSO_unused x z φ envN (pushDBEnv W envS) (h.imp id And.right)]

private theorem toSOCanonNum_substNum_var_loc (x z : Nat) :
    ∀ (t : NumTerm) (envN envS : Nat → Option Nat), envN x = none → envN z = none →
      toSOCanonNum envN envS (t.substNum x (.var z)) = cSubstNum x z (toSOCanonNum envN envS t)
  | .var u, envN, _, hx, hz => by
      dsimp only [NumTerm.substNum]
      by_cases hux : u = x
      · subst hux; simp [toSOCanonNum, cSubstNum, hx, hz]
      · simp only [hux, ↓reduceIte, toSOCanonNum]; cases envN u <;> simp [cSubstNum, hux]
  | .zero, _, _, _, _ | .one, _, _, _, _ => rfl
  | .len X, _, envS, _, _ => by dsimp only [NumTerm.substNum, toSOCanonNum]; cases envS X <;> rfl
  | .add a b, envN, envS, hx, hz | .mul a b, envN, envS, hx, hz => by
      dsimp only [NumTerm.substNum, toSOCanonNum, cSubstNum]
      rw [toSOCanonNum_substNum_var_loc x z a envN envS hx hz,
        toSOCanonNum_substNum_var_loc x z b envN envS hx hz]

private theorem b0BoundVarsGe_mono_loc {n₁ n₂ : Nat} (hn : n₁ ≤ n₂) :
    ∀ φ : SigmaB0Form, φ.boundVarsGe n₂ → φ.boundVarsGe n₁
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => trivial
  | .neg φ, h => b0BoundVarsGe_mono_loc hn φ h
  | .and φ ψ, ⟨h1, h2⟩ | .or φ ψ, ⟨h1, h2⟩ =>
      ⟨b0BoundVarsGe_mono_loc hn φ h1, b0BoundVarsGe_mono_loc hn ψ h2⟩
  | .bAll _ _ φ, ⟨hy, hφ⟩ | .bEx _ _ φ, ⟨hy, hφ⟩ =>
      ⟨Nat.le_trans hn hy, b0BoundVarsGe_mono_loc hn φ hφ⟩

private theorem toSOCanonB0_substNumRaw_var_loc (x z : Nat) :
    ∀ (φ : SigmaB0Form) (envN envS : Nat → Option Nat),
      φ.boundVarsGe (max x z + 1) → envN x = none → envN z = none →
      toSOCanonB0 envN envS (φ.substNumRaw x (.var z)) = cSubstB0 x z (toSOCanonB0 envN envS φ)
  | .eq a b, envN, envS, _, hx, hz
  | .le a b, envN, envS, _, hx, hz
  | .lt a b, envN, envS, _, hx, hz => by
      dsimp only [SigmaB0Form.substNumRaw, toSOCanonB0, cSubstB0]
      rw [toSOCanonNum_substNum_var_loc x z a envN envS hx hz,
        toSOCanonNum_substNum_var_loc x z b envN envS hx hz]
  | .mem t X, envN, envS, _, hx, hz => by
      dsimp only [SigmaB0Form.substNumRaw, toSOCanonB0]
      cases envS X <;> simp only [cSubstB0, toSOCanonNum_substNum_var_loc x z t envN envS hx hz]
  | .const _, _, _, _, _, _ => rfl
  | .neg φ, envN, envS, hb, hx, hz =>
      congrArg SOCanonB0.neg (toSOCanonB0_substNumRaw_var_loc x z φ envN envS hb hx hz)
  | .and φ ψ, envN, envS, ⟨h1, h2⟩, hx, hz
  | .or φ ψ, envN, envS, ⟨h1, h2⟩, hx, hz => by
      dsimp only [SigmaB0Form.substNumRaw, toSOCanonB0, cSubstB0]
      rw [toSOCanonB0_substNumRaw_var_loc x z φ envN envS h1 hx hz,
        toSOCanonB0_substNumRaw_var_loc x z ψ envN envS h2 hx hz]
  | .bAll y b φ, envN, envS, ⟨hy, hφ⟩, hx, hz
  | .bEx y b φ, envN, envS, ⟨hy, hφ⟩, hx, hz => by
      have hyx : y ≠ x := by omega
      have hyz : y ≠ z := by omega
      dsimp only [SigmaB0Form.substNumRaw, toSOCanonB0, cSubstB0]
      rw [toSOCanonNum_substNum_var_loc x z b envN envS hx hz]
      simp only [hyx, ↓reduceIte, toSOCanonB0]
      congr 1
      exact toSOCanonB0_substNumRaw_var_loc x z φ (pushDBEnv y envN) envS hφ
        (by simp [pushDBEnv, Ne.symm hyx, hx]) (by simp [pushDBEnv, Ne.symm hyz, hz])

private theorem numHasNumVar_substNum_var_loc (x z : Nat) :
    ∀ (t : NumTerm) (y : Nat), numHasNumVar y (t.substNum x (.var z)) = true →
      y = z ∨ (y ≠ x ∧ numHasNumVar y t = true)
  | .var u, y, hy => by
      dsimp only [NumTerm.substNum] at hy
      by_cases hux : u = x
      · subst hux; simp only [↓reduceIte, numHasNumVar, beq_iff_eq] at hy; exact Or.inl hy.symm
      · simp only [hux, ↓reduceIte, numHasNumVar, beq_iff_eq] at hy
        subst hy; exact Or.inr ⟨hux, by simp [numHasNumVar]⟩
  | .zero, _, hy | .one, _, hy | .len _, _, hy => by simp [NumTerm.substNum, numHasNumVar] at hy
  | .add a b, y, hy | .mul a b, y, hy => by
      simp only [NumTerm.substNum, numHasNumVar, Bool.or_eq_true] at hy
      rcases hy with ha | hb
      · rcases numHasNumVar_substNum_var_loc x z a y ha with rfl | ⟨hne, ha'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, by simp [numHasNumVar, ha']⟩
      · rcases numHasNumVar_substNum_var_loc x z b y hb with rfl | ⟨hne, hb'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, by simp [numHasNumVar, hb']⟩

private theorem b0HasFreeNum_substNumRaw_var_loc (x z : Nat) :
    ∀ (φ : SigmaB0Form) (y : Nat), b0HasFreeNum y (φ.substNumRaw x (.var z)) = true →
      y = z ∨ (y ≠ x ∧ b0HasFreeNum y φ = true)
  | .eq a b, y, hy | .le a b, y, hy | .lt a b, y, hy => by
      simp only [SigmaB0Form.substNumRaw, b0HasFreeNum, Bool.or_eq_true] at hy
      rcases hy with ha | hb
      · rcases numHasNumVar_substNum_var_loc x z a y ha with rfl | ⟨hne, ha'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, by simp [b0HasFreeNum, ha']⟩
      · rcases numHasNumVar_substNum_var_loc x z b y hb with rfl | ⟨hne, hb'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, by simp [b0HasFreeNum, hb']⟩
  | .mem t _, y, hy => numHasNumVar_substNum_var_loc x z t y hy
  | .const _, _, hy => by simp [SigmaB0Form.substNumRaw, b0HasFreeNum] at hy
  | .neg φ, y, hy => b0HasFreeNum_substNumRaw_var_loc x z φ y hy
  | .and φ ψ, y, hy | .or φ ψ, y, hy => by
      simp only [SigmaB0Form.substNumRaw, b0HasFreeNum, Bool.or_eq_true] at hy
      rcases hy with h1 | h2
      · rcases b0HasFreeNum_substNumRaw_var_loc x z φ y h1 with rfl | ⟨hne, h1'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, by simp [b0HasFreeNum, h1']⟩
      · rcases b0HasFreeNum_substNumRaw_var_loc x z ψ y h2 with rfl | ⟨hne, h2'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, by simp [b0HasFreeNum, h2']⟩
  | .bAll w b φ, y, hy | .bEx w b φ, y, hy => by
      by_cases hwx : w = x <;> simp only [SigmaB0Form.substNumRaw, hwx, ↓reduceIte,
        b0HasFreeNum, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hy
      · rcases hy with hb | ⟨hne, hφ⟩
        · rcases numHasNumVar_substNum_var_loc x z b y hb with rfl | ⟨hyx, hb'⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyx, by simp [b0HasFreeNum, hb']⟩
        · exact Or.inr ⟨fun he => hne (hwx ▸ he.symm), by simp [b0HasFreeNum, hwx, hne, hφ]⟩
      · rcases hy with hb | ⟨hne, hφ⟩
        · rcases numHasNumVar_substNum_var_loc x z b y hb with rfl | ⟨hyx, hb'⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyx, by simp [b0HasFreeNum, hb']⟩
        · rcases b0HasFreeNum_substNumRaw_var_loc x z φ y hφ with rfl | ⟨hyx, hφ'⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyx, by simp [b0HasFreeNum, hne, hφ']⟩

private theorem toSOCanonB0_substNum_var_loc (x z : Nat) (φ : SigmaB0Form)
    (envN envS : Nat → Option Nat) (hx : envN x = none) (hz : envN z = none) :
    toSOCanonB0 envN envS (φ.substNum x (.var z)) = cSubstB0 x z (toSOCanonB0 envN envS φ) := by
  by_cases hgt : φ.maxVar < x
  · have hfree : b0HasFreeNum x φ = false := by
      cases hf : b0HasFreeNum x φ
      · rfl
      · have := b0HasFreeNum_le_maxVar φ x hf; omega
    rw [toSOCanonB0_substNum_unused φ x (.var z) envN envS hfree,
      cSubstB0_unused x z φ envN envS (Or.inr hfree)]
  · dsimp only [SigmaB0Form.substNum]
    let nextN := max φ.maxVar (NumTerm.var z).maxVar + 1
    let eN : Nat → Option Nat := fun u => if u < nextN then envN u else none
    have hxlt : x < nextN := by dsimp [nextN]; omega
    have hzlt : z < nextN := by dsimp [nextN, NumTerm.maxVar]; omega
    have hf : toSOCanonB0 eN envS (SigmaB0Form.freshen id nextN φ).1 = toSOCanonB0 eN envS φ :=
      toSOCanonB0_freshen φ id nextN eN eN envS (fun _ _ => by dsimp [nextN]; omega)
        (fun _ _ => ⟨rfl, fun _ => rfl⟩)
        (fun y _ hy => by by_cases hlt : y < nextN; exact hlt; simp [eN, hlt] at hy)
    have hcb : toSOCanonB0 envN envS φ = toSOCanonB0 eN envS φ :=
      toSOCanonB0_congr_free φ envN eN envS fun y hy => by
        have hlt : y < nextN :=
          Nat.lt_of_le_of_lt (b0HasFreeNum_le_maxVar φ y hy) (by dsimp [nextN]; omega)
        simp [eN, hlt]
    have hfrLt : ∀ v, b0HasFreeNum v (SigmaB0Form.freshen id nextN φ).1 = true → v < nextN :=
      fun v hv => by
        obtain ⟨u, _, heq, _⟩ := b0HasFreeNum_freshen φ id nextN v
          (fun _ _ => by dsimp [nextN]; omega) hv
        dsimp only [id] at heq; subst heq; dsimp [nextN]; omega
    have hcb' : toSOCanonB0 envN envS ((SigmaB0Form.freshen id nextN φ).1.substNumRaw x (.var z)) =
        toSOCanonB0 eN envS ((SigmaB0Form.freshen id nextN φ).1.substNumRaw x (.var z)) :=
      toSOCanonB0_congr_free _ envN eN envS fun y hy => by
        have hlt : y < nextN := by
          rcases b0HasFreeNum_substNumRaw_var_loc x z (SigmaB0Form.freshen id nextN φ).1 y hy with
            rfl | ⟨_, hv⟩
          · exact hzlt
          · exact hfrLt y hv
        simp [eN, hlt]
    rw [hcb, hcb']
    have hbd := b0BoundVarsGe_mono_loc (n₁ := max x z + 1) (n₂ := nextN)
      (by dsimp [nextN, NumTerm.maxVar]; omega) _ (SigmaB0Form.freshen_boundVarsGe id φ nextN)
    rw [toSOCanonB0_substNumRaw_var_loc x z _ eN envS hbd
      (by simp [eN, hxlt, hx]) (by simp [eN, hzlt, hz]), hf]

private theorem soHasFreeNum_substNumRaw_var_loc (x z : Nat) :
    ∀ (φ : SOFormula) (y : Nat), soHasFreeNum y (φ.substNumRaw x (.var z)) = true →
      y = z ∨ (y ≠ x ∧ soHasFreeNum y φ = true)
  | .s0 φ, y, hy => by
      dsimp only [SOFormula.substNumRaw, soHasFreeNum, SigmaB0Form.substNum] at hy
      rcases b0HasFreeNum_substNumRaw_var_loc x z (SigmaB0Form.freshen id _ φ).1 y hy with
        rfl | ⟨hne, hfr⟩
      · exact Or.inl rfl
      · obtain ⟨v, _, heq, hv⟩ := b0HasFreeNum_freshen φ id _ y
          (fun v hv => by dsimp [id]; exact Nat.lt_succ_of_le (Nat.le_trans hv (Nat.le_max_left _ _)))
          hfr
        dsimp only [id] at heq; subst heq; exact Or.inr ⟨hne, hv⟩
  | .neg φ, y, hy => soHasFreeNum_substNumRaw_var_loc x z φ y hy
  | .and φ ψ, y, hy | .or φ ψ, y, hy | .imp φ ψ, y, hy => by
      simp only [SOFormula.substNumRaw, soHasFreeNum, Bool.or_eq_true] at hy
      rcases hy with h1 | h2
      · rcases soHasFreeNum_substNumRaw_var_loc x z φ y h1 with rfl | ⟨hne, h1'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, by simp [soHasFreeNum, h1']⟩
      · rcases soHasFreeNum_substNumRaw_var_loc x z ψ y h2 with rfl | ⟨hne, h2'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, by simp [soHasFreeNum, h2']⟩
  | .bAll w b φ, y, hy | .bEx w b φ, y, hy => by
      by_cases hwx : w = x <;> simp only [SOFormula.substNumRaw, hwx, ↓reduceIte,
        soHasFreeNum, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hy
      · rcases hy with hb | ⟨hne, hφ⟩
        · rcases numHasNumVar_substNum_var_loc x z b y hb with rfl | ⟨hyx, hb'⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyx, by simp [soHasFreeNum, hb']⟩
        · exact Or.inr ⟨fun he => hne (hwx ▸ he.symm), by simp [soHasFreeNum, hwx, hne, hφ]⟩
      · rcases hy with hb | ⟨hne, hφ⟩
        · rcases numHasNumVar_substNum_var_loc x z b y hb with rfl | ⟨hyx, hb'⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyx, by simp [soHasFreeNum, hb']⟩
        · rcases soHasFreeNum_substNumRaw_var_loc x z φ y hφ with rfl | ⟨hyx, hφ'⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyx, by simp [soHasFreeNum, hne, hφ']⟩
  | .exStr _ t φ, y, hy | .allStr _ t φ, y, hy => by
      simp only [SOFormula.substNumRaw, soHasFreeNum, Bool.or_eq_true] at hy
      rcases hy with ht | hφ
      · rcases numHasNumVar_substNum_var_loc x z t y ht with rfl | ⟨hne, ht'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, by simp [soHasFreeNum, ht']⟩
      · rcases soHasFreeNum_substNumRaw_var_loc x z φ y hφ with rfl | ⟨hne, hφ'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, by simp [soHasFreeNum, hφ']⟩

private theorem toSOCanonSO_substNumRaw_var_loc (x z : Nat) :
    ∀ (φ : SOFormula) (envN envS : Nat → Option Nat),
      φ.boundsGe (max x z + 1) 0 → envN x = none → envN z = none →
      toSOCanonSO envN envS (φ.substNumRaw x (.var z)) = cSubstSO x z (toSOCanonSO envN envS φ)
  | .s0 φ, envN, envS, _, hx, hz =>
      congrArg SOCanon.s0 (toSOCanonB0_substNum_var_loc x z φ envN envS hx hz)
  | .neg φ, envN, envS, hb, hx, hz =>
      congrArg SOCanon.neg (toSOCanonSO_substNumRaw_var_loc x z φ envN envS hb hx hz)
  | .and φ ψ, envN, envS, ⟨h1, h2⟩, hx, hz
  | .or φ ψ, envN, envS, ⟨h1, h2⟩, hx, hz
  | .imp φ ψ, envN, envS, ⟨h1, h2⟩, hx, hz => by
      dsimp only [SOFormula.substNumRaw, toSOCanonSO, cSubstSO]
      rw [toSOCanonSO_substNumRaw_var_loc x z φ envN envS h1 hx hz,
        toSOCanonSO_substNumRaw_var_loc x z ψ envN envS h2 hx hz]
  | .bAll y b φ, envN, envS, ⟨hy, hφ⟩, hx, hz
  | .bEx y b φ, envN, envS, ⟨hy, hφ⟩, hx, hz => by
      have hyx : y ≠ x := by omega
      have hyz : y ≠ z := by omega
      dsimp only [SOFormula.substNumRaw, toSOCanonSO, cSubstSO]
      rw [toSOCanonNum_substNum_var_loc x z b envN envS hx hz]
      simp only [hyx, ↓reduceIte, toSOCanonSO]
      congr 1
      exact toSOCanonSO_substNumRaw_var_loc x z φ (pushDBEnv y envN) envS hφ
        (by simp [pushDBEnv, Ne.symm hyx, hx]) (by simp [pushDBEnv, Ne.symm hyz, hz])
  | .exStr W t φ, envN, envS, ⟨_, hφ⟩, hx, hz
  | .allStr W t φ, envN, envS, ⟨_, hφ⟩, hx, hz => by
      dsimp only [SOFormula.substNumRaw, toSOCanonSO, cSubstSO]
      rw [toSOCanonNum_substNum_var_loc x z t envN envS hx hz,
        toSOCanonSO_substNumRaw_var_loc x z φ envN (pushDBEnv W envS) hφ hx hz]

private theorem toSOCanonSO_substNum_var_loc (x z : Nat) :
    ∀ (φ : SOFormula) (envN envS : Nat → Option Nat), envN x = none → envN z = none →
      toSOCanonSO envN envS (φ.substNum x (.var z)) = cSubstSO x z (toSOCanonSO envN envS φ)
  | .s0 φ, envN, envS, hx, hz =>
      congrArg SOCanon.s0 (toSOCanonB0_substNum_var_loc x z φ envN envS hx hz)
  | .neg φ, envN, envS, hx, hz =>
      congrArg SOCanon.neg (toSOCanonSO_substNum_var_loc x z φ envN envS hx hz)
  | .and φ ψ, envN, envS, hx, hz
  | .or φ ψ, envN, envS, hx, hz
  | .imp φ ψ, envN, envS, hx, hz => by
      dsimp only [SOFormula.substNum, toSOCanonSO, cSubstSO]
      rw [toSOCanonSO_substNum_var_loc x z φ envN envS hx hz,
        toSOCanonSO_substNum_var_loc x z ψ envN envS hx hz]
  | .bAll y b φ, envN, envS, hx, hz | .bEx y b φ, envN, envS, hx, hz => by
      dsimp only [SOFormula.substNum]
      by_cases hyx : y = x
      · subst y
        simp only [↓reduceIte, toSOCanonSO, cSubstSO]
        rw [toSOCanonNum_substNum_var_loc x z b envN envS hx hz]
        exact congrArg _
          (cSubstSO_self_of_bound x z φ (pushDBEnv x envN) envS ⟨0, by simp [pushDBEnv]⟩).symm
      · by_cases hyz : y ≤ (NumTerm.var z).maxVar
        · simp only [hyx, ↓reduceIte, hyz, toSOCanonSO, cSubstSO]
          rw [toSOCanonNum_substNum_var_loc x z b envN envS hx hz]
          congr 1
          let nextN := max φ.maxNumVar (max x (max y (NumTerm.var z).maxVar)) + 1
          let nextS := max φ.maxStrVar (numTermMaxStrVar (.var z)) + 1
          let p := φ.freshen (updateEnv id y nextN) id (nextN + 1) nextS
          let eN : Nat → Option Nat := fun u => if u < nextN then envN u else none
          let eS : Nat → Option Nat := fun U => if U < nextS then envS U else none
          have hxlt : x < nextN := by dsimp [nextN]; omega
          have hzlt : z < nextN := by dsimp [nextN, NumTerm.maxVar]; omega
          have hspec := soFreshen_boundsGe φ (updateEnv id y nextN) id (nextN + 1) nextS
          have hbd := soBoundsGe_mono (n₁ := max x z + 1) (n₂ := nextN + 1)
            (s₁ := 0) (s₂ := nextS) (by dsimp [nextN, NumTerm.maxVar]; omega) (Nat.zero_le _) _ hspec
          have hcongr1 : toSOCanonSO (pushDBEnv nextN envN) envS (p.1.substNumRaw x (.var z)) =
              toSOCanonSO (pushDBEnv nextN eN) eS (p.1.substNumRaw x (.var z)) :=
            toSOCanonSO_congr_free (p.1.substNumRaw x (.var z)) _ _ _ _
              (fun u hu => by
                by_cases hun : u = nextN
                · subst hun; simp [pushDBEnv]
                · have hlt : u < nextN := by
                    rcases soHasFreeNum_substNumRaw_var_loc x z p.1 u hu with rfl | ⟨_, hfr⟩
                    · exact hzlt
                    · obtain ⟨v, _, heq, hv⟩ := soHasFreeNum_freshen φ (updateEnv id y nextN) id
                        (nextN + 1) nextS u (fun w _ => by
                          by_cases hwy : w = y
                          · subst hwy; simp [updateEnv_same]
                          · simp only [updateEnv_ne _ _ hwy, id]; dsimp [nextN]; omega) hfr
                      by_cases hvy : v = y
                      · subst hvy; simp only [updateEnv_same] at heq; exact absurd heq.symm hun
                      · simp only [updateEnv_ne _ _ hvy, id] at heq; subst heq
                        exact Nat.lt_of_le_of_lt (soHasFreeNum_le_max φ v hv) (by dsimp [nextN]; omega)
                  simp [pushDBEnv, hun, eN, hlt])
              (fun U hU => by
                have hterm : ∀ (t : NumTerm), numHasStrVar U (t.substNum x (.var z)) = true →
                    numHasStrVar U t = true := by
                  intro t ht
                  induction t with
                  | len _ => exact ht
                  | var u =>
                      dsimp only [NumTerm.substNum] at ht
                      by_cases hux : u = x <;> simp [hux, numHasStrVar] at ht
                  | zero | one => simp [NumTerm.substNum, numHasStrVar] at ht
                  | add t1 t2 i1 i2 | mul t1 t2 i1 i2 =>
                      simp only [NumTerm.substNum, numHasStrVar, Bool.or_eq_true] at ht ⊢
                      exact ht.imp i1 i2
                have hnum : ∀ (a : SOFormula), soHasFreeStr U (a.substNumRaw x (.var z)) = true →
                    soHasFreeStr U a = true := by
                  intro a ha
                  induction a with
                  | s0 b0 =>
                      dsimp only [SOFormula.substNumRaw, soHasFreeStr] at ha ⊢
                      dsimp only [SigmaB0Form.substNum] at ha
                      have hraw : ∀ (c : SigmaB0Form), b0HasStrVar U (c.substNumRaw x (.var z)) = true →
                          b0HasStrVar U c = true := by
                        intro c hc
                        induction c with
                        | eq t1 t2 | le t1 t2 | lt t1 t2 =>
                            simp only [SigmaB0Form.substNumRaw, b0HasStrVar, Bool.or_eq_true] at hc ⊢
                            exact hc.imp (hterm t1) (hterm t2)
                        | mem t _ =>
                            simp only [SigmaB0Form.substNumRaw, b0HasStrVar, Bool.or_eq_true] at hc ⊢
                            exact hc.imp (hterm t) id
                        | const _ => exact hc
                        | neg c ih => exact ih hc
                        | and c1 c2 i1 i2 | or c1 c2 i1 i2 =>
                            simp only [SigmaB0Form.substNumRaw, b0HasStrVar, Bool.or_eq_true] at hc ⊢
                            exact hc.imp i1 i2
                        | bAll w t c ih | bEx w t c ih =>
                            by_cases hwx : w = x <;> simp only [SigmaB0Form.substNumRaw, hwx,
                              ↓reduceIte, b0HasStrVar, Bool.or_eq_true] at hc ⊢
                            · exact hc.imp (hterm t) id
                            · exact hc.imp (hterm t) ih
                      have hfr := hraw (SigmaB0Form.freshen id _ b0).1 ha
                      rwa [b0HasStrVar_freshen] at hfr
                  | neg a ih => exact ih ha
                  | and a b ia ib | or a b ia ib | imp a b ia ib =>
                      simp only [SOFormula.substNumRaw, soHasFreeStr, Bool.or_eq_true] at ha ⊢
                      exact ha.imp ia ib
                  | bAll w t a ih | bEx w t a ih =>
                      by_cases hwx : w = x <;> simp only [SOFormula.substNumRaw, hwx, ↓reduceIte,
                        soHasFreeStr, Bool.or_eq_true] at ha ⊢
                      · exact ha.imp (hterm t) id
                      · exact ha.imp (hterm t) ih
                  | exStr w t a ih | allStr w t a ih =>
                      simp only [SOFormula.substNumRaw, soHasFreeStr, Bool.or_eq_true, Bool.and_eq_true] at ha ⊢
                      exact ha.imp (hterm t) (fun h2 => ⟨h2.1, ih h2.2⟩)
                obtain ⟨V, _, heq, _⟩ := soHasFreeStr_freshen φ (updateEnv id y nextN) id
                  (nextN + 1) nextS U (fun _ _ => by dsimp [id, nextS]; omega) (hnum p.1 hU)
                dsimp only [id] at heq; subst heq
                have hlt : V < nextS := by dsimp [nextS]; omega
                simp [eS, hlt])
          have hfreshen : toSOCanonSO (pushDBEnv nextN eN) eS p.1 =
              toSOCanonSO (pushDBEnv y eN) eS φ :=
            toSOCanonSO_freshen φ (updateEnv id y nextN) id (nextN + 1) nextS
              (pushDBEnv nextN eN) (pushDBEnv y eN) eS eS
              (fun u _ => by
                by_cases huy : u = y
                · subst huy; simp [updateEnv_same]
                · simp only [updateEnv_ne _ _ huy, id]; dsimp [nextN]; omega)
              (fun u _ => by
                by_cases huy : u = y
                · subst huy; simp [updateEnv_same, pushDBEnv]
                · have hun : u ≠ nextN := by dsimp [nextN]; omega
                  simp [updateEnv_ne _ _ huy, id, pushDBEnv, hun, huy])
              (fun u k hu => by
                by_cases hun : u = nextN
                · subst hun; omega
                · simp only [pushDBEnv, hun, ↓reduceIte, Option.map_eq_some_iff] at hu
                  rcases hu with ⟨k₀, hku, _⟩
                  by_cases hlt : u < nextN
                  · omega
                  · simp [eN, hlt] at hku)
              (fun _ _ => by dsimp [id, nextS]; omega)
              (fun _ _ => ⟨rfl, fun _ => rfl⟩)
              (fun U _ hU => by by_cases hlt : U < nextS; exact hlt; simp [eS, hlt] at hU)
          have hcongr2 : toSOCanonSO (pushDBEnv y eN) eS φ = toSOCanonSO (pushDBEnv y envN) envS φ :=
            toSOCanonSO_congr_free φ _ _ _ _
              (fun u hu => by
                by_cases huy : u = y
                · subst huy; simp [pushDBEnv]
                · have hlt : u < nextN :=
                    Nat.lt_of_le_of_lt (soHasFreeNum_le_max φ u hu) (by dsimp [nextN]; omega)
                  simp [pushDBEnv, huy, eN, hlt])
              (fun U hU => by
                have hlt : U < nextS :=
                  Nat.lt_of_le_of_lt (soHasFreeStr_le_max φ U hU) (by dsimp [nextS]; omega)
                simp [eS, hlt])
          have hxn : (pushDBEnv nextN eN) x = none := by
            have hne : x ≠ nextN := by dsimp [nextN]; omega
            simp [pushDBEnv, hne, eN, hxlt, hx]
          have hzn : (pushDBEnv nextN eN) z = none := by
            have hne : z ≠ nextN := by dsimp [nextN, NumTerm.maxVar]; omega
            simp [pushDBEnv, hne, eN, hzlt, hz]
          rw [hcongr1, toSOCanonSO_substNumRaw_var_loc x z p.1 (pushDBEnv nextN eN) eS hbd hxn hzn,
            hfreshen, hcongr2]
        · have hyzn : y ≠ z := by dsimp [NumTerm.maxVar] at hyz; omega
          simp only [hyx, ↓reduceIte, hyz, toSOCanonSO, cSubstSO]
          rw [toSOCanonNum_substNum_var_loc x z b envN envS hx hz,
            toSOCanonSO_substNum_var_loc x z φ (pushDBEnv y envN) envS
              (by simp [pushDBEnv, Ne.symm hyx, hx]) (by simp [pushDBEnv, Ne.symm hyzn, hz])]
  | .exStr W t φ, envN, envS, hx, hz | .allStr W t φ, envN, envS, hx, hz => by
      have hfW : (NumTerm.var z).hasStrVar W = false := rfl
      dsimp only [SOFormula.substNum]
      simp only [hfW, Bool.false_eq_true, ↓reduceIte, toSOCanonSO, cSubstSO]
      rw [toSOCanonNum_substNum_var_loc x z t envN envS hx hz,
        toSOCanonSO_substNum_var_loc x z φ envN (pushDBEnv W envS) hx hz]


/-- Canonical congruence of numeric variable substitution: alpha-equivalent formulas stay
alpha-equivalent after substituting `.var z` for `x`. -/
theorem toSOCanonSO_substNum_var_congr (x z : Nat) (φ₁ φ₂ : SOFormula)
    (h : toSOCanonSO (fun _ => none) (fun _ => none) φ₁ =
      toSOCanonSO (fun _ => none) (fun _ => none) φ₂) :
    toSOCanonSO (fun _ => none) (fun _ => none) (φ₁.substNum x (.var z)) =
      toSOCanonSO (fun _ => none) (fun _ => none) (φ₂.substNum x (.var z)) := by
  rw [toSOCanonSO_substNum_var_loc x z φ₁ _ _ rfl rfl, toSOCanonSO_substNum_var_loc x z φ₂ _ _ rfl rfl, h]

private theorem cSubstNum_chain (x m z : Nat) :
    ∀ (c : SOCanonNum), cSubstNum m z (cSubstNum x m c) = cSubstNum x z (cSubstNum m z c)
  | .nfvar v => by
      dsimp only [cSubstNum]
      by_cases hvx : v = x
      · by_cases hxm : x = m
        · simp [hvx, hxm, cSubstNum]
        · simp [hvx, hxm, cSubstNum]
      · by_cases hvm : v = m <;> simp [hvx, hvm, cSubstNum]
  | .nbvar _ | .zero | .one | .sfvar _ | .sbvar _ => rfl
  | .add a b | .mul a b => by
      dsimp only [cSubstNum]; rw [cSubstNum_chain x m z a, cSubstNum_chain x m z b]

private theorem cSubstB0_chain (x m z : Nat) :
    ∀ (c : SOCanonB0), cSubstB0 m z (cSubstB0 x m c) = cSubstB0 x z (cSubstB0 m z c)
  | .eq a b | .le a b | .lt a b => by
      dsimp only [cSubstB0]; rw [cSubstNum_chain x m z a, cSubstNum_chain x m z b]
  | .mem t k r => congrArg (fun q => SOCanonB0.mem q k r) (cSubstNum_chain x m z t)
  | .const _ => rfl
  | .neg a => congrArg SOCanonB0.neg (cSubstB0_chain x m z a)
  | .and a b | .or a b => by
      dsimp only [cSubstB0]; rw [cSubstB0_chain x m z a, cSubstB0_chain x m z b]
  | .bAll b c | .bEx b c => by
      dsimp only [cSubstB0]; rw [cSubstNum_chain x m z b, cSubstB0_chain x m z c]

private theorem cSubstSO_chain (x m z : Nat) :
    ∀ (c : SOCanon), cSubstSO m z (cSubstSO x m c) = cSubstSO x z (cSubstSO m z c)
  | .s0 a => congrArg SOCanon.s0 (cSubstB0_chain x m z a)
  | .neg a => congrArg SOCanon.neg (cSubstSO_chain x m z a)
  | .and a b | .or a b | .imp a b => by
      dsimp only [cSubstSO]; rw [cSubstSO_chain x m z a, cSubstSO_chain x m z b]
  | .bAll b c | .bEx b c | .exStr b c | .allStr b c => by
      dsimp only [cSubstSO]; rw [cSubstNum_chain x m z b, cSubstSO_chain x m z c]

private theorem soHasFreeNum_substNum_var_loc (x z : Nat) :
    ∀ (φ : SOFormula) (y : Nat), soHasFreeNum y (φ.substNum x (.var z)) = true →
      y = z ∨ (y ≠ x ∧ soHasFreeNum y φ = true)
  | .s0 φ, y, hy => soHasFreeNum_substNumRaw_var_loc x z (.s0 φ) y hy
  | .neg φ, y, hy => soHasFreeNum_substNum_var_loc x z φ y hy
  | .and φ ψ, y, hy | .or φ ψ, y, hy | .imp φ ψ, y, hy => by
      simp only [SOFormula.substNum, soHasFreeNum, Bool.or_eq_true] at hy
      rcases hy with h1 | h2
      · rcases soHasFreeNum_substNum_var_loc x z φ y h1 with rfl | ⟨hne, h1'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, by simp [soHasFreeNum, h1']⟩
      · rcases soHasFreeNum_substNum_var_loc x z ψ y h2 with rfl | ⟨hne, h2'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, by simp [soHasFreeNum, h2']⟩
  | .bAll w b φ, y, hy | .bEx w b φ, y, hy => by
      dsimp only [SOFormula.substNum] at hy
      by_cases hwx : w = x
      · subst hwx
        simp only [↓reduceIte, soHasFreeNum, Bool.or_eq_true, Bool.and_eq_true,
          Bool.not_eq_true', beq_eq_false_iff_ne] at hy
        rcases hy with hb | ⟨hyw, hφ⟩
        · rcases numHasNumVar_substNum_var_loc w z b y hb with rfl | ⟨hne, hb'⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hne, by simp [soHasFreeNum, hb']⟩
        · exact Or.inr ⟨hyw.symm, by simp [soHasFreeNum, hyw, hφ]⟩
      · by_cases hwz : w ≤ (NumTerm.var z).maxVar
        · simp only [hwx, ↓reduceIte, hwz, soHasFreeNum, Bool.or_eq_true, Bool.and_eq_true,
            Bool.not_eq_true', beq_eq_false_iff_ne] at hy
          rcases hy with hb | ⟨hyN, hfr⟩
          · rcases numHasNumVar_substNum_var_loc x z b y hb with rfl | ⟨hne, hb'⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hne, by simp [soHasFreeNum, hb']⟩
          · let nextN := max φ.maxNumVar (max x (max w (NumTerm.var z).maxVar)) + 1
            let nextS := max φ.maxStrVar (numTermMaxStrVar (.var z)) + 1
            rcases soHasFreeNum_substNumRaw_var_loc x z
              (φ.freshen (updateEnv id w nextN) id (nextN + 1) nextS).1 y hfr with
              rfl | ⟨hyx, hfr'⟩
            · exact Or.inl rfl
            · obtain ⟨u, _, heq, hu⟩ := soHasFreeNum_freshen φ (updateEnv id w nextN) id
                (nextN + 1) nextS y (fun u _ => by
                  by_cases huw : u = w
                  · subst huw; simp [updateEnv_same]
                  · simp only [updateEnv_ne _ _ huw, id]; dsimp [nextN]; omega) hfr'
              by_cases huw : u = w
              · subst huw; simp only [updateEnv_same] at heq; exact absurd heq hyN
              · simp only [updateEnv_ne _ _ huw, id] at heq; subst heq
                exact Or.inr ⟨hyx, by simp [soHasFreeNum, Ne.symm huw, hu]⟩
        · simp only [hwx, ↓reduceIte, hwz, soHasFreeNum, Bool.or_eq_true, Bool.and_eq_true,
            Bool.not_eq_true', beq_eq_false_iff_ne] at hy
          rcases hy with hb | ⟨hyw, hφ⟩
          · rcases numHasNumVar_substNum_var_loc x z b y hb with rfl | ⟨hne, hb'⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hne, by simp [soHasFreeNum, hb']⟩
          · rcases soHasFreeNum_substNum_var_loc x z φ y hφ with rfl | ⟨hyx, hφ'⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hyx, by simp [soHasFreeNum, hyw, hφ']⟩
  | .exStr X t φ, y, hy | .allStr X t φ, y, hy => by
      have hfW : (NumTerm.var z).hasStrVar X = false := rfl
      dsimp only [SOFormula.substNum] at hy
      simp only [hfW, Bool.false_eq_true, ↓reduceIte, soHasFreeNum, Bool.or_eq_true] at hy
      rcases hy with ht | hφ
      · rcases numHasNumVar_substNum_var_loc x z t y ht with rfl | ⟨hne, ht'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, by simp [soHasFreeNum, ht']⟩
      · rcases soHasFreeNum_substNum_var_loc x z φ y hφ with rfl | ⟨hne, hφ'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, by simp [soHasFreeNum, hφ']⟩

private theorem soHasFreeNum_substNum_var_unused {x z y : Nat} {φ : SOFormula}
    (hyz : y ≠ z) (hyφ : y = x ∨ soHasFreeNum y φ = false) :
    soHasFreeNum y (φ.substNum x (.var z)) = false := by
  cases hf : soHasFreeNum y (φ.substNum x (.var z))
  · rfl
  · rcases soHasFreeNum_substNum_var_loc x z φ y hf with rfl | ⟨hyx, hφ⟩
    · exact absurd rfl hyz
    · rcases hyφ with rfl | hf0
      · exact absurd rfl hyx
      · rw [hf0] at hφ; cases hφ

private theorem toSOCanonSO_substNum_var_chain (x m z : Nat) (φ : SOFormula)
    (hm : soHasFreeNum m φ = false) :
    toSOCanonSO (fun _ => none) (fun _ => none) ((φ.substNum x (.var m)).substNum m (.var z)) =
      toSOCanonSO (fun _ => none) (fun _ => none) (φ.substNum x (.var z)) := by
  rw [toSOCanonSO_substNum_var_loc m z (φ.substNum x (.var m)) _ _ rfl rfl,
    toSOCanonSO_substNum_var_loc x m φ _ _ rfl rfl,
    cSubstSO_chain x m z _,
    cSubstSO_unused m z φ _ _ (Or.inr hm),
    ← toSOCanonSO_substNum_var_loc x z φ _ _ rfl rfl]

/-- Two-step numeric variable substitution equivalence `(φ[x:=m])[m:=z] ↔ φ[x:=z]` in `ViProof`. -/
def vi_substNum_var_chain_pair {i : Nat} {L : List (Nat × NumTerm)}
    (Γ₀ : List SOFormula) (x m z : Nat) (φ : SOFormula)
    (hφ : IsSigmaOrPiB (max 1 i) φ = true) (hm : soHasFreeNum m φ = false) :
    ViProof i L (((φ.substNum x (.var m)).substNum m (.var z)) :: Γ₀) [φ.substNum x (.var z)] ×
    ViProof i L (φ.substNum x (.var z) :: Γ₀) [(φ.substNum x (.var m)).substNum m (.var z)] :=
  have hcan := toSOCanonSO_substNum_var_chain x m z φ hm
  have h1 : IsSigmaOrPiB (max 1 i) ((φ.substNum x (.var m)).substNum m (.var z)) = true := by
    simpa using hφ
  have h2 : IsSigmaOrPiB (max 1 i) (φ.substNum x (.var z)) = true := by
    simpa using hφ
  ⟨viStruct (by viMem) (by viMem) (viOfSOCanon _ _ h1 hcan),
   viStruct (by viMem) (by viMem) (viOfSOCanon _ _ h2 hcan.symm)⟩

private theorem numTerm_substStrLen_elim (Y : Nat) (lenT : NumTerm) (hY : lenT.hasStrVar Y = false) :
    ∀ t : NumTerm, (t.substStrLen Y lenT).hasStrVar Y = false
  | .var _ | .zero | .one => rfl
  | .len Z => by
      dsimp only [NumTerm.substStrLen]
      by_cases hZY : Z = Y
      · simp [hZY, hY]
      · simp [hZY, NumTerm.hasStrVar]
  | .add a b | .mul a b => by
      simp only [NumTerm.substStrLen, NumTerm.hasStrVar, Bool.or_eq_false_iff]
      exact ⟨numTerm_substStrLen_elim Y lenT hY a, numTerm_substStrLen_elim Y lenT hY b⟩

private theorem numTerm_substStrLen_pres (Y : Nat) (lenT : NumTerm) {Z : Nat}
    (hZlen : lenT.hasStrVar Z = false) :
    ∀ t : NumTerm, t.hasStrVar Z = false → (t.substStrLen Y lenT).hasStrVar Z = false
  | .var _, _ | .zero, _ | .one, _ => rfl
  | .len W, hW => by
      dsimp only [NumTerm.substStrLen]
      by_cases hWY : W = Y
      · simp [hWY, hZlen]
      · simpa [hWY] using hW
  | .add a b, h | .mul a b, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      simp only [NumTerm.substStrLen, NumTerm.hasStrVar, Bool.or_eq_false_iff]
      exact ⟨numTerm_substStrLen_pres Y lenT hZlen a h.1, numTerm_substStrLen_pres Y lenT hZlen b h.2⟩

private theorem numHasStrVar_eq_hasStrVar (Z : Nat) :
    ∀ t : NumTerm, numHasStrVar Z t = t.hasStrVar Z
  | .zero | .one | .var _ => rfl
  | .len _ => rfl
  | .add a b | .mul a b => by
      simp only [numHasStrVar, NumTerm.hasStrVar]
      rw [numHasStrVar_eq_hasStrVar Z a, numHasStrVar_eq_hasStrVar Z b]

private theorem numHasStrVar_substNum_pres (Z x : Nat) (s : NumTerm) (hs : s.hasStrVar Z = false) :
    ∀ t : NumTerm, numHasStrVar Z t = false → numHasStrVar Z (t.substNum x s) = false
  | .var u, hu => by
      by_cases hux : u = x
      · simp [NumTerm.substNum, hux, numHasStrVar_eq_hasStrVar, hs]
      · simpa [NumTerm.substNum, hux] using hu
  | .zero, _ | .one, _ => rfl
  | .len _, ht => ht
  | .add a b, ht | .mul a b, ht => by
      simp only [numHasStrVar, Bool.or_eq_false_iff] at ht
      simp only [NumTerm.substNum, numHasStrVar, Bool.or_eq_false_iff]
      exact ⟨numHasStrVar_substNum_pres Z x s hs a ht.1, numHasStrVar_substNum_pres Z x s hs b ht.2⟩

private theorem b0HasStrVar_substNumRaw (Z x : Nat) (s : NumTerm) (hs : s.hasStrVar Z = false) :
    ∀ φ : SigmaB0Form, b0HasStrVar Z φ = false → b0HasStrVar Z (φ.substNumRaw x s) = false
  | .eq a b, h | .le a b, h | .lt a b, h => by
      simp only [b0HasStrVar, Bool.or_eq_false_iff] at h
      simp only [SigmaB0Form.substNumRaw, b0HasStrVar, Bool.or_eq_false_iff]
      exact ⟨numHasStrVar_substNum_pres Z x s hs a h.1, numHasStrVar_substNum_pres Z x s hs b h.2⟩
  | .mem t W, h => by
      simp only [b0HasStrVar, Bool.or_eq_false_iff] at h
      simp only [SigmaB0Form.substNumRaw, b0HasStrVar, Bool.or_eq_false_iff]
      exact ⟨numHasStrVar_substNum_pres Z x s hs t h.1, h.2⟩
  | .const _, _ => rfl
  | .neg φ, h => b0HasStrVar_substNumRaw Z x s hs φ h
  | .and φ ψ, h | .or φ ψ, h => by
      simp only [b0HasStrVar, Bool.or_eq_false_iff] at h
      simp only [SigmaB0Form.substNumRaw, b0HasStrVar, Bool.or_eq_false_iff]
      exact ⟨b0HasStrVar_substNumRaw Z x s hs φ h.1, b0HasStrVar_substNumRaw Z x s hs ψ h.2⟩
  | .bAll y b φ, h | .bEx y b φ, h => by
      simp only [b0HasStrVar, Bool.or_eq_false_iff] at h
      by_cases hyx : y = x <;> simp only [SigmaB0Form.substNumRaw, hyx, ↓reduceIte, b0HasStrVar,
        Bool.or_eq_false_iff]
      · exact ⟨numHasStrVar_substNum_pres Z x s hs b h.1, h.2⟩
      · exact ⟨numHasStrVar_substNum_pres Z x s hs b h.1, b0HasStrVar_substNumRaw Z x s hs φ h.2⟩

private theorem b0HasStrVar_eq_hasStrVar (Z : Nat) :
    ∀ φ : SigmaB0Form, b0HasStrVar Z φ = φ.hasStrVar Z
  | .eq _ _ | .le _ _ | .lt _ _ => by
      simp only [b0HasStrVar, SigmaB0Form.hasStrVar, numHasStrVar_eq_hasStrVar]
  | .mem _ X => by
      simp only [b0HasStrVar, SigmaB0Form.hasStrVar, numHasStrVar_eq_hasStrVar]
      by_cases hXZ : X = Z <;> simp [hXZ]
  | .const _ => rfl
  | .neg φ => b0HasStrVar_eq_hasStrVar Z φ
  | .and φ ψ | .or φ ψ => by
      simp only [b0HasStrVar, SigmaB0Form.hasStrVar]
      rw [b0HasStrVar_eq_hasStrVar Z φ, b0HasStrVar_eq_hasStrVar Z ψ]
  | .bAll _ _ φ | .bEx _ _ φ => by
      simp only [b0HasStrVar, SigmaB0Form.hasStrVar, numHasStrVar_eq_hasStrVar]
      rw [b0HasStrVar_eq_hasStrVar Z φ]

private theorem sigmaB0_substStrRaw_elim (Y : Nat) (F : SigmaB0StrDef)
    (hFb : F.bitForm.hasStrVar Y = false) (hFl : F.lenTerm.hasStrVar Y = false) :
    ∀ φ : SigmaB0Form, (φ.substStrRaw Y F).hasStrVar Y = false
  | .eq a b | .le a b | .lt a b => by
      simp only [SigmaB0Form.substStrRaw, SigmaB0Form.hasStrVar, Bool.or_eq_false_iff]
      exact ⟨numTerm_substStrLen_elim Y F.lenTerm hFl a, numTerm_substStrLen_elim Y F.lenTerm hFl b⟩
  | .mem t Z => by
      dsimp only [SigmaB0Form.substStrRaw]
      by_cases hZY : Z = Y
      · simp only [hZY, ↓reduceIte, SigmaB0Form.hasStrVar, Bool.or_eq_false_iff]
        refine ⟨⟨numTerm_substStrLen_elim Y F.lenTerm hFl t, hFl⟩, ?_⟩
        rw [← b0HasStrVar_eq_hasStrVar]
        dsimp only [SigmaB0Form.substNum]
        refine b0HasStrVar_substNumRaw Y F.bitVar _ (numTerm_substStrLen_elim Y F.lenTerm hFl t) _ ?_
        rw [b0HasStrVar_freshen, b0HasStrVar_eq_hasStrVar]
        exact hFb
      · rw [← b0HasStrVar_eq_hasStrVar]
        simp only [hZY, ↓reduceIte, b0HasStrVar, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
          numHasStrVar_eq_hasStrVar]
        exact ⟨numTerm_substStrLen_elim Y F.lenTerm hFl t, hZY⟩
  | .const _ => rfl
  | .neg φ => sigmaB0_substStrRaw_elim Y F hFb hFl φ
  | .and φ ψ | .or φ ψ => by
      simp only [SigmaB0Form.substStrRaw, SigmaB0Form.hasStrVar, Bool.or_eq_false_iff]
      exact ⟨sigmaB0_substStrRaw_elim Y F hFb hFl φ, sigmaB0_substStrRaw_elim Y F hFb hFl ψ⟩
  | .bAll _ b φ | .bEx _ b φ => by
      simp only [SigmaB0Form.substStrRaw, SigmaB0Form.hasStrVar, Bool.or_eq_false_iff]
      exact ⟨numTerm_substStrLen_elim Y F.lenTerm hFl b, sigmaB0_substStrRaw_elim Y F hFb hFl φ⟩

private theorem so_hasFreeStr_substStr_elim :
    ∀ (φ : SOFormula) (Y : Nat) (F : SigmaB0StrDef),
      F.bitForm.hasStrVar Y = false → F.lenTerm.hasStrVar Y = false →
      (φ.substStr Y F).hasFreeStrVar Y = false := by
  have hraw : ∀ (φ : SOFormula) (Y : Nat) (F : SigmaB0StrDef),
      F.bitForm.hasStrVar Y = false → F.lenTerm.hasStrVar Y = false →
      (φ.substStrRaw Y F).hasFreeStrVar Y = false := by
    intro φ
    induction φ with
    | s0 ψ =>
        intro Y F hFb hFl
        dsimp only [SOFormula.substStrRaw, SOFormula.hasFreeStrVar, SigmaB0Form.substStr]
        exact sigmaB0_substStrRaw_elim Y F hFb hFl _
    | neg ψ ih => exact ih
    | and a b ia ib | or a b ia ib | imp a b ia ib =>
        intro Y F hFb hFl
        simp only [SOFormula.substStrRaw, SOFormula.hasFreeStrVar, Bool.or_eq_false_iff]
        exact ⟨ia Y F hFb hFl, ib Y F hFb hFl⟩
    | bAll _ t ψ ih | bEx _ t ψ ih =>
        intro Y F hFb hFl
        simp only [SOFormula.substStrRaw, SOFormula.hasFreeStrVar, Bool.or_eq_false_iff]
        exact ⟨numTerm_substStrLen_elim Y F.lenTerm hFl t, ih Y F hFb hFl⟩
    | exStr W t ψ ih | allStr W t ψ ih =>
        intro Y F hFb hFl
        simp only [SOFormula.substStrRaw, SOFormula.hasFreeStrVar, Bool.or_eq_false_iff]
        refine ⟨numTerm_substStrLen_elim Y F.lenTerm hFl t, ?_⟩
        by_cases hWY : W = Y
        · simp [hWY]
        · simp [hWY, ih Y F hFb hFl]
  intro φ Y F hFb hFl
  cases φ with
  | s0 ψ =>
      dsimp only [SOFormula.substStr, SOFormula.hasFreeStrVar, SigmaB0Form.substStr]
      exact sigmaB0_substStrRaw_elim Y F hFb hFl _
  | neg _ | and _ _ | or _ _ | imp _ _ | bAll _ _ _ | bEx _ _ _ | exStr _ _ _ | allStr _ _ _ =>
      exact hraw _ Y F hFb hFl

private theorem numTerm_renameStr_unused (Y Z : Nat) :
    ∀ t : NumTerm, t.hasStrVar Y = false → numTermRenameStr Y Z t = t
  | .zero, _ | .one, _ | .var _, _ => rfl
  | .len W, h => by
      simp only [NumTerm.hasStrVar, decide_eq_false_iff_not] at h
      simp [numTermRenameStr, h]
  | .add a b, h | .mul a b, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [numTermRenameStr]
      rw [numTerm_renameStr_unused Y Z a h.1, numTerm_renameStr_unused Y Z b h.2]

private theorem sigmaB0_renameStr_unused (Y Z : Nat) :
    ∀ φ : SigmaB0Form, φ.hasStrVar Y = false → sigmaB0RenameStr Y Z φ = φ
  | .eq a b, h | .le a b, h | .lt a b, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [sigmaB0RenameStr]
      rw [numTerm_renameStr_unused Y Z a h.1, numTerm_renameStr_unused Y Z b h.2]
  | .mem t W, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
      simp [sigmaB0RenameStr, numTerm_renameStr_unused Y Z t h.1, h.2]
  | .const _, _ => rfl
  | .neg φ, h => congrArg SigmaB0Form.neg (sigmaB0_renameStr_unused Y Z φ h)
  | .and φ ψ, h | .or φ ψ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [sigmaB0RenameStr]
      rw [sigmaB0_renameStr_unused Y Z φ h.1, sigmaB0_renameStr_unused Y Z ψ h.2]
  | .bAll x b φ, h | .bEx x b φ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [sigmaB0RenameStr]
      rw [numTerm_renameStr_unused Y Z b h.1, sigmaB0_renameStr_unused Y Z φ h.2]

private theorem so_renameStr_unused (Y Z : Nat) :
    ∀ (φ : SOFormula), φ.hasFreeStrVar Y = false → φ.renameStr Y Z = φ
  | .s0 φ, h => congrArg SOFormula.s0 (sigmaB0_renameStr_unused Y Z φ h)
  | .neg φ, h => congrArg SOFormula.neg (so_renameStr_unused Y Z φ h)
  | .and φ ψ, h | .or φ ψ, h | .imp φ ψ, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff] at h
      dsimp only [SOFormula.renameStr]
      rw [so_renameStr_unused Y Z φ h.1, so_renameStr_unused Y Z ψ h.2]
  | .bAll x b φ, h | .bEx x b φ, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff] at h
      dsimp only [SOFormula.renameStr]
      rw [numTerm_renameStr_unused Y Z b h.1, so_renameStr_unused Y Z φ h.2]
  | .exStr W t φ, h | .allStr W t φ, h => by
      simp only [SOFormula.hasFreeStrVar, Bool.or_eq_false_iff] at h
      dsimp only [SOFormula.renameStr]
      rw [numTerm_renameStr_unused Y Z t h.1]
      by_cases hWY : W = Y
      · simp [hWY]
      · simp only [hWY, ↓reduceIte] at h ⊢
        rw [so_renameStr_unused Y Z φ h.2]

private def viTrans1 {i : Nat} {L : List (Nat × NumTerm)} {Γ₀ : List SOFormula}
    {A B C : SOFormula} (hB : IsSigmaOrPiB (max 1 i) B = true)
    (h1 : ViProof i L (A :: Γ₀) [B]) (h2 : ViProof i L (B :: Γ₀) [C]) :
    ViProof i L (A :: Γ₀) [C] :=
  viCut1 B hB h1 (viStructL (fun _ h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem B (List.mem_cons_of_mem A h)) h2)

/-- Equivalence between `φ.renameStr W U` and `φ.substStr W F` under length/bit equality of `U` and `F`. -/
def vi_renameStr_to_substStr_pair {i : Nat} {L : List (Nat × NumTerm)}
    (W U : Nat) (F : SigmaB0StrDef) (Γ₀ : List SOFormula)
    (hΓ₀ : AllSigmaOrPiB (max 1 i) Γ₀ = true)
    (hLenU : ViProof i L Γ₀ [.s0 (.eq (.len U) F.lenTerm)])
    (hBit : ∀ s : NumTerm,
      ViProof i L (.s0 (.lt s F.lenTerm) :: Γ₀)
        [.s0 ((SigmaB0Form.mem s U).iff (F.bitForm.substNum F.bitVar s))])
    (φ : SOFormula) (hφ : IsSigmaOrPiB (max 1 i) φ = true)
    (hUφ : U = W ∨ φ.hasBoundStrVar U = false) :
    ViProof i L (φ.renameStr W U :: Γ₀) [φ.substStr W F] ×
    ViProof i L (φ.substStr W F :: Γ₀) [φ.renameStr W U] := by
  let M := φ.maxNumVar + 1
  let S := max φ.maxStrVar (max W U) + 1
  let χ := (φ.freshen id id M S).1
  have hχCan : toSOCanonSO (fun _ => none) (fun _ => none) φ =
      toSOCanonSO (fun _ => none) (fun _ => none) χ :=
    (toSOCanonSO_freshen φ id id M S (fun _ => none) (fun _ => none)
      (fun _ => none) (fun _ => none)
      (fun _ _ => by dsimp [id, M]; omega) (fun _ _ => ⟨rfl, fun _ => rfl⟩)
      (fun _ _ h => by cases h) (fun _ _ => by dsimp [id, S]; omega)
      (fun _ _ => ⟨rfl, fun _ => rfl⟩) (fun _ _ h => by cases h)).symm
  have hRenCan : toSOCanonSO (fun _ => none) (fun _ => none) (φ.renameStr W U) =
      toSOCanonSO (fun _ => none) (fun _ => none) (χ.renameStr W U) :=
    toSOCanonSO_renameStr_open_freshen W U φ M S (by dsimp [M]; omega) (by dsimp [S]; omega) hUφ
  have hSubCan : toSOCanonSO (fun _ => none) (fun _ => none) (χ.substStr W (extStrDef U F.lenTerm)) =
      toSOCanonSO (fun _ => none) (fun _ => none) (φ.substStr W (extStrDef U F.lenTerm)) :=
    toSOCanonSO_substStr_congr W (extStrDef U F.lenTerm) _ _ hχCan.symm
  have hχrank : IsSigmaOrPiB (max 1 i) χ = true := by
    rw [← isSigmaOrPiB_eq_of_toSOCanonSO hχCan (max 1 i)]; exact hφ
  have hbv : χ.boundsGe 0 (max W U + 1) :=
    soBoundsGe_mono (Nat.zero_le _) (by dsimp [S]; omega) _ (soFreshen_boundsGe φ id id M S)
  have hpMid := vi_extStrDef_rename_pair W U F.lenTerm Γ₀ hΓ₀ hLenU χ hχrank hbv
  have hLenExt : ViProof i L Γ₀ [.s0 (.eq (extStrDef U F.lenTerm).lenTerm F.lenTerm)] :=
    viArithValid [.eq F.lenTerm F.lenTerm] (fun _ hc => by
      rcases List.mem_singleton.mp hc with rfl; rfl)
      (fun _ _ => ⟨_, List.mem_cons_self, by simp [satArithAtom]⟩)
      (fun _ hc => by rcases List.mem_singleton.mp hc with rfl; exact List.mem_cons_self)
  have hBitExt : ∀ s : NumTerm,
      ViProof i L (.s0 (.lt s (extStrDef U F.lenTerm).lenTerm) :: Γ₀)
        [.s0 (((extStrDef U F.lenTerm).bitForm.substNum (extStrDef U F.lenTerm).bitVar s).iff
          (F.bitForm.substNum F.bitVar s))] := fun s => by
    have hmem : ((extStrDef U F.lenTerm).bitForm.substNum (extStrDef U F.lenTerm).bitVar s) =
        .mem s U := rfl
    rw [hmem]
    exact hBit s
  have hExt := vi_substStr_extCong_pair W (extStrDef U F.lenTerm) F Γ₀ hΓ₀ hLenExt hBitExt φ hφ
  have hR1 : ViProof i L (φ.renameStr W U :: Γ₀) [χ.renameStr W U] :=
    viStruct (by viMem) (by viMem) (viOfSOCanon _ _ (by simpa using hφ) hRenCan)
  have hR2 : ViProof i L (χ.renameStr W U :: Γ₀) [φ.renameStr W U] :=
    viStruct (by viMem) (by viMem) (viOfSOCanon _ _ (by simpa using hχrank) hRenCan.symm)
  have hS1 : ViProof i L (χ.substStr W (extStrDef U F.lenTerm) :: Γ₀)
      [φ.substStr W (extStrDef U F.lenTerm)] :=
    viStruct (by viMem) (by viMem) (viOfSOCanon _ _ (by simpa using hχrank) hSubCan)
  have hS2 : ViProof i L (φ.substStr W (extStrDef U F.lenTerm) :: Γ₀)
      [χ.substStr W (extStrDef U F.lenTerm)] :=
    viStruct (by viMem) (by viMem) (viOfSOCanon _ _ (by simpa using hφ) hSubCan.symm)
  refine ⟨viTrans1 (by simpa using hχrank) hR1
      (viTrans1 (by simpa using hχrank) hpMid.2
        (viTrans1 (by simpa using hφ) hS1 hExt.1)),
    viTrans1 (by simpa using hφ) hExt.2
      (viTrans1 (by simpa using hχrank) hS2
        (viTrans1 (by simpa using hχrank) hpMid.1 hR2))⟩

/-- Predicate asserting that a `SigmaB0Form` contains no bounded number quantifiers. -/
def B0NoBinders : SigmaB0Form → Prop
  | .eq _ _ | .le _ _ | .lt _ _ | .mem _ _ | .const _ => True
  | .neg φ => B0NoBinders φ
  | .and φ ψ | .or φ ψ => B0NoBinders φ ∧ B0NoBinders ψ
  | .bAll _ _ _ | .bEx _ _ _ => False

private theorem b0NoBinders_boundVarsGe (φ : SigmaB0Form) (h : B0NoBinders φ) (N : Nat) :
    φ.boundVarsGe N := by
  induction φ with
  | eq _ _ | le _ _ | lt _ _ | mem _ _ | const _ => trivial
  | neg _ ih => exact ih h
  | and _ _ i1 i2 | or _ _ i1 i2 => exact ⟨i1 h.1, i2 h.2⟩
  | bAll _ _ _ | bEx _ _ _ => exact False.elim h

private theorem numTerm_mapVar_id : ∀ t : NumTerm, t.mapVar id = t
  | .var _ | .zero | .one | .len _ => rfl
  | .add a b => by dsimp only [NumTerm.mapVar]; rw [numTerm_mapVar_id a, numTerm_mapVar_id b]
  | .mul a b => by dsimp only [NumTerm.mapVar]; rw [numTerm_mapVar_id a, numTerm_mapVar_id b]

/-- Freshening preserves binder-free `SigmaB0Form` formulas verbatim. -/
theorem b0NoBinders_freshen_eq (φ : SigmaB0Form) (h : B0NoBinders φ)
    (n : Nat) : (SigmaB0Form.freshen id n φ).1 = φ := by
  induction φ generalizing n with
  | eq a b | le a b | lt a b =>
      dsimp only [SigmaB0Form.freshen]; rw [numTerm_mapVar_id a, numTerm_mapVar_id b]
  | mem t _ =>
      dsimp only [SigmaB0Form.freshen]; rw [numTerm_mapVar_id t]
  | const _ => rfl
  | neg _ ih => exact congrArg SigmaB0Form.neg (ih h n)
  | and _ _ i1 i2 | or _ _ i1 i2 =>
      dsimp only [SigmaB0Form.freshen]; rw [i1 h.1 n, i2 h.2 _]
  | bAll _ _ _ | bEx _ _ _ => exact False.elim h

private theorem b0NoBinders_substNum_eq_raw (φ : SigmaB0Form) (h : B0NoBinders φ)
    (x : Nat) (s : NumTerm) : φ.substNum x s = φ.substNumRaw x s := by
  dsimp only [SigmaB0Form.substNum]
  rw [b0NoBinders_freshen_eq φ h _]

private theorem b0NoBinders_substNumRaw (φ : SigmaB0Form) (h : B0NoBinders φ)
    (x : Nat) (s : NumTerm) : B0NoBinders (φ.substNumRaw x s) := by
  induction φ with
  | eq _ _ | le _ _ | lt _ _ | mem _ _ | const _ => trivial
  | neg _ ih => exact ih h
  | and _ _ i1 i2 | or _ _ i1 i2 => exact ⟨i1 h.1, i2 h.2⟩
  | bAll _ _ _ | bEx _ _ _ => exact False.elim h

private theorem cSubstB0_substNumRaw_b0NoBinders (x z : Nat) (hx0 : x ≠ 0) (hz0 : z ≠ 0)
    (φ : SigmaB0Form) (hnb : B0NoBinders φ) (t : NumTerm) (envN envS : Nat → Option Nat)
    (hx : envN x = none) (hz : envN z = none) (_h0 : envN 0 = none) :
    cSubstB0 x z (toSOCanonB0 envN envS (φ.substNumRaw 0 t)) =
      toSOCanonB0 envN envS ((φ.substNumRaw x (.var z)).substNumRaw 0 (t.substNum x (.var z))) := by
  induction φ with
  | eq a b | le a b | lt a b =>
      have aux : ∀ u : NumTerm,
          cSubstNum x z (toSOCanonNum envN envS (u.substNum 0 t)) =
            toSOCanonNum envN envS ((u.substNum x (.var z)).substNum 0 (t.substNum x (.var z))) := by
        intro u
        induction u with
        | var v =>
            by_cases hv0 : v = 0
            · subst hv0; simp [NumTerm.substNum, hx0.symm, toSOCanonNum_substNum_var_loc, hx, hz]
            · by_cases hvx : v = x
              · subst hvx; simp [NumTerm.substNum, hx0, hz0, toSOCanonNum, cSubstNum, hx, hz]
              · simp [NumTerm.substNum, hv0, hvx, toSOCanonNum]; cases envN v <;> simp [cSubstNum, hvx]
        | zero | one => rfl
        | len _ => simp only [NumTerm.substNum, toSOCanonNum]; cases envS _ <;> rfl
        | add a b ia ib | mul a b ia ib =>
            dsimp only [NumTerm.substNum, toSOCanonNum, cSubstNum]; rw [ia, ib]
      dsimp only [SigmaB0Form.substNumRaw, toSOCanonB0, cSubstB0]
      rw [aux a, aux b]
  | mem u W =>
      have aux : ∀ w : NumTerm,
          cSubstNum x z (toSOCanonNum envN envS (w.substNum 0 t)) =
            toSOCanonNum envN envS ((w.substNum x (.var z)).substNum 0 (t.substNum x (.var z))) := by
        intro w
        induction w with
        | var v =>
            by_cases hv0 : v = 0
            · subst hv0; simp [NumTerm.substNum, hx0.symm, toSOCanonNum_substNum_var_loc, hx, hz]
            · by_cases hvx : v = x
              · subst hvx; simp [NumTerm.substNum, hx0, hz0, toSOCanonNum, cSubstNum, hx, hz]
              · simp [NumTerm.substNum, hv0, hvx, toSOCanonNum]; cases envN v <;> simp [cSubstNum, hvx]
        | zero | one => rfl
        | len _ => simp only [NumTerm.substNum, toSOCanonNum]; cases envS _ <;> rfl
        | add a b ia ib | mul a b ia ib =>
            dsimp only [NumTerm.substNum, toSOCanonNum, cSubstNum]; rw [ia, ib]
      dsimp only [SigmaB0Form.substNumRaw, toSOCanonB0]
      cases envS W <;> simp only [cSubstB0, aux u]
  | const _ => rfl
  | neg _ ih =>
      dsimp only [SigmaB0Form.substNumRaw, toSOCanonB0, cSubstB0]; exact congrArg SOCanonB0.neg (ih hnb)
  | and _ _ i1 i2 | or _ _ i1 i2 =>
      dsimp only [SigmaB0Form.substNumRaw, toSOCanonB0, cSubstB0]
      rw [i1 hnb.1, i2 hnb.2]
  | bAll _ _ _ | bEx _ _ _ => exact False.elim hnb

private theorem cSubstNum_substStrLen_var (x z Y : Nat) (lenT : NumTerm)
    (envN envS : Nat → Option Nat) (hx : envN x = none) (hz : envN z = none) :
    ∀ t : NumTerm,
      cSubstNum x z (toSOCanonNum envN envS (t.substStrLen Y lenT)) =
        toSOCanonNum envN envS ((t.substNum x (.var z)).substStrLen Y (lenT.substNum x (.var z)))
  | .var v => by
      dsimp only [NumTerm.substStrLen, NumTerm.substNum]
      by_cases hvx : v = x
      · subst hvx; simp [NumTerm.substStrLen, toSOCanonNum, cSubstNum, hx, hz]
      · simp only [hvx, ↓reduceIte, NumTerm.substStrLen, toSOCanonNum]
        cases envN v <;> simp [cSubstNum, hvx]
  | .zero | .one => rfl
  | .len W => by
      dsimp only [NumTerm.substStrLen, NumTerm.substNum]
      by_cases hWY : W = Y
      · simp [hWY, toSOCanonNum_substNum_var_loc x z lenT envN envS hx hz]
      · simp only [hWY, ↓reduceIte, NumTerm.substStrLen, toSOCanonNum]; cases envS W <;> rfl
  | .add a b | .mul a b => by
      dsimp only [NumTerm.substStrLen, NumTerm.substNum, toSOCanonNum, cSubstNum]
      rw [cSubstNum_substStrLen_var x z Y lenT envN envS hx hz a,
        cSubstNum_substStrLen_var x z Y lenT envN envS hx hz b]

private theorem numTerm_substStrLen_substNum (W x z : Nat) (lenT : NumTerm) :
    ∀ t : NumTerm,
      (t.substStrLen W lenT).substNum x (.var z) =
        (t.substNum x (.var z)).substStrLen W (lenT.substNum x (.var z))
  | .var v => by by_cases hvx : v = x <;> simp [NumTerm.substStrLen, NumTerm.substNum, hvx]
  | .zero | .one => rfl
  | .len Z => by by_cases hZW : Z = W <;> simp [NumTerm.substStrLen, NumTerm.substNum, hZW]
  | .add a b | .mul a b => by
      dsimp only [NumTerm.substStrLen, NumTerm.substNum]
      rw [numTerm_substStrLen_substNum W x z lenT a, numTerm_substStrLen_substNum W x z lenT b]

private theorem cSubstB0_substStrRaw (x z Y M : Nat) (hx0 : x ≠ 0) (hz0 : z ≠ 0)
    (hxM : x < M) (hzM : z < M) (h0M : 0 < M)
    (F : SigmaB0StrDef) (hF0 : F.bitVar = 0) (hFnb : B0NoBinders F.bitForm) :
    ∀ (b₀ : SigmaB0Form), b₀.boundVarsGe M →
      ∀ (envN envS : Nat → Option Nat),
        (∀ v, v < M → envN v = none) → envS Y = none →
        cSubstB0 x z (toSOCanonB0 envN envS (b₀.substStrRaw Y F)) =
          toSOCanonB0 envN envS ((b₀.substNumRaw x (.var z)).substStrRaw Y
            ⟨F.lenTerm.substNum x (.var z), 0, F.bitForm.substNumRaw x (.var z)⟩)
  | .eq a b, _, envN, envS, henv, _
  | .le a b, _, envN, envS, henv, _
  | .lt a b, _, envN, envS, henv, _ => by
      dsimp only [SigmaB0Form.substStrRaw, SigmaB0Form.substNumRaw, toSOCanonB0, cSubstB0]
      rw [cSubstNum_substStrLen_var x z Y F.lenTerm envN envS (henv x hxM) (henv z hzM) a,
        cSubstNum_substStrLen_var x z Y F.lenTerm envN envS (henv x hxM) (henv z hzM) b]
  | .mem t W, _, envN, envS, henv, hY => by
      dsimp only [SigmaB0Form.substStrRaw, SigmaB0Form.substNumRaw]
      have hx := henv x hxM
      have hz := henv z hzM
      have h0 := henv 0 h0M
      by_cases hWY : W = Y
      · subst hWY
        simp only [↓reduceIte, toSOCanonB0, cSubstB0]
        rw [cSubstNum_substStrLen_var x z W F.lenTerm envN envS hx hz t,
          toSOCanonNum_substNum_var_loc x z F.lenTerm envN envS hx hz]
        congr 1
        rw [hF0, b0NoBinders_substNum_eq_raw F.bitForm hFnb,
          b0NoBinders_substNum_eq_raw (F.bitForm.substNumRaw x (.var z))
            (b0NoBinders_substNumRaw F.bitForm hFnb x (.var z)),
          ← numTerm_substStrLen_substNum W x z F.lenTerm t]
        exact cSubstB0_substNumRaw_b0NoBinders x z hx0 hz0 F.bitForm hFnb
          (t.substStrLen W F.lenTerm) envN envS hx hz h0
      · simp only [hWY, ↓reduceIte, toSOCanonB0]
        cases envS W <;> simp only [cSubstB0,
          cSubstNum_substStrLen_var x z Y F.lenTerm envN envS hx hz t]
  | .const _, _, _, _, _, _ => rfl
  | .neg φ, hbv, envN, envS, henv, hY =>
      congrArg SOCanonB0.neg
        (cSubstB0_substStrRaw x z Y M hx0 hz0 hxM hzM h0M F hF0 hFnb φ hbv envN envS henv hY)
  | .and φ ψ, hbv, envN, envS, henv, hY | .or φ ψ, hbv, envN, envS, henv, hY => by
      dsimp only [SigmaB0Form.substStrRaw, SigmaB0Form.substNumRaw, toSOCanonB0, cSubstB0]
      rw [cSubstB0_substStrRaw x z Y M hx0 hz0 hxM hzM h0M F hF0 hFnb φ hbv.1 envN envS henv hY,
        cSubstB0_substStrRaw x z Y M hx0 hz0 hxM hzM h0M F hF0 hFnb ψ hbv.2 envN envS henv hY]
  | .bAll y b φ, hbv, envN, envS, henv, hY | .bEx y b φ, hbv, envN, envS, henv, hY => by
      have hyM : M ≤ y := hbv.1
      have hyx : y ≠ x := by omega
      dsimp only [SigmaB0Form.substStrRaw, SigmaB0Form.substNumRaw]
      simp only [hyx, ↓reduceIte, toSOCanonB0, cSubstB0]
      rw [cSubstNum_substStrLen_var x z Y F.lenTerm envN envS (henv x hxM) (henv z hzM) b]
      congr 1
      refine cSubstB0_substStrRaw x z Y M hx0 hz0 hxM hzM h0M F hF0 hFnb φ hbv.2
        (pushDBEnv y envN) envS
        (fun v hv => by
          have hvy : v ≠ y := by omega
          simp only [pushDBEnv, hvy, ↓reduceIte, henv v hv]; rfl) hY

private theorem toSOCanonNum_substStrLen_congr_loc (Y : Nat) (lenT : NumTerm) :
    ∀ (t₁ t₂ : NumTerm) (eN1 eN2 eS1 eS2 : Nat → Option Nat),
      toSOCanonNum eN1 eS1 t₁ = toSOCanonNum eN2 eS2 t₂ →
      (∀ y ≤ lenT.maxVar, eN1 y = none ∧ eN2 y = none) →
      (∀ Z ≤ max Y (numTermMaxStrVar lenT), eS1 Z = none ∧ eS2 Z = none) →
      toSOCanonNum eN1 eS1 (t₁.substStrLen Y lenT) =
        toSOCanonNum eN2 eS2 (t₂.substStrLen Y lenT)
  | .var v₁, t₂, eN1, eN2, eS1, eS2, ht, _, _ => by
      cases h1 : eN1 v₁ <;> simp only [h1, toSOCanonNum] at ht
      · cases t₂ with
        | var v₂ => cases h2 : eN2 v₂ <;> simp_all [NumTerm.substStrLen, toSOCanonNum]
        | len X₂ => cases h2 : eS2 X₂ <;> simp only [h2, toSOCanonNum] at ht <;> contradiction
        | _ => simp only [toSOCanonNum] at ht; contradiction
      · cases t₂ with
        | var v₂ => cases h2 : eN2 v₂ <;> simp_all [NumTerm.substStrLen, toSOCanonNum]
        | len X₂ => cases h2 : eS2 X₂ <;> simp only [h2, toSOCanonNum] at ht <;> contradiction
        | _ => simp only [toSOCanonNum] at ht; contradiction
  | .zero, t₂, _, eN2, _, eS2, ht, _, _ => by
      cases t₂ with
      | zero => rfl
      | var v₂ => cases h2 : eN2 v₂ <;> simp only [h2, toSOCanonNum] at ht <;> contradiction
      | len X₂ => cases h2 : eS2 X₂ <;> simp only [h2, toSOCanonNum] at ht <;> contradiction
      | _ => simp only [toSOCanonNum] at ht; contradiction
  | .one, t₂, _, eN2, _, eS2, ht, _, _ => by
      cases t₂ with
      | one => rfl
      | var v₂ => cases h2 : eN2 v₂ <;> simp only [h2, toSOCanonNum] at ht <;> contradiction
      | len X₂ => cases h2 : eS2 X₂ <;> simp only [h2, toSOCanonNum] at ht <;> contradiction
      | _ => simp only [toSOCanonNum] at ht; contradiction
  | .len X₁, t₂, eN1, eN2, eS1, eS2, ht, hN', hS' => by
      cases h1 : eS1 X₁
      · cases t₂ with
        | var v₂ => cases h2 : eN2 v₂ <;> simp only [h1, h2, toSOCanonNum] at ht <;> contradiction
        | len X₂ =>
            cases h2 : eS2 X₂ <;> simp only [h1, h2, toSOCanonNum] at ht
            · simp only [SOCanonNum.sfvar.injEq] at ht; subst ht
              dsimp only [NumTerm.substStrLen]
              by_cases hXY : X₁ = Y
              · subst hXY; simp only [↓reduceIte]
                exact (toSOCanonNum_congr_envN lenT eN1 eN2 eS1 (fun y hy => by
                  have hle := numHasNumVar_le_maxVar lenT y hy
                  rw [(hN' y hle).1, (hN' y hle).2])).trans
                  (toSOCanonNum_congr_envS lenT eN2 eS1 eS2 fun Z hZ => by
                    have hle := numHasStrVar_le_max lenT Z hZ
                    rw [(hS' Z (Nat.le_trans hle (Nat.le_max_right _ _))).1,
                      (hS' Z (Nat.le_trans hle (Nat.le_max_right _ _))).2])
              · simp [hXY, toSOCanonNum, h1, h2]
            · contradiction
        | _ => simp only [h1, toSOCanonNum] at ht; contradiction
      · rename_i k₁
        cases t₂ with
        | var v₂ => cases h2 : eN2 v₂ <;> simp only [h1, h2, toSOCanonNum] at ht <;> contradiction
        | len X₂ =>
            cases h2 : eS2 X₂ <;> simp only [h1, h2, toSOCanonNum] at ht
            · contradiction
            · simp only [SOCanonNum.sbvar.injEq] at ht; subst ht
              have hX1Y : X₁ ≠ Y := fun heq => by
                subst heq; rw [(hS' X₁ (Nat.le_max_left _ _)).1] at h1; cases h1
              have hX2Y : X₂ ≠ Y := fun heq => by
                subst heq; rw [(hS' X₂ (Nat.le_max_left _ _)).2] at h2; cases h2
              simp [NumTerm.substStrLen, hX1Y, hX2Y, toSOCanonNum, h1, h2]
        | _ => simp only [h1, toSOCanonNum] at ht; contradiction
  | .add a₁ b₁, t₂, eN1, eN2, eS1, eS2, ht, hN', hS' => by
      cases t₂ with
      | var v₂ => cases h2 : eN2 v₂ <;> simp only [h2, toSOCanonNum] at ht <;> contradiction
      | len X₂ => cases h2 : eS2 X₂ <;> simp only [h2, toSOCanonNum] at ht <;> contradiction
      | add a₂ b₂ =>
          simp only [toSOCanonNum, SOCanonNum.add.injEq] at ht
          dsimp only [NumTerm.substStrLen, toSOCanonNum]
          rw [toSOCanonNum_substStrLen_congr_loc Y lenT a₁ a₂ eN1 eN2 eS1 eS2 ht.1 hN' hS',
            toSOCanonNum_substStrLen_congr_loc Y lenT b₁ b₂ eN1 eN2 eS1 eS2 ht.2 hN' hS']
      | _ => simp only [toSOCanonNum] at ht; contradiction
  | .mul a₁ b₁, t₂, eN1, eN2, eS1, eS2, ht, hN', hS' => by
      cases t₂ with
      | var v₂ => cases h2 : eN2 v₂ <;> simp only [h2, toSOCanonNum] at ht <;> contradiction
      | len X₂ => cases h2 : eS2 X₂ <;> simp only [h2, toSOCanonNum] at ht <;> contradiction
      | mul a₂ b₂ =>
          simp only [toSOCanonNum, SOCanonNum.mul.injEq] at ht
          dsimp only [NumTerm.substStrLen, toSOCanonNum]
          rw [toSOCanonNum_substStrLen_congr_loc Y lenT a₁ a₂ eN1 eN2 eS1 eS2 ht.1 hN' hS',
            toSOCanonNum_substStrLen_congr_loc Y lenT b₁ b₂ eN1 eN2 eS1 eS2 ht.2 hN' hS']
      | _ => simp only [toSOCanonNum] at ht; contradiction

private theorem toSOCanonNum_substNum0_congr_loc (t₁ t₂ : NumTerm) (eN1 eN2 eS1 eS2 : Nat → Option Nat)
    (ht : toSOCanonNum eN1 eS1 t₁ = toSOCanonNum eN2 eS2 t₂) :
    ∀ (w : NumTerm),
      (∀ v, numHasNumVar v w = true → v ≠ 0 → eN1 v = none ∧ eN2 v = none) →
      (∀ Z, numHasStrVar Z w = true → eS1 Z = none ∧ eS2 Z = none) →
      toSOCanonNum eN1 eS1 (w.substNum 0 t₁) = toSOCanonNum eN2 eS2 (w.substNum 0 t₂)
  | .var v, hN, _ => by
      by_cases hv0 : v = 0
      · subst hv0; simpa [NumTerm.substNum] using ht
      · simp only [NumTerm.substNum, hv0, ↓reduceIte, toSOCanonNum]
        have hnv := hN v (by simp [numHasNumVar]) hv0
        rw [hnv.1, hnv.2]
  | .zero, _, _ | .one, _, _ => rfl
  | .len W, _, hS => by
      simp only [NumTerm.substNum, toSOCanonNum]
      have hSW := hS W (by simp [numHasStrVar])
      rw [hSW.1, hSW.2]
  | .add a b, hN, hS | .mul a b, hN, hS => by
      dsimp only [NumTerm.substNum, toSOCanonNum]
      rw [toSOCanonNum_substNum0_congr_loc t₁ t₂ eN1 eN2 eS1 eS2 ht a
          (fun v hv => hN v (by simp [numHasNumVar, hv]))
          (fun Z hZ => hS Z (by simp [numHasStrVar, hZ])),
        toSOCanonNum_substNum0_congr_loc t₁ t₂ eN1 eN2 eS1 eS2 ht b
          (fun v hv => hN v (by simp [numHasNumVar, hv]))
          (fun Z hZ => hS Z (by simp [numHasStrVar, hZ]))]

private theorem toSOCanonB0_b0NoBinders_substNumRaw_congr (t₁ t₂ : NumTerm)
    (eN1 eN2 eS1 eS2 : Nat → Option Nat)
    (ht : toSOCanonNum eN1 eS1 t₁ = toSOCanonNum eN2 eS2 t₂) :
    ∀ (φ : SigmaB0Form), B0NoBinders φ →
      (∀ v, b0HasFreeNum v φ = true → v ≠ 0 → eN1 v = none ∧ eN2 v = none) →
      (∀ Z, b0HasStrVar Z φ = true → eS1 Z = none ∧ eS2 Z = none) →
      toSOCanonB0 eN1 eS1 (φ.substNumRaw 0 t₁) = toSOCanonB0 eN2 eS2 (φ.substNumRaw 0 t₂)
  | .eq a b, _, hN, hS | .le a b, _, hN, hS | .lt a b, _, hN, hS => by
      dsimp only [SigmaB0Form.substNumRaw, toSOCanonB0]
      rw [toSOCanonNum_substNum0_congr_loc t₁ t₂ eN1 eN2 eS1 eS2 ht a
          (fun v hv => hN v (by simp [b0HasFreeNum, hv]))
          (fun Z hZ => hS Z (by simp [b0HasStrVar, hZ])),
        toSOCanonNum_substNum0_congr_loc t₁ t₂ eN1 eN2 eS1 eS2 ht b
          (fun v hv => hN v (by simp [b0HasFreeNum, hv]))
          (fun Z hZ => hS Z (by simp [b0HasStrVar, hZ]))]
  | .mem u W, _, hN, hS => by
      have hSW := hS W (by simp [b0HasStrVar])
      dsimp only [SigmaB0Form.substNumRaw, toSOCanonB0]
      rw [hSW.1, hSW.2]
      exact congrArg (fun q => SOCanonB0.mem q none W)
        (toSOCanonNum_substNum0_congr_loc t₁ t₂ eN1 eN2 eS1 eS2 ht u
          (fun v hv => hN v (by simp [b0HasFreeNum, hv]))
          (fun Z hZ => hS Z (by simp [b0HasStrVar, hZ])))
  | .const _, _, _, _ => rfl
  | .neg φ, hnb, hN, hS =>
      congrArg SOCanonB0.neg
        (toSOCanonB0_b0NoBinders_substNumRaw_congr t₁ t₂ eN1 eN2 eS1 eS2 ht φ hnb hN hS)
  | .and φ ψ, hnb, hN, hS | .or φ ψ, hnb, hN, hS => by
      dsimp only [SigmaB0Form.substNumRaw, toSOCanonB0]
      rw [toSOCanonB0_b0NoBinders_substNumRaw_congr t₁ t₂ eN1 eN2 eS1 eS2 ht φ hnb.1
          (fun v hv => hN v (by simp [b0HasFreeNum, hv]))
          (fun Z hZ => hS Z (by simp [b0HasStrVar, hZ])),
        toSOCanonB0_b0NoBinders_substNumRaw_congr t₁ t₂ eN1 eN2 eS1 eS2 ht ψ hnb.2
          (fun v hv => hN v (by simp [b0HasFreeNum, hv]))
          (fun Z hZ => hS Z (by simp [b0HasStrVar, hZ]))]
  | .bAll _ _ _, hnb, _, _ | .bEx _ _ _, hnb, _, _ => False.elim hnb

private theorem toSOCanonB0_substStrRaw_equiv_loc (Y : Nat) (F : SigmaB0StrDef)
    (hF0 : F.bitVar = 0) (hFnb : B0NoBinders F.bitForm) :
    ∀ (φ₁ φ₂ : SigmaB0Form) (eN1 eN2 eS1 eS2 : Nat → Option Nat),
      toSOCanonB0 eN1 eS1 φ₁ = toSOCanonB0 eN2 eS2 φ₂ →
      φ₁.boundVarsGe (F.maxVar + 1) → φ₂.boundVarsGe (F.maxVar + 1) →
      (∀ y ≤ F.maxVar, eN1 y = none ∧ eN2 y = none) →
      (∀ Z ≤ max Y (strDefMaxStrVar F), eS1 Z = none ∧ eS2 Z = none) →
      toSOCanonB0 eN1 eS1 (φ₁.substStrRaw Y F) = toSOCanonB0 eN2 eS2 (φ₂.substStrRaw Y F)
  | .eq a₁ b₁, φ₂, eN1, eN2, eS1, eS2, h, _, _, hN, hS => by
      have hN' : ∀ y ≤ F.lenTerm.maxVar, eN1 y = none ∧ eN2 y = none :=
        fun y hy => hN y (by dsimp [SigmaB0StrDef.maxVar]; omega)
      have hS' : ∀ Z ≤ max Y (numTermMaxStrVar F.lenTerm), eS1 Z = none ∧ eS2 Z = none :=
        fun Z hZ => hS Z (by dsimp [strDefMaxStrVar]; omega)
      cases φ₂ with
      | eq a₂ b₂ =>
          simp only [toSOCanonB0, SOCanonB0.eq.injEq] at h
          dsimp only [SigmaB0Form.substStrRaw, toSOCanonB0]
          rw [toSOCanonNum_substStrLen_congr_loc Y F.lenTerm a₁ a₂ eN1 eN2 eS1 eS2 h.1 hN' hS',
            toSOCanonNum_substStrLen_congr_loc Y F.lenTerm b₁ b₂ eN1 eN2 eS1 eS2 h.2 hN' hS']
      | mem _ X₂ => cases h2 : eS2 X₂ <;> simp only [h2, toSOCanonB0] at h <;> contradiction
      | _ => simp only [toSOCanonB0] at h; contradiction
  | .le a₁ b₁, φ₂, eN1, eN2, eS1, eS2, h, _, _, hN, hS => by
      have hN' : ∀ y ≤ F.lenTerm.maxVar, eN1 y = none ∧ eN2 y = none :=
        fun y hy => hN y (by dsimp [SigmaB0StrDef.maxVar]; omega)
      have hS' : ∀ Z ≤ max Y (numTermMaxStrVar F.lenTerm), eS1 Z = none ∧ eS2 Z = none :=
        fun Z hZ => hS Z (by dsimp [strDefMaxStrVar]; omega)
      cases φ₂ with
      | le a₂ b₂ =>
          simp only [toSOCanonB0, SOCanonB0.le.injEq] at h
          dsimp only [SigmaB0Form.substStrRaw, toSOCanonB0]
          rw [toSOCanonNum_substStrLen_congr_loc Y F.lenTerm a₁ a₂ eN1 eN2 eS1 eS2 h.1 hN' hS',
            toSOCanonNum_substStrLen_congr_loc Y F.lenTerm b₁ b₂ eN1 eN2 eS1 eS2 h.2 hN' hS']
      | mem _ X₂ => cases h2 : eS2 X₂ <;> simp only [h2, toSOCanonB0] at h <;> contradiction
      | _ => simp only [toSOCanonB0] at h; contradiction
  | .lt a₁ b₁, φ₂, eN1, eN2, eS1, eS2, h, _, _, hN, hS => by
      have hN' : ∀ y ≤ F.lenTerm.maxVar, eN1 y = none ∧ eN2 y = none :=
        fun y hy => hN y (by dsimp [SigmaB0StrDef.maxVar]; omega)
      have hS' : ∀ Z ≤ max Y (numTermMaxStrVar F.lenTerm), eS1 Z = none ∧ eS2 Z = none :=
        fun Z hZ => hS Z (by dsimp [strDefMaxStrVar]; omega)
      cases φ₂ with
      | lt a₂ b₂ =>
          simp only [toSOCanonB0, SOCanonB0.lt.injEq] at h
          dsimp only [SigmaB0Form.substStrRaw, toSOCanonB0]
          rw [toSOCanonNum_substStrLen_congr_loc Y F.lenTerm a₁ a₂ eN1 eN2 eS1 eS2 h.1 hN' hS',
            toSOCanonNum_substStrLen_congr_loc Y F.lenTerm b₁ b₂ eN1 eN2 eS1 eS2 h.2 hN' hS']
      | mem _ X₂ => cases h2 : eS2 X₂ <;> simp only [h2, toSOCanonB0] at h <;> contradiction
      | _ => simp only [toSOCanonB0] at h; contradiction
  | .mem t₁ X₁, φ₂, eN1, eN2, eS1, eS2, h, _, _, hN, hS => by
      have hN' : ∀ y ≤ F.lenTerm.maxVar, eN1 y = none ∧ eN2 y = none :=
        fun y hy => hN y (by dsimp [SigmaB0StrDef.maxVar]; omega)
      have hS' : ∀ Z ≤ max Y (numTermMaxStrVar F.lenTerm), eS1 Z = none ∧ eS2 Z = none :=
        fun Z hZ => hS Z (by dsimp [strDefMaxStrVar]; omega)
      cases h1 : eS1 X₁
      · cases φ₂ with
        | mem t₂ X₂ =>
            cases h2 : eS2 X₂ <;> simp only [h1, h2, toSOCanonB0] at h
            · simp only [SOCanonB0.mem.injEq] at h
              rcases h with ⟨ht12, _, rfl⟩
              by_cases hXY : X₁ = Y
              · subst hXY
                dsimp only [SigmaB0Form.substStrRaw]
                simp only [↓reduceIte, toSOCanonB0]
                have hnum := toSOCanonNum_substStrLen_congr_loc X₁ F.lenTerm t₁ t₂
                  eN1 eN2 eS1 eS2 ht12 hN' hS'
                have hlenEq : toSOCanonNum eN1 eS1 F.lenTerm = toSOCanonNum eN2 eS2 F.lenTerm :=
                  (toSOCanonNum_congr_envN F.lenTerm eN1 eN2 eS1 (fun y hy => by
                    have hny := hN' y (numHasNumVar_le_maxVar F.lenTerm y hy)
                    rw [hny.1, hny.2])).trans (toSOCanonNum_congr_envS F.lenTerm eN2 eS1 eS2
                    fun Z hZ => by
                      have hSZ := hS' Z (Nat.le_trans (numHasStrVar_le_max F.lenTerm Z hZ)
                        (Nat.le_max_right _ _))
                      rw [hSZ.1, hSZ.2])
                congr 1
                · rw [hnum, hlenEq]
                · rw [hF0, b0NoBinders_substNum_eq_raw F.bitForm hFnb,
                    b0NoBinders_substNum_eq_raw F.bitForm hFnb]
                  exact toSOCanonB0_b0NoBinders_substNumRaw_congr
                    (t₁.substStrLen X₁ F.lenTerm) (t₂.substStrLen X₁ F.lenTerm)
                    eN1 eN2 eS1 eS2 hnum F.bitForm hFnb
                    (fun v hv _ => hN v (by
                      have := b0HasFreeNum_le_maxVar F.bitForm v hv
                      dsimp [SigmaB0StrDef.maxVar]; omega))
                    (fun Z hZ => hS Z (by
                      have := b0HasStrVar_le_max F.bitForm Z hZ
                      dsimp [strDefMaxStrVar]; omega))
              · dsimp only [SigmaB0Form.substStrRaw]
                simp only [hXY, ↓reduceIte, toSOCanonB0, h1, h2]
                rw [toSOCanonNum_substStrLen_congr_loc Y F.lenTerm t₁ t₂ eN1 eN2 eS1 eS2
                  ht12 hN' hS']
            · simp only [SOCanonB0.mem.injEq] at h; cases h.2.1
        | _ => simp only [h1, toSOCanonB0] at h; contradiction
      · rename_i k₁
        cases φ₂ with
        | mem t₂ X₂ =>
            cases h2 : eS2 X₂ <;> simp only [h1, h2, toSOCanonB0] at h
            · simp only [SOCanonB0.mem.injEq] at h; cases h.2.1
            · simp only [SOCanonB0.mem.injEq, Option.some.injEq] at h
              rcases h with ⟨ht12, rfl, _⟩
              have hX1Y : X₁ ≠ Y := fun heq => by
                subst heq; rw [(hS X₁ (Nat.le_max_left _ _)).1] at h1; cases h1
              have hX2Y : X₂ ≠ Y := fun heq => by
                subst heq; rw [(hS X₂ (Nat.le_max_left _ _)).2] at h2; cases h2
              dsimp only [SigmaB0Form.substStrRaw]
              simp only [hX1Y, hX2Y, ↓reduceIte, toSOCanonB0, h1, h2]
              rw [toSOCanonNum_substStrLen_congr_loc Y F.lenTerm t₁ t₂ eN1 eN2 eS1 eS2
                ht12 hN' hS']
        | _ => simp only [h1, toSOCanonB0] at h; contradiction
  | .const _, φ₂, _, _, _, eS2, h, _, _, _, _ => by
      cases φ₂ with
      | const _ => simp only [toSOCanonB0] at h; cases h; rfl
      | mem _ X₂ => cases h2 : eS2 X₂ <;> simp only [h2, toSOCanonB0] at h <;> contradiction
      | _ => simp only [toSOCanonB0] at h; contradiction
  | .neg φ₁, φ₂, eN1, eN2, eS1, eS2, h, hb1, hb2, hN, hS => by
      cases φ₂ with
      | neg ψ₂ =>
          simp only [toSOCanonB0, SOCanonB0.neg.injEq] at h
          exact congrArg SOCanonB0.neg
            (toSOCanonB0_substStrRaw_equiv_loc Y F hF0 hFnb φ₁ ψ₂ eN1 eN2 eS1 eS2 h hb1 hb2 hN hS)
      | mem _ X₂ => cases h2 : eS2 X₂ <;> simp only [h2, toSOCanonB0] at h <;> contradiction
      | _ => simp only [toSOCanonB0] at h; contradiction
  | .and a₁ b₁, φ₂, eN1, eN2, eS1, eS2, h, hb1, hb2, hN, hS => by
      cases φ₂ with
      | and a₂ b₂ =>
          simp only [toSOCanonB0, SOCanonB0.and.injEq] at h
          dsimp only [SigmaB0Form.substStrRaw, toSOCanonB0]
          rw [toSOCanonB0_substStrRaw_equiv_loc Y F hF0 hFnb a₁ a₂ eN1 eN2 eS1 eS2
              h.1 hb1.1 hb2.1 hN hS,
            toSOCanonB0_substStrRaw_equiv_loc Y F hF0 hFnb b₁ b₂ eN1 eN2 eS1 eS2
              h.2 hb1.2 hb2.2 hN hS]
      | mem _ X₂ => cases h2 : eS2 X₂ <;> simp only [h2, toSOCanonB0] at h <;> contradiction
      | _ => simp only [toSOCanonB0] at h; contradiction
  | .or a₁ b₁, φ₂, eN1, eN2, eS1, eS2, h, hb1, hb2, hN, hS => by
      cases φ₂ with
      | or a₂ b₂ =>
          simp only [toSOCanonB0, SOCanonB0.or.injEq] at h
          dsimp only [SigmaB0Form.substStrRaw, toSOCanonB0]
          rw [toSOCanonB0_substStrRaw_equiv_loc Y F hF0 hFnb a₁ a₂ eN1 eN2 eS1 eS2
              h.1 hb1.1 hb2.1 hN hS,
            toSOCanonB0_substStrRaw_equiv_loc Y F hF0 hFnb b₁ b₂ eN1 eN2 eS1 eS2
              h.2 hb1.2 hb2.2 hN hS]
      | mem _ X₂ => cases h2 : eS2 X₂ <;> simp only [h2, toSOCanonB0] at h <;> contradiction
      | _ => simp only [toSOCanonB0] at h; contradiction
  | .bAll x₁ b₁ φ₁, φ₂, eN1, eN2, eS1, eS2, h, hb1, hb2, hN, hS => by
      have hN' : ∀ y ≤ F.lenTerm.maxVar, eN1 y = none ∧ eN2 y = none :=
        fun y hy => hN y (by dsimp [SigmaB0StrDef.maxVar]; omega)
      have hS' : ∀ Z ≤ max Y (numTermMaxStrVar F.lenTerm), eS1 Z = none ∧ eS2 Z = none :=
        fun Z hZ => hS Z (by dsimp [strDefMaxStrVar]; omega)
      cases φ₂ with
      | bAll x₂ b₂ φ₂' =>
          simp only [toSOCanonB0, SOCanonB0.bAll.injEq] at h
          dsimp only [SigmaB0Form.substStrRaw, toSOCanonB0]
          rw [toSOCanonNum_substStrLen_congr_loc Y F.lenTerm b₁ b₂ eN1 eN2 eS1 eS2 h.1 hN' hS']
          congr 1
          exact toSOCanonB0_substStrRaw_equiv_loc Y F hF0 hFnb φ₁ φ₂'
            (pushDBEnv x₁ eN1) (pushDBEnv x₂ eN2) eS1 eS2 h.2 hb1.2 hb2.2
            (fun y hy => by
              have hx1 : y ≠ x₁ := by have := hb1.1; omega
              have hx2 : y ≠ x₂ := by have := hb2.1; omega
              have hny := hN y hy; simp [pushDBEnv, hx1, hx2, hny.1, hny.2]) hS
      | mem _ X₂ => cases h2 : eS2 X₂ <;> simp only [h2, toSOCanonB0] at h <;> contradiction
      | _ => simp only [toSOCanonB0] at h; contradiction
  | .bEx x₁ b₁ φ₁, φ₂, eN1, eN2, eS1, eS2, h, hb1, hb2, hN, hS => by
      have hN' : ∀ y ≤ F.lenTerm.maxVar, eN1 y = none ∧ eN2 y = none :=
        fun y hy => hN y (by dsimp [SigmaB0StrDef.maxVar]; omega)
      have hS' : ∀ Z ≤ max Y (numTermMaxStrVar F.lenTerm), eS1 Z = none ∧ eS2 Z = none :=
        fun Z hZ => hS Z (by dsimp [strDefMaxStrVar]; omega)
      cases φ₂ with
      | bEx x₂ b₂ φ₂' =>
          simp only [toSOCanonB0, SOCanonB0.bEx.injEq] at h
          dsimp only [SigmaB0Form.substStrRaw, toSOCanonB0]
          rw [toSOCanonNum_substStrLen_congr_loc Y F.lenTerm b₁ b₂ eN1 eN2 eS1 eS2 h.1 hN' hS']
          congr 1
          exact toSOCanonB0_substStrRaw_equiv_loc Y F hF0 hFnb φ₁ φ₂'
            (pushDBEnv x₁ eN1) (pushDBEnv x₂ eN2) eS1 eS2 h.2 hb1.2 hb2.2
            (fun y hy => by
              have hx1 : y ≠ x₁ := by have := hb1.1; omega
              have hx2 : y ≠ x₂ := by have := hb2.1; omega
              have hny := hN y hy; simp [pushDBEnv, hx1, hx2, hny.1, hny.2]) hS
      | mem _ X₂ => cases h2 : eS2 X₂ <;> simp only [h2, toSOCanonB0] at h <;> contradiction
      | _ => simp only [toSOCanonB0] at h; contradiction

private theorem toSOCanonB0_substStrRaw_eq_substStr_loc (Y : Nat) (F : SigmaB0StrDef)
    (hF0 : F.bitVar = 0) (hFnb : B0NoBinders F.bitForm) (b₀ : SigmaB0Form) (M : Nat)
    (hM : max b₀.maxVar F.maxVar < M) :
    toSOCanonB0 (fun _ => none) (fun _ => none) (b₀.substStr Y F) =
      toSOCanonB0 (fun _ => none) (fun _ => none) ((SigmaB0Form.freshen id M b₀).1.substStrRaw Y F) := by
  dsimp only [SigmaB0Form.substStr]
  let n₀ := max b₀.maxVar F.maxVar + 1
  have h1 := toSOCanonB0_freshen b₀ id n₀ (fun _ => none) (fun _ => none) (fun _ => none)
    (fun _ _ => by dsimp [id, n₀]; omega) (fun _ _ => ⟨rfl, fun _ => rfl⟩) (fun _ _ h => by cases h)
  have h2 := toSOCanonB0_freshen b₀ id M (fun _ => none) (fun _ => none) (fun _ => none)
    (fun _ _ => by dsimp [id]; omega) (fun _ _ => ⟨rfl, fun _ => rfl⟩) (fun _ _ h => by cases h)
  exact toSOCanonB0_substStrRaw_equiv_loc Y F hF0 hFnb _ _ _ _ _ _ (h1.trans h2.symm)
    (b0BoundVarsGe_mono_loc (by dsimp [n₀]; omega) _ (SigmaB0Form.freshen_boundVarsGe id b₀ n₀))
    (b0BoundVarsGe_mono_loc (by omega) _ (SigmaB0Form.freshen_boundVarsGe id b₀ M))
    (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩)

private theorem toSOCanonB0_substStr_substNum_b0 (x z Y : Nat) (hx0 : x ≠ 0) (hz0 : z ≠ 0)
    (F : SigmaB0StrDef) (hF0 : F.bitVar = 0) (hFnb : B0NoBinders F.bitForm)
    (b₀ : SigmaB0Form) :
    let F' : SigmaB0StrDef :=
      ⟨F.lenTerm.substNum x (.var z), 0, F.bitForm.substNumRaw x (.var z)⟩
    toSOCanonB0 (fun _ => none) (fun _ => none) ((b₀.substStr Y F).substNum x (.var z)) =
      toSOCanonB0 (fun _ => none) (fun _ => none) ((b₀.substNum x (.var z)).substStr Y F') := by
  intro F'
  let M := max b₀.maxVar (max x (max z (max F.maxVar F'.maxVar))) + 1
  let χ := (SigmaB0Form.freshen id M b₀).1
  have hχ : toSOCanonB0 (fun _ => none) (fun _ => none) χ =
      toSOCanonB0 (fun _ => none) (fun _ => none) b₀ :=
    toSOCanonB0_freshen b₀ id M _ _ _ (fun _ _ => by dsimp [id, M]; omega)
      (fun _ _ => ⟨rfl, fun _ => rfl⟩) (fun _ _ h => by cases h)
  have hχS : toSOCanonB0 (fun _ => none) (fun _ => none) (b₀.substStr Y F) =
      toSOCanonB0 (fun _ => none) (fun _ => none) (χ.substStrRaw Y F) :=
    toSOCanonB0_substStrRaw_eq_substStr_loc Y F hF0 hFnb b₀ M (by dsimp [M]; omega)
  have hbv : χ.boundVarsGe M := SigmaB0Form.freshen_boundVarsGe id b₀ M
  have hbd' : (χ.substNumRaw x (.var z)).boundVarsGe (F'.maxVar + 1) := by
    have aux : ∀ c : SigmaB0Form, c.boundVarsGe M → (c.substNumRaw x (.var z)).boundVarsGe M := by
      intro c; induction c with
      | eq _ _ | le _ _ | lt _ _ | mem _ _ | const _ => intro _; trivial
      | neg _ ih => exact ih
      | and _ _ i1 i2 | or _ _ i1 i2 => intro ⟨h1, h2⟩; exact ⟨i1 h1, i2 h2⟩
      | bAll w _ _ ih | bEx w _ _ ih =>
          intro ⟨hw, hc⟩; by_cases hwx : w = x <;> simp [SigmaB0Form.substNumRaw, hwx, SigmaB0Form.boundVarsGe]
          · exact ⟨hwx ▸ hw, hc⟩
          · exact ⟨hw, ih hc⟩
    exact b0BoundVarsGe_mono_loc (by dsimp [M]; omega) _ (aux χ hbv)
  have hnumCan : toSOCanonB0 (fun _ => none) (fun _ => none) (b₀.substNum x (.var z)) =
      toSOCanonB0 (fun _ => none) (fun _ => none) (χ.substNumRaw x (.var z)) := by
    rw [toSOCanonB0_substNum_var_loc x z b₀ _ _ rfl rfl,
      toSOCanonB0_substNumRaw_var_loc x z χ _ _
        (b0BoundVarsGe_mono_loc (by dsimp [M]; omega) _ hbv) rfl rfl, hχ]
  have hχS' : toSOCanonB0 (fun _ => none) (fun _ => none) ((b₀.substNum x (.var z)).substStr Y F') =
      toSOCanonB0 (fun _ => none) (fun _ => none) ((χ.substNumRaw x (.var z)).substStrRaw Y F') := by
    dsimp only [SigmaB0Form.substStr]
    let n₀ := max (b₀.substNum x (.var z)).maxVar F'.maxVar + 1
    have hf := toSOCanonB0_freshen (b₀.substNum x (.var z)) id n₀
      (fun _ => none) (fun _ => none) (fun _ => none)
      (fun _ _ => by dsimp [id, n₀]; omega) (fun _ _ => ⟨rfl, fun _ => rfl⟩)
      (fun _ _ h => by cases h)
    exact toSOCanonB0_substStrRaw_equiv_loc Y F' rfl (b0NoBinders_substNumRaw F.bitForm hFnb x (.var z))
      _ _ _ _ _ _ (hf.trans hnumCan)
      (b0BoundVarsGe_mono_loc (by dsimp [n₀]; omega) _
        (SigmaB0Form.freshen_boundVarsGe id (b₀.substNum x (.var z)) n₀))
      hbd' (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩)
  rw [toSOCanonB0_substNum_var_loc x z (b₀.substStr Y F) _ _ rfl rfl, hχS, hχS']
  exact cSubstB0_substStrRaw x z Y M hx0 hz0 (by dsimp [M]; omega) (by dsimp [M]; omega)
    (by dsimp [M]; omega) F hF0 hFnb χ hbv _ _ (fun _ _ => rfl) rfl

private theorem numHasNumVar_substNum0_pred (n : Nat) (t : NumTerm) (P : Nat → Prop)
    (hPn : ∀ v, v < n → P v) (ht : ∀ v, numHasNumVar v t = true → P v) :
    ∀ w : NumTerm, w.maxVar < n → ∀ u, numHasNumVar u (w.substNum 0 t) = true → P u
  | .var x, hw, u, hu => by
      by_cases hx0 : x = 0
      · subst hx0; simpa [NumTerm.substNum] using ht u hu
      · simp only [NumTerm.substNum, hx0, ↓reduceIte, numHasNumVar, beq_iff_eq] at hu
        exact hu ▸ hPn x (by dsimp [NumTerm.maxVar] at hw; omega)
  | .zero, _, _, hu | .one, _, _, hu | .len _, _, _, hu => by
      simp [NumTerm.substNum, numHasNumVar] at hu
  | .add w1 w2, hw, u, hu | .mul w1 w2, hw, u, hu => by
      simp only [NumTerm.substNum, numHasNumVar, Bool.or_eq_true] at hu
      dsimp [NumTerm.maxVar] at hw
      exact hu.elim
        (numHasNumVar_substNum0_pred n t P hPn ht w1 (by omega) u)
        (numHasNumVar_substNum0_pred n t P hPn ht w2 (by omega) u)

private theorem b0HasFreeNum_substNumRaw0_pred (n : Nat) (t : NumTerm) (P : Nat → Prop)
    (hPn : ∀ v, v < n → P v) (ht : ∀ v, numHasNumVar v t = true → P v) :
    ∀ (φ : SigmaB0Form), B0NoBinders φ → φ.maxVar < n →
      ∀ v, b0HasFreeNum v (φ.substNumRaw 0 t) = true → P v
  | .eq a b, _, hmax, v, hv | .le a b, _, hmax, v, hv | .lt a b, _, hmax, v, hv => by
      simp only [SigmaB0Form.substNumRaw, b0HasFreeNum, Bool.or_eq_true] at hv
      dsimp [SigmaB0Form.maxVar] at hmax
      exact hv.elim
        (numHasNumVar_substNum0_pred n t P hPn ht a (by omega) v)
        (numHasNumVar_substNum0_pred n t P hPn ht b (by omega) v)
  | .mem w _, _, hmax, v, hv =>
      numHasNumVar_substNum0_pred n t P hPn ht w hmax v hv
  | .const _, _, _, _, hv => by simp [SigmaB0Form.substNumRaw, b0HasFreeNum] at hv
  | .neg φ, hnb, hmax, v, hv => b0HasFreeNum_substNumRaw0_pred n t P hPn ht φ hnb hmax v hv
  | .and φ ψ, hnb, hmax, v, hv | .or φ ψ, hnb, hmax, v, hv => by
      simp only [SigmaB0Form.substNumRaw, b0HasFreeNum, Bool.or_eq_true] at hv
      dsimp [SigmaB0Form.maxVar] at hmax
      exact hv.elim
        (b0HasFreeNum_substNumRaw0_pred n t P hPn ht φ hnb.1 (by omega) v)
        (b0HasFreeNum_substNumRaw0_pred n t P hPn ht ψ hnb.2 (by omega) v)
  | .bAll _ _ _, hnb, _, _, _ | .bEx _ _ _, hnb, _, _, _ => False.elim hnb

private theorem numHasNumVar_substStrLen_pred (Y : Nat) (lenT : NumTerm) (n : Nat)
    (hL : lenT.maxVar < n) (P : Nat → Prop) (hPn : ∀ v, v < n → P v) :
    ∀ t : NumTerm, (∀ v, numHasNumVar v t = true → P v) →
      ∀ v, numHasNumVar v (t.substStrLen Y lenT) = true → P v
  | .var u, ht, v, hv => by simp only [NumTerm.substStrLen] at hv; exact ht v hv
  | .zero, _, _, hv | .one, _, _, hv => by simp [NumTerm.substStrLen, numHasNumVar] at hv
  | .len Z, _, v, hv => by
      dsimp only [NumTerm.substStrLen] at hv
      by_cases hZY : Z = Y
      · simp only [hZY, ↓reduceIte] at hv
        exact hPn v (Nat.lt_of_le_of_lt (numHasNumVar_le_maxVar lenT v hv) hL)
      · simp [hZY, numHasNumVar] at hv
  | .add a b, ht, v, hv | .mul a b, ht, v, hv => by
      simp only [NumTerm.substStrLen, numHasNumVar, Bool.or_eq_true] at hv
      exact hv.elim
        (numHasNumVar_substStrLen_pred Y lenT n hL P hPn a
          (fun w hw => ht w (by simp [numHasNumVar, hw])) v)
        (numHasNumVar_substStrLen_pred Y lenT n hL P hPn b
          (fun w hw => ht w (by simp [numHasNumVar, hw])) v)

private theorem b0HasFreeNum_substStrRaw_pred (Y : Nat) (F : SigmaB0StrDef) (hF0 : F.bitVar = 0)
    (hFnb : B0NoBinders F.bitForm) (n : Nat) (hFn : F.maxVar < n) :
    ∀ (φ : SigmaB0Form) (P : Nat → Prop), (∀ v, v < n → P v) →
      (∀ v, b0HasFreeNum v φ = true → P v) →
      ∀ v, b0HasFreeNum v (φ.substStrRaw Y F) = true → P v
  | .eq a b, P, hPn, hφ, v, hv | .le a b, P, hPn, hφ, v, hv | .lt a b, P, hPn, hφ, v, hv => by
      simp only [SigmaB0Form.substStrRaw, b0HasFreeNum, Bool.or_eq_true] at hv
      have hL : F.lenTerm.maxVar < n := by dsimp [SigmaB0StrDef.maxVar] at hFn; omega
      exact hv.elim
        (numHasNumVar_substStrLen_pred Y F.lenTerm n hL P hPn a
          (fun w hw => hφ w (by simp [b0HasFreeNum, hw])) v)
        (numHasNumVar_substStrLen_pred Y F.lenTerm n hL P hPn b
          (fun w hw => hφ w (by simp [b0HasFreeNum, hw])) v)
  | .mem t Z, P, hPn, hφ, v, hv => by
      have ht := numHasNumVar_substStrLen_pred Y F.lenTerm n
        (by dsimp [SigmaB0StrDef.maxVar] at hFn; omega) P hPn t
        (fun w hw => hφ w (by simp [b0HasFreeNum, hw]))
      dsimp only [SigmaB0Form.substStrRaw] at hv
      by_cases hZY : Z = Y
      · simp only [hZY, ↓reduceIte, b0HasFreeNum, Bool.or_eq_true] at hv
        rcases hv with (h1 | h2) | h3
        · exact ht v h1
        · exact hPn v (Nat.lt_of_le_of_lt (numHasNumVar_le_maxVar F.lenTerm v h2)
            (by dsimp [SigmaB0StrDef.maxVar] at hFn; omega))
        · rw [hF0, b0NoBinders_substNum_eq_raw F.bitForm hFnb] at h3
          exact b0HasFreeNum_substNumRaw0_pred n (t.substStrLen Y F.lenTerm) P hPn ht
            F.bitForm hFnb (by dsimp [SigmaB0StrDef.maxVar] at hFn; omega) v h3
      · simp only [hZY, ↓reduceIte, b0HasFreeNum] at hv; exact ht v hv
  | .const _, _, _, _, _, hv => by simp [SigmaB0Form.substStrRaw, b0HasFreeNum] at hv
  | .neg φ, P, hPn, hφ, v, hv => b0HasFreeNum_substStrRaw_pred Y F hF0 hFnb n hFn φ P hPn hφ v hv
  | .and φ ψ, P, hPn, hφ, v, hv | .or φ ψ, P, hPn, hφ, v, hv => by
      simp only [SigmaB0Form.substStrRaw, b0HasFreeNum, Bool.or_eq_true] at hv
      exact hv.elim
        (b0HasFreeNum_substStrRaw_pred Y F hF0 hFnb n hFn φ P hPn
          (fun w hw => hφ w (by simp [b0HasFreeNum, hw])) v)
        (b0HasFreeNum_substStrRaw_pred Y F hF0 hFnb n hFn ψ P hPn
          (fun w hw => hφ w (by simp [b0HasFreeNum, hw])) v)
  | .bAll y b φ, P, hPn, hφ, v, hv | .bEx y b φ, P, hPn, hφ, v, hv => by
      simp only [SigmaB0Form.substStrRaw, b0HasFreeNum, Bool.or_eq_true, Bool.and_eq_true,
        Bool.not_eq_true', beq_eq_false_iff_ne] at hv
      rcases hv with hb | ⟨hvy, hsub⟩
      · exact numHasNumVar_substStrLen_pred Y F.lenTerm n
          (by dsimp [SigmaB0StrDef.maxVar] at hFn; omega) P hPn b
          (fun w hw => hφ w (by simp [b0HasFreeNum, hw])) v hb
      · refine (b0HasFreeNum_substStrRaw_pred Y F hF0 hFnb n hFn φ
          (fun w => w = y ∨ P w) (fun w hw => Or.inr (hPn w hw)) (fun w hw => ?_) v hsub).resolve_left
          (fun h => by subst h; exact hvy rfl)
        by_cases hwy : w = y
        · exact Or.inl hwy
        · exact Or.inr (hφ w (by simp [b0HasFreeNum, hwy, Ne.symm hwy, hw]))

private theorem b0HasFreeNum_substStrRaw_lt (Y : Nat) (F : SigmaB0StrDef) (hF0 : F.bitVar = 0)
    (hFnb : B0NoBinders F.bitForm) (n : Nat) (hFn : F.maxVar < n)
    (φ : SigmaB0Form) (hφ : ∀ v, b0HasFreeNum v φ = true → v < n) :
    ∀ v, b0HasFreeNum v (φ.substStrRaw Y F) = true → v < n :=
  b0HasFreeNum_substStrRaw_pred Y F hF0 hFnb n hFn φ (· < n) (fun _ h => h) hφ

private theorem toSOCanonB0_substStr_eq_raw_with_env (Y : Nat) (F : SigmaB0StrDef)
    (hF0 : F.bitVar = 0) (hFnb : B0NoBinders F.bitForm) (M : Nat) (hFM : F.maxVar < M)
    (b₀ : SigmaB0Form) (hbv : b₀.boundVarsGe M) (envN envS : Nat → Option Nat)
    (henvN : ∀ v, v < M → envN v = none) (henvS : ∀ Z ≤ max Y (strDefMaxStrVar F), envS Z = none) :
    toSOCanonB0 envN envS (b₀.substStr Y F) = toSOCanonB0 envN envS (b₀.substStrRaw Y F) := by
  dsimp only [SigmaB0Form.substStr]
  let n₁ := max b₀.maxVar F.maxVar + 1
  let b₁ := (SigmaB0Form.freshen id n₁ b₀).1
  let eN1 : Nat → Option Nat := fun v => if v < n₁ then envN v else none
  have hfrLt : ∀ v, b0HasFreeNum v b₁ = true → v < n₁ := fun v hv => by
    obtain ⟨u, _, heq, _⟩ := b0HasFreeNum_freshen b₀ id n₁ v (fun _ _ => by dsimp [id, n₁]; omega) hv
    dsimp only [id] at heq; subst heq; dsimp [n₁]; omega
  have hfrS := b0HasFreeNum_substStrRaw_lt Y F hF0 hFnb n₁ (by dsimp [n₁]; omega) b₁ hfrLt
  have hc1 : toSOCanonB0 envN envS (b₁.substStrRaw Y F) =
      toSOCanonB0 eN1 envS (b₁.substStrRaw Y F) :=
    toSOCanonB0_congr_free _ envN eN1 envS fun v hv => by simp [eN1, hfrS v hv]
  have hf : toSOCanonB0 eN1 envS b₁ = toSOCanonB0 eN1 envS b₀ :=
    toSOCanonB0_freshen b₀ id n₁ eN1 eN1 envS (fun _ _ => by dsimp [id, n₁]; omega)
      (fun _ _ => ⟨rfl, fun _ => rfl⟩)
      (fun v _ hv => by by_cases hlt : v < n₁; exact hlt; simp [eN1, hlt] at hv)
  have hc2 : toSOCanonB0 eN1 envS b₀ = toSOCanonB0 envN envS b₀ :=
    toSOCanonB0_congr_free b₀ eN1 envN envS fun v hv => by
      have hlt : v < n₁ := Nat.lt_of_le_of_lt (b0HasFreeNum_le_maxVar b₀ v hv) (by dsimp [n₁]; omega)
      simp [eN1, hlt]
  have heq := toSOCanonB0_substStrRaw_equiv_loc Y F hF0 hFnb b₁ b₀ eN1 envN envS envS
    (hf.trans hc2)
    (b0BoundVarsGe_mono_loc (by dsimp [n₁]; omega) _ (SigmaB0Form.freshen_boundVarsGe id b₀ n₁))
    (b0BoundVarsGe_mono_loc (by omega) _ hbv)
    (fun v hv => by have hlt : v < n₁ := by dsimp [n₁]; omega
                    have hltM : v < M := by omega
                    simp [eN1, hlt, henvN v hltM])
    (fun Z hZ => ⟨henvS Z hZ, henvS Z hZ⟩)
  exact hc1.trans heq

private theorem b0BoundVarsGe_substNumRaw_loc (x : Nat) (s : NumTerm) (M : Nat) :
    ∀ c : SigmaB0Form, c.boundVarsGe M → (c.substNumRaw x s).boundVarsGe M
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => trivial
  | .neg φ, h => b0BoundVarsGe_substNumRaw_loc x s M φ h
  | .and φ ψ, ⟨h1, h2⟩ | .or φ ψ, ⟨h1, h2⟩ =>
      ⟨b0BoundVarsGe_substNumRaw_loc x s M φ h1, b0BoundVarsGe_substNumRaw_loc x s M ψ h2⟩
  | .bAll w _ φ, ⟨hw, h⟩ | .bEx w _ φ, ⟨hw, h⟩ => by
      by_cases hwx : w = x <;> simp [SigmaB0Form.substNumRaw, hwx, SigmaB0Form.boundVarsGe]
      · exact ⟨hwx ▸ hw, h⟩
      · exact ⟨hw, b0BoundVarsGe_substNumRaw_loc x s M φ h⟩

private theorem b0BoundVarsGe_imp_noBinders_or_maxVar (M : Nat) :
    ∀ φ : SigmaB0Form, φ.boundVarsGe M → B0NoBinders φ ∨ M ≤ φ.maxVar
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => Or.inl trivial
  | .neg φ, h => b0BoundVarsGe_imp_noBinders_or_maxVar M φ h
  | .and φ ψ, ⟨h1, h2⟩ | .or φ ψ, ⟨h1, h2⟩ => by
      rcases b0BoundVarsGe_imp_noBinders_or_maxVar M φ h1 with nb1 | m1
      · rcases b0BoundVarsGe_imp_noBinders_or_maxVar M ψ h2 with nb2 | m2
        · exact Or.inl ⟨nb1, nb2⟩
        · exact Or.inr (by dsimp [SigmaB0Form.maxVar]; omega)
      · exact Or.inr (by dsimp [SigmaB0Form.maxVar]; omega)
  | .bAll y _ _, ⟨hy, _⟩ | .bEx y _ _, ⟨hy, _⟩ =>
      Or.inr (by dsimp [SigmaB0Form.maxVar]; omega)

private theorem b0BoundVarsGe_substNum_loc (x : Nat) (s : NumTerm) (M : Nat)
    (φ : SigmaB0Form) (h : φ.boundVarsGe M) : (φ.substNum x s).boundVarsGe M := by
  rcases b0BoundVarsGe_imp_noBinders_or_maxVar M φ h with hnb | hmax
  · rw [b0NoBinders_substNum_eq_raw φ hnb]
    exact b0NoBinders_boundVarsGe _ (b0NoBinders_substNumRaw φ hnb x s) M
  · dsimp only [SigmaB0Form.substNum]
    refine b0BoundVarsGe_substNumRaw_loc x s M _ ?_
    exact b0BoundVarsGe_mono_loc (by omega) _ (SigmaB0Form.freshen_boundVarsGe id φ _)

private theorem cSubstSO_substStrRaw_gen (x z Y M S : Nat) (hx0 : x ≠ 0) (hz0 : z ≠ 0)
    (hxM : x < M) (hzM : z < M) (h0M : 0 < M) (hYS : Y < S)
    (F : SigmaB0StrDef) (hF0 : F.bitVar = 0) (hFnb : B0NoBinders F.bitForm)
    (hFM : F.maxVar < M) (hFS : strDefMaxStrVar F < S)
    (F' : SigmaB0StrDef) (hF'len : F'.lenTerm = F.lenTerm.substNum x (.var z))
    (hF'bv : F'.bitVar = 0) (hF'bf : F'.bitForm = F.bitForm.substNumRaw x (.var z))
    (hF'M : F'.maxVar < M) (hF'S : strDefMaxStrVar F' < S) :
    ∀ (φ : SOFormula), φ.boundsGe M S → ∀ (envN envS : Nat → Option Nat),
      (∀ v, v < M → envN v = none) → (∀ W, W < S → envS W = none) →
      cSubstSO x z (toSOCanonSO envN envS (φ.substStrRaw Y F)) =
        toSOCanonSO envN envS ((φ.substNumRaw x (.var z)).substStrRaw Y F')
  | .s0 b₀, hbv, envN, envS, henvN, henvS => by
      dsimp only [SOFormula.substStrRaw, SOFormula.substNumRaw, toSOCanonSO, cSubstSO]
      congr 1
      have hbv0 : b₀.boundVarsGe M := hbv
      have hx : envN x = none := henvN x hxM
      have hz : envN z = none := henvN z hzM
      have hF'nb : B0NoBinders F'.bitForm := by
        rw [hF'bf]; exact b0NoBinders_substNumRaw F.bitForm hFnb x (.var z)
      have hbd2 : (b₀.substNum x (.var z)).boundVarsGe M :=
        b0BoundVarsGe_substNum_loc x (.var z) M b₀ hbv0
      have h1 : toSOCanonB0 envN envS (b₀.substStr Y F) = toSOCanonB0 envN envS (b₀.substStrRaw Y F) :=
        toSOCanonB0_substStr_eq_raw_with_env Y F hF0 hFnb M hFM b₀ hbv0 envN envS henvN
          (fun Z hZ => henvS Z (by omega))
      have h2 : toSOCanonB0 envN envS ((b₀.substNum x (.var z)).substStr Y F') =
          toSOCanonB0 envN envS ((b₀.substNum x (.var z)).substStrRaw Y F') :=
        toSOCanonB0_substStr_eq_raw_with_env Y F' hF'bv hF'nb M hF'M (b₀.substNum x (.var z)) hbd2
          envN envS henvN (fun Z hZ => henvS Z (by omega))
      have hnum : toSOCanonB0 envN envS (b₀.substNum x (.var z)) =
          toSOCanonB0 envN envS (b₀.substNumRaw x (.var z)) := by
        rw [toSOCanonB0_substNum_var_loc x z b₀ envN envS hx hz,
          toSOCanonB0_substNumRaw_var_loc x z b₀ envN envS
            (b0BoundVarsGe_mono_loc (by omega) b₀ hbv0) hx hz]
      have h3 : toSOCanonB0 envN envS ((b₀.substNum x (.var z)).substStrRaw Y F') =
          toSOCanonB0 envN envS ((b₀.substNumRaw x (.var z)).substStrRaw Y F') :=
        toSOCanonB0_substStrRaw_equiv_loc Y F' hF'bv hF'nb
          (b₀.substNum x (.var z)) (b₀.substNumRaw x (.var z)) envN envN envS envS hnum
          (b0BoundVarsGe_mono_loc (by omega) _ hbd2)
          (b0BoundVarsGe_mono_loc (by omega) _ (b0BoundVarsGe_substNumRaw_loc x (.var z) M b₀ hbv0))
          (fun y hy => ⟨henvN y (by omega), henvN y (by omega)⟩)
          (fun Z hZ => ⟨henvS Z (by omega), henvS Z (by omega)⟩)
      rw [h1, h2, h3]
      have hF'eq : F' = ⟨F.lenTerm.substNum x (.var z), 0, F.bitForm.substNumRaw x (.var z)⟩ := by
        cases F'; dsimp at hF'len hF'bv hF'bf; simp [hF'len, hF'bv, hF'bf]
      rw [hF'eq]
      exact cSubstB0_substStrRaw x z Y M hx0 hz0 hxM hzM h0M F hF0 hFnb b₀ hbv0 envN envS
        henvN (henvS Y hYS)
  | .neg φ, hbv, envN, envS, henvN, henvS =>
      congrArg SOCanon.neg
        (cSubstSO_substStrRaw_gen x z Y M S hx0 hz0 hxM hzM h0M hYS F hF0 hFnb hFM hFS
          F' hF'len hF'bv hF'bf hF'M hF'S φ hbv envN envS henvN henvS)
  | .and φ ψ, hbv, envN, envS, henvN, henvS
  | .or φ ψ, hbv, envN, envS, henvN, henvS
  | .imp φ ψ, hbv, envN, envS, henvN, henvS => by
      dsimp only [SOFormula.substStrRaw, SOFormula.substNumRaw, toSOCanonSO, cSubstSO]
      rw [cSubstSO_substStrRaw_gen x z Y M S hx0 hz0 hxM hzM h0M hYS F hF0 hFnb hFM hFS
          F' hF'len hF'bv hF'bf hF'M hF'S φ hbv.1 envN envS henvN henvS,
        cSubstSO_substStrRaw_gen x z Y M S hx0 hz0 hxM hzM h0M hYS F hF0 hFnb hFM hFS
          F' hF'len hF'bv hF'bf hF'M hF'S ψ hbv.2 envN envS henvN henvS]
  | .bAll y b φ, hbv, envN, envS, henvN, henvS
  | .bEx y b φ, hbv, envN, envS, henvN, henvS => by
      have hyM : M ≤ y := hbv.1
      have hyx : y ≠ x := by omega
      dsimp only [SOFormula.substStrRaw, SOFormula.substNumRaw]
      simp only [hyx, ↓reduceIte, toSOCanonSO, cSubstSO]
      rw [hF'len, cSubstNum_substStrLen_var x z Y F.lenTerm envN envS (henvN x hxM) (henvN z hzM) b]
      congr 1
      refine cSubstSO_substStrRaw_gen x z Y M S hx0 hz0 hxM hzM h0M hYS F hF0 hFnb hFM hFS
        F' hF'len hF'bv hF'bf hF'M hF'S φ hbv.2 (pushDBEnv y envN) envS
        (fun v hv => by
          have hvy : v ≠ y := by omega
          simp only [pushDBEnv, hvy, ↓reduceIte, henvN v hv]; rfl) henvS
  | .exStr W t φ, hbv, envN, envS, henvN, henvS
  | .allStr W t φ, hbv, envN, envS, henvN, henvS => by
      have hWS : S ≤ W := hbv.1
      have hWY : W ≠ Y := by omega
      dsimp only [SOFormula.substStrRaw, SOFormula.substNumRaw, toSOCanonSO, cSubstSO]
      simp only [hWY, ↓reduceIte]
      rw [hF'len, cSubstNum_substStrLen_var x z Y F.lenTerm envN envS (henvN x hxM) (henvN z hzM) t]
      congr 1
      refine cSubstSO_substStrRaw_gen x z Y M S hx0 hz0 hxM hzM h0M hYS F hF0 hFnb hFM hFS
        F' hF'len hF'bv hF'bf hF'M hF'S φ hbv.2 envN (pushDBEnv W envS) henvN
        (fun U hU => by
          have hUW : U ≠ W := by omega
          simp only [pushDBEnv, hUW, ↓reduceIte, henvS U hU]; rfl)

/-- Canonical commutation of capture-free numeric variable substitution past a
quantifier-free string substitution `Y := F` with `F.bitVar = 0`. -/
theorem toSOCanonSO_substStr_substNum_var (x z Y : Nat) (hx0 : x ≠ 0) (hz0 : z ≠ 0)
    (F : SigmaB0StrDef) (hF0 : F.bitVar = 0) (hFnb : B0NoBinders F.bitForm)
    (φ : SOFormula) :
    let F' : SigmaB0StrDef :=
      ⟨F.lenTerm.substNum x (.var z), 0, F.bitForm.substNumRaw x (.var z)⟩
    toSOCanonSO (fun _ => none) (fun _ => none) ((φ.substStr Y F).substNum x (.var z)) =
      toSOCanonSO (fun _ => none) (fun _ => none) ((φ.substNum x (.var z)).substStr Y F') := by
  intro F'
  let M := max φ.maxNumVar (max x (max z (max F.maxVar F'.maxVar))) + 1
  let S := max φ.maxStrVar (max Y (max (strDefMaxStrVar F) (strDefMaxStrVar F'))) + 1
  let χ := (φ.freshen id id M S).1
  have hχ : toSOCanonSO (fun _ => none) (fun _ => none) χ =
      toSOCanonSO (fun _ => none) (fun _ => none) φ :=
    toSOCanonSO_freshen φ id id M S (fun _ => none) (fun _ => none) (fun _ => none)
      (fun _ => none)
      (fun _ _ => by dsimp [id, M]; omega) (fun _ _ => ⟨rfl, fun _ => rfl⟩)
      (fun _ _ h => by cases h)
      (fun _ _ => by dsimp [id, S]; omega) (fun _ _ => ⟨rfl, fun _ => rfl⟩)
      (fun _ _ h => by cases h)
  have hbv : χ.boundsGe M S := soFreshen_boundsGe φ id id M S
  have hχS : toSOCanonSO (fun _ => none) (fun _ => none) (φ.substStr Y F) =
      toSOCanonSO (fun _ => none) (fun _ => none) (χ.substStrRaw Y F) := by
    rw [toSOCanonSO_substStr_congr Y F φ χ hχ.symm]
    exact (toSOCanonSO_substStrRaw_eq_substStr Y F χ
      (soBoundsGe_mono (by dsimp [M]; omega) (by dsimp [S]; omega) _ hbv)).symm
  have hnumCan : toSOCanonSO (fun _ => none) (fun _ => none) (φ.substNum x (.var z)) =
      toSOCanonSO (fun _ => none) (fun _ => none) (χ.substNumRaw x (.var z)) := by
    rw [toSOCanonSO_substNum_var_loc x z φ _ _ rfl rfl,
      toSOCanonSO_substNumRaw_var_loc x z χ _ _
        (soBoundsGe_mono (by dsimp [M]; omega) (Nat.zero_le _) _ hbv) rfl rfl, hχ]
  have hχS' : toSOCanonSO (fun _ => none) (fun _ => none) ((φ.substNum x (.var z)).substStr Y F') =
      toSOCanonSO (fun _ => none) (fun _ => none) ((χ.substNumRaw x (.var z)).substStrRaw Y F') := by
    rw [toSOCanonSO_substStr_congr Y F' _ _ hnumCan]
    exact (toSOCanonSO_substStrRaw_eq_substStr Y F' (χ.substNumRaw x (.var z))
      (soBoundsGe_mono (by dsimp [M]; omega) (by dsimp [S]; omega) _
        (soBoundsGe_substNumRaw x (.var z) M S χ hbv))).symm
  rw [toSOCanonSO_substNum_var_loc x z (φ.substStr Y F) _ _ rfl rfl, hχS, hχS']
  exact cSubstSO_substStrRaw_gen x z Y M S hx0 hz0 (by dsimp [M]; omega) (by dsimp [M]; omega)
    (by dsimp [M]; omega) (by dsimp [S]; omega) F hF0 hFnb (by dsimp [M]; omega)
    (by dsimp [S]; omega) F' rfl rfl rfl (by dsimp [M]; omega) (by dsimp [S]; omega) χ hbv
    _ _ (fun _ _ => rfl) (fun _ _ => rfl)

/-- Commutation of `substStr Y F` and `substNum x (.var z)` inside `ViProof` for binder-free `F`. -/
def vi_substStr_substNum_var_pair {i : Nat} {L : List (Nat × NumTerm)}
    (Γ₀ : List SOFormula) (x z Y : Nat) (hx0 : x ≠ 0) (hz0 : z ≠ 0)
    (F : SigmaB0StrDef) (hF0 : F.bitVar = 0) (hFnb : B0NoBinders F.bitForm) (φ : SOFormula)
    (hφ : IsSigmaOrPiB (max 1 i) φ = true) :
    let F' : SigmaB0StrDef :=
      ⟨F.lenTerm.substNum x (.var z), 0, F.bitForm.substNumRaw x (.var z)⟩
    ViProof i L (((φ.substStr Y F).substNum x (.var z)) :: Γ₀)
      [(φ.substNum x (.var z)).substStr Y F'] ×
    ViProof i L (((φ.substNum x (.var z)).substStr Y F') :: Γ₀)
      [(φ.substStr Y F).substNum x (.var z)] :=
  have hcan := toSOCanonSO_substStr_substNum_var x z Y hx0 hz0 F hF0 hFnb φ
  have h1 : IsSigmaOrPiB (max 1 i) ((φ.substStr Y F).substNum x (.var z)) = true := by
    simpa using hφ
  have h2 : IsSigmaOrPiB (max 1 i)
      ((φ.substNum x (.var z)).substStr Y
        ⟨F.lenTerm.substNum x (.var z), 0, F.bitForm.substNumRaw x (.var z)⟩) = true := by
    simpa using hφ
  ⟨viStruct (by viMem) (by viMem) (viOfSOCanon _ _ h1 hcan),
   viStruct (by viMem) (by viMem) (viOfSOCanon _ _ h2 hcan.symm)⟩

/-- `IsDeltaB i` closure combinators (`1 ≤ i`). -/
theorem isDeltaB_s0 (i : Nat) (b : SigmaB0Form) : IsDeltaB i (.s0 b) = true := by
  cases i <;> rfl

/-- Conjunction preserves `IsDeltaB i`. -/
theorem isDeltaB_and (i : Nat) (φ ψ : SOFormula) :
    IsDeltaB i (.and φ ψ) = (IsDeltaB i φ && IsDeltaB i ψ) := by
  simp only [IsDeltaB, isSigmaB_and_iff, isPiB_and_iff]
  cases IsSigmaB i φ <;> cases IsSigmaB i ψ <;> cases IsPiB i φ <;> cases IsPiB i ψ <;> rfl

/-- Disjunction preserves `IsDeltaB i`. -/
theorem isDeltaB_or (i : Nat) (φ ψ : SOFormula) :
    IsDeltaB i (.or φ ψ) = (IsDeltaB i φ && IsDeltaB i ψ) := by
  cases i with
  | zero => simp [IsDeltaB, isSigmaB_zero, isPiB_zero, hasNoStrQuant]
  | succ k =>
      simp only [IsDeltaB, isSigmaB_succ_or, isPiB_succ_or]
      cases IsSigmaB (k + 1) φ <;> cases IsSigmaB (k + 1) ψ <;>
        cases IsPiB (k + 1) φ <;> cases IsPiB (k + 1) ψ <;> rfl

/-- Implication preserves `IsDeltaB i`. -/
theorem isDeltaB_imp (i : Nat) (φ ψ : SOFormula) :
    IsDeltaB i (.imp φ ψ) = (IsDeltaB i φ && IsDeltaB i ψ) := by
  simp only [IsDeltaB, isSigmaB_imp_iff, isPiB_imp_iff]
  cases IsSigmaB i φ <;> cases IsSigmaB i ψ <;> cases IsPiB i φ <;> cases IsPiB i ψ <;> rfl

/-- Bounded universal numeric quantification preserves `IsDeltaB i`. -/
theorem isDeltaB_bAll (i x : Nat) (b : NumTerm) (φ : SOFormula) :
    IsDeltaB i (.bAll x b φ) = IsDeltaB i φ := by
  simp only [IsDeltaB, isSigmaB_bAll_iff, isPiB_bAll_iff]

/-- Bounded existential numeric quantification preserves `IsDeltaB i`. -/
theorem isDeltaB_bEx (i x : Nat) (b : NumTerm) (φ : SOFormula) :
    IsDeltaB i (.bEx x b φ) = IsDeltaB i φ := by
  simp only [IsDeltaB, isSigmaB_bEx_iff, isPiB_bEx_iff]

private theorem toSOCanonNum_substNum_pushDB (x y : Nat) (e₁ e₂ envS : Nat → Option Nat)
    (hxy : ∃ d, e₁ y = some d ∧ e₂ x = some d)
    (hrest : ∀ v, v ≠ x → v ≠ y → e₁ v = e₂ v) :
    ∀ t : NumTerm, numHasNumVar y t = false →
      toSOCanonNum e₁ envS (t.substNum x (.var y)) = toSOCanonNum e₂ envS t
  | .var v, hv => by
      simp only [numHasNumVar, beq_eq_false_iff_ne] at hv
      by_cases hvx : v = x
      · subst hvx
        obtain ⟨d, hd1, hd2⟩ := hxy
        simp only [NumTerm.substNum, ↓reduceIte, toSOCanonNum, hd1, hd2]
      · simp only [NumTerm.substNum, hvx, ↓reduceIte, toSOCanonNum, hrest v hvx hv]
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add a b, hab | .mul a b, hab => by
      simp only [numHasNumVar, Bool.or_eq_false_iff] at hab
      dsimp only [NumTerm.substNum, toSOCanonNum]
      rw [toSOCanonNum_substNum_pushDB x y e₁ e₂ envS hxy hrest a hab.1,
        toSOCanonNum_substNum_pushDB x y e₁ e₂ envS hxy hrest b hab.2]

private theorem toSOCanonB0_substNumRaw_pushDB (x y : Nat) (hxy_ne : x ≠ y) :
    ∀ (φ : SigmaB0Form) (e₁ e₂ envS : Nat → Option Nat),
      φ.boundVarsGe (max x y + 1) →
      (∃ d, e₁ y = some d ∧ e₂ x = some d) →
      (∀ v, v ≠ x → v ≠ y → e₁ v = e₂ v) →
      b0HasFreeNum y φ = false →
      toSOCanonB0 e₁ envS (φ.substNumRaw x (.var y)) = toSOCanonB0 e₂ envS φ
  | .eq a b, e₁, e₂, envS, _, hxy, hrest, hfree
  | .le a b, e₁, e₂, envS, _, hxy, hrest, hfree
  | .lt a b, e₁, e₂, envS, _, hxy, hrest, hfree => by
      simp only [b0HasFreeNum, Bool.or_eq_false_iff] at hfree
      dsimp only [SigmaB0Form.substNumRaw, toSOCanonB0]
      rw [toSOCanonNum_substNum_pushDB x y e₁ e₂ envS hxy hrest a hfree.1,
        toSOCanonNum_substNum_pushDB x y e₁ e₂ envS hxy hrest b hfree.2]
  | .mem t W, e₁, e₂, envS, _, hxy, hrest, hfree => by
      dsimp only [SigmaB0Form.substNumRaw, toSOCanonB0]
      cases envS W <;> simp only [toSOCanonNum_substNum_pushDB x y e₁ e₂ envS hxy hrest t hfree]
  | .const _, _, _, _, _, _, _, _ => rfl
  | .neg φ, e₁, e₂, envS, hbv, hxy, hrest, hfree =>
      congrArg SOCanonB0.neg (toSOCanonB0_substNumRaw_pushDB x y hxy_ne φ e₁ e₂ envS hbv hxy hrest hfree)
  | .and φ ψ, e₁, e₂, envS, ⟨hb1, hb2⟩, hxy, hrest, hfree
  | .or φ ψ, e₁, e₂, envS, ⟨hb1, hb2⟩, hxy, hrest, hfree => by
      simp only [b0HasFreeNum, Bool.or_eq_false_iff] at hfree
      dsimp only [SigmaB0Form.substNumRaw, toSOCanonB0]
      rw [toSOCanonB0_substNumRaw_pushDB x y hxy_ne φ e₁ e₂ envS hb1 hxy hrest hfree.1,
        toSOCanonB0_substNumRaw_pushDB x y hxy_ne ψ e₁ e₂ envS hb2 hxy hrest hfree.2]
  | .bAll w b φ, e₁, e₂, envS, ⟨hw, hb⟩, hxy, hrest, hfree
  | .bEx w b φ, e₁, e₂, envS, ⟨hw, hb⟩, hxy, hrest, hfree => by
      have hwx : w ≠ x := by omega
      have hwy : w ≠ y := by omega
      simp only [b0HasFreeNum, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        Bool.not_eq_false', beq_iff_eq] at hfree
      dsimp only [SigmaB0Form.substNumRaw]
      simp only [hwx, ↓reduceIte, toSOCanonB0]
      rw [toSOCanonNum_substNum_pushDB x y e₁ e₂ envS hxy hrest b hfree.1]
      congr 1
      obtain ⟨d, hd1, hd2⟩ := hxy
      refine toSOCanonB0_substNumRaw_pushDB x y hxy_ne φ (pushDBEnv w e₁) (pushDBEnv w e₂) envS hb
        ⟨d + 1, by simp [pushDBEnv, Ne.symm hwy, hd1], by simp [pushDBEnv, Ne.symm hwx, hd2]⟩
        (fun v hvx hvy => by
          by_cases hvw : v = w
          · subst hvw; simp [pushDBEnv]
          · simp [pushDBEnv, hvw, hrest v hvx hvy])
        (hfree.2.resolve_left (by omega))

private theorem toSOCanonB0_substNum_pushDB (x y : Nat) (hxy_ne : x ≠ y)
    (b₀ : SigmaB0Form) (hb0 : b0HasFreeNum y b₀ = false)
    (e₁ e₂ envS : Nat → Option Nat)
    (hxy : ∃ d, e₁ y = some d ∧ e₂ x = some d)
    (hrest : ∀ v, v ≠ x → v ≠ y → e₁ v = e₂ v) :
    toSOCanonB0 e₁ envS (b₀.substNum x (.var y)) = toSOCanonB0 e₂ envS b₀ := by
  by_cases hgt : b₀.maxVar < x
  · have hfrx : b0HasFreeNum x b₀ = false := by
      cases hx : b0HasFreeNum x b₀
      · rfl
      · have := b0HasFreeNum_le_maxVar b₀ x hx; omega
    rw [toSOCanonB0_substNum_unused b₀ x (.var y) e₁ envS hfrx]
    exact toSOCanonB0_congr_free b₀ e₁ e₂ envS fun v hv => by
      have hvx : v ≠ x := by intro heq; subst heq; rw [hv] at hfrx; cases hfrx
      have hvy : v ≠ y := by intro heq; subst heq; rw [hv] at hb0; cases hb0
      exact hrest v hvx hvy
  · dsimp only [SigmaB0Form.substNum]
    let nextN := max b₀.maxVar (NumTerm.var y).maxVar + 1
    let eN1 : Nat → Option Nat := fun u => if u < nextN then e₁ u else none
    let eN2 : Nat → Option Nat := fun u => if u < nextN then e₂ u else none
    have hxlt : x < nextN := by dsimp [nextN]; omega
    have hylt : y < nextN := by dsimp [nextN, NumTerm.maxVar]; omega
    have hf : toSOCanonB0 eN2 envS (SigmaB0Form.freshen id nextN b₀).1 =
        toSOCanonB0 eN2 envS b₀ :=
      toSOCanonB0_freshen b₀ id nextN eN2 eN2 envS (fun _ _ => by dsimp [nextN]; omega)
        (fun _ _ => ⟨rfl, fun _ => rfl⟩)
        (fun v _ hv => by by_cases hlt : v < nextN; exact hlt; simp [eN2, hlt] at hv)
    have hcb : toSOCanonB0 e₂ envS b₀ = toSOCanonB0 eN2 envS b₀ :=
      toSOCanonB0_congr_free b₀ e₂ eN2 envS fun v hv => by
        have hlt : v < nextN := Nat.lt_of_le_of_lt (b0HasFreeNum_le_maxVar b₀ v hv) (by dsimp [nextN]; omega)
        simp [eN2, hlt]
    have hfrLt : ∀ v, b0HasFreeNum v (SigmaB0Form.freshen id nextN b₀).1 = true → v < nextN :=
      fun v hv => by
        obtain ⟨u, _, heq, _⟩ := b0HasFreeNum_freshen b₀ id nextN v
          (fun _ _ => by dsimp [nextN]; omega) hv
        dsimp only [id] at heq; subst heq; dsimp [nextN]; omega
    have hcb' : toSOCanonB0 e₁ envS ((SigmaB0Form.freshen id nextN b₀).1.substNumRaw x (.var y)) =
        toSOCanonB0 eN1 envS ((SigmaB0Form.freshen id nextN b₀).1.substNumRaw x (.var y)) :=
      toSOCanonB0_congr_free _ e₁ eN1 envS fun v hv => by
        have hlt : v < nextN := by
          rcases b0HasFreeNum_substNumRaw_var_loc x y (SigmaB0Form.freshen id nextN b₀).1 v hv with
            rfl | ⟨_, hrv⟩
          · exact hylt
          · exact hfrLt v hrv
        simp [eN1, hlt]
    have hfry : b0HasFreeNum y (SigmaB0Form.freshen id nextN b₀).1 = false := by
      cases hyf : b0HasFreeNum y (SigmaB0Form.freshen id nextN b₀).1
      · rfl
      · obtain ⟨u, _, hu2, hu3⟩ := b0HasFreeNum_freshen b₀ id nextN y
          (fun _ _ => by dsimp [nextN]; omega) hyf
        dsimp only [id] at hu2; subst hu2; rw [hu3] at hb0; cases hb0
    have hbd := b0BoundVarsGe_mono_loc (n₁ := max x y + 1) (n₂ := nextN)
      (by dsimp [nextN, NumTerm.maxVar]; omega) _ (SigmaB0Form.freshen_boundVarsGe id b₀ nextN)
    rw [hcb', hcb, ← hf]
    obtain ⟨d, hd1, hd2⟩ := hxy
    exact toSOCanonB0_substNumRaw_pushDB x y hxy_ne _ eN1 eN2 envS hbd
      ⟨d, by simp [eN1, hylt, hd1], by simp [eN2, hxlt, hd2]⟩
      (fun v hvx hvy => by
        by_cases hlt : v < nextN
        · simp [eN1, eN2, hlt, hrest v hvx hvy]
        · simp [eN1, eN2, hlt])
      hfry

private theorem toSOCanonSO_substNumRaw_pushDB (x y : Nat) (hxy_ne : x ≠ y) :
    ∀ (φ : SOFormula) (e₁ e₂ envS : Nat → Option Nat),
      φ.boundsGe (max x y + 1) 0 →
      (∃ d, e₁ y = some d ∧ e₂ x = some d) →
      (∀ v, v ≠ x → v ≠ y → e₁ v = e₂ v) →
      soHasFreeNum y φ = false →
      toSOCanonSO e₁ envS (φ.substNumRaw x (.var y)) = toSOCanonSO e₂ envS φ
  | .s0 b₀, e₁, e₂, envS, _, hxy, hrest, hfree =>
      congrArg SOCanon.s0 (toSOCanonB0_substNum_pushDB x y hxy_ne b₀ hfree e₁ e₂ envS hxy hrest)
  | .neg φ, e₁, e₂, envS, hbv, hxy, hrest, hfree =>
      congrArg SOCanon.neg
        (toSOCanonSO_substNumRaw_pushDB x y hxy_ne φ e₁ e₂ envS hbv hxy hrest hfree)
  | .and φ ψ, e₁, e₂, envS, ⟨hb1, hb2⟩, hxy, hrest, hfree
  | .or φ ψ, e₁, e₂, envS, ⟨hb1, hb2⟩, hxy, hrest, hfree
  | .imp φ ψ, e₁, e₂, envS, ⟨hb1, hb2⟩, hxy, hrest, hfree => by
      simp only [soHasFreeNum, Bool.or_eq_false_iff] at hfree
      dsimp only [SOFormula.substNumRaw, toSOCanonSO]
      rw [toSOCanonSO_substNumRaw_pushDB x y hxy_ne φ e₁ e₂ envS hb1 hxy hrest hfree.1,
        toSOCanonSO_substNumRaw_pushDB x y hxy_ne ψ e₁ e₂ envS hb2 hxy hrest hfree.2]
  | .bAll w b φ, e₁, e₂, envS, ⟨hw, hb⟩, hxy, hrest, hfree
  | .bEx w b φ, e₁, e₂, envS, ⟨hw, hb⟩, hxy, hrest, hfree => by
      have hwx : w ≠ x := by omega
      have hwy : w ≠ y := by omega
      simp only [soHasFreeNum, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        Bool.not_eq_false', beq_iff_eq] at hfree
      dsimp only [SOFormula.substNumRaw]
      simp only [hwx, ↓reduceIte, toSOCanonSO]
      rw [toSOCanonNum_substNum_pushDB x y e₁ e₂ envS hxy hrest b hfree.1]
      congr 1
      obtain ⟨d, hd1, hd2⟩ := hxy
      refine toSOCanonSO_substNumRaw_pushDB x y hxy_ne φ (pushDBEnv w e₁) (pushDBEnv w e₂) envS hb
        ⟨d + 1, by simp [pushDBEnv, Ne.symm hwy, hd1], by simp [pushDBEnv, Ne.symm hwx, hd2]⟩
        (fun v hvx hvy => by
          by_cases hvw : v = w
          · subst hvw; simp [pushDBEnv]
          · simp [pushDBEnv, hvw, hrest v hvx hvy])
        (hfree.2.resolve_left (by omega))
  | .exStr W t φ, e₁, e₂, envS, ⟨_, hb⟩, hxy, hrest, hfree
  | .allStr W t φ, e₁, e₂, envS, ⟨_, hb⟩, hxy, hrest, hfree => by
      simp only [soHasFreeNum, Bool.or_eq_false_iff] at hfree
      dsimp only [SOFormula.substNumRaw, toSOCanonSO]
      rw [toSOCanonNum_substNum_pushDB x y e₁ e₂ envS hxy hrest t hfree.1,
        toSOCanonSO_substNumRaw_pushDB x y hxy_ne φ e₁ e₂ (pushDBEnv W envS) hb hxy hrest hfree.2]

private theorem soHasFreeStr_substNumRaw_var (U x z : Nat) :
    ∀ a : SOFormula, soHasFreeStr U (a.substNumRaw x (.var z)) = true → soHasFreeStr U a = true := by
  have hterm : ∀ t : NumTerm, numHasStrVar U (t.substNum x (.var z)) = true → numHasStrVar U t = true := by
    intro t ht; induction t with
    | len _ => exact ht
    | var u => dsimp only [NumTerm.substNum] at ht; by_cases hux : u = x <;> simp [hux, numHasStrVar] at ht
    | zero | one => simp [NumTerm.substNum, numHasStrVar] at ht
    | add t1 t2 i1 i2 | mul t1 t2 i1 i2 =>
        simp only [NumTerm.substNum, numHasStrVar, Bool.or_eq_true] at ht ⊢; exact ht.imp i1 i2
  intro a ha; induction a with
  | s0 b0 =>
      dsimp only [SOFormula.substNumRaw, soHasFreeStr, SigmaB0Form.substNum] at ha ⊢
      have hraw : ∀ c : SigmaB0Form, b0HasStrVar U (c.substNumRaw x (.var z)) = true →
          b0HasStrVar U c = true := by
        intro c hc; induction c with
        | eq t1 t2 | le t1 t2 | lt t1 t2 =>
            simp only [SigmaB0Form.substNumRaw, b0HasStrVar, Bool.or_eq_true] at hc ⊢
            exact hc.imp (hterm t1) (hterm t2)
        | mem t _ =>
            simp only [SigmaB0Form.substNumRaw, b0HasStrVar, Bool.or_eq_true] at hc ⊢
            exact hc.imp (hterm t) id
        | const _ => exact hc
        | neg _ ih => exact ih hc
        | and _ _ i1 i2 | or _ _ i1 i2 =>
            simp only [SigmaB0Form.substNumRaw, b0HasStrVar, Bool.or_eq_true] at hc ⊢
            exact hc.imp i1 i2
        | bAll w t _ ih | bEx w t _ ih =>
            by_cases hwx : w = x <;> simp only [SigmaB0Form.substNumRaw, hwx, ↓reduceIte,
              b0HasStrVar, Bool.or_eq_true] at hc ⊢
            · exact hc.imp (hterm t) id
            · exact hc.imp (hterm t) ih
      have hfr := hraw (SigmaB0Form.freshen id _ b0).1 ha
      rwa [b0HasStrVar_freshen] at hfr
  | neg _ ih => exact ih ha
  | and _ _ ia ib | or _ _ ia ib | imp _ _ ia ib =>
      simp only [SOFormula.substNumRaw, soHasFreeStr, Bool.or_eq_true] at ha ⊢; exact ha.imp ia ib
  | bAll w t _ ih | bEx w t _ ih =>
      by_cases hwx : w = x <;> simp only [SOFormula.substNumRaw, hwx, ↓reduceIte,
        soHasFreeStr, Bool.or_eq_true] at ha ⊢
      · exact ha.imp (hterm t) id
      · exact ha.imp (hterm t) ih
  | exStr _ t _ ih | allStr _ t _ ih =>
      simp only [SOFormula.substNumRaw, soHasFreeStr, Bool.or_eq_true, Bool.and_eq_true] at ha ⊢
      exact ha.imp (hterm t) (fun h2 => ⟨h2.1, ih h2.2⟩)

private theorem toSOCanonSO_substNum_pushDB (x y : Nat) (hxy_ne : x ≠ y) :
    ∀ (φ : SOFormula) (e₁ e₂ envS : Nat → Option Nat),
      (∃ d, e₁ y = some d ∧ e₂ x = some d) →
      (∀ v, v ≠ x → v ≠ y → e₁ v = e₂ v) →
      soHasFreeNum y φ = false →
      toSOCanonSO e₁ envS (φ.substNum x (.var y)) = toSOCanonSO e₂ envS φ
  | .s0 b₀, e₁, e₂, envS, hxy, hrest, hfree =>
      congrArg SOCanon.s0 (toSOCanonB0_substNum_pushDB x y hxy_ne b₀ hfree e₁ e₂ envS hxy hrest)
  | .neg φ, e₁, e₂, envS, hxy, hrest, hfree =>
      congrArg SOCanon.neg
        (toSOCanonSO_substNum_pushDB x y hxy_ne φ e₁ e₂ envS hxy hrest hfree)
  | .and φ ψ, e₁, e₂, envS, hxy, hrest, hfree
  | .or φ ψ, e₁, e₂, envS, hxy, hrest, hfree
  | .imp φ ψ, e₁, e₂, envS, hxy, hrest, hfree => by
      simp only [soHasFreeNum, Bool.or_eq_false_iff] at hfree
      dsimp only [SOFormula.substNum, toSOCanonSO]
      rw [toSOCanonSO_substNum_pushDB x y hxy_ne φ e₁ e₂ envS hxy hrest hfree.1,
        toSOCanonSO_substNum_pushDB x y hxy_ne ψ e₁ e₂ envS hxy hrest hfree.2]
  | .bAll w b φ, e₁, e₂, envS, hxy, hrest, hfree
  | .bEx w b φ, e₁, e₂, envS, hxy, hrest, hfree => by
      simp only [soHasFreeNum, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        Bool.not_eq_false', beq_iff_eq] at hfree
      dsimp only [SOFormula.substNum]
      by_cases hwx : w = x
      · subst w
        simp only [↓reduceIte, toSOCanonSO]
        rw [toSOCanonNum_substNum_pushDB x y e₁ e₂ envS hxy hrest b hfree.1]
        congr 1
        refine toSOCanonSO_congr_free φ (pushDBEnv x e₁) (pushDBEnv x e₂) envS envS
          (fun v hv => ?_) (fun _ _ => rfl)
        have hvy : v ≠ y := by
          intro hvy; subst hvy
          have hyfree := hfree.2.resolve_left hxy_ne
          rw [hv] at hyfree; cases hyfree
        by_cases hvx : v = x
        · subst hvx; simp [pushDBEnv]
        · simp [pushDBEnv, hvx, hrest v hvx hvy]
      · by_cases hwy_le : w ≤ (NumTerm.var y).maxVar
        · simp only [hwx, ↓reduceIte, hwy_le, toSOCanonSO]
          rw [toSOCanonNum_substNum_pushDB x y e₁ e₂ envS hxy hrest b hfree.1]
          congr 1
          let nextN := max φ.maxNumVar (max x (max w (NumTerm.var y).maxVar)) + 1
          let nextS := max φ.maxStrVar (numTermMaxStrVar (.var y)) + 1
          let p := φ.freshen (updateEnv id w nextN) id (nextN + 1) nextS
          let eN1 : Nat → Option Nat := fun u => if u < nextN then e₁ u else none
          let eN2 : Nat → Option Nat := fun u => if u < nextN then e₂ u else none
          let eS : Nat → Option Nat := fun U => if U < nextS then envS U else none
          have hfrN : ∀ u, soHasFreeNum u p.1 = true → u ≤ nextN := fun u hu => by
            obtain ⟨v, _, heq, hv⟩ := soHasFreeNum_freshen φ (updateEnv id w nextN) id
              (nextN + 1) nextS u (fun a _ => by
                by_cases haw : a = w
                · subst haw; simp [updateEnv_same]
                · simp only [updateEnv_ne _ _ haw, id]; dsimp [nextN]; omega) hu
            by_cases hvw : v = w
            · subst hvw; simp only [updateEnv_same] at heq; subst heq; exact Nat.le_refl _
            · simp only [updateEnv_ne _ _ hvw, id] at heq; subst v
              exact Nat.le_of_lt (Nat.lt_of_le_of_lt (soHasFreeNum_le_max φ u hv)
                (by dsimp [nextN]; omega))
          have hfrS : ∀ U, soHasFreeStr U p.1 = true → U < nextS := fun U hU => by
            obtain ⟨V, _, heq, hV⟩ := soHasFreeStr_freshen φ (updateEnv id w nextN) id
              (nextN + 1) nextS U (fun _ _ => by dsimp [id, nextS]; omega) hU
            dsimp only [id] at heq; subst V
            exact Nat.lt_of_le_of_lt (soHasFreeStr_le_max φ U hV) (by dsimp [nextS]; omega)
          have hylt : y < nextN := by dsimp [nextN, NumTerm.maxVar]; omega
          have hxlt : x < nextN := by dsimp [nextN]; omega
          have hc1 : toSOCanonSO (pushDBEnv nextN e₁) envS (p.1.substNumRaw x (.var y)) =
              toSOCanonSO (pushDBEnv nextN eN1) eS (p.1.substNumRaw x (.var y)) := by
            refine toSOCanonSO_congr_free _ _ _ _ _ (fun u hu => ?_) (fun U hU => ?_)
            · by_cases hun : u = nextN
              · subst hun; simp [pushDBEnv]
              · have hlt : u < nextN := by
                  rcases soHasFreeNum_substNumRaw_var_loc x y p.1 u hu with rfl | ⟨_, hrv⟩
                  · exact hylt
                  · exact Nat.lt_of_le_of_ne (hfrN u hrv) hun
                simp [pushDBEnv, hun, eN1, hlt]
            · simp [eS, hfrS U (soHasFreeStr_substNumRaw_var U x y p.1 hU)]
          have hc2 : toSOCanonSO (pushDBEnv w e₂) envS φ =
              toSOCanonSO (pushDBEnv w eN2) eS φ :=
            toSOCanonSO_congr_free φ _ _ _ _
              (fun u hu => by
                by_cases huw : u = w
                · subst huw; simp [pushDBEnv]
                · have hlt : u < nextN :=
                    Nat.lt_of_le_of_lt (soHasFreeNum_le_max φ u hu) (by dsimp [nextN]; omega)
                  simp [pushDBEnv, huw, eN2, hlt])
              (fun U hU => by
                have hlt : U < nextS :=
                  Nat.lt_of_le_of_lt (soHasFreeStr_le_max φ U hU) (by dsimp [nextS]; omega)
                simp [eS, hlt])
          have hf := toSOCanonSO_freshen φ (updateEnv id w nextN) id (nextN + 1) nextS
            (pushDBEnv nextN eN2) (pushDBEnv w eN2) eS eS
            (fun u _ => by
              by_cases huw : u = w
              · subst huw; simp [updateEnv_same]
              · simp only [updateEnv_ne _ _ huw, id]; dsimp [nextN]; omega)
            (fun u _ => by
              by_cases huw : u = w
              · subst huw; simp [updateEnv_same, pushDBEnv]
              · have hun : u ≠ nextN := by dsimp [nextN]; omega
                simp [updateEnv_ne _ _ huw, id, pushDBEnv, hun, huw])
            (fun u k hu => by
              by_cases hun : u = nextN
              · subst hun; omega
              · simp only [pushDBEnv, hun, ↓reduceIte, Option.map_eq_some_iff] at hu
                rcases hu with ⟨k₀, hku, _⟩
                by_cases hult : u < nextN
                · omega
                · simp [eN2, hult] at hku)
            (fun _ _ => by dsimp [id, nextS]; omega)
            (fun _ _ => ⟨rfl, fun _ => rfl⟩)
            (fun U _ hU => by by_cases hlt : U < nextS; exact hlt; simp [eS, hlt] at hU)
          have hfry : soHasFreeNum y p.1 = false := by
            cases hyf : soHasFreeNum y p.1
            · rfl
            · obtain ⟨v, _, heq, hv⟩ := soHasFreeNum_freshen φ (updateEnv id w nextN) id
                (nextN + 1) nextS y (fun a _ => by
                  by_cases haw : a = w
                  · subst haw; simp [updateEnv_same]
                  · simp only [updateEnv_ne _ _ haw, id]; dsimp [nextN]; omega) hyf
              by_cases hvw : v = w
              · subst hvw; simp only [updateEnv_same] at heq; dsimp [nextN, NumTerm.maxVar] at heq; omega
              · simp only [updateEnv_ne _ _ hvw, id] at heq; subst heq
                have hyfree := hfree.2.resolve_left (Ne.symm hvw)
                rw [hv] at hyfree; cases hyfree
          have hbd := soBoundsGe_mono (n₁ := max x y + 1) (n₂ := nextN + 1)
            (s₁ := 0) (s₂ := nextS) (by dsimp [nextN, NumTerm.maxVar]; omega) (Nat.zero_le _) _
            (soFreshen_boundsGe φ (updateEnv id w nextN) id (nextN + 1) nextS)
          rw [hc1, hc2, ← hf]
          obtain ⟨d, hd1, hd2⟩ := hxy
          refine toSOCanonSO_substNumRaw_pushDB x y hxy_ne p.1
            (pushDBEnv nextN eN1) (pushDBEnv nextN eN2) eS hbd ?_ ?_ hfry
          · have hyn : y ≠ nextN := by omega
            have hxn : x ≠ nextN := by omega
            exact ⟨d + 1, by simp [pushDBEnv, hyn, eN1, hylt, hd1],
              by simp [pushDBEnv, hxn, eN2, hxlt, hd2]⟩
          · intro v hvx hvy
            by_cases hvn : v = nextN
            · subst hvn; simp [pushDBEnv]
            · by_cases hvlt : v < nextN
              · simp [pushDBEnv, hvn, eN1, eN2, hvlt, hrest v hvx hvy]
              · simp [pushDBEnv, hvn, eN1, eN2, hvlt]
        · have hwy : w ≠ y := by dsimp [NumTerm.maxVar] at hwy_le; omega
          simp only [hwx, ↓reduceIte, hwy_le, toSOCanonSO]
          rw [toSOCanonNum_substNum_pushDB x y e₁ e₂ envS hxy hrest b hfree.1]
          congr 1
          obtain ⟨d, hd1, hd2⟩ := hxy
          refine toSOCanonSO_substNum_pushDB x y hxy_ne φ (pushDBEnv w e₁) (pushDBEnv w e₂) envS
            ⟨d + 1, by simp [pushDBEnv, Ne.symm hwy, hd1], by simp [pushDBEnv, Ne.symm hwx, hd2]⟩
            (fun v hvx hvy => by
              by_cases hvw : v = w
              · subst hvw; simp [pushDBEnv]
              · simp [pushDBEnv, hvw, hrest v hvx hvy])
            (hfree.2.resolve_left (by omega))
  | .exStr W t φ, e₁, e₂, envS, hxy, hrest, hfree
  | .allStr W t φ, e₁, e₂, envS, hxy, hrest, hfree => by
      simp only [soHasFreeNum, Bool.or_eq_false_iff] at hfree
      have hfW : (NumTerm.var y).hasStrVar W = false := rfl
      dsimp only [SOFormula.substNum]
      simp only [hfW, Bool.false_eq_true, ↓reduceIte, toSOCanonSO]
      rw [toSOCanonNum_substNum_pushDB x y e₁ e₂ envS hxy hrest t hfree.1,
        toSOCanonSO_substNum_pushDB x y hxy_ne φ e₁ e₂ (pushDBEnv W envS) hxy hrest hfree.2]

/-- Canonical de Bruijn identity for substituting a fresh numeric variable at top binder depth. -/
theorem toSOCanonSO_substNum_pushDB0 (x y : Nat) (hxy : x ≠ y) (φ : SOFormula)
    (hyφ : soHasFreeNum y φ = false) :
    toSOCanonSO (pushDBEnv y (fun _ => none)) (fun _ => none) (φ.substNum x (.var y)) =
      toSOCanonSO (pushDBEnv x (fun _ => none)) (fun _ => none) φ :=
  toSOCanonSO_substNum_pushDB x y hxy φ _ _ (fun _ => none)
    ⟨0, by simp [pushDBEnv], by simp [pushDBEnv]⟩
    (fun v hvx hvy => by simp [pushDBEnv, hvx, hvy]) hyφ

private theorem isSigmaOrPiB_max1_of_sigmaB {i : Nat} {φ : SOFormula}
    (h : IsSigmaB i φ = true) : IsSigmaOrPiB (max 1 i) φ = true := by
  cases i with
  | zero => simp [IsSigmaOrPiB, isSigmaB_mono (Nat.zero_le 1) φ h]
  | succ _ => simp [IsSigmaOrPiB, h]

/-- Every positive `0 < s` admits a predecessor `u < s` (`s = u + 1`) provably in `ViProof`. -/
def vi_pred_exists {i : Nat} {L : List (Nat × NumTerm)}
    (Γ₀ Δ₀ : List SOFormula)
    (hΓ₀ : AllSigmaOrPiB (max 1 i) Γ₀ = true) (hΔ₀ : AllSigmaOrPiB (max 1 i) Δ₀ = true)
    (s : NumTerm) (u : Nat) (hus : numHasNumVar u s = false) :
    ViProof i L (.s0 (.lt .zero s) :: Γ₀)
      (.bEx u s (.s0 (.eq s (.add (.var u) .one))) :: Δ₀) := by
  let m := max (lenCtxMaxNumVar L) (max s.maxVar
    (max (soListMaxNumVar Γ₀) (max (soListMaxNumVar Δ₀) u))) + 1
  let u' := m + 1
  let phiAt : NumTerm → SOFormula := fun t =>
    .imp (.s0 (.lt .zero t)) (.bEx u' t (.s0 (.eq t (.add (.var u') .one))))
  let phi := phiAt (.var m)
  have hPhiRank : ∀ t : NumTerm, IsSigmaB i (phiAt t) = true := fun t => by
    cases i with
    | zero => rfl
    | succ _ => rfl
  have hPhiCan : ∀ t : NumTerm, t.maxVar ≤ m →
      toSOCanonSO (fun _ => none) (fun _ => none) (phi.substNum m t) =
        toSOCanonSO (fun _ => none) (fun _ => none) (phiAt t) := fun t htm => by
    have hu'm : u' ≠ m := by omega
    have hu'le : ¬ u' ≤ t.maxVar := by omega
    have hmu' : m ≠ u' := by omega
    dsimp only [phi, phiAt, SOFormula.substNum, SOFormula.substNumRaw]
    simp only [hu'm, ↓reduceIte, hu'le, SigmaB0Form.substNum]
    rw [b0NoBinders_freshen_eq (.lt .zero (.var m)) trivial _,
      b0NoBinders_freshen_eq (.eq (.var m) (.add (.var u') .one)) trivial _]
    simp [NumTerm.substNum, hu'm, hmu', SigmaB0Form.substNumRaw]
  have hBase : ViProof i L Γ₀ (phi.substNum m .zero :: Δ₀) := by
    have h0 : ViProof i L Γ₀ [phiAt .zero] :=
      .impR _ _ (viArithBot1 (.lt .zero .zero) rfl fun ρ L' hlt => by
        dsimp only [satArithAtomP, NumTerm.evalLen] at hlt; omega)
    exact viRewriteR (phiAt .zero) (phi.substNum m .zero)
      (isSigmaOrPiB_max1_of_sigmaB (hPhiRank .zero))
      (viStruct (by viMem) (by viMem) (viOfSOCanon _ _ (isSigmaOrPiB_max1_of_sigmaB (hPhiRank .zero))
        (hPhiCan .zero (by dsimp [NumTerm.maxVar]; omega)).symm))
      (viStructR (by viMem) h0)
  have hStep : ViProof i L (.s0 (.lt (.var m) s) :: phi :: Γ₀)
      (phi.substNum m (.add (.var m) .one) :: Δ₀) := by
    have h1 : ViProof i L (.s0 (.lt (.var m) s) :: phi :: Γ₀) [phiAt (.add (.var m) .one)] := by
      refine .impR _ _ (viCut1 (.s0 (.lt (.var m) (.add (.var m) .one))) (by simp [IsSigmaOrPiB])
        (viArithValid [.lt (.var m) (.add (.var m) .one)]
          (fun c hc => by rcases List.mem_singleton.mp hc with rfl; rfl)
          (fun ρ L' => ⟨_, List.mem_cons_self, by simp [satArithAtom, NumTerm.evalLen]⟩)
          (fun c hc => by rcases List.mem_singleton.mp hc with rfl; exact List.mem_cons_self))
        (.bExR u' (.add (.var m) .one) (.var m) _ ?_))
      exact viArithValid [.eq (.add (.var m) .one) (.add (.var m) .one)]
        (fun c hc => by rcases List.mem_singleton.mp hc with rfl; rfl)
        (fun ρ L' => ⟨_, List.mem_cons_self, by simp [satArithAtom, NumTerm.evalLen]⟩)
        (fun c hc => by
          rcases List.mem_singleton.mp hc with rfl
          have hsub : (SOFormula.s0 (.eq (.add (.var m) .one) (.add (.var u') .one))).substNum u' (.var m) =
              .s0 (.eq (.add (.var m) .one) (.add (.var m) .one)) := by
            dsimp only [SOFormula.substNum, SigmaB0Form.substNum]
            rw [b0NoBinders_freshen_eq (.eq (.add (.var m) .one) (.add (.var u') .one)) trivial _]
            simp [SigmaB0Form.substNumRaw, NumTerm.substNum]
          rw [hsub]
          exact List.mem_cons_self)
    refine viRewriteR (phiAt (.add (.var m) .one)) (phi.substNum m (.add (.var m) .one))
      (isSigmaOrPiB_max1_of_sigmaB (hPhiRank (.add (.var m) .one)))
      (viStruct (by viMem) (by viMem)
        (viOfSOCanon _ _ (isSigmaOrPiB_max1_of_sigmaB (hPhiRank (.add (.var m) .one)))
          (hPhiCan (.add (.var m) .one) (by dsimp [NumTerm.maxVar]; omega)).symm))
      (viStructR (by viMem) h1)
  have hInd : ViProof i L Γ₀ (phi.substNum m s :: Δ₀) :=
    .ind m s phi (hPhiRank (.var m)) hΓ₀ hΔ₀
      ⟨fun p hp => Nat.lt_of_le_of_lt (lenCtxMaxNumVar_mem hp) (by dsimp [m]; omega),
       by dsimp [m]; omega,
       fun γ hγ => Nat.lt_of_le_of_lt (soListMaxNumVar_mem hγ) (by dsimp [m]; omega),
       fun δ hδ => Nat.lt_of_le_of_lt (soListMaxNumVar_mem hδ) (by dsimp [m]; omega)⟩
      hBase hStep
  have hIndS : ViProof i L Γ₀ (phiAt s :: Δ₀) :=
    viRewriteR (phi.substNum m s) (phiAt s)
      (by simpa using isSigmaOrPiB_max1_of_sigmaB (hPhiRank (.var m)))
      (viStruct (by viMem) (by viMem)
        (viOfSOCanon _ _ (by simpa using isSigmaOrPiB_max1_of_sigmaB (hPhiRank (.var m)))
          (hPhiCan s (by dsimp [m]; omega))))
      hInd
  have hWit' : ViProof i L (.s0 (.lt .zero s) :: Γ₀)
      (.bEx u' s (.s0 (.eq s (.add (.var u') .one))) :: Δ₀) :=
    .cut (phiAt s) (isSigmaOrPiB_max1_of_sigmaB (hPhiRank s))
      (viStruct (by viMem) (by viMem) hIndS)
      (.impL (.s0 (.lt .zero s)) (.bEx u' s (.s0 (.eq s (.add (.var u') .one))))
        (viStruct (by viMem) (by viMem) (.ax (.s0 (.lt .zero s))))
        (viStruct (by viMem) (by viMem) (.ax (.bEx u' s (.s0 (.eq s (.add (.var u') .one)))))))
  have hu's : numHasNumVar u' s = false := by
    cases hs : numHasNumVar u' s
    · rfl
    · have := numHasNumVar_le_maxVar s u' hs; dsimp [u', m] at *; omega
  have hCanU : toSOCanonSO (fun _ => none) (fun _ => none)
        (.bEx u' s (.s0 (.eq s (.add (.var u') .one)))) =
      toSOCanonSO (fun _ => none) (fun _ => none)
        (.bEx u s (.s0 (.eq s (.add (.var u) .one)))) := by
    dsimp only [toSOCanonSO]
    congr 1
    have huu' : u ≠ u' := by dsimp [u', m]; omega
    have hu'f : soHasFreeNum u' (.s0 (.eq s (.add (.var u) .one))) = false := by
      simp [soHasFreeNum, b0HasFreeNum, numHasNumVar, hu's, huu', Ne.symm huu']
    have hEqCan : toSOCanonSO (pushDBEnv u' (fun _ => none)) (fun _ => none)
          ((SOFormula.s0 (.eq s (.add (.var u) .one))).substNum u (.var u')) =
        toSOCanonSO (pushDBEnv u (fun _ => none)) (fun _ => none)
          (.s0 (.eq s (.add (.var u) .one))) :=
      toSOCanonSO_substNum_pushDB0 u u' huu' _ hu'f
    have hSub : (SOFormula.s0 (.eq s (.add (.var u) .one))).substNum u (.var u') =
        .s0 (.eq (s.substNum u (.var u')) (.add (.var u') .one)) := by
      dsimp only [SOFormula.substNum, SigmaB0Form.substNum]
      rw [b0NoBinders_freshen_eq (.eq s (.add (.var u) .one)) trivial _]
      simp [SigmaB0Form.substNumRaw, NumTerm.substNum]
    have hSs : s.substNum u (.var u') = s := soHasFreeNum_substNumRaw_unused_helper u (.var u') s hus
    rw [hSub, hSs] at hEqCan
    exact hEqCan
  have hRankU : IsSigmaOrPiB (max 1 i) (.bEx u' s (.s0 (.eq s (.add (.var u') .one)))) = true := by
    cases i <;> simp [IsSigmaOrPiB]
  exact viRewriteR _ _ hRankU
    (viStruct (by viMem) (by viMem) (viOfSOCanon _ _ hRankU hCanU)) hWit'

/-- **`Σ^B_i-MAX` in `V^{i+1}` (`vi_succ_proves_sigmaB_i_max`):**
Every bounded `Σ^B_i` formula `φ(y)` (`IsSigmaB i φ = true`) witnessed below `b` attains a
maximum witness `y < b` (`∀ z < b, y < z → ¬ φ[y := z]`) provably in `ViProof (i + 1)`. -/
def vi_succ_proves_sigmaB_i_max {i : Nat} {L : List (Nat × NumTerm)}
    (Γ₀ Δ₀ : List SOFormula) (hΓ₀ : AllSigmaOrPiB (max 1 (i + 1)) Γ₀ = true)
    (hΔ₀ : AllSigmaOrPiB (max 1 (i + 1)) Δ₀ = true)
    (y z : Nat) (b : NumTerm) (φ : SOFormula)
    (hφ : IsSigmaB i φ = true) (hyz : y ≠ z) (hzφ : soHasFreeNum z φ = false)
    (hyb : numHasNumVar y b = false) :
    ViProof (i + 1) L (.bEx y b φ :: Γ₀)
      (.bEx y b (.and φ (.bAll z b (.imp (.s0 (.lt (.var y) (.var z)))
        (.neg (φ.substNum y (.var z)))))) :: Δ₀) := by
  let m := max (lenCtxMaxNumVar L) (max b.maxVar (max (soListMaxNumVar Γ₀)
    (max (soListMaxNumVar Δ₀) (max φ.maxNumVar (max y z))))) + 1
  let y' := m + 1
  let z' := m + 2
  let φy := φ.substNum y (.var y')
  let φz := φ.substNum y (.var z')
  let maxBody : NumTerm → SOFormula := fun t =>
    .and φy (.bAll z' t (.imp (.s0 (.lt (.var y') (.var z'))) (.neg φz)))
  let maxWit : NumTerm → SOFormula := fun t => .bEx y' t (maxBody t)
  let phiAt : NumTerm → SOFormula := fun t => .imp (.bEx y' t φy) (maxWit t)
  let phi := phiAt (.var m)
  have hmax1 : max 1 (i + 1) = i + 1 := by omega
  have hφ_s : IsSigmaB (i + 1) φ = true := isSigmaB_mono (Nat.le_succ i) φ hφ
  have hφ_p : IsPiB (i + 1) φ = true := isSigmaB_to_isPiB_succ hφ
  have hφy_s : IsSigmaB (i + 1) φy = true := by simpa [φy] using hφ_s
  have hφy_p : IsPiB (i + 1) φy = true := by simpa [φy] using hφ_p
  have hφz_p : IsPiB (i + 1) φz = true := by simpa [φz] using hφ_p
  have hPhiRank : ∀ t : NumTerm, IsSigmaB (i + 1) (phiAt t) = true := fun t => by
    simp only [phiAt, maxWit, maxBody, isSigmaB_succ_imp, isPiB_succ_bEx, hφy_p,
      isSigmaB_succ_bEx, isSigmaB_succ_and, hφy_s, isSigmaB_succ_bAll, isPiB_succ_bAll,
      isPiB_succ_imp, isSigmaB_s0, isPiB_s0, isPiB_neg, isSigmaB_neg, hφz_p, Bool.and_self]
  have hPhiSP : ∀ t : NumTerm, IsSigmaOrPiB (max 1 (i + 1)) (phiAt t) = true := fun t => by
    simp [hmax1, IsSigmaOrPiB, hPhiRank t]
  have hφSP : IsSigmaOrPiB (max 1 (i + 1)) φ = true := by simp [hmax1, IsSigmaOrPiB, hφ_s]
  have hφySP : IsSigmaOrPiB (max 1 (i + 1)) φy = true := by simp [hmax1, IsSigmaOrPiB, hφy_s]
  have hm_L : lenCtxMaxNumVar L < m := Nat.lt_succ_of_le (Nat.le_max_left _ _)
  have hm_b : b.maxVar < m :=
    Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have hm_Γ : soListMaxNumVar Γ₀ < m :=
    Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _)
      (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  have hm_Δ : soListMaxNumVar Δ₀ < m :=
    Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _)
      (le_trans (Nat.le_max_right _ _)
        (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
  have hm_φ : φ.maxNumVar < m :=
    Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _)
      (le_trans (Nat.le_max_right _ _)
        (le_trans (Nat.le_max_right _ _)
          (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))
  have hm_yz : max y z < m :=
    Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _)
      (le_trans (Nat.le_max_right _ _)
        (le_trans (Nat.le_max_right _ _)
          (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))
  have hm_y : y < m := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hm_yz
  have hm_z : z < m := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hm_yz
  have hmφ : soHasFreeNum m φ = false := by
    cases hf : soHasFreeNum m φ
    · rfl
    · have := soHasFreeNum_le_max φ m hf; omega
  have hy'φ : soHasFreeNum y' φ = false := by
    cases hf : soHasFreeNum y' φ
    · rfl
    · have := soHasFreeNum_le_max φ y' hf; omega
  have hz'φ : soHasFreeNum z' φ = false := by
    cases hf : soHasFreeNum z' φ
    · rfl
    · have := soHasFreeNum_le_max φ z' hf; omega
  have hmφy : soHasFreeNum m φy = false :=
    soHasFreeNum_substNum_var_unused (by omega) (Or.inr hmφ)
  have hmφz : soHasFreeNum m φz = false :=
    soHasFreeNum_substNum_var_unused (by omega) (Or.inr hmφ)
  have hy'φz : soHasFreeNum y' φz = false :=
    soHasFreeNum_substNum_var_unused (by omega) (Or.inr hy'φ)
  have hPhiCan : ∀ t : NumTerm, t.maxVar ≤ m →
      toSOCanonSO (fun _ => none) (fun _ => none) (phi.substNum m t) =
        toSOCanonSO (fun _ => none) (fun _ => none) (phiAt t) := fun t htm => by
    have hy'm : y' ≠ m := by omega
    have hz'm : z' ≠ m := by omega
    have hy'le : ¬ y' ≤ t.maxVar := by omega
    have hz'le : ¬ z' ≤ t.maxVar := by omega
    have htm_sub : (NumTerm.var m).substNum m t = t := by simp [NumTerm.substNum]
    have hy'mt : (NumTerm.var y').substNum m t = .var y' := by
      simp [NumTerm.substNum, hy'm]
    have hz'mt : (NumTerm.var z').substNum m t = .var z' := by
      simp [NumTerm.substNum, hz'm]
    dsimp only [phi, phiAt, maxWit, maxBody, SOFormula.substNum, SOFormula.substNumRaw]
    simp only [hy'm, hz'm, ↓reduceIte, hy'le, hz'le, htm_sub, hy'mt, hz'mt,
      SigmaB0Form.substNum, NumTerm.substNum, toSOCanonSO]
    rw [b0NoBinders_freshen_eq (.lt (.var y') (.var z')) trivial _]
    simp only [SigmaB0Form.substNumRaw, NumTerm.substNum, hz'm, hy'm, ↓reduceIte]
    rw [toSOCanonSO_substNum_unused φy m t (pushDBEnv y' (fun _ => none)) (fun _ => none) hmφy,
      toSOCanonSO_substNum_unused φz m t (pushDBEnv z' (pushDBEnv y' (fun _ => none)))
        (fun _ => none) hmφz]
  have hAllCan : ∀ (w : Nat) (bound : NumTerm), m < w → w ≠ z' → bound.maxVar ≤ m →
      toSOCanonSO (fun _ => none) (fun _ => none)
        ((SOFormula.bAll z' bound (.imp (.s0 (.lt (.var y') (.var z'))) (.neg φz))).substNum y'
          (.var w)) =
      toSOCanonSO (fun _ => none) (fun _ => none)
        (.bAll z' bound (.imp (.s0 (.lt (.var w) (.var z'))) (.neg φz))) := by
    intro w bound hwm hwz' hbm
    have hby' : numHasNumVar y' bound = false := by
      cases hb : numHasNumVar y' bound
      · rfl
      · have := numHasNumVar_le_maxVar bound y' hb; omega
    rw [toSOCanonSO_substNum_var_loc y' w _ _ _ rfl rfl]
    have hLayer : cSubstSO y' w (toSOCanonSO (fun _ => none) (fun _ => none)
          (.bAll z' bound (.imp (.s0 (.lt (.var y') (.var z'))) (.neg φz)))) =
        SOCanon.bAll (cSubstNum y' w (toSOCanonNum (fun _ => none) (fun _ => none) bound))
          (cSubstSO y' w (toSOCanonSO (pushDBEnv z' (fun _ => none)) (fun _ => none)
            (.imp (.s0 (.lt (.var y') (.var z'))) (.neg φz)))) := rfl
    rw [hLayer, cSubstNum_unused y' w bound _ _ (Or.inr hby')]
    congr 1
    have hpy' : pushDBEnv z' (fun _ => none) y' = none := by simp [pushDBEnv, show y' ≠ z' by omega]
    have hpw : pushDBEnv z' (fun _ => none) w = none := by simp [pushDBEnv, hwz']
    rw [← toSOCanonSO_substNum_var_loc y' w
      (.imp (.s0 (.lt (.var y') (.var z'))) (.neg φz)) (pushDBEnv z' (fun _ => none))
      (fun _ => none) hpy' hpw]
    dsimp only [SOFormula.substNum, SOFormula.substNumRaw, SigmaB0Form.substNum]
    rw [b0NoBinders_freshen_eq (.lt (.var y') (.var z')) trivial _]
    simp only [SigmaB0Form.substNumRaw, NumTerm.substNum, show z' ≠ y' by omega, ↓reduceIte,
      toSOCanonSO]
    rw [toSOCanonSO_substNum_unused φz y' (.var w) (pushDBEnv z' (fun _ => none))
      (fun _ => none) hy'φz]
  -- Helper proving `Γ_cur ⊢ maxWit (m + 1) :: Δ₀` when `φ[y := m]` holds in `Γ_cur`.
  have maxAtM : ∀ (Γc : List SOFormula),
      AllSigmaOrPiB (max 1 (i + 1)) Γc = true →
      φy.substNum y' (.var m) ∈ Γc →
      ViProof (i + 1) L Γc (maxWit (.add (.var m) .one) :: Δ₀) := by
    intro Γc hΓc hφm
    have hm_le_z' : ¬ z' ≤ (NumTerm.var m).maxVar := by dsimp [NumTerm.maxVar]; omega
    have hz'y' : z' ≠ y' := by omega
    have hBodyM : (maxBody (.add (.var m) .one)).substNum y' (.var m) =
        .and (φy.substNum y' (.var m)) (.bAll z' (.add (.var m) .one)
          (.imp (.s0 (.lt (.var m) (.var z'))) (.neg (φz.substNum y' (.var m))))) := by
      dsimp only [maxBody, SOFormula.substNum, SOFormula.substNumRaw]
      simp only [hz'y', ↓reduceIte, hm_le_z', SigmaB0Form.substNum]
      rw [b0NoBinders_freshen_eq (.lt (.var y') (.var z')) trivial _]
      simp [hz'y', NumTerm.substNum, SigmaB0Form.substNumRaw]
    have hBodyM_lt : ViProof (i + 1) L Γc
        (((maxBody (.add (.var m) .one)).substNum y' (.var m)) :: Δ₀) := by
      rw [hBodyM]
      refine .andR _ _
        (viStruct (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact hφm)
          (by viMem) (.ax (φy.substNum y' (.var m)))) ?_
      let w := max (lenCtxMaxNumVar L)
        (max (soListMaxNumVar Γc)
        (max (soListMaxNumVar Δ₀) (max (NumTerm.add (.var m) .one).maxVar
          (SOFormula.imp (.s0 (.lt (.var m) (.var z')))
            (.neg (φz.substNum y' (.var m)))).maxNumVar))) + 1
      refine .bAllR z' w (.add (.var m) .one) _ hΓc hΔ₀
        ⟨fun p hp => Nat.lt_of_le_of_lt (lenCtxMaxNumVar_mem hp)
          (Nat.lt_succ_of_le (Nat.le_max_left _ _)),
         Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _)
           (le_trans (Nat.le_max_right _ _)
             (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))),
         Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _)
           (le_trans (Nat.le_max_right _ _)
             (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))),
         fun γ hγ => Nat.lt_of_le_of_lt (soListMaxNumVar_mem hγ)
           (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))),
         fun δ hδ => Nat.lt_of_le_of_lt (soListMaxNumVar_mem hδ)
           (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _)
             (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))⟩
        ?_
      have hImpM : (SOFormula.imp (.s0 (.lt (.var m) (.var z')))
          (.neg (φz.substNum y' (.var m)))).substNum z' (.var w) =
          .imp (.s0 (.lt (.var m) (.var w)))
            (.neg ((φz.substNum y' (.var m)).substNum z' (.var w))) := by
        dsimp only [SOFormula.substNum, SOFormula.substNumRaw, SigmaB0Form.substNum]
        rw [b0NoBinders_freshen_eq (.lt (.var m) (.var z')) trivial _]
        simp [SigmaB0Form.substNumRaw, NumTerm.substNum, show m ≠ z' by omega]
      rw [hImpM]
      exact .impR _ _ (viArithBot2 (.lt (.var w) (.add (.var m) .one)) (.lt (.var m) (.var w))
        rfl rfl (fun ρ L' h1 h2 => by dsimp only [satArithAtomP, NumTerm.evalLen] at h1 h2; omega)
        (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
    exact viCut1 (.s0 (.lt (.var m) (.add (.var m) .one))) (by simp [hmax1, IsSigmaOrPiB])
      (viArithValid [.lt (.var m) (.add (.var m) .one)]
        (fun c hc => by rcases List.mem_singleton.mp hc with rfl; rfl)
        (fun ρ L' => ⟨_, List.mem_cons_self, by simp [satArithAtom, NumTerm.evalLen]⟩)
        (fun c hc => by rcases List.mem_singleton.mp hc with rfl; exact List.mem_cons_self))
      (.bExR y' (.add (.var m) .one) (.var m) _ hBodyM_lt)
  have hBase : ViProof (i + 1) L Γ₀ (phi.substNum m .zero :: Δ₀) := by
    let ΔB := maxWit .zero :: Δ₀
    have hΔB : AllSigmaOrPiB (max 1 (i + 1)) ΔB = true :=
      allSigmaOrPiB_cons (by simp [hmax1, IsSigmaOrPiB, maxWit, maxBody, hφy_s, hφz_p]) hΔ₀
    let u₀ := max (lenCtxMaxNumVar L) (max (soListMaxNumVar Γ₀)
      (max (soListMaxNumVar ΔB) φy.maxNumVar)) + 1
    have h0 : ViProof (i + 1) L Γ₀ (phiAt .zero :: Δ₀) := by
      refine .impR _ _ ?_
      change ViProof (i + 1) L (.bEx y' .zero φy :: Γ₀) ΔB
      refine .bExL y' u₀ .zero φy hΓ₀ hΔB
        ⟨fun p hp => Nat.lt_of_le_of_lt (lenCtxMaxNumVar_mem hp)
          (Nat.lt_succ_of_le (Nat.le_max_left _ _)),
         Nat.lt_succ_of_le (Nat.zero_le _),
         Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _)
           (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))),
         fun γ hγ => Nat.lt_of_le_of_lt (soListMaxNumVar_mem hγ)
           (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))),
         fun δ hδ => Nat.lt_of_le_of_lt (soListMaxNumVar_mem hδ)
           (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _)
             (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))⟩
        ?_
      exact viArithBot1 (.lt (.var u₀) .zero) rfl
        (fun ρ L' h => by dsimp only [satArithAtomP, NumTerm.evalLen] at h; omega)
    exact viRewriteR (phiAt .zero) (phi.substNum m .zero) (hPhiSP .zero)
      (viStruct (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
        (fun _ h => h) (viOfSOCanon _ _ (hPhiSP .zero)
        (hPhiCan .zero (by dsimp [NumTerm.maxVar]; omega)).symm)) h0
  have hStep : ViProof (i + 1) L (.s0 (.lt (.var m) b) :: phi :: Γ₀)
      (phi.substNum m (.add (.var m) .one) :: Δ₀) := by
    let ΓS := .s0 (.lt (.var m) b) :: phi :: Γ₀
    have hΓS : AllSigmaOrPiB (max 1 (i + 1)) ΓS = true :=
      allSigmaOrPiB_cons (by simp [hmax1, IsSigmaOrPiB]) (allSigmaOrPiB_cons (hPhiSP (.var m)) hΓ₀)
    let ΔW := maxWit (.add (.var m) .one) :: Δ₀
    have hΔW : AllSigmaOrPiB (max 1 (i + 1)) ΔW = true :=
      allSigmaOrPiB_cons (by simp [hmax1, IsSigmaOrPiB, maxWit, maxBody, hφy_s, hφz_p]) hΔ₀
    have h1 : ViProof (i + 1) L ΓS (phiAt (.add (.var m) .one) :: Δ₀) := by
      refine .impR _ _ ?_
      let u := max (lenCtxMaxNumVar L) (max (NumTerm.add (.var m) .one).maxVar (max φy.maxNumVar
        (max (soListMaxNumVar ΓS) (max (soListMaxNumVar ΔW) (max φz.maxNumVar (m + 5)))))) + 1
      have hu_m : m + 5 < u :=
        Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _)
          (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _)
            (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _)
              (Nat.le_max_right _ _))))))
      change ViProof (i + 1) L (.bEx y' (.add (.var m) .one) φy :: ΓS) ΔW
      refine .bExL y' u (.add (.var m) .one) φy hΓS hΔW
        ⟨fun p hp => Nat.lt_of_le_of_lt (lenCtxMaxNumVar_mem hp)
          (Nat.lt_succ_of_le (Nat.le_max_left _ _)),
         Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)),
         Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _)
           (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))),
         fun γ hγ => Nat.lt_of_le_of_lt (soListMaxNumVar_mem hγ)
           (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _)
             (le_trans (Nat.le_max_right _ _)
               (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))),
         fun δ hδ => Nat.lt_of_le_of_lt (soListMaxNumVar_mem hδ)
           (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _)
             (le_trans (Nat.le_max_right _ _)
               (le_trans (Nat.le_max_right _ _)
                 (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))))⟩
        ?_
      let ΓU := .s0 (.lt (.var u) (.add (.var m) .one)) :: φy.substNum y' (.var u) :: ΓS
      have hΓU : AllSigmaOrPiB (max 1 (i + 1)) ΓU = true :=
        allSigmaOrPiB_cons (by simp [hmax1, IsSigmaOrPiB]) (allSigmaOrPiB_cons (by simpa using hφySP) hΓS)
      refine viSplitLtSucc (.var u) (.var m) List.mem_cons_self ?_ ?_
      · -- Branch `u < m`: extract `maxWit (.var m)` from `phi` and case-split on `φ[y := m]`.
        have hExM : ViProof (i + 1) L (.s0 (.lt (.var u) (.var m)) :: ΓU) [.bEx y' (.var m) φy] :=
          .bExR y' (.var m) (.var u) φy
            (viStruct (fun _ h => by
              rcases List.mem_singleton.mp h with rfl
              exact List.mem_cons_of_mem _ List.mem_cons_self)
              (fun _ h => h) (.ax (φy.substNum y' (.var u))))
        have hWitM : ViProof (i + 1) L (.s0 (.lt (.var u) (.var m)) :: ΓU) [maxWit (.var m)] :=
          viStructL (fun _ h => by
            rcases List.mem_cons.mp h with rfl | h
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            · exact h)
            (.impL (.bEx y' (.var m) φy) (maxWit (.var m))
              (viStructR (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self) hExM)
              (viStruct (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
                (fun _ h => h) (.ax (maxWit (.var m)))))
        refine viCut1 (maxWit (.var m)) (by simp [hmax1, IsSigmaOrPiB, maxWit, maxBody, hφy_s, hφz_p])
          hWitM ?_
        let ΓW := .s0 (.lt (.var u) (.var m)) :: ΓU
        have hΓW : AllSigmaOrPiB (max 1 (i + 1)) ΓW = true :=
          allSigmaOrPiB_cons (by simp [hmax1, IsSigmaOrPiB]) hΓU
        let v := max (lenCtxMaxNumVar L) (max (NumTerm.var m).maxVar
          (max (maxBody (.var m)).maxNumVar (max (soListMaxNumVar ΓW)
            (max (soListMaxNumVar ΔW) (max u (m + 5)))))) + 1
        have hv_um : max u (m + 5) < v :=
          Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _)
            (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _)
              (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))
        have hv_u : u < v := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hv_um
        have hv_m5 : m + 5 < v := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hv_um
        change ViProof (i + 1) L (.bEx y' (.var m) (maxBody (.var m)) :: ΓW) ΔW
        refine .bExL y' v (.var m) (maxBody (.var m)) hΓW hΔW
          ⟨fun p hp => Nat.lt_of_le_of_lt (lenCtxMaxNumVar_mem hp)
            (Nat.lt_succ_of_le (Nat.le_max_left _ _)),
           Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)),
           Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _)
             (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))),
           fun γ hγ => Nat.lt_of_le_of_lt (soListMaxNumVar_mem hγ)
             (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _)
               (le_trans (Nat.le_max_right _ _)
                 (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))),
           fun δ hδ => Nat.lt_of_le_of_lt (soListMaxNumVar_mem hδ)
             (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _)
               (le_trans (Nat.le_max_right _ _)
                 (le_trans (Nat.le_max_right _ _)
                   (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))))⟩
          ?_
        have hAndSplit : (maxBody (.var m)).substNum y' (.var v) =
            .and (φy.substNum y' (.var v))
              ((SOFormula.bAll z' (.var m)
                (.imp (.s0 (.lt (.var y') (.var z'))) (.neg φz))).substNum y' (.var v)) := rfl
        rw [hAndSplit]
        refine viSwapL (.andL _ _ ?_)
        let allV_raw := (SOFormula.bAll z' (.var m)
          (.imp (.s0 (.lt (.var y') (.var z'))) (.neg φz))).substNum y' (.var v)
        let allV : SOFormula :=
          .bAll z' (.var m) (.imp (.s0 (.lt (.var v) (.var z'))) (.neg φz))
        have hallV_sp : IsSigmaOrPiB (max 1 (i + 1)) allV_raw = true := by
          simp [hmax1, allV_raw, IsSigmaOrPiB, hφz_p]
        have hAllV_eq : ViProof (i + 1) L (allV_raw :: []) [allV] :=
          viOfSOCanon allV_raw allV hallV_sp
            (hAllCan v (.var m) (by omega) (by omega) le_rfl)
        refine viCut1 allV (by simp [hmax1, allV, IsSigmaOrPiB, hφz_p])
          (viStructL (fun _ h => by
            rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_of_mem _ List.mem_cons_self)
            hAllV_eq) ?_
        let ΓV := allV :: φy.substNum y' (.var v) :: allV_raw ::
          .s0 (.lt (.var v) (.var m)) :: ΓW
        have hΓV : AllSigmaOrPiB (max 1 (i + 1)) ΓV = true :=
          allSigmaOrPiB_cons (by simp [hmax1, allV, IsSigmaOrPiB, hφz_p])
            (allSigmaOrPiB_cons (by simpa using hφySP)
              (allSigmaOrPiB_cons hallV_sp
                (allSigmaOrPiB_cons (by simp [hmax1, IsSigmaOrPiB]) hΓW)))
        refine viCut1 (.or (φy.substNum y' (.var m)) (.neg (φy.substNum y' (.var m))))
          (by simp [hmax1, IsSigmaOrPiB, hφy_s, hφy_p])
          (viStruct (fun _ h => by cases h) (fun _ h => by
            rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
            (.orR (φy.substNum y' (.var m)) (.neg (φy.substNum y' (.var m)))
              (viPropEM [] [] (φy.substNum y' (.var m)))))
          (.orL (φy.substNum y' (.var m)) (.neg (φy.substNum y' (.var m)))
            (maxAtM (φy.substNum y' (.var m) :: ΓV)
              (allSigmaOrPiB_cons (by simpa using hφySP) hΓV) List.mem_cons_self)
            ?_)
        -- Negative subbranch `¬ φ[y := m]`: keep witness `v`.
        let ΓNeg := .neg (φy.substNum y' (.var m)) :: ΓV
        have hΓNeg : AllSigmaOrPiB (max 1 (i + 1)) ΓNeg = true :=
          allSigmaOrPiB_cons (by simp [hmax1, IsSigmaOrPiB, hφy_p]) hΓV
        have hLtSucc : ViProof (i + 1) L ΓNeg [.s0 (.lt (.var v) (.add (.var m) .one))] :=
          viArith1 (.lt (.var v) (.var m)) (.lt (.var v) (.add (.var m) .one)) rfl rfl
            (fun ρ L' h => by dsimp only [satArithAtomP, NumTerm.evalLen] at h ⊢; omega)
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self))))
            List.mem_cons_self
        refine viCut1 (.s0 (.lt (.var v) (.add (.var m) .one))) (by simp [hmax1, IsSigmaOrPiB])
          (viStructR (fun _ h => h) hLtSucc) ?_
        refine .bExR y' (.add (.var m) .one) (.var v) (maxBody (.add (.var m) .one)) ?_
        have hAndV : (maxBody (.add (.var m) .one)).substNum y' (.var v) =
            .and (φy.substNum y' (.var v))
              ((SOFormula.bAll z' (.add (.var m) .one)
                (.imp (.s0 (.lt (.var y') (.var z'))) (.neg φz))).substNum y' (.var v)) := rfl
        rw [hAndV]
        refine .andR _ _ (viStruct (fun _ h => by
          rcases List.mem_singleton.mp h with rfl
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
          (.ax (φy.substNum y' (.var v)))) ?_
        let allV1 : SOFormula :=
          .bAll z' (.add (.var m) .one) (.imp (.s0 (.lt (.var v) (.var z'))) (.neg φz))
        have hallV1_sp : IsSigmaOrPiB (max 1 (i + 1)) allV1 = true := by
          simp [hmax1, allV1, IsSigmaOrPiB, hφz_p]
        refine viRewriteR allV1 _ hallV1_sp
          (viStruct (fun _ h => by
            rcases List.mem_cons.mp h with rfl | h
            · exact List.mem_cons_self
            · cases h)
            (fun _ h => h) (viOfSOCanon allV1 _ hallV1_sp
            (hAllCan v (.add (.var m) .one) (by omega) (by omega)
              (by dsimp [NumTerm.maxVar]; exact Nat.max_le.mpr ⟨le_rfl, Nat.zero_le _⟩)).symm)) ?_
        let q := max (lenCtxMaxNumVar L) (max (soListMaxNumVar ΓNeg) (max (soListMaxNumVar Δ₀)
          (max (NumTerm.add (.var m) .one).maxVar (max v (max z' φz.maxNumVar))))) + 1
        have hq_tail : max v (max z' φz.maxNumVar) < q :=
          Nat.lt_succ_of_le (le_trans (Nat.le_max_right _ _)
            (le_trans (Nat.le_max_right _ _)
              (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
        have hq_v : v < q := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hq_tail
        have hq_z'φ : max z' φz.maxNumVar < q := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hq_tail
        have hq_z' : z' < q := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hq_z'φ
        have hq_φz : φz.maxNumVar < q := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hq_z'φ
        have hImpB_lt : (SOFormula.imp (.s0 (.lt (.var v) (.var z'))) (.neg φz)).maxNumVar < q := by
          dsimp [SOFormula.maxNumVar, SigmaB0Form.maxVar, NumTerm.maxVar]
          exact max_lt (max_lt hq_v hq_z') hq_φz
        change ViProof (i + 1) L ΓNeg (allV1 :: Δ₀)
        refine .bAllR z' q (.add (.var m) .one) _ hΓNeg hΔ₀
          ⟨fun p hp => Nat.lt_of_le_of_lt (lenCtxMaxNumVar_mem hp)
            (Nat.lt_succ_of_le (Nat.le_max_left _ _)),
           Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _)
             (le_trans (Nat.le_max_right _ _)
               (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))),
           hImpB_lt,
           fun γ hγ => Nat.lt_of_le_of_lt (soListMaxNumVar_mem hγ)
             (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))),
           fun δ hδ => Nat.lt_of_le_of_lt (soListMaxNumVar_mem hδ)
             (Nat.lt_succ_of_le (le_trans (Nat.le_max_left _ _)
               (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))⟩
          ?_
        have hImpQ : (SOFormula.imp (.s0 (.lt (.var v) (.var z'))) (.neg φz)).substNum z' (.var q) =
            .imp (.s0 (.lt (.var v) (.var q))) (.neg (φz.substNum z' (.var q))) := by
          dsimp only [SOFormula.substNum, SOFormula.substNumRaw, SigmaB0Form.substNum]
          rw [b0NoBinders_freshen_eq (.lt (.var v) (.var z')) trivial _]
          simp [SigmaB0Form.substNumRaw, NumTerm.substNum, show v ≠ z' by omega]
        rw [hImpQ]
        refine .impR _ _ ?_
        refine viSplitLtSucc (.var q) (.var m) (List.mem_cons_of_mem _ List.mem_cons_self) ?_ ?_
        · -- `q < m`: use `allV` (`∀ z' < m, ...`).
          have hImpQM : (SOFormula.imp (.s0 (.lt (.var v) (.var z'))) (.neg φz)).substNum z'
              (.var q) = .imp (.s0 (.lt (.var v) (.var q))) (.neg (φz.substNum z' (.var q))) :=
            hImpQ
          refine viStructL (fun _ h => by
            rcases List.mem_cons.mp h with rfl | h
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp h with rfl | h
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ List.mem_cons_self)))
              · exact List.mem_cons_of_mem _ h)
            (.bAllL z' (.var m) (.var q) (.imp (.s0 (.lt (.var v) (.var z'))) (.neg φz)) ?_)
          rw [hImpQM]
          exact .impL _ _
            (viStruct (fun _ h => by
              rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
              (fun _ h => by
                rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
              (.ax (.s0 (.lt (.var v) (.var q)))))
            (viStruct (fun _ h => by
              rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
              (fun _ h => by
                rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
              (.ax (.neg (φz.substNum z' (.var q)))))
        · -- `q = m`: transport `¬ φy[y' := m]` via `vi_eq_var_congr_pair m q`.
          let ΓE := .s0 (.eq (.var q) (.var m)) ::
            .s0 (.lt (.var v) (.var q)) :: .s0 (.lt (.var q) (.add (.var m) .one)) :: ΓNeg
          have hΓE : AllSigmaOrPiB (max 1 (i + 1)) ΓE = true :=
            allSigmaOrPiB_cons (by simp [hmax1, IsSigmaOrPiB])
              (allSigmaOrPiB_cons (by simp [hmax1, IsSigmaOrPiB])
                (allSigmaOrPiB_cons (by simp [hmax1, IsSigmaOrPiB]) hΓNeg))
          have hChain1 : ViProof (i + 1) L [φz.substNum z' (.var q)] [φy.substNum y' (.var q)] := by
            have h1 := (vi_substNum_var_chain_pair (L := L) [] y z' q φ hφSP hz'φ).1
            have h2 := (vi_substNum_var_chain_pair (L := L) [] y y' q φ hφSP hy'φ).2
            exact viCut1 (φ.substNum y (.var q)) (by simpa using hφSP) h1
              (viStructL (fun _ h => by
                rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self) h2)
          have hChain2 : ViProof (i + 1) L [φy.substNum y' (.var q)]
              [(φy.substNum y' (.var m)).substNum m (.var q)] :=
            (vi_substNum_var_chain_pair (L := L) [] y' m q φy (by simpa using hφySP)
              (by simpa [φy] using hmφy)).2
          have hEqQ : ViProof (i + 1) L ΓE [.s0 (.eq (.var m) (.var q))] :=
            viArith1 (.eq (.var q) (.var m)) (.eq (.var m) (.var q)) rfl rfl
              (fun ρ L' h => by dsimp only [satArithAtomP, NumTerm.evalLen] at h ⊢; omega)
              List.mem_cons_self List.mem_cons_self
          have hC := (vi_eq_var_congr_pair m q ΓE hΓE hEqQ (φy.substNum y' (.var m))
            (by simpa using hφySP)).2
          have hContra : ViProof (i + 1) L (φy.substNum y' (.var m) :: ΓE) Δ₀ :=
            viStruct (fun _ h => by
              rcases List.mem_cons.mp h with rfl | h
              · exact List.mem_cons_self
              · rcases List.mem_singleton.mp h with rfl
                exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ List.mem_cons_self))))
              (fun _ h => h)
              (viNotContra (φy.substNum y' (.var m)))
          have hMid1 : ViProof (i + 1) L (φz.substNum z' (.var q) :: ΓE)
              [(φy.substNum y' (.var m)).substNum m (.var q)] :=
            viCut1 (φy.substNum y' (.var q)) (by simpa using hφySP)
              (viStructL (fun _ h => by
                rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self) hChain1)
              (viStructL (fun _ h => by
                rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self) hChain2)
          have hMid2 : ViProof (i + 1) L (φz.substNum z' (.var q) :: ΓE) [φy.substNum y' (.var m)] :=
            viCut1 ((φy.substNum y' (.var m)).substNum m (.var q)) (by simpa using hφySP)
              hMid1 (viStructL (fun _ h => by
                rcases List.mem_cons.mp h with rfl | h
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) hC)
          exact .negR (φz.substNum z' (.var q))
            (viCut1 (φy.substNum y' (.var m)) (by simpa using hφySP) hMid2
              (viStructL (fun _ h => by
                rcases List.mem_cons.mp h with rfl | h
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) hContra))
      · -- Branch `u = m`: transport `φ[y' := u]` to `φ[y' := m]` and apply `maxAtM`.
        let ΓEq := .s0 (.eq (.var u) (.var m)) :: ΓU
        have hΓEq : AllSigmaOrPiB (max 1 (i + 1)) ΓEq = true :=
          allSigmaOrPiB_cons (by simp [hmax1, IsSigmaOrPiB]) hΓU
        have hu_φy : soHasFreeNum u φy = false := by
          cases hf : soHasFreeNum u φy
          · rfl
          · rcases soHasFreeNum_substNum_var_loc y y' φ u hf with heq | ⟨_, hv⟩
            · omega
            · have := soHasFreeNum_le_max φ u hv; omega
        have hUm : ViProof (i + 1) L ΓEq [φy.substNum y' (.var m)] :=
          viCut1 ((φy.substNum y' (.var u)).substNum u (.var m)) (by simpa using hφySP)
            (viStructL (fun _ h => by
              rcases List.mem_cons.mp h with rfl | h
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
              · exact h)
              ((vi_eq_var_congr_pair u m ΓEq hΓEq
                (viStruct (fun _ h => by
                  rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
                  (fun _ h => h) (.ax (.s0 (.eq (.var u) (.var m)))))
                (φy.substNum y' (.var u)) (by simpa using hφySP)).1))
            (viStructL (fun _ h => by
              rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
              (vi_substNum_var_chain_pair (L := L) [] y' u m φy hφySP hu_φy).1)
        exact viCut1 (φy.substNum y' (.var m)) (by simpa using hφySP) hUm
          (maxAtM (φy.substNum y' (.var m) :: ΓEq)
            (allSigmaOrPiB_cons (by simpa using hφySP) hΓEq) List.mem_cons_self)
    exact viRewriteR (phiAt (.add (.var m) .one)) (phi.substNum m (.add (.var m) .one))
      (hPhiSP (.add (.var m) .one))
      (viStruct (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
        (fun _ h => h) (viOfSOCanon _ _ (hPhiSP (.add (.var m) .one))
        (hPhiCan (.add (.var m) .one)
          (by dsimp [NumTerm.maxVar]; exact Nat.max_le.mpr ⟨le_rfl, Nat.zero_le _⟩)).symm)) h1
  have hInd : ViProof (i + 1) L Γ₀ (phi.substNum m b :: Δ₀) :=
    .ind m b phi (hPhiRank (.var m)) hΓ₀ hΔ₀
      ⟨fun p hp => Nat.lt_of_le_of_lt (lenCtxMaxNumVar_mem hp) hm_L,
       hm_b,
       fun γ hγ => Nat.lt_of_le_of_lt (soListMaxNumVar_mem hγ) hm_Γ,
       fun δ hδ => Nat.lt_of_le_of_lt (soListMaxNumVar_mem hδ) hm_Δ⟩
      hBase hStep
  have hIndB : ViProof (i + 1) L Γ₀ (phiAt b :: Δ₀) :=
    viRewriteR (phi.substNum m b) (phiAt b) (by simpa using hPhiSP (.var m))
      (viStruct (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
        (fun _ h => h)
        (viOfSOCanon _ _ (by simpa using hPhiSP (.var m)) (hPhiCan b (Nat.le_of_lt hm_b))))
      hInd
  have hAntCan : toSOCanonSO (fun _ => none) (fun _ => none) (.bEx y b φ) =
      toSOCanonSO (fun _ => none) (fun _ => none) (.bEx y' b φy) := by
    dsimp only [toSOCanonSO]; congr 1
    exact (toSOCanonSO_substNum_pushDB0 y y' (by omega) φ hy'φ).symm
  have hConCan : toSOCanonSO (fun _ => none) (fun _ => none) (maxWit b) =
      toSOCanonSO (fun _ => none) (fun _ => none)
        (.bEx y b (.and φ (.bAll z b (.imp (.s0 (.lt (.var y) (.var z)))
          (.neg (φ.substNum y (.var z))))))) := by
    have hy'b : numHasNumVar y' b = false := by
      cases hb : numHasNumVar y' b
      · rfl
      · have := numHasNumVar_le_maxVar b y' hb; omega
    have hbEq : toSOCanonNum (pushDBEnv y' (fun _ => none)) (fun _ => none) b =
        toSOCanonNum (pushDBEnv y (fun _ => none)) (fun _ => none) b :=
      toSOCanonNum_congr_envN b _ _ _ fun v hv => by
        have hvy' : v ≠ y' := by intro heq; subst heq; rw [hv] at hy'b; cases hy'b
        have hvy : v ≠ y := by intro heq; subst heq; rw [hv] at hyb; cases hyb
        simp [pushDBEnv, hvy', hvy]
    have hltEq : toSOCanonB0 (pushDBEnv z' (pushDBEnv y' (fun _ => none))) (fun _ => none)
          (.lt (.var y') (.var z')) =
        toSOCanonB0 (pushDBEnv z (pushDBEnv y (fun _ => none))) (fun _ => none)
          (.lt (.var y) (.var z)) := by
      simp [toSOCanonB0, toSOCanonNum, pushDBEnv, show y' ≠ z' by omega, hyz]
    dsimp only [maxWit, maxBody, toSOCanonSO]
    rw [toSOCanonSO_substNum_pushDB0 y y' (by omega) φ hy'φ, hbEq, hltEq]
    refine congrArg (SOCanon.bEx _) (congrArg (SOCanon.and _)
      (congrArg (SOCanon.bAll _) (congrArg (SOCanon.imp _) (congrArg SOCanon.neg ?_))))
    have hDrop1 : toSOCanonSO (pushDBEnv z' (pushDBEnv y' (fun _ => none))) (fun _ => none) φz =
        toSOCanonSO (pushDBEnv z' (fun _ => none)) (fun _ => none) φz :=
      toSOCanonSO_congr_free φz _ _ _ _ (fun v hv => by
        have hvy' : v ≠ y' := by intro heq; subst heq; rw [hv] at hy'φz; cases hy'φz
        by_cases hvz' : v = z' <;> simp [pushDBEnv, hvz', hvy']) (fun _ _ => rfl)
    have hy_φz : soHasFreeNum y (φ.substNum y (.var z)) = false :=
      soHasFreeNum_substNum_var_unused hyz (Or.inl rfl)
    have hDrop2 : toSOCanonSO (pushDBEnv z (pushDBEnv y (fun _ => none))) (fun _ => none)
          (φ.substNum y (.var z)) =
        toSOCanonSO (pushDBEnv z (fun _ => none)) (fun _ => none) (φ.substNum y (.var z)) :=
      toSOCanonSO_congr_free (φ.substNum y (.var z)) _ _ _ _ (fun v hv => by
        have hvy : v ≠ y := by intro heq; subst heq; rw [hv] at hy_φz; cases hy_φz
        by_cases hvz : v = z <;> simp [pushDBEnv, hvz, hvy]) (fun _ _ => rfl)
    rw [hDrop1, hDrop2, toSOCanonSO_substNum_pushDB0 y z' (by omega) φ hz'φ,
      toSOCanonSO_substNum_pushDB0 y z hyz φ hzφ]
  have hAntSP : IsSigmaOrPiB (max 1 (i + 1)) (.bEx y b φ) = true := by
    simp [hmax1, IsSigmaOrPiB, hφ_s]
  have hMaxWitSP : IsSigmaOrPiB (max 1 (i + 1)) (maxWit b) = true := by
    simp [hmax1, IsSigmaOrPiB, maxWit, maxBody, hφy_s, hφz_p]
  refine .cut (phiAt b) (hPhiSP b)
    (viStruct (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) hIndB) ?_
  refine .impL (.bEx y' b φy) (maxWit b) ?_ ?_
  · exact viStruct (fun _ h => by
      rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
      (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
      (viOfSOCanon _ _ hAntSP hAntCan)
  · exact viStruct (fun _ h => by
      rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
      (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
      (viOfSOCanon _ _ hMaxWitSP hConCan)

end ViSuccDerivations
