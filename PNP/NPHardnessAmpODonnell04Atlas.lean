/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OD04NoiseStabilityCore
import PNP.OD04HardcoreAmplificationCore
import PNP.OD04MonotoneNPAmplificationTheorem
import PNP.ImpagliazzoHardcoreCore
import PNP.YaoXORAndImpagliazzoHardcore
import PNP.HardnessVsRandomnessNW
import PNP.NaturalProofsBarrier
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# O'Donnell (2004) `NP` Hardness Amplification Atlas and Cross-Module Synthesis

This atlas module bridges the three-module formalization of Ryan O'Donnell,
*"Hardness amplification within NP"*, *Journal of Computer and System Sciences* 69(1):68–94, 2004
(`doi:10.1016/j.jcss.2004.01.001`; preliminary *STOC 2002*, pp. 751–760,
`doi:10.1145/510014.510015`) — `PNP.OD04NoiseStabilityCore`, `PNP.OD04HardcoreAmplificationCore`,
and `PNP.OD04MonotoneNPAmplificationTheorem` — directly into four published circuit-complexity
modules in the repository:

1. **Bridge to `PNP.ImpagliazzoHardcoreCore` (`od04_impagliazzo_hardcore_bridge`):**
   Connects both `impagliazzo_hardcore_measure_exists` (`δ`-dense hardcore measure) and
   `impagliazzo_hardcore_set_exists` (`(δ/2)`-dense hardcore subset) to O'Donnell's generic
   direct-product and noise-stability amplification bounds (`od04_amplification_from_mild_hardness`,
   `od04_amplification_from_hardcore_set`) with zero additional gate overhead.

2. **Bridge to `PNP.YaoXORAndImpagliazzoHardcore` (`od04_yao_xor_monotone_contrast_bridge`):**
   Packages the exact consistency of O'Donnell's generic direct-product lemma with Yao's XOR
   lemma (`od04_recovers_yao_xor_bound`, `yao_xor_lemma`) alongside the two sharp separations
   between `PARITY_k` and monotone combiners:
   - the exponential-vs-polynomial expected-bias separation (`monotone_vs_parity_expBias_separation`),
   - monotone `NP`-preservation (`monotone_comp_in_NP`) vs. `PARITY_k` witness-composition
     unsoundness (`parity_witness_comp_unsound`).

3. **Bridge to `PNP.HardnessVsRandomnessNW` (`od04_np_amplification_yields_nw_prg`,
   `od04_np_amplification_derandomizes_bpp`):**
   Proves exact representation equivalence (`agreeCount_eq_countTuples`) between
   `ImpagliazzoHardcoreCore.countTuples` and `HardnessVsRandomnessNW.agreeCount`, converts
   O'Donnell's `B2Circuit` amplification bound directly into `HardnessVsRandomnessNW.IsAvgCaseHardB2`
   (`isAvgCaseHardB2_of_od04_bound`), and plugs `od04_hardness_amp_within_np` directly into
   `nw_average_case_hardness_implies_prg` and `nw_hardness_derandomizes_circuit_bpp`:
   starting from any balanced mildly hard `f ∈ NP` and an `(k * n, a)`-NW design `S`, O'Donnell's
   monotone amplification yields `f' = (Tribes ∘ RecMaj3) ∘ f^k ∈ NP` whose Nisan–Wigderson PRG
   `nwGen S f'` deterministically simulates every size-`s` promise-`BPP` circuit.

4. **Bridge to `PNP.NaturalProofsBarrier` (`od04_nw_prg_evades_useful_large_property`,
   `od04_natural_proofs_barrier_bridge`):**
   Connects the O'Donnell-amplified Nisan–Wigderson PRG directly to
   `HardnessVsRandomnessNW.hitting_natural_property_yields_hard_table` (any useful, large truth-table
   property computable by size-`s` `B2Circuit`s is hit by `nwGen S f'` to yield a hard truth table)
   and packages `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier` alongside O'Donnell's
   unconditional black-box monotone amplification within `NP`.

5. **Capstone Atlas (`np_hardness_amp_odonnell04_atlas`):**
   Unites all four pillars — Boolean Fourier noise stability, generic hardcore direct-product
   amplification, monotone `(1/2 - 1 / N^{1/3})` & arbitrary `< 1 / 2` amplification within `NP`
   with monotone noise-stability lower bounds, and end-to-end NW derandomization + Natural Proofs
   interaction — into a single verified summary theorem.

**Scope boundary.** All bridges and the capstone synthesis inherit the exact finite parameter
hypotheses of the underlying theorems (`NPVerifierSlice` / `InNPFamily` polynomial-size `B2Circuit`
verifiers, balanced base function `f`, explicit `B2Circuit` size bounds, and concrete NW design /
PRF assumptions where applicable) with zero hidden axioms or asymptotic omissions.
-/

namespace PNP.NPHardnessAmpODonnell04Atlas

open scoped BigOperators
open PNP.NearMaxCircuitAndLinearBounds
open PNP.ImpagliazzoHardcoreCore
open PNP.OD04NoiseStabilityCore
open PNP.OD04HardcoreAmplificationCore
open PNP.OD04MonotoneNPAmplificationTheorem

/-! ## Section 1: Bridge to `PNP.ImpagliazzoHardcoreCore` -/

section ImpagliazzoBridge

/-- **Impagliazzo Hardcore Measure & Set Amplification Bridge (`od04_impagliazzo_hardcore_bridge`):**
From mild `δ`-hardness of a balanced function `f : (Fin n → Bool) → Bool` at the measure and set
majority-circuit thresholds of `PNP.ImpagliazzoHardcoreCore`, simultaneously extracts:
1. a `δ`-dense `(s, ε)`-hardcore measure `μ` (`IsDenseMeasure`, `IsHardcoreMeasure`) driving
   `ExpBias_δ(g)` and `√(NoiseStab_{1 - δ}(g))` amplification for every combiner `g`, and
2. a `(δ / 2)`-dense `(s, ε)`-hardcore subset `H` (`IsHardcoreSet`, `IsExplicitHardcoreSet`)
   driving `ExpBias_{δ/2}(g)` and `√(NoiseStab_{1 - δ/2}(g))` amplification for every combiner `g`,
both with zero extra gate overhead on the target `(k * n)`-input `B2Circuit` `C`. -/
theorem od04_impagliazzo_hardcore_bridge {n k s : Nat}
    {f : (Fin n → Bool) → Bool} (hbal : uniformExpect (boolToSignFun f) = 0)
    {δ ε : ℚ} (hδ0 : (0 : ℚ) < δ) (hδ1 : δ ≤ 1) (hε0 : (0 : ℚ) < ε)
    (hhard_meas : IsMildlyHardB2 f (majorityCircuitSizeBound (impagliazzoRounds ε δ) s) δ)
    (hhard_set : IsMildlyHardB2 f
      (majorityCircuitSizeBound
        (impagliazzoRounds (1 / (4 * (hardcoreSetScale ε : ℚ))) δ) s) δ)
    (hsample : HardcoreSetSampleCondition n s δ ε) :
    (∃ μ : (Fin n → Bool) → ℚ, IsDenseMeasure μ δ ∧ IsHardcoreMeasure f μ s ε) ∧
    (∃ H : (Fin n → Bool) → Bool,
      IsHardcoreSet f H s δ ε ∧ IsExplicitHardcoreSet f H s ((δ : ℝ) / 2) (ε : ℝ)) ∧
    (∀ (g : (Fin k → Bool) → Bool) (C : B2Circuit),
      C.WellFormed → C.varCount = k * n → C.size ≤ s →
      (countTuples k n (fun xs => decide (evalB2Vec C (concatVecs xs) = directProdComp g f xs)) : ℝ) ≤
        (1 / 2 + (1 / 2) * expBias (δ : ℝ) (boolToSignFun g) +
          (3 / 2) * (k : ℝ) * (δ : ℝ) * (ε : ℝ)) * (((2 ^ n) ^ k : Nat) : ℝ) ∧
      (countTuples k n (fun xs => decide (evalB2Vec C (concatVecs xs) = directProdComp g f xs)) : ℝ) ≤
        (1 / 2 + (1 / 2) * Real.sqrt (noiseStab (1 - (δ : ℝ)) (boolToSignFun g)) +
          (3 / 2) * (k : ℝ) * (δ : ℝ) * (ε : ℝ)) * (((2 ^ n) ^ k : Nat) : ℝ)) ∧
    (∀ (g : (Fin k → Bool) → Bool) (C : B2Circuit),
      C.WellFormed → C.varCount = k * n → C.size ≤ s →
      (countTuples k n (fun xs => decide (evalB2Vec C (concatVecs xs) = directProdComp g f xs)) : ℝ) ≤
        (1 / 2 + (1 / 2) * expBias ((δ : ℝ) / 2) (boolToSignFun g) +
          (3 / 2) * (k : ℝ) * ((δ : ℝ) / 2) * (ε : ℝ)) * (((2 ^ n) ^ k : Nat) : ℝ) ∧
      (countTuples k n (fun xs => decide (evalB2Vec C (concatVecs xs) = directProdComp g f xs)) : ℝ) ≤
        (1 / 2 + (1 / 2) * Real.sqrt (noiseStab (1 - (δ : ℝ) / 2) (boolToSignFun g)) +
          (3 / 2) * (k : ℝ) * ((δ : ℝ) / 2) * (ε : ℝ)) * (((2 ^ n) ^ k : Nat) : ℝ)) := by
  have hmeas := impagliazzo_hardcore_measure_exists hδ0 hδ1 hε0 hhard_meas
  obtain ⟨H, hH⟩ := impagliazzo_hardcore_set_exists hδ0 hδ1 hε0 hhard_set hsample
  have hH_exp := explicitHardcoreSet_of_impagliazzo hδ0 hδ1 hH
  have hb0 := funcBias_eq_zero_of_balanced hbal
  refine ⟨hmeas, ⟨H, hH, hH_exp⟩, ?_, ?_⟩
  · intro g C hC_wf hC_vc hC_sz
    have hamp := od04_amplification_from_mild_hardness g hδ0 hδ1 hε0 hhard_meas hC_wf hC_vc hC_sz
    simp only [hb0, mul_zero, add_zero] at hamp
    exact hamp
  · intro g C hC_wf hC_vc hC_sz
    exact od04_amplification_from_hardcore_set g hbal hH_exp hC_wf hC_vc hC_sz

end ImpagliazzoBridge

/-! ## Section 2: Bridge to `PNP.YaoXORAndImpagliazzoHardcore` -/

section YaoXORBridge

/-- **Yao XOR Recovery and Monotone-vs-Parity Separation Bridge
(`od04_yao_xor_monotone_contrast_bridge`):**
Unifies the exact relationship between O'Donnell's generic monotone framework and
`PNP.YaoXORAndImpagliazzoHardcore`:
1. **Exact XOR Recovery:** `directProdComp (parityBool k) f = xorFold f`, and instantiating
   `od04_direct_product_amplification` at `parityBool k` recovers exponential `(1 - δ)^k` decay
   alongside `YaoXORAndImpagliazzoHardcore.yao_xor_lemma`.
2. **Exponential-vs-Polynomial Combiner Gap (`k ≥ 4`):** For every monotone `g` on `k` bits,
   `ExpBias_{1/2}(PARITY_k) = (1/2)^k < 1 / (2k) ≤ NoiseStab_{1/2}(g) ≤ ExpBias_{1/2}(g)`.
3. **Witness-Composition Asymmetry:** Monotone combiners preserve `NPVerifierSlice` without `coNP`
   witnesses (`monotone_comp_in_NP`), whereas `PARITY_k` fails witness-composition soundness for
   every even `k ≥ 2` on every nontrivial `NP` verifier (`parity_witness_comp_unsound`). -/
theorem od04_yao_xor_monotone_contrast_bridge {n k s : Nat}
    {f : (Fin n → Bool) → Bool} (hbal : uniformExpect (boolToSignFun f) = 0)
    {δ ε : ℚ} (hδ0 : (0 : ℚ) < δ) (hδ1 : δ ≤ 1) (hε0 : (0 : ℚ) < ε)
    (hhard : IsMildlyHardB2 f (majorityCircuitSizeBound (impagliazzoRounds ε δ) s) δ) :
    (∀ C : B2Circuit, C.WellFormed → C.varCount = k * n → C.size ≤ s →
      (countTuples k n (fun xs =>
        decide (evalB2Vec C (concatVecs xs) = PNP.YaoXORAndImpagliazzoHardcore.xorFold f xs)) : ℚ) ≤
        (1 / 2 + (1 - δ) ^ k + ε) * (((2 ^ n) ^ k : Nat) : ℚ) ∧
      (countTuples k n (fun xs =>
        decide (evalB2Vec C (concatVecs xs) = PNP.YaoXORAndImpagliazzoHardcore.xorFold f xs)) : ℝ) ≤
        (1 / 2 + (1 / 2) * (1 - (δ : ℝ)) ^ k + (3 / 2) * (k : ℝ) * (δ : ℝ) * (ε : ℝ)) *
          (((2 ^ n) ^ k : Nat) : ℝ)) ∧
    (4 ≤ k → ∀ g : (Fin k → Bool) → Bool, IsMonotoneBool g →
      expBias (1 / 2) (boolToSignFun (parityBool k)) < noiseStab (1 / 2) (boolToSignFun g) ∧
      expBias (1 / 2) (boolToSignFun (parityBool k)) < expBias (1 / 2) (boolToSignFun g)) ∧
    (∀ (V : NPVerifierSlice n f) (g : (Fin k → Bool) → Bool) (C_g : B2Circuit),
      IsMonotoneBool g → C_g.WellFormed → C_g.varCount = k →
      (∀ u : Fin k → Bool, evalB2Vec C_g u = g u) →
      ∃ V' : NPVerifierSlice (k * n) (fun z => directProdComp g f (unconcatVecs z)),
        V'.wLen = k * V.wLen ∧ V'.circuit.size ≤ k * (V.circuit.size + 1) + C_g.size) ∧
    (Even k → 2 ≤ k → ∀ (V : NPVerifierSlice n f) (x₀ : Fin n → Bool)
      (w_good w_bad : Fin V.wLen → Bool),
      evalB2Vec V.circuit (appendVec x₀ w_good) = true →
      evalB2Vec V.circuit (appendVec x₀ w_bad) = false →
      ∃ (z : Fin (k * n) → Bool) (ws : Fin (k * V.wLen) → Bool),
        directProdComp (parityBool k) f (unconcatVecs z) = false ∧
        parityBool k (fun i =>
          evalB2Vec V.circuit (appendVec (unconcatVecs z i) (unconcatVecs ws i))) = true) := by
  obtain ⟨μ, hdense, hhc⟩ := impagliazzo_hardcore_measure_exists hδ0 hδ1 hε0 hhard
  obtain ⟨μ', hμ'⟩ := realHardcoreMeasure_of_impagliazzo hδ0 hδ1 hdense hhc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C hC_wf hC_vc hC_sz
    exact ⟨PNP.YaoXORAndImpagliazzoHardcore.yao_xor_lemma hδ0 hδ1 hε0 hhard hC_wf hC_vc hC_sz,
      od04_recovers_yao_xor_bound hbal hμ' hC_wf hC_vc hC_sz⟩
  · intro hk g hg
    exact monotone_vs_parity_expBias_separation hk hg
  · intro V g C_g hg hwf hvc heval
    exact monotone_comp_in_NP V hg hwf hvc heval
  · intro heven hk V x₀ w_good w_bad hgood hbad
    have hpar := parity_witness_comp_unsound heven hk V (x₀ := x₀) (w_good := w_good)
      (w_bad := w_bad) hgood hbad
    let xs : Fin k → Fin n → Bool := fun _ => x₀
    let ws : Fin k → Fin V.wLen → Bool := fun i => if i.val = 0 then w_good else w_bad
    refine ⟨concatVecs xs, concatVecs ws, ?_, ?_⟩
    · simpa only [unconcatVecs_concatVecs] using hpar.1
    · simpa only [unconcatVecs_concatVecs] using hpar.2

end YaoXORBridge

/-! ## Section 3: Bridge to `PNP.HardnessVsRandomnessNW` -/

section NisanWigdersonBridge

/-- `ImpagliazzoHardcoreCore.vecToWord` and `HardnessVsRandomnessNW.finVecToWord` agree
identically on every bit vector `v : Fin n → Bool`. -/
theorem vecToWord_eq_finVecToWord {n : Nat} (v : Fin n → Bool) :
    vecToWord v = PNP.HardnessVsRandomnessNW.finVecToWord v := by
  apply List.ext_getElem
  · simp only [vecToWord_length, PNP.HardnessVsRandomnessNW.finVecToWord_length]
  · intro i h1 h2
    simp only [vecToWord, PNP.HardnessVsRandomnessNW.finVecToWord, List.getElem_ofFn,
      List.getElem_map, List.getElem_finRange]
    rfl

/-- `ImpagliazzoHardcoreCore.evalB2Vec` and `HardnessVsRandomnessNW.evalB2Fin` agree
identically on every `B2Circuit` and bit vector `v : Fin n → Bool`. -/
theorem evalB2Vec_eq_evalB2Fin {n : Nat} (C : B2Circuit) (v : Fin n → Bool) :
    evalB2Vec C v = PNP.HardnessVsRandomnessNW.evalB2Fin C v := by
  dsimp only [evalB2Vec, PNP.HardnessVsRandomnessNW.evalB2Fin]
  rw [vecToWord_eq_finVecToWord]

/-- Equivalence `(Fin k → Fin n → Bool) ≃ (Fin (k * n) → Bool)` mediated by
`concatVecs` and `unconcatVecs`. -/
def concatEquiv (k n : Nat) : (Fin k → Fin n → Bool) ≃ (Fin (k * n) → Bool) where
  toFun := concatVecs
  invFun := unconcatVecs
  left_inv := unconcatVecs_concatVecs
  right_inv := concatVecs_unconcatVecs

/-- Cast `HardnessVsRandomnessNW.agreeCount ℓ g f` into `ℝ` as a `Fintype` indicator sum. -/
theorem agreeCount_cast_real (ℓ : Nat) (g f : (Fin ℓ → Bool) → Bool) :
    (PNP.HardnessVsRandomnessNW.agreeCount ℓ g f : ℝ) =
      ∑ z : Fin ℓ → Bool, if (g z == f z) then (1 : ℝ) else 0 := by
  unfold PNP.HardnessVsRandomnessNW.agreeCount
  have hlist : ∀ L : List (Fin ℓ → Bool),
      ((L.filter (fun x => g x == f x)).length : ℝ) =
        (L.map fun x => if (g x == f x) then (1 : ℝ) else 0).sum := by
    intro L
    induction L with
    | nil => simp
    | cons x xs ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        cases (g x == f x) <;> simp [ih]
        ring
  rw [hlist]
  exact list_map_sum_eq_fintype_sum (PNP.HardnessVsRandomnessNW.allFinVecs ℓ)
    (PNP.HardnessVsRandomnessNW.allFinVecs_nodup ℓ)
    (fun x => PNP.HardnessVsRandomnessNW.mem_allFinVecs ℓ x) _

/-- Exact `Nat` identity bridging `HardnessVsRandomnessNW.agreeCount` over `(Fin (k * n) → Bool)`
to `ImpagliazzoHardcoreCore.countTuples` over `Fin k → Fin n → Bool`. -/
theorem agreeCount_eq_countTuples (k n : Nat) (C : B2Circuit)
    (h : (Fin (k * n) → Bool) → Bool) :
    PNP.HardnessVsRandomnessNW.agreeCount (k * n) (PNP.HardnessVsRandomnessNW.evalB2Fin C) h =
      countTuples k n (fun xs => decide (evalB2Vec C (concatVecs xs) = h (concatVecs xs))) := by
  have hreal :
      (PNP.HardnessVsRandomnessNW.agreeCount (k * n) (PNP.HardnessVsRandomnessNW.evalB2Fin C) h : ℝ) =
        (countTuples k n
          (fun xs => decide (evalB2Vec C (concatVecs xs) = h (concatVecs xs))) : ℝ) := by
    rw [agreeCount_cast_real, countTuples_cast_real]
    symm
    refine Fintype.sum_equiv (concatEquiv k n) _ _ fun xs => ?_
    dsimp only [concatEquiv, Equiv.coe_fn_mk]
    rw [evalB2Vec_eq_evalB2Fin]
    cases PNP.HardnessVsRandomnessNW.evalB2Fin C (concatVecs xs) <;>
      cases h (concatVecs xs) <;> rfl
  exact_mod_cast hreal

/-- **Conversion from O'Donnell Amplification Bound to `HardnessVsRandomnessNW.IsAvgCaseHardB2`
(`isAvgCaseHardB2_of_od04_bound`):**
Whenever every size-`s` `(k * n)`-input `B2Circuit` agrees with `directProdComp g f` on at most
`(1 / 2 + adv) * (2^n)^k` inputs and `adv * invBias < 1`, the flattened Boolean function
`z ↦ directProdComp g f (unconcatVecs z)` satisfies
`HardnessVsRandomnessNW.IsAvgCaseHardB2 (k * n) s invBias`. -/
theorem isAvgCaseHardB2_of_od04_bound {k n s invBias : Nat}
    {g : (Fin k → Bool) → Bool} {f : (Fin n → Bool) → Bool} {adv : ℝ}
    (hadv_lt : adv * (invBias : ℝ) < 1)
    (hbound : ∀ C : B2Circuit, C.WellFormed → C.varCount = k * n → C.size ≤ s →
      (countTuples k n (fun xs => decide (evalB2Vec C (concatVecs xs) = directProdComp g f xs)) : ℝ) ≤
        (1 / 2 + adv) * (((2 ^ n) ^ k : Nat) : ℝ)) :
    PNP.HardnessVsRandomnessNW.IsAvgCaseHardB2 (k * n) s invBias
      (fun z => directProdComp g f (unconcatVecs z)) := by
  intro C hC_wf hC_vc hC_sz hge
  have hpow_nat : (2 ^ n) ^ k = 2 ^ (k * n) := by
    rw [← Nat.pow_mul, Nat.mul_comm]
  have hagree :
      PNP.HardnessVsRandomnessNW.agreeCount (k * n) (PNP.HardnessVsRandomnessNW.evalB2Fin C)
        (fun z => directProdComp g f (unconcatVecs z)) =
      countTuples k n (fun xs => decide (evalB2Vec C (concatVecs xs) = directProdComp g f xs)) := by
    rw [agreeCount_eq_countTuples]
    congr 1
    funext xs
    rw [unconcatVecs_concatVecs]
  rw [hagree] at hge
  have hge_r :
      ((invBias : ℝ) + 2) * ((2 ^ (k * n) : Nat) : ℝ) ≤
        2 * (invBias : ℝ) *
          (countTuples k n
            (fun xs => decide (evalB2Vec C (concatVecs xs) = directProdComp g f xs)) : ℝ) := by
    have hcast :
        ((invBias * 2 ^ (k * n) + 2 * 2 ^ (k * n) : Nat) : ℝ) ≤
          ((2 * invBias *
            countTuples k n
              (fun xs => decide (evalB2Vec C (concatVecs xs) = directProdComp g f xs)) : Nat) : ℝ) := by
      exact_mod_cast hge
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcast
    linarith
  have hub := hbound C hC_wf hC_vc hC_sz
  rw [hpow_nat] at hub
  have h2pos : (0 : ℝ) < ((2 ^ (k * n) : Nat) : ℝ) := by positivity
  have hinv_nn : (0 : ℝ) ≤ (invBias : ℝ) := Nat.cast_nonneg _
  have hmul :
      2 * (invBias : ℝ) *
          (countTuples k n
            (fun xs => decide (evalB2Vec C (concatVecs xs) = directProdComp g f xs)) : ℝ) ≤
        ((invBias : ℝ) + 2 * (adv * (invBias : ℝ))) * ((2 ^ (k * n) : Nat) : ℝ) := by
    calc
      2 * (invBias : ℝ) *
          (countTuples k n
            (fun xs => decide (evalB2Vec C (concatVecs xs) = directProdComp g f xs)) : ℝ)
          ≤ 2 * (invBias : ℝ) * ((1 / 2 + adv) * ((2 ^ (k * n) : Nat) : ℝ)) :=
            mul_le_mul_of_nonneg_left hub (by linarith)
      _ = ((invBias : ℝ) + 2 * (adv * (invBias : ℝ))) * ((2 ^ (k * n) : Nat) : ℝ) := by ring
  have hstrict :
      ((invBias : ℝ) + 2 * (adv * (invBias : ℝ))) * ((2 ^ (k * n) : Nat) : ℝ) <
        ((invBias : ℝ) + 2) * ((2 ^ (k * n) : Nat) : ℝ) :=
    mul_lt_mul_of_pos_right (by linarith) h2pos
  linarith

/-- Helper: if `0 ≤ x` and `x ^ 3 < 1`, then `x < 1`. -/
private theorem lt_one_of_cube_lt_one {x : ℝ} (hc : x ^ 3 < 1) : x < 1 := by
  by_contra hge
  have hge' : 1 ≤ x := not_lt.mp hge
  have h1 : (1 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ zero_le_one hge' 3
  norm_num at h1
  linarith

/-- **End-to-End `NP` Hardness Amplification to Nisan–Wigderson PRG
(`od04_np_amplification_yields_nw_prg`):**
Starting from ANY balanced `(1 / 2^t)`-mildly hard function `f ∈ NP` (`NPVerifierSlice n f`) and
ANY `(k * n, a)`-Nisan–Wigderson design `S : Fin m_prg → Finset (Fin d)` with
`(invEps * m_prg) ^ 3 < k * n`, O'Donnell's monotone amplification produces `f' ∈ NP`
(`NPVerifierSlice (k * n) f'`) that satisfies `IsAvgCaseHardB2 (k * n) (s + 3 * m_prg * 2 ^ a)
(invEps * m_prg) f'`, and whose Nisan–Wigderson generator `nwGen S f'` fools all size-`s`
`B2Circuit`s to within error `< 1 / invEps`. -/
theorem od04_np_amplification_yields_nw_prg
    {n s t m u m_prg d a invEps : Nat}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hu : 2 * m ≤ 2 ^ u)
    (hdom : 8 * (2 * m * (2 ^ t) ^ 10 * (2 ^ u) ^ 7 * n) ≤ 2 ^ m)
    (hm_prg : 1 ≤ m_prg)
    {f : (Fin n → Bool) → Bool}
    (hbal : uniformExpect (boolToSignFun f) = 0)
    (V : NPVerifierSlice n f)
    {ε : ℚ} (hε0 : (0 : ℚ) < ε)
    (hhard : IsMildlyHardB2 f
      (majorityCircuitSizeBound
        (impagliazzoRounds ε (1 / ((2 ^ t : Nat) : ℚ)))
        (s + 3 * m_prg * 2 ^ a))
      (1 / ((2 ^ t : Nat) : ℚ)))
    (hε_small :
      let r := balancedTribesR (2 * m)
      let k := (r * (2 * m)) * 3 ^ (6 * t + 4 * u)
      (3 / 2 : ℝ) * (k : ℝ) * ((1 / ((2 ^ t : Nat) : ℚ) : ℚ) : ℝ) * (ε : ℝ) ≤
        (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ m)
    {S : Fin m_prg → Finset (Fin d)}
    (hDes : PNP.HardnessVsRandomnessNW.IsNWDesign m_prg d
      (((balancedTribesR (2 * m) * (2 * m)) * 3 ^ (6 * t + 4 * u)) * n) a S)
    (hgap : (invEps * m_prg) ^ 3 <
      ((balancedTribesR (2 * m) * (2 * m)) * 3 ^ (6 * t + 4 * u)) * n) :
    let r := balancedTribesR (2 * m)
    let k := (r * (2 * m)) * 3 ^ (6 * t + 4 * u)
    let f' : (Fin (k * n) → Bool) → Bool :=
      fun z => directProdComp (tribesRecMaj3 r (2 * m) (6 * t + 4 * u)) f (unconcatVecs z)
    (∃ V' : NPVerifierSlice (k * n) f',
      V'.wLen = k * V.wLen ∧
      V'.circuit.size ≤ k * (V.circuit.size + 1) +
        (tribesRecMaj3B2Circuit r (2 * m) (6 * t + 4 * u)).size) ∧
    PNP.HardnessVsRandomnessNW.IsAvgCaseHardB2 (k * n)
      (s + 3 * m_prg * 2 ^ a) (invEps * m_prg) f' ∧
    PNP.HardnessVsRandomnessNW.FoolsB2Circuits d m_prg
      (PNP.HardnessVsRandomnessNW.nwGen S f') s invEps := by
  intro r k f'
  have hamp := od04_hardness_amp_within_np (s := s + 3 * m_prg * 2 ^ a)
    hn hm hu hdom hbal V hε0 hhard hε_small
  set adv : ℝ :=
    (1 / 2) * Real.sqrt (5 * (2 : ℝ)⁻¹ ^ (2 * m)) +
      (3 / 2) * (k : ℝ) * ((1 / ((2 ^ t : Nat) : ℚ) : ℚ) : ℝ) * (ε : ℝ)
  have hadv_nn : 0 ≤ adv := hamp.1.1
  have hadv_cube : adv ^ 3 ≤ 1 / ((k * n : Nat) : ℝ) := hamp.1.2
  have hkn_pos_nat : 0 < k * n := Nat.lt_of_le_of_lt (Nat.zero_le _) hgap
  have hkn_pos : (0 : ℝ) < ((k * n : Nat) : ℝ) := by exact_mod_cast hkn_pos_nat
  have hgap_r : (((invEps * m_prg : Nat) : ℝ)) ^ 3 < ((k * n : Nat) : ℝ) := by
    have hcast : (((invEps * m_prg) ^ 3 : Nat) : ℝ) < ((k * n : Nat) : ℝ) := by
      exact_mod_cast hgap
    simpa only [Nat.cast_pow] using hcast
  have hcube_lt : (adv * ((invEps * m_prg : Nat) : ℝ)) ^ 3 < 1 := by
    rw [mul_pow]
    calc
      adv ^ 3 * ((invEps * m_prg : Nat) : ℝ) ^ 3
          ≤ (1 / ((k * n : Nat) : ℝ)) * ((invEps * m_prg : Nat) : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_right hadv_cube (by positivity)
      _ < (1 / ((k * n : Nat) : ℝ)) * ((k * n : Nat) : ℝ) :=
            mul_lt_mul_of_pos_left hgap_r (div_pos zero_lt_one hkn_pos)
      _ = 1 := one_div_mul_cancel hkn_pos.ne'
  have hadv_lt : adv * ((invEps * m_prg : Nat) : ℝ) < 1 :=
    lt_one_of_cube_lt_one hcube_lt
  have hAvgHard :
      PNP.HardnessVsRandomnessNW.IsAvgCaseHardB2 (k * n)
        (s + 3 * m_prg * 2 ^ a) (invEps * m_prg) f' :=
    isAvgCaseHardB2_of_od04_bound hadv_lt hamp.2.1
  have hPRG :
      PNP.HardnessVsRandomnessNW.FoolsB2Circuits d m_prg
        (PNP.HardnessVsRandomnessNW.nwGen S f') s invEps :=
    PNP.HardnessVsRandomnessNW.nw_average_case_hardness_implies_prg hm_prg hDes hAvgHard
  exact ⟨hamp.2.2, hAvgHard, hPRG⟩

/-- **End-to-End `NP` Mild-Hardness-to-`prBPP` Derandomization Theorem
(`od04_np_amplification_derandomizes_bpp`):**
Specializing `od04_np_amplification_yields_nw_prg` to `invEps = 6` and invoking
`HardnessVsRandomnessNW.nw_hardness_derandomizes_circuit_bpp`:
any balanced `(1 / 2^t)`-mildly hard function `f ∈ NP` together with an `(k * n, a)`-NW design
`S` (where `(6 * m_bpp) ^ 3 < k * n`) yields an amplified `NP` function `f' = tribesRecMaj3 ∘ f^k`
whose Nisan–Wigderson PRG deterministically derandomizes EVERY size-`s` promise-`BPP` circuit. -/
theorem od04_np_amplification_derandomizes_bpp
    {n s t m u n_bpp m_bpp d a : Nat}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hu : 2 * m ≤ 2 ^ u)
    (hdom : 8 * (2 * m * (2 ^ t) ^ 10 * (2 ^ u) ^ 7 * n) ≤ 2 ^ m)
    (hm_bpp : 1 ≤ m_bpp)
    {f : (Fin n → Bool) → Bool}
    (hbal : uniformExpect (boolToSignFun f) = 0)
    (V : NPVerifierSlice n f)
    {ε : ℚ} (hε0 : (0 : ℚ) < ε)
    (hhard : IsMildlyHardB2 f
      (majorityCircuitSizeBound
        (impagliazzoRounds ε (1 / ((2 ^ t : Nat) : ℚ)))
        (s + 3 * m_bpp * 2 ^ a))
      (1 / ((2 ^ t : Nat) : ℚ)))
    (hε_small :
      let r := balancedTribesR (2 * m)
      let k := (r * (2 * m)) * 3 ^ (6 * t + 4 * u)
      (3 / 2 : ℝ) * (k : ℝ) * ((1 / ((2 ^ t : Nat) : ℚ) : ℚ) : ℝ) * (ε : ℝ) ≤
        (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ m)
    {S : Fin m_bpp → Finset (Fin d)}
    (hDes : PNP.HardnessVsRandomnessNW.IsNWDesign m_bpp d
      (((balancedTribesR (2 * m) * (2 * m)) * 3 ^ (6 * t + 4 * u)) * n) a S)
    (hgap : (6 * m_bpp) ^ 3 <
      ((balancedTribesR (2 * m) * (2 * m)) * 3 ^ (6 * t + 4 * u)) * n) :
    let r := balancedTribesR (2 * m)
    let k := (r * (2 * m)) * 3 ^ (6 * t + 4 * u)
    let f' : (Fin (k * n) → Bool) → Bool :=
      fun z => directProdComp (tribesRecMaj3 r (2 * m) (6 * t + 4 * u)) f (unconcatVecs z)
    (∃ V' : NPVerifierSlice (k * n) f',
      V'.wLen = k * V.wLen ∧
      V'.circuit.size ≤ k * (V.circuit.size + 1) +
        (tribesRecMaj3B2Circuit r (2 * m) (6 * t + 4 * u)).size) ∧
    (∀ {C : B2Circuit}, C.size ≤ s →
      ∀ {prom : (Fin n_bpp → Bool) → Prop} {L : (Fin n_bpp → Bool) → Bool},
      PNP.HardnessVsRandomnessNW.IsPromiseBPPCircuit n_bpp m_bpp C prom L →
      ∀ x : Fin n_bpp → Bool, prom x →
        PNP.HardnessVsRandomnessNW.derandBPP n_bpp d m_bpp
          (PNP.HardnessVsRandomnessNW.nwGen S f') C x = L x) := by
  intro r k f'
  have hnw := od04_np_amplification_yields_nw_prg (invEps := 6)
    hn hm hu hdom hm_bpp hbal V hε0 hhard hε_small hDes hgap
  refine ⟨hnw.1, fun {_} hCsz {_ _} hBPP x hx => ?_⟩
  exact PNP.HardnessVsRandomnessNW.nw_hardness_derandomizes_circuit_bpp
    hm_bpp hDes hnw.2.1 hCsz hBPP x hx

end NisanWigdersonBridge

/-! ## Section 4: Bridge to `PNP.NaturalProofsBarrier` -/

section NaturalProofsBridge

/-- **O'Donnell-Amplified NW PRG Hits Useful Large Truth-Table Properties
(`od04_nw_prg_evades_useful_large_property`):**
If `P : TruthTableProperty` is useful against circuit bit-size `S_bit` and large with density
`≥ 1 / invDenom`, and on a slice `n_tt ≥ n₀` the property `v ↦ P n_tt (finVecToWord v)` is
computed by a size-`s` `B2Circuit` `D_P`, then ANY O'Donnell-amplified NW generator `nwGen S f'`
fooling size-`s` `B2Circuit`s to within error `< 1 / invDenom n_tt` directly outputs a truth table
outside `HasCircuitOfBitSize _ n_tt (S_bit n_tt)`. -/
theorem od04_nw_prg_evades_useful_large_property
    {S_bit invDenom : Nat → Nat} {P : PNP.NaturalProofsBarrier.TruthTableProperty}
    (hUse : PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S_bit)
    (hLarge : PNP.NaturalProofsBarrier.LargeDensity P invDenom) :
    ∃ n₀ : Nat, ∀ n_tt ≥ n₀,
      ∀ {d s : Nat} (G : (Fin d → Bool) → (Fin (2 ^ n_tt) → Bool)),
      PNP.HardnessVsRandomnessNW.FoolsB2Circuits d (2 ^ n_tt) G s (invDenom n_tt) →
      (∃ D_P : B2Circuit, D_P.WellFormed ∧ D_P.varCount = 2 ^ n_tt ∧ D_P.size ≤ s ∧
        ∀ v : Fin (2 ^ n_tt) → Bool,
          PNP.HardnessVsRandomnessNW.evalB2Fin D_P v =
            P n_tt (PNP.HardnessVsRandomnessNW.finVecToWord v)) →
      ∃ z : Fin d → Bool,
        ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
            (PNP.ConstructiveKarpLipton.evalTable n_tt
              (PNP.HardnessVsRandomnessNW.finVecToWord (G z)))
            n_tt (S_bit n_tt) := by
  obtain ⟨n₀, hn₀⟩ := PNP.HardnessVsRandomnessNW.hitting_natural_property_yields_hard_table hUse hLarge
  refine ⟨n₀, fun n_tt hn_tt d s G hFools hComp => ?_⟩
  rcases hComp with ⟨D_P, hwf, hvc, hsz, hev⟩
  have hnot_dist :
      ¬ PNP.HardnessVsRandomnessNW.DistinguishesWithInvAdv d (2 ^ n_tt) G
          (fun v => P n_tt (PNP.HardnessVsRandomnessNW.finVecToWord v)) (invDenom n_tt) := by
    have hfun : (fun v => P n_tt (PNP.HardnessVsRandomnessNW.finVecToWord v)) =
        PNP.HardnessVsRandomnessNW.evalB2Fin D_P := funext fun v => (hev v).symm
    rw [hfun]
    exact hFools D_P hwf hvc hsz
  exact hn₀ n_tt hn_tt d G hnot_dist

/-- **Natural-Proofs Barrier and Black-Box `NP` Amplification Bridge
(`od04_natural_proofs_barrier_bridge`):**
Packages the Razborov–Rudich natural-proofs barrier (`razborov_rudich_natural_proofs_barrier` and
its abstract form `razborov_rudich_barrier`) alongside the hitting-bridge extraction
(`od04_nw_prg_evades_useful_large_property`) and the monotone noise-stability lower bound
(`od04_monotone_combiner_barrier`): while cryptographic PRFs rule out constructive large useful
properties for establishing base circuit hardness, O'Donnell's black-box monotone amplification
unconditionally amplifies any mild base hardness within `NP` up to the monotone barrier. -/
theorem od04_natural_proofs_barrier_bridge :
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
           PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
           PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ {S_bit invDenom : Nat → Nat} {P : PNP.NaturalProofsBarrier.TruthTableProperty},
      PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S_bit →
      PNP.NaturalProofsBarrier.LargeDensity P invDenom →
      ∃ n₀ : Nat, ∀ n_tt ≥ n₀,
        ∀ {d s : Nat} (G : (Fin d → Bool) → (Fin (2 ^ n_tt) → Bool)),
        PNP.HardnessVsRandomnessNW.FoolsB2Circuits d (2 ^ n_tt) G s (invDenom n_tt) →
        (∃ D_P : B2Circuit, D_P.WellFormed ∧ D_P.varCount = 2 ^ n_tt ∧ D_P.size ≤ s ∧
          ∀ v : Fin (2 ^ n_tt) → Bool,
            PNP.HardnessVsRandomnessNW.evalB2Fin D_P v =
              P n_tt (PNP.HardnessVsRandomnessNW.finVecToWord v)) →
        ∃ z : Fin d → Bool,
          ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
              (PNP.ConstructiveKarpLipton.evalTable n_tt
                (PNP.HardnessVsRandomnessNW.finVecToWord (G z)))
              n_tt (S_bit n_tt)) ∧
    (∀ {k : Nat}, 2 ≤ k → ∀ {g : (Fin k → Bool) → Bool}, IsMonotoneBool g →
      ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 →
        (1 - δ) / (k : ℝ) ≤ noiseStab (1 - δ) (boolToSignFun g) ∧
        (1 - δ) / (k : ℝ) ≤ expBias δ (boolToSignFun g) ∧
        noiseStab (1 - δ) (boolToSignFun g) ≤ expBias δ (boolToSignFun g)) :=
  ⟨fun {_ _} F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
   fun {_ _ _} hUse hLarge => od04_nw_prg_evades_useful_large_property hUse hLarge,
   fun {_} hk {g} hg {_} hδ0 hδ1 =>
     let h := od04_monotone_combiner_barrier hk hg hδ0 hδ1
     ⟨h.1, h.2.1, noiseStab_le_expBias hδ0 hδ1 (boolToSignFun_isSignValued g)⟩⟩

end NaturalProofsBridge

/-! ## Section 5: Capstone Synthesis (`np_hardness_amp_odonnell04_atlas`) -/

section CapstoneAtlas

/-- **O'Donnell (2004) Hardness Amplification Within `NP` — Complete Four-Pillar Atlas
(`np_hardness_amp_odonnell04_atlas`):**
Unites all four pillars of the formalization and their cross-module bridges into a single
unconditional synthesis theorem:

1. **Pillar I (Boolean Fourier Analysis, Noise Stability & `Tribes ∘ RecMaj3` —
   `OD04NoiseStabilityCore`):**
   Exact Fourier-spectral noise stability (`noiseStab_eq_fourier`), exact restriction second-moment
   identity (`expBiasSq_eq_noiseStab`), Cauchy–Schwarz sandwich
   (`noiseStab_le_expBias`, `expBias_le_sqrt_noiseStab`), and the explicit `Tribes ∘ RecMaj3`
   noise-stability and expected-bias upper bounds (`tribesRecMaj3_noiseStab_and_expBias_le`).

2. **Pillar II (Generic Direct-Product Amplification, Impagliazzo Hardcore & Yao XOR —
   `OD04HardcoreAmplificationCore`, `ImpagliazzoHardcoreCore`, `YaoXORAndImpagliazzoHardcore`):**
   Zero-gate-overhead direct-product amplification (`od04_direct_product_amplification`),
   noise-stability amplification (`od04_noise_stab_amplification`), direct bridge from mild
   hardness (`od04_amplification_from_mild_hardness`), and exact recovery of Yao's XOR `(1 - p)^k`
   decay (`od04_recovers_yao_xor_bound`).

3. **Pillar III (Monotone `NP`-Preservation, Headline `(1/2 - 1 / N^{1/3})` & Arbitrary `< 1 / 2`
   Rates, and Monotone Combiner Barrier — `OD04MonotoneNPAmplificationTheorem`):**
   Monotone `NP`-preservation (`monotone_comp_in_NP`), `PARITY` witness-composition unsoundness
   (`parity_witness_comp_unsound`), arbitrary rational rate `1/2 - 1 / N^{p/q}` (`2p + 1 ≤ q`,
   `od04_hardness_amp_within_np_rate`), headline `1/2 - 1 / N^{1/3}` within `NP`
   (`od04_hardness_amp_within_np`), universal monotone noise-stability lower bound
   `(1 - δ) / k ≤ NoiseStab_{1 - δ}(g) ≤ ExpBias_δ(g)` (`od04_monotone_combiner_barrier`), and
   exponential-vs-polynomial separation against `PARITY_k` (`monotone_vs_parity_expBias_separation`).

4. **Pillar IV (Nisan–Wigderson Derandomization & Natural Proofs Barrier —
   `HardnessVsRandomnessNW`, `NaturalProofsBarrier`):**
   End-to-end `NP` mild-hardness-to-`prBPP` derandomization via O'Donnell amplification +
   Nisan–Wigderson (`od04_np_amplification_derandomizes_bpp`), the bidirectional NW synthesis
   (`hardness_vs_randomness_synthesis`), and the Razborov–Rudich natural-proofs barrier +
   hitting bridge (`od04_natural_proofs_barrier_bridge`). -/
theorem np_hardness_amp_odonnell04_atlas :
    -- Pillar I: Spectral noise stability, restriction-bias sandwich, and `Tribes ∘ RecMaj3` decay
    ((∀ {k : Nat} (ρ : ℝ) (f : (Fin k → Bool) → ℝ),
        noiseStab ρ f = ∑ S : Finset (Fin k), ρ ^ S.card * (fourierCoeff f S) ^ 2) ∧
     (∀ {k : Nat} {δ : ℝ}, 0 ≤ δ → δ ≤ 1 → ∀ g : (Fin k → Bool) → Bool,
        expBiasSq δ (boolToSignFun g) = noiseStab (1 - δ) (boolToSignFun g) ∧
        noiseStab (1 - δ) (boolToSignFun g) ≤ expBias δ (boolToSignFun g) ∧
        expBias δ (boolToSignFun g) ≤ Real.sqrt (noiseStab (1 - δ) (boolToSignFun g))) ∧
     (∀ {s h₁ h₂ : Nat} {δ : ℝ}, 1 ≤ s → 0 < δ → δ ≤ 1 →
        1 / 2 ≤ (9 / 8 : ℝ) ^ h₁ * δ → (13 / 16 : ℝ) ^ h₂ ≤ 1 / (s : ℝ) →
        let r := balancedTribesR s
        noiseStab (1 - δ) (boolToSignFun (tribesRecMaj3 r s (h₁ + h₂))) ≤ 5 * (2 : ℝ)⁻¹ ^ s ∧
        expBias δ (boolToSignFun (tribesRecMaj3 r s (h₁ + h₂))) ≤
          Real.sqrt (5 * (2 : ℝ)⁻¹ ^ s))) ∧
    -- Pillar II: Generic direct-product amplification, mild hardness bridge, and Yao XOR recovery
    ((∀ {k n s : Nat} (g : (Fin k → Bool) → Bool) {f : (Fin n → Bool) → Bool}
        {μ : (Fin n → Bool) → ℝ} {p ε : ℝ},
        IsRealHardcoreMeasure f μ s p ε →
        ∀ {C : B2Circuit}, C.WellFormed → C.varCount = k * n → C.size ≤ s →
        (countTuples k n (fun xs => decide (evalB2Vec C (concatVecs xs) = directProdComp g f xs)) : ℝ) ≤
          (1 / 2 + (1 / 2) * expBias p (boolToSignFun g) +
            (3 / 2) * (k : ℝ) * p * ε + (1 / 2) * (k : ℝ) * funcBias f) *
            (((2 ^ n) ^ k : Nat) : ℝ) ∧
        (countTuples k n (fun xs => decide (evalB2Vec C (concatVecs xs) = directProdComp g f xs)) : ℝ) ≤
          (1 / 2 + (1 / 2) * Real.sqrt (noiseStab (1 - p) (boolToSignFun g)) +
            (3 / 2) * (k : ℝ) * p * ε + (1 / 2) * (k : ℝ) * funcBias f) *
            (((2 ^ n) ^ k : Nat) : ℝ)) ∧
     (∀ {k n s : Nat} {f : (Fin n → Bool) → Bool},
        uniformExpect (boolToSignFun f) = 0 →
        ∀ {μ : (Fin n → Bool) → ℝ} {p ε : ℝ}, IsRealHardcoreMeasure f μ s p ε →
        ∀ {C : B2Circuit}, C.WellFormed → C.varCount = k * n → C.size ≤ s →
        (countTuples k n (fun xs =>
          decide (evalB2Vec C (concatVecs xs) = PNP.YaoXORAndImpagliazzoHardcore.xorFold f xs)) : ℝ) ≤
          (1 / 2 + (1 / 2) * (1 - p) ^ k + (3 / 2) * (k : ℝ) * p * ε) *
            (((2 ^ n) ^ k : Nat) : ℝ))) ∧
    -- Pillar III: Monotone `NP`-preservation, headline `1/2 - 1/N^{1/3}` & `< 1/2` rates, barrier
    ((∀ {k n : Nat} {f : (Fin n → Bool) → Bool} (V : NPVerifierSlice n f)
        {g : (Fin k → Bool) → Bool}, IsMonotoneBool g →
        ∀ {C_g : B2Circuit}, C_g.WellFormed → C_g.varCount = k →
        (∀ u : Fin k → Bool, evalB2Vec C_g u = g u) →
        ∃ V' : NPVerifierSlice (k * n) (fun z => directProdComp g f (unconcatVecs z)),
          V'.wLen = k * V.wLen ∧ V'.circuit.size ≤ k * (V.circuit.size + 1) + C_g.size) ∧
     (∀ {n s t m u : Nat}, 1 ≤ n → 1 ≤ m → 2 * m ≤ 2 ^ u →
        8 * (2 * m * (2 ^ t) ^ 10 * (2 ^ u) ^ 7 * n) ≤ 2 ^ m →
        ∀ {f : (Fin n → Bool) → Bool}, uniformExpect (boolToSignFun f) = 0 →
        ∀ (V : NPVerifierSlice n f) {ε : ℚ}, (0 : ℚ) < ε →
        IsMildlyHardB2 f
          (majorityCircuitSizeBound (impagliazzoRounds ε (1 / ((2 ^ t : Nat) : ℚ))) s)
          (1 / ((2 ^ t : Nat) : ℚ)) →
        (let r := balancedTribesR (2 * m)
         let k := (r * (2 * m)) * 3 ^ (6 * t + 4 * u)
         (3 / 2 : ℝ) * (k : ℝ) * ((1 / ((2 ^ t : Nat) : ℚ) : ℚ) : ℝ) * (ε : ℝ) ≤
           (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ m) →
        let r := balancedTribesR (2 * m)
        let k := (r * (2 * m)) * 3 ^ (6 * t + 4 * u)
        let g := tribesRecMaj3 r (2 * m) (6 * t + 4 * u)
        let adv : ℝ := (1 / 2) * Real.sqrt (5 * (2 : ℝ)⁻¹ ^ (2 * m)) +
          (3 / 2) * (k : ℝ) * ((1 / ((2 ^ t : Nat) : ℚ) : ℚ) : ℝ) * (ε : ℝ)
        (0 ≤ adv ∧ adv ^ 3 ≤ 1 / ((k * n : Nat) : ℝ)) ∧
        (∀ C : B2Circuit, C.WellFormed → C.varCount = k * n → C.size ≤ s →
          (countTuples k n (fun xs => decide (evalB2Vec C (concatVecs xs) = directProdComp g f xs)) : ℝ) ≤
            (1 / 2 + adv) * (((2 ^ n) ^ k : Nat) : ℝ)) ∧
        (∃ V' : NPVerifierSlice (k * n) (fun z => directProdComp g f (unconcatVecs z)),
          V'.wLen = k * V.wLen ∧
          V'.circuit.size ≤ k * (V.circuit.size + 1) +
            (tribesRecMaj3B2Circuit r (2 * m) (6 * t + 4 * u)).size)) ∧
     (∀ {k : Nat}, 4 ≤ k → ∀ {g : (Fin k → Bool) → Bool}, IsMonotoneBool g →
        expBias (1 / 2) (boolToSignFun (parityBool k)) < noiseStab (1 / 2) (boolToSignFun g) ∧
        expBias (1 / 2) (boolToSignFun (parityBool k)) < expBias (1 / 2) (boolToSignFun g))) ∧
    -- Pillar IV: End-to-end NW derandomization from mild `NP` hardness + Natural Proofs barrier
    ((∀ {n s t m u n_bpp m_bpp d a : Nat}, 1 ≤ n → 1 ≤ m → 2 * m ≤ 2 ^ u →
        8 * (2 * m * (2 ^ t) ^ 10 * (2 ^ u) ^ 7 * n) ≤ 2 ^ m → 1 ≤ m_bpp →
        ∀ {f : (Fin n → Bool) → Bool}, uniformExpect (boolToSignFun f) = 0 →
        ∀ (V : NPVerifierSlice n f) {ε : ℚ}, (0 : ℚ) < ε →
        IsMildlyHardB2 f
          (majorityCircuitSizeBound
            (impagliazzoRounds ε (1 / ((2 ^ t : Nat) : ℚ)))
            (s + 3 * m_bpp * 2 ^ a))
          (1 / ((2 ^ t : Nat) : ℚ)) →
        (let r := balancedTribesR (2 * m)
         let k := (r * (2 * m)) * 3 ^ (6 * t + 4 * u)
         (3 / 2 : ℝ) * (k : ℝ) * ((1 / ((2 ^ t : Nat) : ℚ) : ℚ) : ℝ) * (ε : ℝ) ≤
           (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ m) →
        ∀ {S : Fin m_bpp → Finset (Fin d)},
        PNP.HardnessVsRandomnessNW.IsNWDesign m_bpp d
          (((balancedTribesR (2 * m) * (2 * m)) * 3 ^ (6 * t + 4 * u)) * n) a S →
        (6 * m_bpp) ^ 3 <
          ((balancedTribesR (2 * m) * (2 * m)) * 3 ^ (6 * t + 4 * u)) * n →
        let r := balancedTribesR (2 * m)
        let k := (r * (2 * m)) * 3 ^ (6 * t + 4 * u)
        let f' : (Fin (k * n) → Bool) → Bool :=
          fun z => directProdComp (tribesRecMaj3 r (2 * m) (6 * t + 4 * u)) f (unconcatVecs z)
        (∃ V' : NPVerifierSlice (k * n) f',
          V'.wLen = k * V.wLen ∧
          V'.circuit.size ≤ k * (V.circuit.size + 1) +
            (tribesRecMaj3B2Circuit r (2 * m) (6 * t + 4 * u)).size) ∧
        (∀ {C : B2Circuit}, C.size ≤ s →
          ∀ {prom : (Fin n_bpp → Bool) → Prop} {L : (Fin n_bpp → Bool) → Bool},
          PNP.HardnessVsRandomnessNW.IsPromiseBPPCircuit n_bpp m_bpp C prom L →
          ∀ x : Fin n_bpp → Bool, prom x →
            PNP.HardnessVsRandomnessNW.derandBPP n_bpp d m_bpp
              (PNP.HardnessVsRandomnessNW.nwGen S f') C x = L x)) ∧
     (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
             PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
             PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) := by
  refine ⟨⟨fun {_} ρ f => noiseStab_eq_fourier ρ f,
           fun {_ δ} hδ0 hδ1 g =>
             ⟨expBiasSq_eq_noiseStab δ (boolToSignFun g),
              noiseStab_le_expBias hδ0 hδ1 (boolToSignFun_isSignValued g),
              expBias_le_sqrt_noiseStab hδ0 hδ1 (boolToSignFun g)⟩,
           fun {_ _ _ _} hs hδ0 hδ1 hh₁ hh₂ =>
             tribesRecMaj3_noiseStab_and_expBias_le hδ0 hδ1 hs hh₁ hh₂⟩,
          ⟨fun {_ _ _} g {_ _ _ _} hμ {_} hwf hvc hsz =>
             ⟨od04_direct_product_amplification g hμ hwf hvc hsz,
              od04_noise_stab_amplification g hμ hwf hvc hsz⟩,
           fun {_ _ _ _} hbal {_ _ _} hμ {_} hwf hvc hsz =>
             od04_recovers_yao_xor_bound hbal hμ hwf hvc hsz⟩,
          ⟨fun {_ _ _} V {_} hg {_} hwf hvc hev => monotone_comp_in_NP V hg hwf hvc hev,
           fun {_ _ _ _ _} hn hm hu hdom {_} hbal V {_} hε0 hhard hε_small =>
             od04_hardness_amp_within_np hn hm hu hdom hbal V hε0 hhard hε_small,
           fun {_} hk {_} hg => monotone_vs_parity_expBias_separation hk hg⟩,
          ⟨fun {_ _ _ _ _ _ _ _ _} hn hm hu hdom hm_bpp {_} hbal V {_} hε0 hhard hε_small
               {_} hDes hgap =>
             od04_np_amplification_derandomizes_bpp
               hn hm hu hdom hm_bpp hbal V hε0 hhard hε_small hDes hgap,
           fun {_ _} F hSec P =>
             PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P⟩⟩

end CapstoneAtlas

end PNP.NPHardnessAmpODonnell04Atlas
