/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AC0ParityLowerBound
import PNP.GKKRWHypercontractivityKKLCore
import PNP.HardnessVsRandomnessNW
import PNP.MOO10HypercontractivityInvarianceCore
import PNP.MOO10LowInfluenceGaussianInvarianceCore
import PNP.MOO10NoiseStabilityInvarianceTheorem
import PNP.NaturalProofsBarrier
import PNP.ThresholdAndNaturalProofsFrontier

/-!
# Atlas: Noise Stability of Functions with Low Influences (Mossel–O'Donnell–Oleszkiewicz, 2010)

This atlas packages the four-module Lean 4 formalization of the invariance principle and
noise-stability theory of Elchanan Mossel, Ryan O'Donnell, and Krzysztof Oleszkiewicz,
*"Noise Stability of Functions with Low Influences: Invariance and Optimality"*,
*Annals of Mathematics* 171(1):295–341 (2010), `doi:10.4007/annals.2010.171.295`
(preliminary version *FOCS 2005*, `doi:10.1109/sfcs.2005.53`), and connects it to five
published modules in `PNP/`:

- `PNP.GKKRWHypercontractivityKKLCore` (Boolean Fourier characters and `(2 → 2m)` hypercontractivity),
- `PNP.ThresholdAndNaturalProofsFrontier` (majority/LTF depth-2 lower bounds and discrepancy barrier),
- `PNP.AC0ParityLowerBound` (`PARITY` low-degree failure and Razborov–Rudich polynomial barrier),
- `PNP.HardnessVsRandomnessNW` (Nisan–Wigderson computational pseudorandomness synthesis), and
- `PNP.NaturalProofsBarrier` (diagonal hardness beyond natural proofs).

## Architecture

1. `PNP.MOO10HypercontractivityInvarianceCore`: multilinear polynomials `evalPoly Q`,
   coordinate influences `infCoord`, total influence `totalInf`, variance `variance`,
   finite-support product ensembles `FinRV` / `Ensemble n` (including `rademacherRV`,
   three-point `N(0, 1)`-moment-matched `discreteGauss3RV`, and standardized `m`-bit binomial
   CLT variables `stdBinomRV m`), exact general-ensemble `(2, 4)`-hypercontractivity
   `moo10_bonami_2_4_hypercontractivity`, exact 3rd- and 4th-order Taylor remainder bounds
   (`HasTaylorBound3`, `HasTaylorBound4`), and the explicit piecewise degree-9 `C^4` mollifier
   `smoothClipDistSq ε` for `dist(t, [0, 1])^2`.
2. `PNP.MOO10LowInfluenceGaussianInvarianceCore`: unconditional `n`-step non-linear Lindeberg
   invariance (`moo10_lindeberg_invariance_order3` with `O_d(C_3 √τ)` error for arbitrary
   moment-2 matched ensembles, and sharp `moo10_lindeberg_invariance_order4` with `O_d(C_4 τ)`
   error for moment-3 matched / symmetric ensembles), Boolean Fourier inversion and Parseval,
   Markov-kernel `[0, 1]`-contraction of `T_ρ`, and the degree-`≤ d` truncation bridge.
3. `PNP.MOO10NoiseStabilityInvarianceTheorem`: correlated-ensemble noise stability
   `ensembleNoiseStab`, unconditional `[0, 1]`-clipping distance invariance, the headline
   unconditional MOO10 Noise-Stability Invariance Theorem (`moo10_noise_stability_invariance`
   and its `stdBinomEnsemble` CLT specialization), exact sharpness witnesses
   (`Stab_ρ(Dictator) = ρ`, `Stab_ρ(MAJ_3) = (3/4) ρ + (1/4) ρ^3`, `Stab_ρ(PARITY_n) = ρ^n`,
   strict Dictator-beats-`MAJ_3` separation, and the `ρ = 1/2` hierarchy
   `1/3 < 13/32 < 1/2`), and the conditional Majority-Is-Stablest corollary
   `moo10_majority_is_stablest_of_borell` parameterized explicitly by `BorellGaussianIsoperimetry`.
4. `PNP.InvariancePrincipleMOO10Atlas` (this module): exact Fourier/hypercontractivity bridge
   to `PNP.GKKRWHypercontractivityKKLCore`, cross-atlas bridges to `ThresholdAndNaturalProofsFrontier`,
   `AC0ParityLowerBound`, `HardnessVsRandomnessNW`, and `NaturalProofsBarrier`, and the unified
   capstone `invariance_principle_moo10_atlas`.

## Honest Scope Notes

- **What is proved outright (100% unconditional, standard axioms only).** Everything in M1,
  M2, Sections 1–4 of M3, and all bridges in M4 uses only `[propext, Classical.choice, Quot.sound]`:
  finite-support product-ensemble `(2, 4)`-hypercontractivity, explicit `C^4` smooth clipping
  mollification, 3rd-order (`O_d(√τ)`) and sharp 4th-order (`O_d(τ)`) non-linear Lindeberg
  invariance, `T_ρ` `[0, 1]`-contraction and degree-`≤ d` truncation, the full MOO10
  Noise-Stability Invariance transfer to arbitrary `(C, B₃)`-hypercontractive ensembles
  (including `stdBinomEnsemble m n` and `discreteGauss3Ensemble n`), and the concrete
  Dictator / `MAJ_3` / `PARITY_n` stability formulas and separations.
- **What is parameterized by an explicit hypothesis.** Borell's continuous Gaussian
  isoperimetric theorem (that halfspaces maximize Gaussian noise stability `Stab_ρ` at fixed
  mean, yielding `(2 / π) arcsin ρ` for balanced functions) is NOT formalized from scratch in
  measure theory; instead it is stated cleanly as the named proposition
  `BorellGaussianIsoperimetry ρ Λ Y`, from which `moo10_majority_is_stablest_of_borell` and
  `moo10_majority_is_stablest_balanced_pm_of_borell` derive the Majority-Is-Stablest ceiling
  on the Boolean hypercube with zero custom Lean axioms.
- **Finite-support ensembles.** Expectations are formulated over arbitrary finite-support
  product random variables (`FinRV` / `Ensemble n`), which cover Rademacher bits, moment-matched
  discrete Gaussians `{-√3, 0, +√3}`, and arbitrarily fine standardized binomial CLT
  approximations `stdBinomEnsemble m n` without importing heavy Lebesgue-integration machinery.
-/

set_option autoImplicit false

namespace PNP.MOO10Atlas

open Finset
open PNP.MOO10HypercontractivityInvarianceCore
open PNP.MOO10LowInfluenceGaussianInvarianceCore
open PNP.MOO10NoiseStabilityInvarianceTheorem

noncomputable section

/-! ## Section 1: Exact Fourier and hypercontractivity bridge to `GKKRWHypercontractivityKKLCore` -/

/-- Support subset of a Boolean character index `s : Fin n → Bool`. -/
def supportFinset {n : ℕ} (s : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => s i = true)

/-- Indicator vector of a subset `S : Finset (Fin n)`. -/
def indicatorVec {n : ℕ} (S : Finset (Fin n)) : Fin n → Bool :=
  fun i => decide (i ∈ S)

/-- `supportFinset` and `indicatorVec` form an explicit equivalence `(Fin n → Bool) ≃ Finset (Fin n)`. -/
def boolVecEquivFinset (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun := supportFinset
  invFun := indicatorVec
  left_inv := fun s => by
    ext i
    unfold indicatorVec supportFinset
    cases hs : s i <;> simp [hs]
  right_inv := fun S => by
    ext i
    simp [supportFinset, indicatorVec]

/-- Exact character agreement between `GKKRWHypercontractivityKKLCore.chi` and MOO10's
`monomial (supportFinset s) (boolVecToSign x)`. -/
theorem chi_eq_monomial_boolVecToSign {n : ℕ} (s x : Fin n → Bool) :
    PNP.GKKRWHypercontractivityKKLCore.chi s x =
      monomial (supportFinset s) (boolVecToSign x) := by
  unfold PNP.GKKRWHypercontractivityKKLCore.chi PNP.GKKRWHypercontractivityKKLCore.sgn
    monomial supportFinset boolVecToSign boolToSign
  rw [← Finset.univ_inter (Finset.univ.filter (fun i : Fin n => s i = true)),
    ← Finset.prod_ite_mem]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases hs : s i <;> simp [hs]

/-- Hamming weight `GKKRWHypercontractivityKKLCore.wt s` equals `(supportFinset s).card`. -/
theorem wt_eq_card_supportFinset {n : ℕ} (s : Fin n → Bool) :
    PNP.GKKRWHypercontractivityKKLCore.wt s = (supportFinset s).card := by
  unfold PNP.GKKRWHypercontractivityKKLCore.wt supportFinset
  rw [Finset.card_filter]

/-- Exact equality between `GKKRW`'s `noiseEval ρ c x` and MOO10's `evalPoly (noisePoly ρ Q)`. -/
theorem noiseEval_eq_evalPoly_noisePoly {n : ℕ} (ρ : ℝ) (c : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) :
    PNP.GKKRWHypercontractivityKKLCore.noiseEval ρ c x =
      evalPoly (noisePoly ρ (fun S => c (indicatorVec S))) (boolVecToSign x) := by
  unfold PNP.GKKRWHypercontractivityKKLCore.noiseEval evalPoly noisePoly
  rw [← Equiv.sum_comp (boolVecEquivFinset n).symm]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hwt : PNP.GKKRWHypercontractivityKKLCore.wt (indicatorVec S) = S.card := by
    rw [wt_eq_card_supportFinset]
    exact (boolVecEquivFinset n).right_inv S |> congrArg Finset.card
  have hchi : PNP.GKKRWHypercontractivityKKLCore.chi (indicatorVec S) x =
      monomial S (boolVecToSign x) := by
    rw [chi_eq_monomial_boolVecToSign]
    have hsup : supportFinset (indicatorVec S) = S := (boolVecEquivFinset n).right_inv S
    rw [hsup]
  change ρ ^ PNP.GKKRWHypercontractivityKKLCore.wt (indicatorVec S) * c (indicatorVec S) *
      PNP.GKKRWHypercontractivityKKLCore.chi (indicatorVec S) x = _
  rw [hwt, hchi]

/-- Bridge pairing `GKKRWHypercontractivityKKLCore`'s Boolean `(2 → 2m)` Bonami–Beckner
hypercontractivity with MOO10's general product-ensemble `(2, 4)`-hypercontractivity. -/
theorem gkkrw_moo10_hypercontractivity_bridge :
    (∀ (m : ℕ) (_hm : 1 ≤ m) (ρ : ℝ) (_hρm : ρ ^ 2 * (2 * m - 1) ≤ 1)
      (n : ℕ) (c : (Fin n → Bool) → ℝ),
      ∑ x, (PNP.GKKRWHypercontractivityKKLCore.noiseEval ρ c x) ^ (2 * m) ≤
        (2 : ℝ) ^ n * (∑ s, c s ^ 2) ^ m) ∧
    (∀ (n d : ℕ) (E : Ensemble n) (C : ℝ) (_hC : 1 ≤ C)
      (_hE : ∀ i : Fin n, IsHypercontractive24 (E i) C)
      (Q : Finset (Fin n) → ℝ) (_hdeg : HasDegLe Q d),
      expectProd E (fun x => (evalPoly Q x) ^ 4) ≤ C ^ (2 * d) * (l2Sq Q) ^ 2) :=
  ⟨fun m hm ρ hρm n c =>
    PNP.GKKRWHypercontractivityKKLCore.hypercontractive_bonami_beckner m hm ρ hρm n c,
   fun _ _ _ _ hC hE _ hdeg => moo10_bonami_2_4_hypercontractivity hC hE hdeg⟩

/-! ## Section 2: Bridges to Threshold/TC0, AC0 Parity, NW Pseudorandomness, and Natural Proofs -/

/-- Bridge pairing MOO10's noise-stability analysis of `MAJ_3` vs. `Dictator` with the
`TC⁰` majority/LTF lower bound and discrepancy natural-proofs barrier in
`PNP.ThresholdAndNaturalProofsFrontier`. -/
theorem threshold_majority_frontier_bridge :
    (∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      noiseStab ρ maj3PM < noiseStab ρ (dictatorPM (0 : Fin 3))) ∧
    (∀ (n A k : Nat) (C : PNP.ThresholdAndNaturalProofsFrontier.Depth2MAJLTFCircuit (2 * n)),
      (∀ g ∈ C.gates, g.weightSum ≤ A * (n + 2) ^ k) →
      (∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
        ∀ y ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
        C.eval (x ++ y) = PNP.ThresholdAndNaturalProofsFrontier.ip2 x y) →
      2 ^ (n / 2) ≤ (C.gates.length + 1) * (2 * A * (n + 2) ^ k + 1)) :=
  ⟨fun _ h0 h1 => (dictator_strictly_beats_maj3 h0 h1).1,
   fun n A k C hW hcomp =>
     PNP.ThresholdAndNaturalProofsFrontier.ip2_depth2_polyweight_requires_exp_size
       n A k C hW hcomp⟩

/-- Bridge pairing MOO10's exponential noise-stability decay of `PARITY_n`
(`Stab_ρ(PARITY_n) = ρ^n`, unit coordinate influences) with the low-degree polynomial
failure and Razborov–Rudich barrier in `PNP.AC0ParityLowerBound`. -/
theorem ac0_parity_noise_bridge :
    (∀ (n : ℕ) (ρ : ℝ), noiseStab ρ (parityPM n) = ρ ^ n) ∧
    (∀ (n : ℕ) (i : Fin n), infCoord (fourierCoeff (parityPM n)) i = 1) ∧
    (∀ (n : Nat),
      PNP.AC0ParityLowerBound.failsLowDegreeSpan (fun m => m / 4) 32 n
        (PNP.AC0ParityLowerBound.parityTable n) = true) :=
  ⟨noiseStab_parityPM, infCoord_parityPM,
   fun n => PNP.AC0ParityLowerBound.parity_satisfies_failsLowDegreeSpan n⟩

/-- Bridge pairing MOO10's analytic pseudorandomness (low-influence multilinear polynomials
are fooled by any moment-matched product ensemble) with Nisan–Wigderson computational
pseudorandomness in `PNP.HardnessVsRandomnessNW`. -/
theorem nw_pseudorandomness_invariance_bridge :
    (∀ (n d : ℕ) (X Y : Ensemble n) (C B₃ τ C₃ : ℝ),
      1 ≤ C → 0 ≤ B₃ →
      (∀ i : Fin n, IsHypercontractive24 (X i) C) →
      (∀ i : Fin n, IsHypercontractive24 (Y i) C) →
      (∀ i : Fin n, (X i).expect (fun t => |t| ^ 3) ≤ B₃) →
      (∀ i : Fin n, (Y i).expect (fun t => |t| ^ 3) ≤ B₃) →
      ∀ (Q : Finset (Fin n) → ℝ), HasDegLe Q d → (∀ i : Fin n, infCoord Q i ≤ τ) →
      ∀ (ψ ψ₁ ψ₂ : ℝ → ℝ), HasTaylorBound3 ψ ψ₁ ψ₂ C₃ →
      |expectProd X (fun x => ψ (evalPoly Q x)) - expectProd Y (fun x => ψ (evalPoly Q x))| ≤
        (C₃ / 3) * B₃ * C ^ (d - 1) * Real.sqrt τ * totalInf Q) ∧
    (∀ {q ℓ a : Nat} (hprime : Nat.Prime q) (hq : ℓ ≤ q),
      PNP.HardnessVsRandomnessNW.IsNWDesign (q ^ (a + 1)) (q ^ 2) ℓ a
        (PNP.HardnessVsRandomnessNW.polyNWDesign q ℓ a hq hprime.pos)) :=
  ⟨fun _ _ _ _ _ _ _ _ hC hB₃ hX hY hX3 hY3 _ hdeg hinf _ _ _ hψ =>
    moo10_lindeberg_invariance_order3 hC hB₃ hX hY hX3 hY3 hdeg hinf hψ,
   fun hprime hq => PNP.HardnessVsRandomnessNW.hardness_vs_randomness_synthesis.1 hprime hq⟩

/-- Bridge connecting MOO10's invariance principle with the diagonal hardness witness beyond
natural proofs in `PNP.NaturalProofsBarrier`. -/
theorem natural_proofs_invariance_bridge :
    (∀ (n m d : ℕ), 1 ≤ m → ∀ (τ C₄ : ℝ) (Q : Finset (Fin n) → ℝ),
      HasDegLe Q d → (∀ i : Fin n, infCoord Q i ≤ τ) →
      ∀ (ψ ψ₁ ψ₂ ψ₃ : ℝ → ℝ), HasTaylorBound4 ψ ψ₁ ψ₂ ψ₃ C₄ →
      |expectProd (rademacherEnsemble n) (fun x => ψ (evalPoly Q x)) -
          expectProd (stdBinomEnsemble m n) (fun x => ψ (evalPoly Q x))| ≤
        (C₄ / 4) * 3 ^ (2 * (d - 1)) * τ * totalInf Q) ∧
    (Primrec₂ PNP.ConstructiveKarpLipton.firstHardTable ∧
      Primrec₂ PNP.NaturalProofsBarrier.switchedHardTable) :=
  ⟨fun _ _ _ hm _ _ _ hdeg hinf _ _ _ _ hψ =>
    moo10_rademacher_vs_stdBinom_order4 hm hdeg hinf hψ,
   ⟨PNP.NaturalProofsBarrier.firstHardTable_primrec,
    PNP.NaturalProofsBarrier.switchedHardTable_primrec⟩⟩

/-! ## Section 3: Unified Capstone Atlas (`InvariancePrincipleMOO10Atlas`) -/

/-- Bundled capstone statement for the Mossel–O'Donnell–Oleszkiewicz (2010) Invariance
Principle, Noise-Stability Transfer, Sharpness Witnesses, Conditional Majority-Is-Stablest,
and Live `PNP/` Cross-Atlas Bridges. See the module header for honest scope notes. -/
structure InvariancePrincipleMOO10Atlas : Prop where
  -- Unconditional `(2, 4)`-hypercontractivity for general finite-support product ensembles.
  hypercontractivity_2_4 :
    ∀ (n d : ℕ) (E : Ensemble n) (C : ℝ), 1 ≤ C →
      (∀ i : Fin n, IsHypercontractive24 (E i) C) →
      ∀ (Q : Finset (Fin n) → ℝ), HasDegLe Q d →
      expectProd E (fun x => (evalPoly Q x) ^ 4) ≤ C ^ (2 * d) * (l2Sq Q) ^ 2
  -- Unconditional 3rd-order non-linear Lindeberg invariance (`O_d(C_3 √τ)`).
  lindeberg_invariance_order3 :
    ∀ (n d : ℕ) (X Y : Ensemble n) (C B₃ τ C₃ : ℝ), 1 ≤ C → 0 ≤ B₃ →
      (∀ i : Fin n, IsHypercontractive24 (X i) C) →
      (∀ i : Fin n, IsHypercontractive24 (Y i) C) →
      (∀ i : Fin n, (X i).expect (fun t => |t| ^ 3) ≤ B₃) →
      (∀ i : Fin n, (Y i).expect (fun t => |t| ^ 3) ≤ B₃) →
      ∀ (Q : Finset (Fin n) → ℝ), HasDegLe Q d → variance Q ≤ 1 →
      (∀ i : Fin n, infCoord Q i ≤ τ) →
      ∀ (ψ ψ₁ ψ₂ : ℝ → ℝ), HasTaylorBound3 ψ ψ₁ ψ₂ C₃ →
      |expectProd X (fun x => ψ (evalPoly Q x)) - expectProd Y (fun x => ψ (evalPoly Q x))| ≤
        (C₃ / 3) * B₃ * C ^ (d - 1) * (d : ℝ) * Real.sqrt τ
  -- Unconditional sharp 4th-order Lindeberg invariance (`O_d(C_4 τ)`) for moment-3 matched
  -- ensembles, including Rademacher vs. `{-√3, 0, +√3}` and standardized binomial CLT ensembles.
  lindeberg_invariance_order4 :
    ∀ (n d : ℕ) (X Y : Ensemble n) (C B₄ τ C₄ : ℝ), 1 ≤ C → 0 ≤ B₄ → 0 ≤ τ →
      (∀ i : Fin n, IsHypercontractive24 (X i) C) →
      (∀ i : Fin n, IsHypercontractive24 (Y i) C) →
      (∀ i : Fin n, (X i).expect (fun t => t ^ 3) = (Y i).expect (fun t => t ^ 3)) →
      (∀ i : Fin n, (X i).expect (fun t => t ^ 4) ≤ B₄) →
      (∀ i : Fin n, (Y i).expect (fun t => t ^ 4) ≤ B₄) →
      ∀ (Q : Finset (Fin n) → ℝ), HasDegLe Q d → variance Q ≤ 1 →
      (∀ i : Fin n, infCoord Q i ≤ τ) →
      ∀ (ψ ψ₁ ψ₂ ψ₃ : ℝ → ℝ), HasTaylorBound4 ψ ψ₁ ψ₂ ψ₃ C₄ →
      |expectProd X (fun x => ψ (evalPoly Q x)) - expectProd Y (fun x => ψ (evalPoly Q x))| ≤
        (C₄ / 12) * B₄ * C ^ (2 * (d - 1)) * (d : ℝ) * τ
  -- Unconditional `T_ρ` `[0, 1]`-contraction and degree-`≤ d` truncation error bound.
  noise_truncation_bridge :
    (∀ (n : ℕ) (ρ : ℝ), -1 ≤ ρ → ρ ≤ 1 →
      ∀ (f : (Fin n → Bool) → ℝ), (∀ y, 0 ≤ f y ∧ f y ≤ 1) →
      ∀ x, 0 ≤ noiseOp ρ f x ∧ noiseOp ρ f x ≤ 1) ∧
    (∀ (n d : ℕ) (ρ : ℝ), |ρ| ≤ 1 → ∀ (Q : Finset (Fin n) → ℝ),
      l2Sq (fun S => noisePoly ρ Q S - truncPoly d (noisePoly ρ Q) S) ≤ ρ ^ (2 * d) * l2Sq Q ∧
      ∀ i : Fin n, infCoord (truncPoly d (noisePoly ρ Q)) i ≤ infCoord Q i)
  -- Unconditional MOO10 Noise-Stability Invariance Theorem for arbitrary `(C, B₃)` ensembles.
  noise_stability_invariance :
    ∀ (C B₃ ρ η : ℝ), 3 ≤ C → 1 ≤ B₃ → 0 ≤ ρ → ρ < 1 → 0 < η →
      ∃ (γ : ℝ) (d : ℕ) (τ₀ : ℝ), 0 < γ ∧ γ < 1 ∧ 0 < τ₀ ∧
        ∀ (n : ℕ) (Y : Ensemble n)
          (_hY : ∀ i : Fin n, IsHypercontractive24 (Y i) C)
          (_hY3 : ∀ i : Fin n, (Y i).expect (fun t => |t| ^ 3) ≤ B₃)
          (f : (Fin n → Bool) → ℝ)
          (_hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
          (_hinf : ∀ i : Fin n, infCoord (fourierCoeff f) i ≤ τ₀),
          let Q := truncPoly d (noisePoly γ (fourierCoeff f))
          let g : (Fin n → ℝ) → ℝ := fun y => clip01 (evalPoly Q y)
          (∀ y, 0 ≤ g y ∧ g y ≤ 1) ∧
          expectProd Y (fun y => clipDistSq (evalPoly Q y)) ≤ η ∧
          |expectProd Y g - expectBool f| ≤ η ∧
          |noiseStab ρ f - ensembleNoiseStab Y ρ g| ≤ η
  -- Unconditional Dictator vs. `MAJ_3` sharpness separation and `ρ = 1/2` hierarchy witness.
  dictator_vs_maj3_sharpness :
    (∀ ρ : ℝ, noiseStab ρ (dictatorPM (0 : Fin 3)) = ρ ∧
      noiseStab ρ maj3PM = (3 / 4) * ρ + (1 / 4) * ρ ^ 3) ∧
    (∀ ρ : ℝ, 0 < ρ → ρ < 1 →
      noiseStab ρ maj3PM < noiseStab ρ (dictatorPM (0 : Fin 3))) ∧
    (borellBalancedStabPM (1 / 2) = 1 / 3 ∧
      borellBalancedStabPM (1 / 2) < noiseStab (1 / 2) maj3PM ∧
      noiseStab (1 / 2) maj3PM < noiseStab (1 / 2) (dictatorPM (0 : Fin 3)))
  -- Conditional Majority-Is-Stablest theorem derived cleanly from `BorellGaussianIsoperimetry`.
  majority_is_stablest_of_borell :
    ∀ (ρ η : ℝ) (Λ : ℝ → ℝ) (Y : ℕ → ∀ n : ℕ, Ensemble n),
      BorellGaussianIsoperimetry ρ Λ Y →
      Λ (1 / 2) = borellBalancedStab01 ρ →
      0 ≤ ρ → ρ < 1 → 0 < η →
      ∃ τ₀ > 0, ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ),
        (∀ x, |f x| ≤ 1) →
        expectBool f = 0 →
        (∀ i : Fin n, infCoord (fourierCoeff f) i ≤ τ₀) →
        noiseStab ρ f ≤ borellBalancedStabPM ρ + η
  -- Exact character/hypercontractivity bridge to `PNP.GKKRWHypercontractivityKKLCore`.
  gkkrw_bridge :
    (∀ (n : ℕ) (s x : Fin n → Bool),
      PNP.GKKRWHypercontractivityKKLCore.chi s x =
        monomial (supportFinset s) (boolVecToSign x)) ∧
    (∀ (m : ℕ) (_hm : 1 ≤ m) (ρ : ℝ) (_hρm : ρ ^ 2 * (2 * m - 1) ≤ 1)
      (n : ℕ) (c : (Fin n → Bool) → ℝ),
      ∑ x, (PNP.GKKRWHypercontractivityKKLCore.noiseEval ρ c x) ^ (2 * m) ≤
        (2 : ℝ) ^ n * (∑ s, c s ^ 2) ^ m)
  -- Cross-atlas bridges to `ThresholdAndNaturalProofsFrontier`, `AC0ParityLowerBound`, and
  -- `HardnessVsRandomnessNW`.
  complexity_frontier_bridges :
    (∀ (n A k : Nat) (C : PNP.ThresholdAndNaturalProofsFrontier.Depth2MAJLTFCircuit (2 * n)),
      (∀ g ∈ C.gates, g.weightSum ≤ A * (n + 2) ^ k) →
      (∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
        ∀ y ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
        C.eval (x ++ y) = PNP.ThresholdAndNaturalProofsFrontier.ip2 x y) →
      2 ^ (n / 2) ≤ (C.gates.length + 1) * (2 * A * (n + 2) ^ k + 1)) ∧
    (∀ (n : ℕ) (ρ : ℝ), noiseStab ρ (parityPM n) = ρ ^ n) ∧
    (∀ (n : Nat),
      PNP.AC0ParityLowerBound.failsLowDegreeSpan (fun m => m / 4) 32 n
        (PNP.AC0ParityLowerBound.parityTable n) = true) ∧
    (∀ {q ℓ a : Nat} (hprime : Nat.Prime q) (hq : ℓ ≤ q),
      PNP.HardnessVsRandomnessNW.IsNWDesign (q ^ (a + 1)) (q ^ 2) ℓ a
        (PNP.HardnessVsRandomnessNW.polyNWDesign q ℓ a hq hprime.pos))

/-- Proof of the unified MOO10 Invariance Principle Atlas. -/
theorem invariance_principle_moo10_atlas : InvariancePrincipleMOO10Atlas where
  hypercontractivity_2_4 := fun _ _ _ _ hC hE _ hdeg =>
    moo10_bonami_2_4_hypercontractivity hC hE hdeg
  lindeberg_invariance_order3 := fun _ _ _ _ _ _ _ _ hC hB₃ hX hY hX3 hY3 _ hdeg hvar hinf
      _ _ _ hψ =>
    moo10_lindeberg_invariance_order3_var_le_one hC hB₃ hX hY hX3 hY3 hdeg hvar hinf hψ
  lindeberg_invariance_order4 := fun _ _ _ _ _ _ _ _ hC hB₄ hτ hX hY h3m hX4 hY4 _ hdeg hvar hinf
      _ _ _ _ hψ =>
    moo10_lindeberg_invariance_order4_var_le_one hC hB₄ hτ hX hY h3m hX4 hY4 hdeg hvar hinf hψ
  noise_truncation_bridge :=
    ⟨fun _ _ hρ1 hρ2 _ hf x => noiseOp_mem_Icc hρ1 hρ2 hf x,
     fun _ _ _ hρ Q => ⟨l2Sq_noisePoly_sub_trunc hρ Q, fun i => infCoord_trunc_noise_le hρ Q i⟩⟩
  noise_stability_invariance := fun _ _ _ _ hC hB₃ hρ0 hρ1 hη =>
    moo10_noise_stability_invariance hC hB₃ hρ0 hρ1 hη
  dictator_vs_maj3_sharpness :=
    ⟨fun ρ => ⟨noiseStab_dictatorPM (0 : Fin 3) ρ, noiseStab_maj3PM ρ⟩,
     fun _ h0 h1 => (dictator_strictly_beats_maj3 h0 h1).1,
     half_stability_hierarchy⟩
  majority_is_stablest_of_borell := fun _ _ _ _ hBorell hΛhalf hρ0 hρ1 hη =>
    moo10_majority_is_stablest_balanced_pm_of_borell hBorell hΛhalf hρ0 hρ1 hη
  gkkrw_bridge :=
    ⟨fun _ s x => chi_eq_monomial_boolVecToSign s x,
     fun m hm ρ hρm n c =>
       PNP.GKKRWHypercontractivityKKLCore.hypercontractive_bonami_beckner m hm ρ hρm n c⟩
  complexity_frontier_bridges :=
    ⟨fun n A k C hW hcomp =>
       PNP.ThresholdAndNaturalProofsFrontier.ip2_depth2_polyweight_requires_exp_size
         n A k C hW hcomp,
     noiseStab_parityPM,
     fun n => PNP.AC0ParityLowerBound.parity_satisfies_failsLowDegreeSpan n,
     fun hprime hq => PNP.HardnessVsRandomnessNW.hardness_vs_randomness_synthesis.1 hprime hq⟩

end

end PNP.MOO10Atlas
