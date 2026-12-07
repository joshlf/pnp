/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.ProductStateSwapTestQMA2Core
import PNP.Shor04ChannelAdditivityEquivCore

/-!
# Hayden–Winter (2008) Quantum Rényi Output Entropy Non-Additivity & Werner–Holevo `p > 4.79`

This module formalizes the maximal `p`-norm / quantum Rényi output entropy (`S_p`, `p > 1`)
counterexamples to channel additivity of Hayden and Winter (*Commun. Math. Phys.* 284:263–290,
2008, `doi:10.1007/s00220-008-0624-0`) together with the explicit deterministic `d = 3`
Werner–Holevo counterexample (`W_3`):

1. **Quantum Rényi Entropy `S_p` & Maximal `p`-Norm (`Section 1`):**
   - Defines `renyiTracePow ρ p := ∑ i, λ_i ^ p`, `renyiEntropy ρ p := (1 / (1 - p)) log Tr(ρ^p)`,
     `minRenyiOutputEntropy Φ p`, and integer-power `renyiPurityNat ρ n := Re Tr(ρ^n)`.
   - Proves unitary invariance, tensor multiplicativity `Tr((ρ ⊗ σ)^p) = Tr(ρ^p) Tr(σ^p)`,
     subadditivity `S_p^{min}(Φ₁ ⊗ Φ₂) ≤ S_p^{min}(Φ₁) + S_p^{min}(Φ₂)`, and the Fano-free
     max-eigenvalue upper bound `S_p(ρ) ≤ -(p / (p - 1)) log q` whenever `q ≤ Re ⟨φ, ρ φ⟩`.
2. **Hayden–Winter Conjugate-Isometry Bell Overlap (`Section 2`):**
   - Formalizes maximally entangled states `|Ω_k⟩` and conjugate channels `Φ̄` (`K̄_i = K_i^*`).
   - Proves the exact Bell-overlap identity
     `⟨Ω_d | (Φ ⊗ Φ̄)(Ω_k) | Ω_d⟩ = (1 / (k d)) ∑_{i,j} |Tr(K_jᴴ K_i)|^2` and derives the
     deterministic Cauchy–Schwarz lower bound `⟨Ω_d | (Φ ⊗ Φ̄)(Ω_k) | Ω_d⟩ ≥ k / (d e)` for any
     CPTP channel with `e` Kraus operators (`≥ 1 / 2` when `e = 2` and `k = d`).
3. **Deterministic `d = 3` Werner–Holevo Channel `W_3` (`Section 3`):**
   - Constructs `wernerHolevo3` explicitly from three rank-2 antisymmetric Kraus operators and
     proves CPTP, unitality (`W_3(I_3 / 3) = I_3 / 3`), self-conjugacy (`W̄_3 = W_3`), and
     constant pure-state output spectrum `{0, 1/2, 1/2}` (`S_min(W_3) = log 2`,
     `S_p^{min}(W_3) = log 2` for all `p > 1`).
   - Computes `(W_3 ⊗ W_3)(Ω_3) = (1/12) I_9 + (1/4) Ω_3` with exact eigenvalues `1/3` (×1) and
     `1/12` (×8), establishing:
     - Exact Bell overlap `⟨Ω_3 | (W_3 ⊗ W_3)(Ω_3) | Ω_3⟩ = 1/3` (matching `k / (d e) = 3 / (3 · 3)`
       and separating `W_3` from Hayden–Winter's `e = 2, k = d` `1/2` regime);
     - Certified `p = 5` violation via `decide` (`43 / 10368 > 1 / 256`, `S_{5,2} < 2`) and
       all-`p ≥ 5` non-additivity `S_p^{min}(W_3 ⊗ W_3) < 2 · S_p^{min}(W_3)`.
4. **Mandatory `p = 1` von Neumann MOE Guard (`Section 4`):**
   - Explicitly separates `p > 1` Rényi non-additivity from `p = 1` von Neumann MOE by proving
     `S((W_3 ⊗ W_3)(Ω_3)) = (4/3) log 2 + log 3 > 2 log 2 = 2 · S_min(W_3)`, showing that `W_3`
     does **not** violate `p = 1` minimum output entropy on `Ω_3`.

## Prior-Art Attribution

Related Lean 4 quantum information developments are explicitly credited without duplication:
- `https://github.com/LionSR/QICLean` (`ParallelTransposeDepolarizing.lean`, `Superactivation.lean`,
  `DistillationNonadditivity.lean`, `TensorAdditivity.lean`);
- `https://github.com/google-deepmind/formal-papers` (`InformationTheory/ChannelCapacity/Holevo.lean`,
  `Quantum/Entropy/Holevo.lean`);
- `https://github.com/cslib-community/cslib-frontier` (`QuantumHolevo.lean`).
-/

set_option autoImplicit false

namespace PNP.HaydenWinterRenyiViolationCore

open scoped BigOperators ComplexConjugate ComplexOrder
open Finset Matrix
open PNP.ProductStateSwapTestQMA2Core
open PNP.Shor04ChannelAdditivityEquivCore

/-! ## Section 1: Quantum Rényi Output Entropy `S_p` (`p > 1`) & Purity Bounds -/

/-- Spectral `p`-norm trace `Tr(ρ^p) = ∑ i, λ_i ^ p` for `p > 1`. -/
noncomputable def renyiTracePow {α : Type*} [Fintype α] [DecidableEq α]
    (ρ : DensityMat α) (p : ℝ) : ℝ :=
  ∑ i : α, (ρ.psd.isHermitian.eigenvalues i) ^ p

/-- Order-`p` quantum Rényi entropy `S_p(ρ) = (1 / (1 - p)) * log Tr(ρ^p)` (natural log). -/
noncomputable def renyiEntropy {α : Type*} [Fintype α] [DecidableEq α]
    (ρ : DensityMat α) (p : ℝ) : ℝ :=
  (1 / (1 - p)) * Real.log (renyiTracePow ρ p)

/-- Integer-order matrix purity `Re Tr(ρ^n)`. -/
noncomputable def renyiPurityNat {α : Type*} [Fintype α] [DecidableEq α]
    (ρ : DensityMat α) (n : Nat) : ℝ :=
  ((ρ.mat ^ n).trace).re

/-- Minimum order-`p` output Rényi entropy `S_p^{min}(Φ)` over pure input states. -/
noncomputable def minRenyiOutputEntropy {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (Φ : KrausChannel α β γ) (p : ℝ) : ℝ :=
  ⨅ x : PureInput α, renyiEntropy (Φ.apply (pureDensity x.1 x.2)) p

/-- `renyiTracePow ρ p` is strictly positive and at most `1` whenever `1 < p`. -/
theorem renyiTracePow_bounds {α : Type*} [Fintype α] [DecidableEq α]
    (ρ : DensityMat α) {p : ℝ} (hp : 1 < p) :
    0 < renyiTracePow ρ p ∧ renyiTracePow ρ p ≤ 1 := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hle1 : renyiTracePow ρ p ≤ 1 := by
    calc ∑ i : α, (ρ.psd.isHermitian.eigenvalues i) ^ p
        ≤ ∑ i : α, ρ.psd.isHermitian.eigenvalues i :=
          Finset.sum_le_sum fun i _ =>
            Real.rpow_le_self_of_le_one (density_eigenvalues_nonneg ρ i)
              (density_eigenvalues_le_one ρ i) hp.le
      _ = 1 := density_eigenvalues_sum_one ρ
  have hex : ∃ i₀ : α, 0 < ρ.psd.isHermitian.eigenvalues i₀ := by
    by_contra h0; push Not at h0
    have hz : ∑ i : α, ρ.psd.isHermitian.eigenvalues i = 0 :=
      Finset.sum_eq_zero fun i _ => le_antisymm (h0 i) (density_eigenvalues_nonneg ρ i)
    linarith [density_eigenvalues_sum_one ρ]
  obtain ⟨i₀, hi₀⟩ := hex
  have hterm : 0 < (ρ.psd.isHermitian.eigenvalues i₀) ^ p := Real.rpow_pos_of_pos hi₀ p
  have hsum_pos : 0 < renyiTracePow ρ p :=
    lt_of_lt_of_le hterm (Finset.single_le_sum
      (fun i _ => Real.rpow_nonneg (density_eigenvalues_nonneg ρ i) p) (Finset.mem_univ i₀))
  exact ⟨hsum_pos, hle1⟩

/-- Nonnegativity of Rényi entropy `0 ≤ S_p(ρ)` for `1 < p`. -/
theorem renyiEntropy_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    (ρ : DensityMat α) {p : ℝ} (hp : 1 < p) : 0 ≤ renyiEntropy ρ p := by
  obtain ⟨hpos, hle1⟩ := renyiTracePow_bounds ρ hp
  have hlog : Real.log (renyiTracePow ρ p) ≤ 0 := Real.log_nonpos hpos.le hle1
  have hneg : 1 / (1 - p) < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
  unfold renyiEntropy
  exact mul_nonneg_of_nonpos_of_nonpos hneg.le hlog

/-- Spectral orthonormal-eigenbasis invariance for `renyiTracePow`. -/
theorem renyiTracePow_eq_of_ortho_eigensystem {α ι : Type*}
    [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (ρ : DensityMat α) (v : ι → α → ℂ) (d : ι → ℝ) (p : ℝ)
    (hv_orth : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0)
    (hv_comp : ∀ a₁ a₂, ∑ i : ι, v i a₁ * star (v i a₂) = if a₁ = a₂ then 1 else 0)
    (heig : ∀ i, ρ.mat *ᵥ v i = ((d i : ℝ) : ℂ) • v i) :
    renyiTracePow ρ p = ∑ i : ι, (d i) ^ p :=
  sum_eig_fn_eq_of_ortho_eigensystem ρ v d (fun t => t ^ p) hv_orth hv_comp heig

/-- Tensor multiplicativity of `renyiTracePow`: `Tr((ρ ⊗ σ)^p) = Tr(ρ^p) · Tr(σ^p)`. -/
theorem renyiTracePow_tensor {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (ρ : DensityMat α) (σ : DensityMat β) (p : ℝ) :
    renyiTracePow (tensorDensity ρ σ) p = renyiTracePow ρ p * renyiTracePow σ p := by
  let hA := ρ.psd.isHermitian; let hB := σ.psd.isHermitian
  let v : α × β → α × β → ℂ := fun (i, j) (a, b) => hermEigVec hA i a * hermEigVec hB j b
  let d : α × β → ℝ := fun (i, j) => hA.eigenvalues i * hB.eigenvalues j
  have hv_orth : ∀ q₁ q₂, star (v q₁) ⬝ᵥ v q₂ = if q₁ = q₂ then 1 else 0 := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ => by
    simp only [dotProduct, v, Fintype.sum_prod_type, Pi.star_apply, star_mul]
    have hfac : (∑ a : α, ∑ b : β, (star (hermEigVec hB j₁ b) * star (hermEigVec hA i₁ a)) *
          (hermEigVec hA i₂ a * hermEigVec hB j₂ b)) =
        (star (hermEigVec hA i₁) ⬝ᵥ hermEigVec hA i₂) *
          (star (hermEigVec hB j₁) ⬝ᵥ hermEigVec hB j₂) := by
      unfold dotProduct; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by simp only [Pi.star_apply]; ring
    rw [hfac, hermEigVec_orthonormal hA i₁ i₂, hermEigVec_orthonormal hB j₁ j₂]
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]
  have hv_comp : ∀ x₁ x₂, ∑ q : α × β, v q x₁ * star (v q x₂) = if x₁ = x₂ then 1 else 0 :=
    fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by
      dsimp only [v]; rw [Fintype.sum_prod_type]
      have hfac : (∑ i : α, ∑ j : β, (hermEigVec hA i a₁ * hermEigVec hB j b₁) *
            star (hermEigVec hA i a₂ * hermEigVec hB j b₂)) =
          (∑ i : α, hermEigVec hA i a₁ * star (hermEigVec hA i a₂)) *
            (∑ j : β, hermEigVec hB j b₁ * star (hermEigVec hB j b₂)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp only [star_mul]; ring
      rw [hfac, hermEigVec_complete hA a₁ a₂, hermEigVec_complete hB b₁ b₂]
      by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
  have heig : ∀ q : α × β, (tensorDensity ρ σ).mat *ᵥ v q = ((d q : ℝ) : ℂ) • v q := fun ⟨i, j⟩ => by
    ext ⟨a₁, b₁⟩
    simp only [Matrix.mulVec, dotProduct, tensorDensity, Matrix.kroneckerMap, Matrix.of_apply,
      Pi.smul_apply, smul_eq_mul, v, d, Fintype.sum_prod_type]
    have h1 : (∑ a₂ : α, ρ.mat a₁ a₂ * hermEigVec hA i a₂) = (hA.eigenvalues i : ℂ) * hermEigVec hA i a₁ :=
      congrFun (herm_mulVec_eigVec hA i) a₁
    have h2 : (∑ b₂ : β, σ.mat b₁ b₂ * hermEigVec hB j b₂) = (hB.eigenvalues j : ℂ) * hermEigVec hB j b₁ :=
      congrFun (herm_mulVec_eigVec hB j) b₁
    calc ∑ a₂ : α, ∑ b₂ : β, ρ.mat a₁ a₂ * σ.mat b₁ b₂ * (hermEigVec hA i a₂ * hermEigVec hB j b₂)
        = (∑ a₂ : α, ρ.mat a₁ a₂ * hermEigVec hA i a₂) *
            (∑ b₂ : β, σ.mat b₁ b₂ * hermEigVec hB j b₂) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [h1, h2]; push_cast; ring
  rw [renyiTracePow_eq_of_ortho_eigensystem (tensorDensity ρ σ) v d p hv_orth hv_comp heig,
    Fintype.sum_prod_type]
  have hfac : ∀ i : α, ∀ j : β, (d (i, j)) ^ p =
      (hA.eigenvalues i) ^ p * (hB.eigenvalues j) ^ p := fun i j =>
    Real.mul_rpow (density_eigenvalues_nonneg ρ i) (density_eigenvalues_nonneg σ j)
  simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul]; rfl

/-- Tensor additivity of quantum Rényi entropy: `S_p(ρ ⊗ σ) = S_p(ρ) + S_p(σ)` for `1 < p`. -/
theorem renyiEntropy_tensor {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (ρ : DensityMat α) (σ : DensityMat β)
    {p : ℝ} (hp : 1 < p) :
    renyiEntropy (tensorDensity ρ σ) p = renyiEntropy ρ p + renyiEntropy σ p := by
  obtain ⟨hρ, _⟩ := renyiTracePow_bounds ρ hp
  obtain ⟨hσ, _⟩ := renyiTracePow_bounds σ hp
  unfold renyiEntropy
  rw [renyiTracePow_tensor, Real.log_mul hρ.ne' hσ.ne', mul_add]

/-- Upper bound `minRenyiOutputEntropy Φ p ≤ S_p(Φ(|ψ⟩⟨ψ|))` for any pure state `ψ`. -/
theorem minRenyiOutputEntropy_le_pure {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (Φ : KrausChannel α β γ) {p : ℝ} (hp : 1 < p) (ψ : α → ℂ) (hψ : IsUnitState ψ) :
    minRenyiOutputEntropy Φ p ≤ renyiEntropy (Φ.apply (pureDensity ψ hψ)) p := by
  have hbdd : BddBelow (Set.range fun x : PureInput α => renyiEntropy (Φ.apply (pureDensity x.1 x.2)) p) :=
    ⟨0, fun _ ⟨x, hx⟩ => hx ▸ renyiEntropy_nonneg _ hp⟩
  exact ciInf_le hbdd ⟨ψ, hψ⟩

/-- Subadditivity of `minRenyiOutputEntropy`: `S_p^{min}(Φ₁ ⊗ Φ₂) ≤ S_p^{min}(Φ₁) + S_p^{min}(Φ₂)`. -/
theorem minRenyiOutputEntropy_subadd {α₁ β₁ γ₁ α₂ β₂ γ₂ : Type*}
    [Fintype α₁] [Fintype β₁] [Fintype γ₁] [Fintype α₂] [Fintype β₂] [Fintype γ₂]
    [DecidableEq α₁] [DecidableEq β₁] [DecidableEq γ₁]
    [DecidableEq α₂] [DecidableEq β₂] [DecidableEq γ₂]
    [Nonempty α₁] [Nonempty α₂]
    (Φ₁ : KrausChannel α₁ β₁ γ₁) (Φ₂ : KrausChannel α₂ β₂ γ₂) {p : ℝ} (hp : 1 < p) :
    minRenyiOutputEntropy (Φ₁.tensor Φ₂) p ≤
      minRenyiOutputEntropy Φ₁ p + minRenyiOutputEntropy Φ₂ p := by
  have h1 : ∀ (x₁ : PureInput α₁) (x₂ : PureInput α₂),
      minRenyiOutputEntropy (Φ₁.tensor Φ₂) p ≤
        renyiEntropy (Φ₁.apply (pureDensity x₁.1 x₁.2)) p +
          renyiEntropy (Φ₂.apply (pureDensity x₂.1 x₂.2)) p := by
    intro ⟨ψ₁, hψ₁⟩ ⟨ψ₂, hψ₂⟩
    let ψ : α₁ × α₂ → ℂ := fun (a₁, a₂) => ψ₁ a₁ * ψ₂ a₂
    have hψ : IsUnitState ψ := by
      unfold IsUnitState stateNormSq ψ; rw [Fintype.sum_prod_type]
      have hfac : (∑ x : α₁, ∑ y : α₂, Complex.normSq (ψ₁ x * ψ₂ y)) =
          (∑ x : α₁, Complex.normSq (ψ₁ x)) * ∑ y : α₂, Complex.normSq (ψ₂ y) := by
        simp_rw [Complex.normSq_mul]; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      have hu1 : ∑ x : α₁, Complex.normSq (ψ₁ x) = 1 := hψ₁
      have hu2 : ∑ y : α₂, Complex.normSq (ψ₂ y) = 1 := hψ₂
      rw [hfac, hu1, hu2, mul_one]
    have hp_mat : pureDensity ψ hψ = tensorDensity (pureDensity ψ₁ hψ₁) (pureDensity ψ₂ hψ₂) := by
      apply densityMat_ext; ext ⟨a₁, a₂⟩ ⟨a₁', a₂'⟩
      simp only [pureDensity, tensorDensity, Matrix.kroneckerMap, Matrix.of_apply, ψ, map_mul]; ring
    have he : (Φ₁.tensor Φ₂).apply (pureDensity ψ hψ) =
        tensorDensity (Φ₁.apply (pureDensity ψ₁ hψ₁)) (Φ₂.apply (pureDensity ψ₂ hψ₂)) :=
      densityMat_ext (by rw [hp_mat, Φ₁.tensor_apply_tensor])
    have hle : minRenyiOutputEntropy (Φ₁.tensor Φ₂) p ≤
        renyiEntropy ((Φ₁.tensor Φ₂).apply (pureDensity ψ hψ)) p :=
      minRenyiOutputEntropy_le_pure (Φ₁.tensor Φ₂) hp ψ hψ
    exact hle.trans (by rw [he, renyiEntropy_tensor _ _ hp])
  have h2 : ∀ x₁ : PureInput α₁,
      minRenyiOutputEntropy (Φ₁.tensor Φ₂) p - renyiEntropy (Φ₁.apply (pureDensity x₁.1 x₁.2)) p ≤
        minRenyiOutputEntropy Φ₂ p :=
    fun x₁ => le_ciInf fun x₂ => sub_le_iff_le_add'.mpr (h1 x₁ x₂)
  have h3 : minRenyiOutputEntropy (Φ₁.tensor Φ₂) p - minRenyiOutputEntropy Φ₂ p ≤
      minRenyiOutputEntropy Φ₁ p :=
    le_ciInf fun x₁ => sub_le_iff_le_add.mpr (by linarith [h2 x₁])
  linarith

/-- Lower bound on `minRenyiOutputEntropy` from an arbitrary pure-state ensemble lower bound. -/
theorem le_minRenyiOutputEntropy {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Nonempty α]
    (Φ : KrausChannel α β γ) {p c : ℝ}
    (hc : ∀ (ψ : α → ℂ) (hψ : IsUnitState ψ), c ≤ renyiEntropy (Φ.apply (pureDensity ψ hψ)) p) :
    c ≤ minRenyiOutputEntropy Φ p :=
  le_ciInf fun ⟨ψ, hψ⟩ => hc ψ hψ

/-- **Max-Eigenvalue Rényi Upper Bound (`renyiEntropy_le_of_max_eig_ge`):**
If `1 < p`, `0 < q`, and some unit vector `φ` satisfies `q ≤ Re ⟨φ, ρ φ⟩`, then
`S_p(ρ) ≤ -(p / (p - 1)) * log q`. -/
theorem renyiEntropy_le_of_max_eig_ge {α : Type*} [Fintype α] [DecidableEq α]
    (ρ : DensityMat α) {p q : ℝ} (hp : 1 < p) (hq : 0 < q)
    {φ : α → ℂ} (hφ : IsUnitState φ)
    (hquad : q ≤ (star φ ⬝ᵥ (ρ.mat *ᵥ φ)).re) :
    renyiEntropy ρ p ≤ -(p / (p - 1)) * Real.log q := by
  let hA := ρ.psd.isHermitian
  have hex : ∃ i₀ : α, q ≤ hA.eigenvalues i₀ := by
    by_contra hnone; push Not at hnone
    have hsum_w : ∑ i : α, Complex.normSq (star (hermEigVec hA i) ⬝ᵥ φ) = 1 := by
      rw [parseval_sum_normSq_left (hermEigVec hA) (hermEigVec_complete hA) φ]
      unfold dotProduct; rw [Complex.re_sum]
      have hn : ∀ a : α, (star (φ a) * φ a).re = Complex.normSq (φ a) := fun a => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      simp_rw [Pi.star_apply, hn]; exact hφ
    have hne_pos : ∃ i : α, 0 < Complex.normSq (star (hermEigVec hA i) ⬝ᵥ φ) := by
      by_contra h0; push Not at h0
      have hz : ∑ i : α, Complex.normSq (star (hermEigVec hA i) ⬝ᵥ φ) = 0 :=
        Finset.sum_eq_zero fun i _ => le_antisymm (h0 i) (Complex.normSq_nonneg _)
      linarith
    obtain ⟨i1, hi1⟩ := hne_pos
    have hlt : (∑ i : α, Complex.normSq (star (hermEigVec hA i) ⬝ᵥ φ) * hA.eigenvalues i) <
        ∑ i : α, Complex.normSq (star (hermEigVec hA i) ⬝ᵥ φ) * q :=
      Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hnone i).le
        (Complex.normSq_nonneg _)) ⟨i1, Finset.mem_univ i1, mul_lt_mul_of_pos_left (hnone i1) hi1⟩
    rw [← Finset.sum_mul, hsum_w, one_mul] at hlt
    rw [quad_herm_spectral ρ φ] at hquad; linarith
  obtain ⟨i₀, hi₀⟩ := hex
  have htr_ge : q ^ p ≤ renyiTracePow ρ p :=
    le_trans (Real.rpow_le_rpow hq.le hi₀ (by linarith))
      (Finset.single_le_sum (fun i _ => Real.rpow_nonneg (density_eigenvalues_nonneg ρ i) p)
        (Finset.mem_univ i₀))
  have hlog : Real.log (q ^ p) ≤ Real.log (renyiTracePow ρ p) :=
    Real.log_le_log (Real.rpow_pos_of_pos hq p) htr_ge
  rw [Real.log_rpow hq] at hlog
  have hneg : 1 / (1 - p) ≤ 0 := (div_neg_of_pos_of_neg one_pos (by linarith)).le
  have hmul := mul_le_mul_of_nonpos_left hlog hneg
  unfold renyiEntropy
  have halg : (1 / (1 - p)) * (p * Real.log q) = -(p / (p - 1)) * Real.log q := by
    have hp1 : p - 1 ≠ 0 := by linarith
    have hp1' : 1 - p ≠ 0 := by linarith
    field_simp [hp1, hp1']; ring
  linarith

/-! ## Section 2: Hayden–Winter Conjugate-Isometry Bell Overlap `⟨Ω_d | (Φ ⊗ Φ̄)(Ω_k) | Ω_d⟩ ≥ k / (d e)` -/

/-- Normalized maximally entangled Bell vector `|Ω_k⟩ = k^{-1/2} ∑_i |i, i⟩` on `Fin k × Fin k`. -/
noncomputable def bellVec (k : Nat) : Fin k × Fin k → ℂ :=
  fun (i, j) => if i = j then ((1 / Real.sqrt k : ℝ) : ℂ) else 0

/-- `bellVec k` is a unit vector whenever `0 < k`. -/
theorem bellVec_isUnit {k : Nat} (hk : 0 < k) : IsUnitState (bellVec k) := by
  unfold IsUnitState stateNormSq bellVec
  rw [Fintype.sum_prod_type]
  have hrow : ∀ i : Fin k, ∑ j : Fin k,
      Complex.normSq (if i = j then ((1 / Real.sqrt k : ℝ) : ℂ) else 0) = 1 / (k : ℝ) := fun i => by
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, Complex.normSq_ofReal]
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (Nat.cast_nonneg k)]
    · intro j _ hne; simp [hne.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  field_simp [hk0]

/-- Maximally entangled density matrix `Ω_k = |Ω_k⟩⟨Ω_k|` on `Fin k × Fin k`. -/
noncomputable def bellDensity {k : Nat} (hk : 0 < k) : DensityMat (Fin k × Fin k) :=
  pureDensity (bellVec k) (bellVec_isUnit hk)

/-- Complex-conjugate quantum channel `Φ̄` (`K̄_g = (K_g)^*` entrywise). -/
noncomputable def conjChannel {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (Φ : KrausChannel α β γ) : KrausChannel α β γ where
  K := fun g => Matrix.of fun b a => starRingEnd ℂ (Φ.K g b a)
  complete := by
    ext a₁ a₂
    have hcp := congrArg (starRingEnd ℂ) (congrFun (congrFun Φ.complete a₁) a₂)
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, map_sum, map_mul] at hcp ⊢
    convert hcp using 1
    · refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun b _ => ?_
      simp
    · by_cases ha : a₁ = a₂ <;> simp [ha]

/-- Isometric channel `Φ_V : (Fin k) → (Fin d)` induced by an isometry `V : Matrix (Fin d × Fin e) (Fin k) ℂ`. -/
noncomputable def isoChannel {k d e : Nat}
    (V : Matrix (Fin d × Fin e) (Fin k) ℂ) (hV : Vᴴ * V = 1) :
    KrausChannel (Fin k) (Fin d) (Fin e) where
  K := fun g => Matrix.of fun b a => V (b, g) a
  complete := by
    ext a₁ a₂
    have hv := congrFun (congrFun hV a₁) a₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, Fintype.sum_prod_type] at hv ⊢
    rwa [Finset.sum_comm]

/-- **Exact Hayden–Winter Bell Overlap Identity (`hayden_winter_bell_overlap_eq`):**
For any CPTP channel `Φ : KrausChannel (Fin k) (Fin d) (Fin e)` (`0 < k, 0 < d`),
`⟨Ω_d | (Φ ⊗ Φ̄)(Ω_k) | Ω_d⟩ = (1 / (k * d)) * ∑ g₁ g₂, |Tr((K_{g₂})ᴴ K_{g₁})|^2`. -/
theorem hayden_winter_bell_overlap_eq {k d e : Nat} (hk : 0 < k) (hd : 0 < d)
    (Φ : KrausChannel (Fin k) (Fin d) (Fin e)) :
    (star (bellVec d) ⬝ᵥ (((Φ.tensor (conjChannel Φ)).apply (bellDensity hk)).mat *ᵥ bellVec d)).re =
      (1 / ((k : ℝ) * (d : ℝ))) *
        ∑ g₁ : Fin e, ∑ g₂ : Fin e, Complex.normSq (((Φ.K g₂)ᴴ * Φ.K g₁).trace) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hC : (star (bellVec d) ⬝ᵥ (((Φ.tensor (conjChannel Φ)).apply (bellDensity hk)).mat *ᵥ bellVec d)) =
      (((1 / ((k : ℝ) * (d : ℝ))) *
        ∑ g₁ : Fin e, ∑ g₂ : Fin e, Complex.normSq (((Φ.K g₂)ᴴ * Φ.K g₁).trace) : ℝ) : ℂ) := by
    let M := ((Φ.tensor (conjChannel Φ)).apply (bellDensity hk)).mat
    have hbd : star (bellVec d) ⬝ᵥ (M *ᵥ bellVec d) =
        ∑ b₁ : Fin d, ∑ b₂ : Fin d,
          star (if b₁ = b₂ then ((1 / Real.sqrt d : ℝ) : ℂ) else 0) *
            ∑ b₁' : Fin d, ∑ b₂' : Fin d, M (b₁, b₂) (b₁', b₂') *
              (if b₁' = b₂' then ((1 / Real.sqrt d : ℝ) : ℂ) else 0) := by
      simp only [Matrix.mulVec, dotProduct, bellVec, Pi.star_apply, Fintype.sum_prod_type]
    have hdiag_d : ∀ M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
        (∑ b₁ : Fin d, ∑ b₂ : Fin d,
          star (if b₁ = b₂ then ((1 / Real.sqrt d : ℝ) : ℂ) else 0) *
            ∑ b₁' : Fin d, ∑ b₂' : Fin d, M (b₁, b₂) (b₁', b₂') *
              (if b₁' = b₂' then ((1 / Real.sqrt d : ℝ) : ℂ) else 0)) =
        ((1 / (d : ℝ) : ℝ) : ℂ) * ∑ b : Fin d, ∑ b' : Fin d, M (b, b) (b', b') := fun M => by
      have hsq : star ((1 / Real.sqrt d : ℝ) : ℂ) * ((1 / Real.sqrt d : ℝ) : ℂ) =
          ((1 / (d : ℝ) : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, div_mul_div_comm, one_mul,
          Real.mul_self_sqrt (Nat.cast_nonneg d)]
      have hinner : ∀ b : Fin d, (∑ b₁' : Fin d, ∑ b₂' : Fin d, M (b, b) (b₁', b₂') *
            (if b₁' = b₂' then ((1 / Real.sqrt d : ℝ) : ℂ) else 0)) =
          ((1 / Real.sqrt d : ℝ) : ℂ) * ∑ b' : Fin d, M (b, b) (b', b') := fun b => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.sum_eq_single b']
        · simp [mul_comm]
        · intro y _ hy; simp [hy.symm]
        · intro h; exact absurd (Finset.mem_univ b') h
      have houter : (∑ b₁ : Fin d, ∑ b₂ : Fin d,
            star (if b₁ = b₂ then ((1 / Real.sqrt d : ℝ) : ℂ) else 0) *
              ∑ b₁' : Fin d, ∑ b₂' : Fin d, M (b₁, b₂) (b₁', b₂') *
                (if b₁' = b₂' then ((1 / Real.sqrt d : ℝ) : ℂ) else 0)) =
          ∑ b : Fin d, star ((1 / Real.sqrt d : ℝ) : ℂ) *
            (((1 / Real.sqrt d : ℝ) : ℂ) * ∑ b' : Fin d, M (b, b) (b', b')) := by
        refine Finset.sum_congr rfl fun b _ => ?_; rw [Finset.sum_eq_single b]
        · simp only [↓reduceIte]; rw [hinner b]
        · intro y _ hy; simp [hy.symm]
        · intro h; exact absurd (Finset.mem_univ b) h
      rw [houter, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [← mul_assoc, hsq]
    rw [hbd, hdiag_d M]
    dsimp only [M]
    simp only [KrausChannel.apply, KrausChannel.tensor, conjChannel, bellDensity, pureDensity, bellVec,
      Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap, Matrix.of_apply, Fintype.sum_prod_type, ← Complex.star_def]
    have hdiag_k : ∀ (g₁ g₂ : Fin e) (b b' : Fin d),
        (∑ y₁ : Fin k, ∑ y₂ : Fin k,
          (∑ x₁ : Fin k, ∑ x₂ : Fin k,
            (Φ.K g₁ b x₁ * star (Φ.K g₂ b x₂)) *
              ((if x₁ = x₂ then ((1 / Real.sqrt k : ℝ) : ℂ) else 0) *
                star (if y₁ = y₂ then ((1 / Real.sqrt k : ℝ) : ℂ) else 0))) *
            star (Φ.K g₁ b' y₁ * star (Φ.K g₂ b' y₂))) =
        ((1 / (k : ℝ) : ℝ) : ℂ) *
          ((∑ x : Fin k, Φ.K g₁ b x * star (Φ.K g₂ b x)) *
            starRingEnd ℂ (∑ y : Fin k, Φ.K g₁ b' y * star (Φ.K g₂ b' y))) := fun g₁ g₂ b b' => by
      have hsq : ((1 / Real.sqrt k : ℝ) : ℂ) * star ((1 / Real.sqrt k : ℝ) : ℂ) =
          ((1 / (k : ℝ) : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, div_mul_div_comm, one_mul,
          Real.mul_self_sqrt (Nat.cast_nonneg k)]
      have hinner_x : ∀ y : Fin k, (∑ x₁ : Fin k, ∑ x₂ : Fin k,
            (Φ.K g₁ b x₁ * star (Φ.K g₂ b x₂)) *
              ((if x₁ = x₂ then ((1 / Real.sqrt k : ℝ) : ℂ) else 0) *
                star ((1 / Real.sqrt k : ℝ) : ℂ))) =
          ((1 / (k : ℝ) : ℝ) : ℂ) * (∑ x : Fin k, Φ.K g₁ b x * star (Φ.K g₂ b x)) := fun _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single x]
        · simp only [↓reduceIte]; rw [hsq, mul_comm]
        · intro x₂ _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ x) h
      have hsum_y : (∑ y₁ : Fin k, ∑ y₂ : Fin k,
            (∑ x₁ : Fin k, ∑ x₂ : Fin k,
              (Φ.K g₁ b x₁ * star (Φ.K g₂ b x₂)) *
                ((if x₁ = x₂ then ((1 / Real.sqrt k : ℝ) : ℂ) else 0) *
                  star (if y₁ = y₂ then ((1 / Real.sqrt k : ℝ) : ℂ) else 0))) *
              star (Φ.K g₁ b' y₁ * star (Φ.K g₂ b' y₂))) =
          ∑ y : Fin k, (((1 / (k : ℝ) : ℝ) : ℂ) * (∑ x : Fin k, Φ.K g₁ b x * star (Φ.K g₂ b x))) *
            starRingEnd ℂ (Φ.K g₁ b' y * star (Φ.K g₂ b' y)) := by
        refine Finset.sum_congr rfl fun y₁ _ => ?_; rw [Finset.sum_eq_single y₁]
        · simp only [↓reduceIte]; rw [hinner_x y₁, Complex.star_def]
        · intro y₂ _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ y₁) h
      rw [hsum_y, ← Finset.mul_sum, map_sum, mul_assoc]
    have hpull1 : (∑ b : Fin d, ∑ b' : Fin d, ∑ g₁ : Fin e, ∑ g₂ : Fin e,
          ((1 / (k : ℝ) : ℝ) : ℂ) * ((∑ x : Fin k, Φ.K g₁ b x * star (Φ.K g₂ b x)) *
            starRingEnd ℂ (∑ y : Fin k, Φ.K g₁ b' y * star (Φ.K g₂ b' y)))) =
        ∑ g₁ : Fin e, ∑ g₂ : Fin e, ∑ b : Fin d, ∑ b' : Fin d,
          ((1 / (k : ℝ) : ℝ) : ℂ) * ((∑ x : Fin k, Φ.K g₁ b x * star (Φ.K g₂ b x)) *
            starRingEnd ℂ (∑ y : Fin k, Φ.K g₁ b' y * star (Φ.K g₂ b' y))) := by
      have hA : (∑ b : Fin d, ∑ b' : Fin d, ∑ g₁ : Fin e, ∑ g₂ : Fin e,
            ((1 / (k : ℝ) : ℝ) : ℂ) * ((∑ x : Fin k, Φ.K g₁ b x * star (Φ.K g₂ b x)) *
              starRingEnd ℂ (∑ y : Fin k, Φ.K g₁ b' y * star (Φ.K g₂ b' y)))) =
          ∑ b : Fin d, ∑ g₁ : Fin e, ∑ g₂ : Fin e, ∑ b' : Fin d,
            ((1 / (k : ℝ) : ℝ) : ℂ) * ((∑ x : Fin k, Φ.K g₁ b x * star (Φ.K g₂ b x)) *
              starRingEnd ℂ (∑ y : Fin k, Φ.K g₁ b' y * star (Φ.K g₂ b' y))) :=
        Finset.sum_congr rfl fun _ _ => by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hA, Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]
    have hpull : (∑ b : Fin d, ∑ b' : Fin d, ∑ g₁ : Fin e, ∑ g₂ : Fin e,
          ∑ y₁ : Fin k, ∑ y₂ : Fin k,
            (∑ x₁ : Fin k, ∑ x₂ : Fin k,
              (Φ.K g₁ b x₁ * star (Φ.K g₂ b x₂)) *
                ((if x₁ = x₂ then ((1 / Real.sqrt k : ℝ) : ℂ) else 0) *
                  star (if y₁ = y₂ then ((1 / Real.sqrt k : ℝ) : ℂ) else 0))) *
              star (Φ.K g₁ b' y₁ * star (Φ.K g₂ b' y₂))) =
        ((1 / (k : ℝ) : ℝ) : ℂ) * ∑ g₁ : Fin e, ∑ g₂ : Fin e,
          ((Complex.normSq (((Φ.K g₂)ᴴ * Φ.K g₁).trace) : ℝ) : ℂ) := by
      have hstep : ∀ (b b' : Fin d) (g₁ g₂ : Fin e),
          (∑ y₁ : Fin k, ∑ y₂ : Fin k,
            (∑ x₁ : Fin k, ∑ x₂ : Fin k,
              (Φ.K g₁ b x₁ * star (Φ.K g₂ b x₂)) *
                ((if x₁ = x₂ then ((1 / Real.sqrt k : ℝ) : ℂ) else 0) *
                  star (if y₁ = y₂ then ((1 / Real.sqrt k : ℝ) : ℂ) else 0))) *
              star (Φ.K g₁ b' y₁ * star (Φ.K g₂ b' y₂))) =
          ((1 / (k : ℝ) : ℝ) : ℂ) * ((∑ x : Fin k, Φ.K g₁ b x * star (Φ.K g₂ b x)) *
            starRingEnd ℂ (∑ y : Fin k, Φ.K g₁ b' y * star (Φ.K g₂ b' y))) :=
        fun b b' g₁ g₂ => hdiag_k g₁ g₂ b b'
      simp_rw [hstep]; rw [hpull1, Finset.mul_sum]; refine Finset.sum_congr rfl fun g₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g₂ _ => ?_
      have htr_g : ((Φ.K g₂)ᴴ * Φ.K g₁).trace =
          ∑ b : Fin d, ∑ x : Fin k, Φ.K g₁ b x * star (Φ.K g₂ b x) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      have hnorm : (∑ b : Fin d, ∑ b' : Fin d, ((1 / (k : ℝ) : ℝ) : ℂ) *
            ((∑ x : Fin k, Φ.K g₁ b x * star (Φ.K g₂ b x)) *
              starRingEnd ℂ (∑ y : Fin k, Φ.K g₁ b' y * star (Φ.K g₂ b' y)))) =
          ((1 / (k : ℝ) : ℝ) : ℂ) * (((Φ.K g₂)ᴴ * Φ.K g₁).trace *
            starRingEnd ℂ (((Φ.K g₂)ᴴ * Φ.K g₁).trace)) := by
        have h1 : (∑ b : Fin d, ∑ b' : Fin d, ((1 / (k : ℝ) : ℝ) : ℂ) *
              ((∑ x : Fin k, Φ.K g₁ b x * star (Φ.K g₂ b x)) *
                starRingEnd ℂ (∑ y : Fin k, Φ.K g₁ b' y * star (Φ.K g₂ b' y)))) =
            ((1 / (k : ℝ) : ℝ) : ℂ) * ∑ b : Fin d, ∑ b' : Fin d,
              ((∑ x : Fin k, Φ.K g₁ b x * star (Φ.K g₂ b x)) *
                starRingEnd ℂ (∑ y : Fin k, Φ.K g₁ b' y * star (Φ.K g₂ b' y))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
        rw [h1]; congr 1
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← map_sum, ← htr_g]
      rw [hnorm, Complex.mul_conj]
    have houter_prod : ((1 / (d : ℝ) : ℝ) : ℂ) *
          (∑ b : Fin d, ∑ b' : Fin d, ∑ g₁ : Fin e, ∑ g₂ : Fin e,
            ∑ y₁ : Fin k, ∑ y₂ : Fin k,
              (∑ x₁ : Fin k, ∑ x₂ : Fin k,
                (Φ.K g₁ b x₁ * star (Φ.K g₂ b x₂)) *
                  ((if x₁ = x₂ then ((1 / Real.sqrt k : ℝ) : ℂ) else 0) *
                    star (if y₁ = y₂ then ((1 / Real.sqrt k : ℝ) : ℂ) else 0))) *
                star (Φ.K g₁ b' y₁ * star (Φ.K g₂ b' y₂))) =
        ((1 / (d : ℝ) : ℝ) : ℂ) * (((1 / (k : ℝ) : ℝ) : ℂ) * ∑ g₁ : Fin e, ∑ g₂ : Fin e,
          ((Complex.normSq (((Φ.K g₂)ᴴ * Φ.K g₁).trace) : ℝ) : ℂ)) :=
      congrArg (((1 / (d : ℝ) : ℝ) : ℂ) * ·) hpull
    rw [houter_prod, ← mul_assoc]; push_cast; ring
  rw [hC, Complex.ofReal_re]

/-- **Hayden–Winter ('08) Deterministic Bell-Overlap Lower Bound (`hayden_winter_bell_overlap_lb`):**
For any CPTP channel `Φ` from `Fin k` to `Fin d` with `e` Kraus operators (`0 < k, 0 < d, 0 < e`),
`⟨Ω_d | (Φ ⊗ Φ̄)(Ω_k) | Ω_d⟩ ≥ k / (d * e)` (in particular `≥ 1 / 2` whenever `e = 2` and `k = d`). -/
theorem hayden_winter_bell_overlap_lb {k d e : Nat} (hk : 0 < k) (hd : 0 < d) (he : 0 < e)
    (Φ : KrausChannel (Fin k) (Fin d) (Fin e)) :
    (k : ℝ) / ((d : ℝ) * (e : ℝ)) ≤
      (star (bellVec d) ⬝ᵥ (((Φ.tensor (conjChannel Φ)).apply (bellDensity hk)).mat *ᵥ bellVec d)).re := by
  rw [hayden_winter_bell_overlap_eq hk hd Φ]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have he_pos : (0 : ℝ) < e := Nat.cast_pos.mpr he
  have hdiag : ∑ g : Fin e, Complex.normSq (((Φ.K g)ᴴ * Φ.K g).trace) ≤
      ∑ g₁ : Fin e, ∑ g₂ : Fin e, Complex.normSq (((Φ.K g₂)ᴴ * Φ.K g₁).trace) := by
    refine Finset.sum_le_sum fun g _ => ?_
    exact Finset.single_le_sum (f := fun g₂ => Complex.normSq (((Φ.K g₂)ᴴ * Φ.K g).trace))
      (fun g' _ => Complex.normSq_nonneg _) (Finset.mem_univ g)
  have htr_sum : ∑ g : Fin e, (((Φ.K g)ᴴ * Φ.K g).trace).re = (k : ℝ) := by
    have hC : ∑ g : Fin e, ((Φ.K g)ᴴ * Φ.K g).trace = (k : ℂ) := by
      rw [← Matrix.trace_sum, Φ.complete]; simp [Matrix.trace]
    have hre := congrArg Complex.re hC
    simpa only [Complex.re_sum, Complex.natCast_re] using hre
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin e))
    (fun _ => (1 : ℝ)) (fun g => (((Φ.K g)ᴴ * Φ.K g).trace).re)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, htr_sum] at hcs
  have hre_le : ∑ g : Fin e, ((((Φ.K g)ᴴ * Φ.K g).trace).re) ^ 2 ≤
      ∑ g : Fin e, Complex.normSq (((Φ.K g)ᴴ * Φ.K g).trace) :=
    Finset.sum_le_sum fun g _ => by
      rw [Complex.normSq_apply, sq]; linarith [mul_self_nonneg (((Φ.K g)ᴴ * Φ.K g).trace).im]
  have hkd_pos : 0 < (k : ℝ) * (d : ℝ) := mul_pos hk_pos hd_pos
  have he_le := mul_le_mul_of_nonneg_left (hre_le.trans hdiag) he_pos.le
  have hdiv : (k : ℝ) ^ 2 / (e : ℝ) ≤ ∑ g₁ : Fin e, ∑ g₂ : Fin e,
      Complex.normSq (((Φ.K g₂)ᴴ * Φ.K g₁).trace) := by
    rw [div_le_iff₀ he_pos]; linarith
  calc (k : ℝ) / ((d : ℝ) * (e : ℝ))
      = (1 / ((k : ℝ) * (d : ℝ))) * ((k : ℝ) ^ 2 / (e : ℝ)) := by
          field_simp [hk_pos.ne', hd_pos.ne', he_pos.ne']
    _ ≤ (1 / ((k : ℝ) * (d : ℝ))) * _ := mul_le_mul_of_nonneg_left hdiv (by positivity)

/-- **Hayden–Winter `e = 2, k = d` `1 / 2` Bell Overlap & Rényi Cap:**
When a channel has `e = 2` Kraus operators and `k = d` (`0 < d`), the Bell overlap is at least
`1 / 2` and consequently `S_p((Φ ⊗ Φ̄)(Ω_d)) ≤ (p / (p - 1)) * log 2` for every `p > 1`. -/
theorem hayden_winter_e2_bell_overlap_and_renyi_ub {d : Nat} (hd : 0 < d)
    (Φ : KrausChannel (Fin d) (Fin d) (Fin 2)) {p : ℝ} (hp : 1 < p) :
    (1 / 2 : ℝ) ≤ (star (bellVec d) ⬝ᵥ
        (((Φ.tensor (conjChannel Φ)).apply (bellDensity hd)).mat *ᵥ bellVec d)).re ∧
      minRenyiOutputEntropy (Φ.tensor (conjChannel Φ)) p ≤ (p / (p - 1)) * Real.log 2 := by
  have hlb : (1 / 2 : ℝ) ≤ (star (bellVec d) ⬝ᵥ
      (((Φ.tensor (conjChannel Φ)).apply (bellDensity hd)).mat *ᵥ bellVec d)).re := by
    have h := hayden_winter_bell_overlap_lb hd hd (by norm_num : 0 < 2) Φ
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have h12 : (d : ℝ) / ((d : ℝ) * ((2 : Nat) : ℝ)) = 1 / 2 := by push_cast; field_simp [hd_ne]
    rwa [h12] at h
  have hren := renyiEntropy_le_of_max_eig_ge ((Φ.tensor (conjChannel Φ)).apply (bellDensity hd))
    hp (by norm_num : (0 : ℝ) < 1 / 2) (bellVec_isUnit hd) hlb
  have hlog : -(p / (p - 1)) * Real.log (1 / 2 : ℝ) = (p / (p - 1)) * Real.log 2 := by
    rw [one_div, Real.log_inv]; ring
  rw [hlog] at hren
  exact ⟨hlb, (minRenyiOutputEntropy_le_pure (Φ.tensor (conjChannel Φ)) hp (bellVec d) (bellVec_isUnit hd)).trans hren⟩

/-! ## Section 3: Deterministic `d = 3` Werner–Holevo Channel `W_3` (`p > 4.79`, `p = 5` Witness) -/

/-- Explicit antisymmetric rank-2 Kraus operators for the `d = 3` Werner–Holevo channel `W_3`:
`K_g = 2^{-1/2} (|g+1⟩⟨g+2| - |g+2⟩⟨g+1|)` on `Fin 3`. -/
noncomputable def wh3Kraus (g : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.of fun a b : Fin 3 =>
    if a = g + 1 ∧ b = g + 2 then (1 : ℂ) else if a = g + 2 ∧ b = g + 1 then (-1 : ℂ) else 0

/-- Deterministic `d = 3` Werner–Holevo CPTP channel `W_3(X) = (1/2) (Tr(X) I_3 - X^T)`. -/
noncomputable def wernerHolevo3 : KrausChannel (Fin 3) (Fin 3) (Fin 3) where
  K := wh3Kraus
  complete := by
    have hc_mul : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hc_sq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by rw [sq]; exact hc_mul
    ext a₁ a₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      wh3Kraus, Matrix.of_apply, Matrix.one_apply, smul_eq_mul, star_mul, Fin.sum_univ_three]
    fin_cases a₁ <;> fin_cases a₂ <;> simp [hc_mul] <;> norm_num

/-- Exact closed-form matrix formula for `W_3` on arbitrary `3 × 3` matrices `X`:
`∑ g, K_g X K_gᴴ = (1 / 2) • (Tr(X) I_3 - X^T)`. -/
theorem wernerHolevo3_matrix_apply (X : Matrix (Fin 3) (Fin 3) ℂ) :
    (∑ g : Fin 3, wh3Kraus g * X * (wh3Kraus g)ᴴ) =
      (1 / 2 : ℂ) • (X.trace • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Xᵀ) := by
  have hc_mul : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hc_sq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by rw [sq]; exact hc_mul
  ext a b
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.trace, Matrix.diag,
    wh3Kraus, Matrix.of_apply, smul_eq_mul, star_mul, Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;> (simp; ring_nf; rw [hc_sq]; ring)

/-- Exact density-matrix action `W_3(ρ) = (1 / 2) • (I_3 - ρ^T)`. -/
theorem wernerHolevo3_apply (ρ : DensityMat (Fin 3)) :
    (wernerHolevo3.apply ρ).mat =
      (1 / 2 : ℂ) • ((1 : Matrix (Fin 3) (Fin 3) ℂ) - ρ.matᵀ) := by
  change (∑ g : Fin 3, wh3Kraus g * ρ.mat * (wh3Kraus g)ᴴ) = _
  rw [wernerHolevo3_matrix_apply, ρ.trace_one, one_smul]

/-- `W_3` is unital at local dimension `d = 3`: `W_3(I_3 / 3) = I_3 / 3`
(crucial contrast against King's `d = 2`-only qubit unital multiplicativity theorem!). -/
theorem wernerHolevo3_unital :
    wernerHolevo3.apply (maxMixedDensity (Fin 3)) = maxMixedDensity (Fin 3) := by
  apply densityMat_ext; rw [wernerHolevo3_apply]
  ext a b; simp only [maxMixedDensity, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply,
    Matrix.one_apply, Fintype.card_fin, smul_eq_mul]
  by_cases h : a = b
  · simp [h]; norm_num
  · simp [h, eq_comm]

/-- Helper: a rank-1 pure density matrix `P = |φ⟩⟨φ|` is idempotent (`P^2 = P`) and its eigenvalues
all lie in `{0, 1}` with sum `1`. -/
private theorem pureDensity_idem_and_eig01 {α : Type*} [Fintype α] [DecidableEq α]
    (φ : α → ℂ) (hφ : IsUnitState φ) :
    let P := pureDensity φ hφ
    P.mat * P.mat = P.mat ∧ ∀ i : α, P.psd.isHermitian.eigenvalues i = 0 ∨
      P.psd.isHermitian.eigenvalues i = 1 := by
  intro P
  have hidem : P.mat * P.mat = P.mat := by
    ext a b; simp only [P, pureDensity, Matrix.mul_apply, Matrix.of_apply]
    calc ∑ x : α, φ a * star (φ x) * (φ x * star (φ b))
        = (φ a * star (φ b)) * ∑ x : α, star (φ x) * φ x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = φ a * star (φ b) := by
          have h1 : (∑ x : α, star (φ x) * φ x) = (stateNormSq φ : ℂ) := by
            unfold stateNormSq; rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun x _ => ?_
            rw [mul_comm, Complex.star_def, Complex.mul_conj]
          rw [h1, hφ, Complex.ofReal_one, mul_one]
  refine ⟨hidem, fun i => ?_⟩
  have h1 := herm_mulVec_eigVec P.psd.isHermitian i
  have h2 := congrArg (P.mat *ᵥ ·) h1
  rw [Matrix.mulVec_mulVec, hidem, h1, Matrix.mulVec_smul, h1, smul_smul] at h2
  have hex : ∃ a : α, hermEigVec P.psd.isHermitian i a ≠ 0 := by
    by_contra h0; push Not at h0
    have hz : stateNormSq (hermEigVec P.psd.isHermitian i) = 0 := by
      unfold stateNormSq; exact Finset.sum_eq_zero fun a _ => by simp [h0 a]
    have hu := hermEigVec_unit P.psd.isHermitian i
    unfold IsUnitState at hu; linarith
  obtain ⟨a, ha⟩ := hex
  have hcomp := congrFun h2 a
  simp only [Pi.smul_apply, smul_eq_mul] at hcomp
  have heqC := mul_right_cancel₀ ha hcomp
  have heqR : (P.psd.isHermitian.eigenvalues i) ^ 2 = P.psd.isHermitian.eigenvalues i :=
    Complex.ofReal_injective (by push_cast; rw [sq]; exact heqC.symm)
  rcases mul_eq_zero.mp (show P.psd.isHermitian.eigenvalues i *
      (P.psd.isHermitian.eigenvalues i - 1) = 0 by linarith) with h0 | h1'
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1')

/-- **Single-Copy `W_3` Constant Output Spectrum (`wernerHolevo3_pure_entropy`):**
For every pure state `|ψ⟩⟨ψ|` on `Fin 3`, `W_3(|ψ⟩⟨ψ|)` has spectrum `{0, 1/2, 1/2}`, so
`S(W_3(|ψ⟩⟨ψ|)) = log 2` and `S_p(W_3(|ψ⟩⟨ψ|)) = log 2` (`∀ p > 1`), hence
`minOutputEntropy wernerHolevo3 = log 2` and `minRenyiOutputEntropy wernerHolevo3 p = log 2`. -/
theorem wernerHolevo3_pure_entropy (ψ : Fin 3 → ℂ) (hψ : IsUnitState ψ) :
    vnEntropy (wernerHolevo3.apply (pureDensity ψ hψ)) = Real.log 2 ∧
      ∀ {p : ℝ}, 1 < p → renyiEntropy (wernerHolevo3.apply (pureDensity ψ hψ)) p = Real.log 2 := by
  let φ : Fin 3 → ℂ := fun a => starRingEnd ℂ (ψ a)
  have hφ : IsUnitState φ := by
    unfold IsUnitState stateNormSq φ
    simp_rw [Complex.normSq_conj]; exact hψ
  let P := pureDensity φ hφ
  have hmat : (wernerHolevo3.apply (pureDensity ψ hψ)).mat =
      (1 / 2 : ℂ) • ((1 : Matrix (Fin 3) (Fin 3) ℂ) - P.mat) := by
    rw [wernerHolevo3_apply]
    have hT : (pureDensity ψ hψ).matᵀ = P.mat := by
      ext a b; simp [P, φ, pureDensity, Matrix.transpose_apply, mul_comm]
    rw [hT]
  let v := hermEigVec P.psd.isHermitian
  let μ := P.psd.isHermitian.eigenvalues
  have heig01 := (pureDensity_idem_and_eig01 φ hφ).2
  have hsum_μ : μ 0 + μ 1 + μ 2 = 1 := by
    simpa [Fin.sum_univ_three] using density_eigenvalues_sum_one P
  have heigW : ∀ i : Fin 3, (wernerHolevo3.apply (pureDensity ψ hψ)).mat *ᵥ v i =
      (((1 / 2 : ℝ) * (1 - μ i) : ℝ) : ℂ) • v i := fun i => by
    rw [hmat, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, herm_mulVec_eigVec,
      smul_sub, smul_smul, ← sub_smul]
    ext a; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
  have hvn_eq := vnEntropy_eq_of_ortho_eigensystem (wernerHolevo3.apply (pureDensity ψ hψ))
    v (fun i => (1 / 2 : ℝ) * (1 - μ i)) (hermEigVec_orthonormal P.psd.isHermitian)
    (hermEigVec_complete P.psd.isHermitian) heigW
  have hren_fn : ∀ p : ℝ, renyiTracePow (wernerHolevo3.apply (pureDensity ψ hψ)) p =
      ∑ i : Fin 3, ((1 / 2 : ℝ) * (1 - μ i)) ^ p := fun p =>
    renyiTracePow_eq_of_ortho_eigensystem _ v _ p (hermEigVec_orthonormal P.psd.isHermitian)
      (hermEigVec_complete P.psd.isHermitian) heigW
  have hspec_fn : ∀ (g : ℝ → ℝ),
      (∑ i : Fin 3, g ((1 / 2 : ℝ) * (1 - μ i))) = g 0 + 2 * g (1 / 2) := fun g => by
    rw [Fin.sum_univ_three]
    dsimp only [μ] at hsum_μ ⊢
    rcases heig01 0 with h0 | h0 <;> rcases heig01 1 with h1 | h1 <;>
      rcases heig01 2 with h2 | h2 <;> rw [h0, h1, h2] at hsum_μ <;>
      (try (exfalso; linarith)) <;> simp [h0, h1, h2] <;> ring
  refine ⟨?_, fun {p} hp => ?_⟩
  · rw [hvn_eq, hspec_fn negMulLog, negMulLog_zero, zero_add]
    unfold negMulLog; rw [one_div, Real.log_inv]; ring
  · unfold renyiEntropy
    rw [hren_fn p, hspec_fn (fun t => t ^ p), Real.zero_rpow (by linarith), zero_add]
    have hpow : (2 : ℝ) * (1 / 2 : ℝ) ^ p = (2 : ℝ) ^ (1 - p) := by
      rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_sub (by norm_num), Real.rpow_one]
      rw [div_eq_mul_inv]
    rw [hpow, Real.log_rpow (by norm_num)]
    have hp1 : 1 - p ≠ 0 := by linarith
    field_simp [hp1]

/-- Exact `minOutputEntropy` and `minRenyiOutputEntropy` of `W_3` both equal `Real.log 2`. -/
theorem wernerHolevo3_min_entropies :
    minOutputEntropy wernerHolevo3 = Real.log 2 ∧
      ∀ {p : ℝ}, 1 < p → minRenyiOutputEntropy wernerHolevo3 p = Real.log 2 := by
  have hconst_vn : ∀ x : PureInput (Fin 3),
      vnEntropy (wernerHolevo3.apply (pureDensity x.1 x.2)) = Real.log 2 := fun x =>
    (wernerHolevo3_pure_entropy x.1 x.2).1
  refine ⟨?_, fun {p} hp => ?_⟩
  · unfold minOutputEntropy; simp_rw [hconst_vn, ciInf_const]
  · unfold minRenyiOutputEntropy
    have hconst_p : ∀ x : PureInput (Fin 3),
        renyiEntropy (wernerHolevo3.apply (pureDensity x.1 x.2)) p = Real.log 2 := fun x =>
      (wernerHolevo3_pure_entropy x.1 x.2).2 hp
    simp_rw [hconst_p, ciInf_const]

/-- **Two-Copy Werner–Holevo Bell-Output Matrix Identity (`wernerHolevo3_tensor_bell_eq`):**
`(W_3 ⊗ W_3)(Ω_3) = (1 / 12) I_9 + (1 / 4) Ω_3`. -/
theorem wernerHolevo3_tensor_bell_eq :
    ((wernerHolevo3.tensor wernerHolevo3).apply (bellDensity (by norm_num : 0 < 3))).mat =
      (1 / 12 : ℂ) • (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) +
        (1 / 4 : ℂ) • (bellDensity (by norm_num : 0 < 3)).mat := by
  have helem : ∀ x y b b' : Fin 3,
      (∑ g : Fin 3, wh3Kraus g b x * star (wh3Kraus g b' y)) =
      (1 / 2 : ℂ) * ((if x = y then 1 else 0) * (if b = b' then 1 else 0) -
        (if b' = x ∧ b = y then 1 else 0)) := fun x y b b' => by
    let E : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => if i = x ∧ j = y then 1 else 0
    have hE := congrFun (congrFun (wernerHolevo3_matrix_apply E) b) b'
    have htr : E.trace = if x = y then 1 else 0 := by
      simp only [Matrix.trace, Matrix.diag, E, Matrix.of_apply, Fin.sum_univ_three]
      fin_cases x <;> fin_cases y <;> simp
    have hL : (∑ g : Fin 3, (wh3Kraus g * E * (wh3Kraus g)ᴴ) b b') =
        ∑ g : Fin 3, wh3Kraus g b x * star (wh3Kraus g b' y) := by
      refine Finset.sum_congr rfl fun g _ => ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, E, Matrix.of_apply]
      rw [Finset.sum_eq_single y, Finset.sum_eq_single x]
      · simp
      · intro z _ hz; simp [hz]
      · intro hx; exact absurd (Finset.mem_univ x) hx
      · intro z _ hz; rw [Finset.sum_eq_zero (fun w _ => by simp [hz]), zero_mul]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply,
      Matrix.one_apply, E, Matrix.of_apply, smul_eq_mul, htr] at hE
    rw [hL] at hE; convert hE using 2
  ext ⟨b₁, b₂⟩ ⟨b₁', b₂'⟩
  simp only [KrausChannel.tensor, KrausChannel.apply, wernerHolevo3, bellDensity, pureDensity,
    bellVec, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap,
    Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Fintype.sum_prod_type, Nat.cast_ofNat, ← Complex.star_def]
  have hsq : ((1 / Real.sqrt 3 : ℝ) : ℂ) * star ((1 / Real.sqrt 3 : ℝ) : ℂ) = (1 / 3 : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, div_mul_div_comm, one_mul,
      Real.mul_self_sqrt (by norm_num)]; norm_num
  have hcollapse : (∑ g₁ : Fin 3, ∑ g₂ : Fin 3, ∑ y₁ : Fin 3, ∑ y₂ : Fin 3,
        (∑ x₁ : Fin 3, ∑ x₂ : Fin 3,
          (wh3Kraus g₁ b₁ x₁ * wh3Kraus g₂ b₂ x₂) *
            ((if x₁ = x₂ then ((1 / Real.sqrt 3 : ℝ) : ℂ) else 0) *
              star (if y₁ = y₂ then ((1 / Real.sqrt 3 : ℝ) : ℂ) else 0))) *
          star (wh3Kraus g₁ b₁' y₁ * wh3Kraus g₂ b₂' y₂)) =
      ∑ g₁ : Fin 3, ∑ g₂ : Fin 3, (1 / 3 : ℂ) * ∑ x : Fin 3, ∑ y : Fin 3,
        (wh3Kraus g₁ b₁ x * star (wh3Kraus g₁ b₁' y)) *
          (wh3Kraus g₂ b₂ x * star (wh3Kraus g₂ b₂' y)) := by
    refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun g₂ _ => ?_
    have hy : ∀ y₁ : Fin 3, (∑ y₂ : Fin 3,
          (∑ x₁ : Fin 3, ∑ x₂ : Fin 3,
            (wh3Kraus g₁ b₁ x₁ * wh3Kraus g₂ b₂ x₂) *
              ((if x₁ = x₂ then ((1 / Real.sqrt 3 : ℝ) : ℂ) else 0) *
                star (if y₁ = y₂ then ((1 / Real.sqrt 3 : ℝ) : ℂ) else 0))) *
            star (wh3Kraus g₁ b₁' y₁ * wh3Kraus g₂ b₂' y₂)) =
        (1 / 3 : ℂ) * ∑ x : Fin 3,
          (wh3Kraus g₁ b₁ x * star (wh3Kraus g₁ b₁' y₁)) *
            (wh3Kraus g₂ b₂ x * star (wh3Kraus g₂ b₂' y₁)) := fun y₁ => by
      rw [Finset.sum_eq_single y₁]
      · simp only [↓reduceIte]; rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.sum_mul, Finset.sum_eq_single x₁]
        · simp only [↓reduceIte, star_mul]; rw [← hsq]; ring
        · intro x₂ _ hx; simp [hx.symm]
        · intro hx; exact absurd (Finset.mem_univ x₁) hx
      · intro y₂ _ hy
        rw [Finset.sum_eq_zero, zero_mul]
        intro _ _; exact Finset.sum_eq_zero fun _ _ => by simp [hy.symm]
      · intro hy; exact absurd (Finset.mem_univ y₁) hy
    have hsum_y : (∑ y₁ : Fin 3, ∑ y₂ : Fin 3,
          (∑ x₁ : Fin 3, ∑ x₂ : Fin 3,
            (wh3Kraus g₁ b₁ x₁ * wh3Kraus g₂ b₂ x₂) *
              ((if x₁ = x₂ then ((1 / Real.sqrt 3 : ℝ) : ℂ) else 0) *
                star (if y₁ = y₂ then ((1 / Real.sqrt 3 : ℝ) : ℂ) else 0))) *
            star (wh3Kraus g₁ b₁' y₁ * wh3Kraus g₂ b₂' y₂)) =
        ∑ y₁ : Fin 3, (1 / 3 : ℂ) * ∑ x : Fin 3,
          (wh3Kraus g₁ b₁ x * star (wh3Kraus g₁ b₁' y₁)) *
            (wh3Kraus g₂ b₂ x * star (wh3Kraus g₂ b₂' y₁)) :=
      Finset.sum_congr rfl fun y₁ _ => hy y₁
    rw [hsum_y, ← Finset.mul_sum, Finset.sum_comm]
  change (∑ g₁ : Fin 3, ∑ g₂ : Fin 3, ∑ y₁ : Fin 3, ∑ y₂ : Fin 3,
        (∑ x₁ : Fin 3, ∑ x₂ : Fin 3,
          (wh3Kraus g₁ b₁ x₁ * wh3Kraus g₂ b₂ x₂) *
            ((if x₁ = x₂ then ((1 / Real.sqrt 3 : ℝ) : ℂ) else 0) *
              star (if y₁ = y₂ then ((1 / Real.sqrt 3 : ℝ) : ℂ) else 0))) *
          star (wh3Kraus g₁ b₁' y₁ * wh3Kraus g₂ b₂' y₂)) = _
  rw [hcollapse]
  have hpull : (∑ g₁ : Fin 3, ∑ g₂ : Fin 3, (1 / 3 : ℂ) * ∑ x : Fin 3, ∑ y : Fin 3,
        (wh3Kraus g₁ b₁ x * star (wh3Kraus g₁ b₁' y)) * (wh3Kraus g₂ b₂ x * star (wh3Kraus g₂ b₂' y))) =
      (1 / 3 : ℂ) * ∑ x : Fin 3, ∑ y : Fin 3,
        (∑ g₁ : Fin 3, wh3Kraus g₁ b₁ x * star (wh3Kraus g₁ b₁' y)) *
        (∑ g₂ : Fin 3, wh3Kraus g₂ b₂ x * star (wh3Kraus g₂ b₂' y)) := by
    have hpull0 : (∑ g₁ : Fin 3, ∑ g₂ : Fin 3, (1 / 3 : ℂ) * ∑ x : Fin 3, ∑ y : Fin 3,
          (wh3Kraus g₁ b₁ x * star (wh3Kraus g₁ b₁' y)) * (wh3Kraus g₂ b₂ x * star (wh3Kraus g₂ b₂' y))) =
        (1 / 3 : ℂ) * ∑ g₁ : Fin 3, ∑ g₂ : Fin 3, ∑ x : Fin 3, ∑ y : Fin 3,
          (wh3Kraus g₁ b₁ x * star (wh3Kraus g₁ b₁' y)) * (wh3Kraus g₂ b₂ x * star (wh3Kraus g₂ b₂' y)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    rw [hpull0]; congr 1
    have hA : (∑ g₁ : Fin 3, ∑ g₂ : Fin 3, ∑ x : Fin 3, ∑ y : Fin 3,
          (wh3Kraus g₁ b₁ x * star (wh3Kraus g₁ b₁' y)) * (wh3Kraus g₂ b₂ x * star (wh3Kraus g₂ b₂' y))) =
        ∑ x : Fin 3, ∑ y : Fin 3, ∑ g₁ : Fin 3, ∑ g₂ : Fin 3,
          (wh3Kraus g₁ b₁ x * star (wh3Kraus g₁ b₁' y)) * (wh3Kraus g₂ b₂ x * star (wh3Kraus g₂ b₂' y)) := by
      have h1 : ∀ g₁ : Fin 3, (∑ g₂ : Fin 3, ∑ x : Fin 3, ∑ y : Fin 3,
            (wh3Kraus g₁ b₁ x * star (wh3Kraus g₁ b₁' y)) *
              (wh3Kraus g₂ b₂ x * star (wh3Kraus g₂ b₂' y))) =
          ∑ x : Fin 3, ∑ y : Fin 3, ∑ g₂ : Fin 3,
            (wh3Kraus g₁ b₁ x * star (wh3Kraus g₁ b₁' y)) *
              (wh3Kraus g₂ b₂ x * star (wh3Kraus g₂ b₂' y)) := fun _ => by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hA]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  rw [hpull]; simp_rw [helem]
  have hsq_inv_mul : (Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)⁻¹ = (1 / 3 : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsum_xy : (1 / 3 : ℂ) * ∑ x : Fin 3, ∑ y : Fin 3,
        ((1 / 2 : ℂ) * ((if x = y then 1 else 0) * (if b₁ = b₁' then 1 else 0) -
          (if b₁' = x ∧ b₁ = y then 1 else 0))) *
        ((1 / 2 : ℂ) * ((if x = y then 1 else 0) * (if b₂ = b₂' then 1 else 0) -
          (if b₂' = x ∧ b₂ = y then 1 else 0))) =
      (1 / 12 : ℂ) * (if (b₁, b₂) = (b₁', b₂') then 1 else 0) +
        (1 / 4 : ℂ) * ((if b₁ = b₂ then ((1 / Real.sqrt 3 : ℝ) : ℂ) else 0) *
          star (if b₁' = b₂' then ((1 / Real.sqrt 3 : ℝ) : ℂ) else 0)) := by
    simp only [Fin.sum_univ_three]
    fin_cases b₁ <;> fin_cases b₂ <;> fin_cases b₁' <;> fin_cases b₂' <;>
      (simp [hsq_inv_mul]; try norm_num)
  exact hsum_xy

/-- Exact eigenvalues (`1 / 3` ×1 and `1 / 12` ×8) for `(W_3 ⊗ W_3)(Ω_3)` summed over any `g : ℝ → ℝ`. -/
private theorem wernerHolevo3_tensor_bell_spectral_sum (g : ℝ → ℝ) :
    let σ := (wernerHolevo3.tensor wernerHolevo3).apply (bellDensity (by norm_num : 0 < 3))
    ∑ i : Fin 3 × Fin 3, g (σ.psd.isHermitian.eigenvalues i) = g (1 / 3) + 8 * g (1 / 12) := by
  intro σ
  let P := bellDensity (by norm_num : 0 < 3)
  let v := hermEigVec P.psd.isHermitian
  let μ := P.psd.isHermitian.eigenvalues
  have heig01 := (pureDensity_idem_and_eig01 (bellVec 3) (bellVec_isUnit (by norm_num : 0 < 3))).2
  have hsum_μ : ∑ i : Fin 3 × Fin 3, μ i = 1 := density_eigenvalues_sum_one P
  have heigσ : ∀ i : Fin 3 × Fin 3, σ.mat *ᵥ v i =
      (((1 / 12 : ℝ) + (1 / 4 : ℝ) * μ i : ℝ) : ℂ) • v i := fun i => by
    change ((wernerHolevo3.tensor wernerHolevo3).apply (bellDensity (by norm_num : 0 < 3))).mat *ᵥ v i = _
    rw [wernerHolevo3_tensor_bell_eq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, herm_mulVec_eigVec, smul_smul, ← add_smul]
    ext a; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
  rw [sum_eig_fn_eq_of_ortho_eigensystem σ v (fun i => (1 / 12 : ℝ) + (1 / 4 : ℝ) * μ i) g
    (hermEigVec_orthonormal P.psd.isHermitian) (hermEigVec_complete P.psd.isHermitian) heigσ]
  have hpt : ∀ i : Fin 3 × Fin 3, g ((1 / 12 : ℝ) + (1 / 4 : ℝ) * μ i) =
      μ i * g (1 / 3) + (1 - μ i) * g (1 / 12) := fun i => by
    rcases heig01 i with h0 | h1
    · rw [show μ i = 0 from h0]; norm_num
    · rw [show μ i = 1 from h1]; norm_num
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, hsum_μ]
  norm_num

/-- **Exact `W_3` Two-Copy Bell Overlap (`1 / 3`) & `p = 5` Rényi Violation (`43 / 10368 > 1 / 256`):**
1. Exact Bell overlap `⟨Ω_3 | (W_3 ⊗ W_3)(Ω_3) | Ω_3⟩ = 1 / 3` (matching Hayden–Winter's `k / (d e)`
   with `k = d = e = 3`, strictly less than the `e = 2, k = d` `1 / 2` bound);
2. `Tr((W_3 ⊗ W_3)(Ω_3)^5) = 43 / 10368 > 1 / 256`, yielding certified `p = 5` non-additivity
   `S_5((W_3 ⊗ W_3)(Ω_3)) < 2 · log 2 = 2 · S_5^{min}(W_3)` (and hence for all `p ≥ 5`). -/
theorem wernerHolevo3_renyi_violation_witnesses :
    (star (bellVec 3) ⬝ᵥ
      (((wernerHolevo3.tensor wernerHolevo3).apply (bellDensity (by norm_num : 0 < 3))).mat *ᵥ
        bellVec 3)).re = (1 / 3 : ℝ) ∧
    ((43 : ℚ) / 10368 > (1 : ℚ) / 256 ∧ (479 : ℚ) / 100 < 5) ∧
    ∀ {p : ℝ}, 5 ≤ p →
      minRenyiOutputEntropy (wernerHolevo3.tensor wernerHolevo3) p <
        2 * minRenyiOutputEntropy wernerHolevo3 p := by
  let σ := (wernerHolevo3.tensor wernerHolevo3).apply (bellDensity (by norm_num : 0 < 3))
  have hbell : (star (bellVec 3) ⬝ᵥ (σ.mat *ᵥ bellVec 3)).re = (1 / 3 : ℝ) := by
    have hP : (bellDensity (by norm_num : 0 < 3)).mat *ᵥ bellVec 3 = bellVec 3 := by
      ext ⟨a, b⟩
      simp only [bellDensity, pureDensity, Matrix.mulVec, dotProduct, Matrix.of_apply, ← Complex.star_def]
      have h1 : (∑ x : Fin 3 × Fin 3, bellVec 3 (a, b) * star (bellVec 3 x) * bellVec 3 x) =
          bellVec 3 (a, b) * ∑ x : Fin 3 × Fin 3, star (bellVec 3 x) * bellVec 3 x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have h2 : ∑ x : Fin 3 × Fin 3, star (bellVec 3 x) * bellVec 3 x = 1 := by
        have hs : (∑ x : Fin 3 × Fin 3, star (bellVec 3 x) * bellVec 3 x) =
            (stateNormSq (bellVec 3) : ℂ) := by
          unfold stateNormSq; rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun x _ => ?_
          rw [mul_comm, Complex.star_def, Complex.mul_conj]
        rw [hs, bellVec_isUnit (by norm_num : 0 < 3), Complex.ofReal_one]
      exact h1.trans (by rw [h2, mul_one])
    have hmul : σ.mat *ᵥ bellVec 3 = ((1 / 3 : ℝ) : ℂ) • bellVec 3 := by
      dsimp only [σ]; rw [wernerHolevo3_tensor_bell_eq, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, hP, ← add_smul]
      ext a; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
    have hdot : star (bellVec 3) ⬝ᵥ bellVec 3 = 1 := by
      have hs : (star (bellVec 3) ⬝ᵥ bellVec 3) = (stateNormSq (bellVec 3) : ℂ) := by
        unfold dotProduct stateNormSq; rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Pi.star_apply]; rw [mul_comm, Complex.star_def, Complex.mul_conj]
      rw [hs, bellVec_isUnit (by norm_num : 0 < 3), Complex.ofReal_one]
    rw [hmul, dotProduct_smul, hdot, smul_eq_mul, mul_one, Complex.ofReal_re]
  have hdec : (43 : ℚ) / 10368 > (1 : ℚ) / 256 ∧ (479 : ℚ) / 100 < 5 := by norm_num
  refine ⟨hbell, hdec, fun {p} hp => ?_⟩
  have hp1 : 1 < p := by linarith
  have hsingle := wernerHolevo3_min_entropies.2 hp1
  have htr : renyiTracePow σ p = (1 / 3 : ℝ) ^ p + 8 * (1 / 12 : ℝ) ^ p :=
    wernerHolevo3_tensor_bell_spectral_sum (fun t => t ^ p)
  have hpow_gt : (2 : ℝ) ^ (2 * (1 - p)) < renyiTracePow σ p := by
    have h43 : (4 : ℝ) < (4 / 3 : ℝ) ^ p := by
      have h5 : (4 : ℝ) < (4 / 3 : ℝ) ^ (5 : Nat) := by norm_num
      have hr : (4 / 3 : ℝ) ^ (5 : ℝ) ≤ (4 / 3 : ℝ) ^ p :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hp
      rw [← Real.rpow_natCast] at h5; linarith
    have hgt3 : (2 : ℝ) ^ (2 * (1 - p)) < (1 / 3 : ℝ) ^ p := by
      have h1 : (2 : ℝ) ^ (2 * (1 - p)) = 4 * (1 / 4 : ℝ) ^ p := by
        rw [show 2 * (1 - p) = 2 - 2 * p by ring, Real.rpow_sub (by norm_num),
          show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num, Real.rpow_mul (by norm_num),
          show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num, one_div, Real.inv_rpow (by norm_num),
          div_eq_mul_inv]
      have h2 : (1 / 3 : ℝ) ^ p = (4 / 3 : ℝ) ^ p * (1 / 4 : ℝ) ^ p := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; congr 1; norm_num
      rw [h1, h2]; exact mul_lt_mul_of_pos_right h43 (Real.rpow_pos_of_pos (by norm_num) p)
    linarith [show (0 : ℝ) < 8 * (1 / 12 : ℝ) ^ p by positivity]
  have hlog_gt : Real.log ((2 : ℝ) ^ (2 * (1 - p))) < Real.log (renyiTracePow σ p) :=
    Real.log_lt_log (Real.rpow_pos_of_pos (by norm_num) _) hpow_gt
  rw [Real.log_rpow (by norm_num)] at hlog_gt
  have hneg : 1 / (1 - p) < 0 := div_neg_of_pos_of_neg one_pos (by linarith)
  have hren_lt : renyiEntropy σ p < 2 * Real.log 2 := by
    unfold renyiEntropy
    have hmul := mul_lt_mul_of_neg_left hlog_gt hneg
    have halg : (1 / (1 - p)) * (2 * (1 - p) * Real.log 2) = 2 * Real.log 2 := by
      have hp1' : 1 - p ≠ 0 := by linarith
      field_simp [hp1']
    linarith
  have hmin_le := minRenyiOutputEntropy_le_pure (wernerHolevo3.tensor wernerHolevo3) hp1
    (bellVec 3) (bellVec_isUnit (by norm_num : 0 < 3))
  rw [hsingle]; exact hmin_le.trans_lt hren_lt

/-! ## Section 4: Mandatory `p = 1` von Neumann MOE Guard (`W_3` Does NOT Violate `p = 1` on `Ω_3`) -/

/-- **Mandatory `p = 1` Separation Guard (`wernerHolevo3_bell_vnEntropy_guard`):**
In sharp contrast to `p > 4.79` (`p = 5`), at `p = 1` the two-copy Werner–Holevo output on `Ω_3`
has exact von Neumann entropy `(4 / 3) log 2 + log 3 > 2 log 2 = 2 · S_min(W_3)`.
Thus `W_3` provides a deterministic Rényi (`p > 1`) non-additivity witness without violating
`p = 1` additivity on `Ω_3`. -/
theorem wernerHolevo3_bell_vnEntropy_guard :
    let σ := (wernerHolevo3.tensor wernerHolevo3).apply (bellDensity (by norm_num : 0 < 3))
    vnEntropy σ = (4 / 3 : ℝ) * Real.log 2 + Real.log 3 ∧
      2 * minOutputEntropy wernerHolevo3 < vnEntropy σ := by
  intro σ
  have hvn : vnEntropy σ = (4 / 3 : ℝ) * Real.log 2 + Real.log 3 := by
    have hs := wernerHolevo3_tensor_bell_spectral_sum negMulLog
    change vnEntropy σ = _ at hs
    unfold negMulLog at hs
    rw [show (1 / 3 : ℝ) = 3⁻¹ by norm_num, Real.log_inv,
      show (1 / 12 : ℝ) = (2 ^ 2 * 3 : ℝ)⁻¹ by norm_num, Real.log_inv,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at hs
    push_cast at hs; linarith
  have hlt : 2 * Real.log 2 < (4 / 3 : ℝ) * Real.log 2 + Real.log 3 := by
    have h27 : (4 : ℝ) < 27 := by norm_num
    have hlog := Real.log_lt_log (by norm_num) h27
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, show (27 : ℝ) = 3 ^ 3 by norm_num,
      Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog; linarith
  rw [wernerHolevo3_min_entropies.1]
  exact ⟨hvn, hvn ▸ hlt⟩

end PNP.HaydenWinterRenyiViolationCore