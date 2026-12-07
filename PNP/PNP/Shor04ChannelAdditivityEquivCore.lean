/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.ProductStateSwapTestQMA2Core
import PNP.QuantumPinskerSDPEntropyCore

/-!
# Shor (2004) Global Channel Additivity Equivalence via Kraus, Stinespring, & Weyl Twirling

This module formalizes finite-dimensional completely positive trace-preserving (CPTP) quantum
channels (in both Kraus and Stinespring isometric dilation forms), von Neumann entropy `S(ρ)`,
minimum output entropy `S_min(Φ)`, Holevo capacity `χ(Φ)`, entanglement of formation `E_F(ρ_{AB})`,
and the global additivity equivalence theorem of Shor (*Commun. Math. Phys.* 246:453–472, 2004,
`doi:10.1007/s00220-004-1071-1`):

1. **Von Neumann Entropy, Spectral Duality, Klein's Inequality, & Concavity (`Section 1`):**
   - Defines `vnEntropy` on `PNP.ProductStateSwapTestQMA2Core.DensityMat` using
     `Matrix.IsHermitian.eigenvalues`, proving `0 ≤ S(ρ) ≤ log |α|`, `S(|ψ⟩⟨ψ|) = 0`, unitary
     invariance `S(U ρ Uᴴ) = S(ρ)`, and tensor additivity `S(ρ ⊗ σ) = S(ρ) + S(σ)` via a
     doubly-stochastic Jensen identity derived from `sub_le_mul_log_div`.
   - Proves Schmidt spectral-entropy duality `S(M * Mᴴ) = S(Mᴴ * M)` for arbitrary rectangular
     matrices `M : Matrix β ε ℂ` with `Tr(M * Mᴴ) = 1`.
   - Proves complex Klein's inequality `complexRelEntropy ≥ 0`, concavity of von Neumann entropy
     `∑ p_i S(ρ_i) ≤ S(∑ p_i ρ_i)`, subadditivity `S(ρ_{AB}) ≤ S(ρ_A) + S(ρ_B)`, the purity lower
     bound `log d - (d Tr(ρ^2) - 1) ≤ S(ρ)`, and the pinching / max-eigenvalue upper bound
     `S(ρ) ≤ H_2(q) + (1 - q) log (|α| - 1)`.
2. **CPTP Channels, Stinespring Complements, & Weyl–Heisenberg Twirling (`Section 2`):**
   - Formalizes `KrausChannel α β γ` (`∑ K_iᴴ K_i = 1`), `StinespringRep α β ε` (`Vᴴ V = 1`),
     complementary channels `Φ^c`, tensor-product channels `Φ ⊗ Ψ`, and pure-state duality
     `S(Φ(|ψ⟩⟨ψ|)) = S(Φ^c(|ψ⟩⟨ψ|))`.
   - Constructs the discrete Weyl–Heisenberg unitary basis `W_{a,b} = X^a Z^b` on `Fin d` and proves
     the exact depolarizing twirl identity `(1 / d^2) ∑_{a,b} W_{a,b} ρ W_{a,b}ᴴ = I_d / d`.
3. **Channel & State Additivity Quantities (`Section 3`):**
   - Defines `minOutputEntropy`, `holevoQuantity`, `holevoCapacity`, and `entanglementOfFormation`,
     proving `S_min` subadditivity, `χ` superadditivity, and `E_F` subadditivity.
4. **Shor (2004) Global Existential Equivalence (`Section 4`):**
   - Proves unconditionally:
     - `GlobalEFStrongSuperadditivity → GlobalEFAdditivity`;
     - `GlobalEFStrongSuperadditivity → GlobalHolevoAdditivity` (via Stinespring range projection);
     - `GlobalHolevoAdditivity → GlobalMOEAdditivity` (via explicit Weyl–Heisenberg flag twirling).
   - Under `ShorConstrainedPenaltyHyp` (the `δ → 0` constrained-MOE penalty reduction), closes the
     full four-way equivalence linking `S_min`, `χ`, `E_F`, and strong superadditivity of `E_F`.

## Prior-Art Attribution

Related Lean 4 quantum information developments are explicitly credited without duplication:
- `https://github.com/LionSR/QICLean` (`ParallelTransposeDepolarizing.lean`, `Superactivation.lean`,
  `DistillationNonadditivity.lean`, `TensorAdditivity.lean`);
- `https://github.com/google-deepmind/formal-papers` (`InformationTheory/ChannelCapacity/Holevo.lean`,
  `Quantum/Entropy/Holevo.lean`);
- `https://github.com/cslib-community/cslib-frontier` (`QuantumHolevo.lean`).
-/

set_option autoImplicit false

namespace PNP.Shor04ChannelAdditivityEquivCore

open scoped BigOperators ComplexConjugate ComplexOrder
open Finset Matrix
open PNP.ProductStateSwapTestQMA2Core
open PNP.QuantumPinskerSDPEntropyCore (ProbDist sub_le_mul_log_div)

/-! ## Section 1: Spectral Von Neumann Entropy, Schmidt Duality, Klein, & Concavity -/

/-- Scalar Shannon entropy contribution `t ↦ - t * log t` (evaluating to `0` at `t = 0`). -/
noncomputable def negMulLog (t : ℝ) : ℝ := -(t * Real.log t)

/-- `negMulLog 0 = 0`. -/
@[simp] theorem negMulLog_zero : negMulLog 0 = 0 := by
  simp [negMulLog]

/-- `negMulLog 1 = 0`. -/
@[simp] theorem negMulLog_one : negMulLog 1 = 0 := by
  simp [negMulLog]

/-- For `t ∈ [0, 1]`, `0 ≤ negMulLog t`. -/
theorem negMulLog_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ negMulLog t := by
  unfold negMulLog
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · simp
  · have hlog : Real.log t ≤ 0 := Real.log_nonpos ht0 ht1
    linarith [mul_nonpos_of_nonneg_of_nonpos ht0 hlog]

/-- Binary Shannon entropy `H_2(q) = negMulLog q + negMulLog (1 - q)`. -/
noncomputable def binEntropy (q : ℝ) : ℝ := negMulLog q + negMulLog (1 - q)

/-- For `q ∈ [0, 1]`, `0 ≤ binEntropy q`. -/
theorem binEntropy_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : 0 ≤ binEntropy q := by
  unfold binEntropy
  exact add_nonneg (negMulLog_nonneg hq0 hq1) (negMulLog_nonneg (by linarith) (by linarith))

/-- Concavity of `negMulLog` on `[0, ∞)` in stochastic-mixing form:
for weights `w b ≥ 0` summing to `1` and values `d b ≥ 0`,
`∑ b, w b * negMulLog (d b) ≤ negMulLog (∑ b, w b * d b)`. -/
theorem sum_mul_negMulLog_le {β : Type*} [Fintype β] (w d : β → ℝ)
    (hw0 : ∀ b, 0 ≤ w b) (hw1 : ∑ b, w b = 1) (hd0 : ∀ b, 0 ≤ d b) :
    ∑ b : β, w b * negMulLog (d b) ≤ negMulLog (∑ b : β, w b * d b) := by
  let m : ℝ := ∑ b : β, w b * d b
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun b _ => mul_nonneg (hw0 b) (hd0 b)
  rcases eq_or_lt_of_le hm0 with hm_eq | hm_pos
  · have hzero : ∀ b : β, w b * negMulLog (d b) = 0 := by
      intro b
      have hterm : w b * d b = 0 := by
        have hle : w b * d b ≤ m :=
          Finset.single_le_sum (fun x _ => mul_nonneg (hw0 x) (hd0 x)) (Finset.mem_univ b)
        linarith [mul_nonneg (hw0 b) (hd0 b)]
      rcases mul_eq_zero.mp hterm with hw | hd
      · simp [hw]
      · simp [hd]
    simp [m, ← hm_eq, hzero]
  · have hpt : ∀ b : β, w b * (d b - m) ≤ w b * (d b * Real.log (d b / m)) := fun b =>
      mul_le_mul_of_nonneg_left (sub_le_mul_log_div (hd0 b) hm_pos) (hw0 b)
    have hsum := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hpt b
    have hlhs : ∑ b : β, w b * (d b - m) = 0 := by
      have hexp : ∑ b : β, w b * (d b - m) = (∑ b : β, w b * d b) - m * (∑ b : β, w b) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm m]
      rw [hexp, hw1, mul_one]
      simp [m]
    have hrhs : ∑ b : β, w b * (d b * Real.log (d b / m)) =
        negMulLog m - ∑ b : β, w b * negMulLog (d b) := by
      have hterm : ∀ b : β, w b * (d b * Real.log (d b / m)) =
          -(w b * negMulLog (d b)) - (w b * d b) * Real.log m := by
        intro b
        rcases eq_or_lt_of_le (hd0 b) with hdb0 | hdb_pos
        · simp [← hdb0]
        · unfold negMulLog
          rw [Real.log_div hdb_pos.ne' hm_pos.ne']
          ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul]
      unfold negMulLog
      change -∑ b : β, w b * -(d b * Real.log (d b)) - m * Real.log m = _
      ring
    linarith

/-- Doubly-stochastic Jensen invariance: if `T : α → β → ℝ` is nonnegative with row sums `1` and
column sums `1`, and `d : β → ℝ` is nonnegative, then letting `lam a = ∑ b, T a b * d b`,
we have `∑ b, negMulLog (d b) ≤ ∑ a, negMulLog (lam a)`. -/
theorem sum_negMulLog_le_of_doubly_stochastic {α β : Type*} [Fintype α] [Fintype β]
    (T : α → β → ℝ) (d : β → ℝ)
    (hT0 : ∀ a b, 0 ≤ T a b)
    (hrow : ∀ a, ∑ b : β, T a b = 1)
    (hcol : ∀ b, ∑ a : α, T a b = 1)
    (hd0 : ∀ b, 0 ≤ d b) :
    ∑ b : β, negMulLog (d b) ≤ ∑ a : α, negMulLog (∑ b : β, T a b * d b) := by
  have h1 : ∀ a : α, ∑ b : β, T a b * negMulLog (d b) ≤ negMulLog (∑ b : β, T a b * d b) :=
    fun a => sum_mul_negMulLog_le (T a) d (hT0 a) (hrow a) hd0
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h1 a
  have hswap : ∑ a : α, ∑ b : β, T a b * negMulLog (d b) = ∑ b : β, negMulLog (d b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul, hcol b, one_mul]
  linarith

/-- Every eigenvalue of a `DensityMat α` lies in `[0, 1]`. -/
theorem density_eigenvalues_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    (ρ : DensityMat α) (i : α) : 0 ≤ ρ.psd.isHermitian.eigenvalues i :=
  ρ.psd.eigenvalues_nonneg i

/-- Sum of eigenvalues of a `DensityMat α` equals `1`. -/
theorem density_eigenvalues_sum_one {α : Type*} [Fintype α] [DecidableEq α]
    (ρ : DensityMat α) : ∑ i : α, ρ.psd.isHermitian.eigenvalues i = 1 := by
  have htr := ρ.psd.isHermitian.trace_eq_sum_eigenvalues
  rw [ρ.trace_one] at htr
  have hre := congrArg Complex.re htr
  simp only [Complex.one_re, Complex.re_sum] at hre
  simpa using hre.symm

/-- Every eigenvalue of a `DensityMat α` is at most `1`. -/
theorem density_eigenvalues_le_one {α : Type*} [Fintype α] [DecidableEq α]
    (ρ : DensityMat α) (i : α) : ρ.psd.isHermitian.eigenvalues i ≤ 1 := by
  have hle : ρ.psd.isHermitian.eigenvalues i ≤ ∑ j : α, ρ.psd.isHermitian.eigenvalues j :=
    Finset.single_le_sum (fun j _ => density_eigenvalues_nonneg ρ j) (Finset.mem_univ i)
  linarith [density_eigenvalues_sum_one ρ]

/-- Von Neumann entropy `S(ρ) = - ∑_i λ_i log λ_i` of a finite-dimensional density matrix `ρ`. -/
noncomputable def vnEntropy {α : Type*} [Fintype α] [DecidableEq α] (ρ : DensityMat α) : ℝ :=
  ∑ i : α, negMulLog (ρ.psd.isHermitian.eigenvalues i)

/-- Von Neumann entropy is always nonnegative: `0 ≤ S(ρ)`. -/
theorem vnEntropy_nonneg {α : Type*} [Fintype α] [DecidableEq α] (ρ : DensityMat α) :
    0 ≤ vnEntropy ρ :=
  Finset.sum_nonneg fun i _ =>
    negMulLog_nonneg (density_eigenvalues_nonneg ρ i) (density_eigenvalues_le_one ρ i)

/-- Von Neumann entropy is bounded above by `log |α|` (for nonempty `α`). -/
theorem vnEntropy_le_log_card {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (ρ : DensityMat α) : vnEntropy ρ ≤ Real.log (Fintype.card α : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let q : ℝ := 1 / (Fintype.card α : ℝ)
  have hq_pos : 0 < q := by positivity
  have hpt : ∀ i : α, ρ.psd.isHermitian.eigenvalues i - q ≤
      ρ.psd.isHermitian.eigenvalues i * Real.log (ρ.psd.isHermitian.eigenvalues i / q) :=
    fun i => sub_le_mul_log_div (density_eigenvalues_nonneg ρ i) hq_pos
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
  have hlhs : ∑ i : α, (ρ.psd.isHermitian.eigenvalues i - q) = 0 := by
    rw [Finset.sum_sub_distrib, density_eigenvalues_sum_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    simp [q, hcard_pos.ne']
  have hrhs : ∑ i : α, ρ.psd.isHermitian.eigenvalues i *
        Real.log (ρ.psd.isHermitian.eigenvalues i / q) =
      Real.log (Fintype.card α : ℝ) - vnEntropy ρ := by
    have hterm : ∀ i : α,
        ρ.psd.isHermitian.eigenvalues i * Real.log (ρ.psd.isHermitian.eigenvalues i / q) =
        -negMulLog (ρ.psd.isHermitian.eigenvalues i) +
          ρ.psd.isHermitian.eigenvalues i * Real.log (Fintype.card α : ℝ) := by
      intro i
      rcases eq_or_lt_of_le (density_eigenvalues_nonneg ρ i) with hi0 | hipos
      · simp [← hi0]
      · have hdiv : ρ.psd.isHermitian.eigenvalues i / q =
            ρ.psd.isHermitian.eigenvalues i * (Fintype.card α : ℝ) := by
          simp [q]
        rw [hdiv, Real.log_mul hipos.ne' hcard_pos.ne']
        unfold negMulLog
        ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
      density_eigenvalues_sum_one, one_mul]
    unfold vnEntropy
    ring
  linarith

/-- Helper: extracting orthonormal eigenvector components `u i : α → ℂ` from `hA.eigenvectorBasis`. -/
noncomputable def hermEigVec {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) (i : α) : α → ℂ :=
  (hA.eigenvectorBasis i).ofLp

/-- Orthonormality of `hermEigVec`: `star (hermEigVec hA i) ⬝ᵥ hermEigVec hA j = if i = j then 1 else 0`. -/
theorem hermEigVec_orthonormal {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) (i j : α) :
    star (hermEigVec hA i) ⬝ᵥ hermEigVec hA j = if i = j then 1 else 0 := by
  have ho := hA.eigenvectorBasis.orthonormal
  have hij := orthonormal_iff_ite.mp ho i j
  have hinner : @inner ℂ (EuclideanSpace ℂ α) _ (hA.eigenvectorBasis i) (hA.eigenvectorBasis j) =
      star (hermEigVec hA i) ⬝ᵥ hermEigVec hA j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    unfold dotProduct hermEigVec
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.star_apply]
    ring
  rw [← hinner, hij]

/-- Every `hermEigVec hA i` has unit `ℓ₂`-norm. -/
theorem hermEigVec_unit {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) (i : α) :
    IsUnitState (hermEigVec hA i) := by
  unfold IsUnitState stateNormSq
  have hnorm : ∑ a : α, (Complex.normSq (hermEigVec hA i a) : ℂ) = 1 := by
    have hpt : ∀ a : α, (Complex.normSq (hermEigVec hA i a) : ℂ) =
        star (hermEigVec hA i a) * hermEigVec hA i a := fun a => by
      rw [mul_comm]; exact (Complex.mul_conj _).symm
    simp_rw [hpt]
    simpa [dotProduct] using hermEigVec_orthonormal hA i i
  have hre := congrArg Complex.re hnorm
  simpa only [Complex.re_sum, Complex.ofReal_re, Complex.one_re] using hre

/-- Extensionality for `DensityMat` via underlying matrix equality. -/
theorem densityMat_ext {α : Type*} [Fintype α] [DecidableEq α]
    {ρ σ : DensityMat α} (h : ρ.mat = σ.mat) : ρ = σ := by
  cases ρ; cases σ; simp only [DensityMat.mk.injEq]; exact h

/-- Any density matrix `ρ` lives on a nonempty finite index type (`trace = 1 ≠ 0`). -/
theorem densityMat_nonempty {α : Type*} [Fintype α] [DecidableEq α] (ρ : DensityMat α) :
    Nonempty α := by
  by_contra h
  rw [not_nonempty_iff] at h
  have ht := ρ.trace_one
  simp [Matrix.trace] at ht

/-- Completeness of `hermEigVec`: `∑ i, hermEigVec hA i a * star (hermEigVec hA i b) = if a = b then 1 else 0`. -/
theorem hermEigVec_complete {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) (a b : α) :
    ∑ i : α, hermEigVec hA i a * star (hermEigVec hA i b) = if a = b then 1 else 0 := by
  let U : Matrix α α ℂ := (hA.eigenvectorUnitary : Matrix α α ℂ)
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hentry := congrFun (congrFun hUU a) b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hentry
  convert hentry using 2 with i _
  rfl

/-- Spectral representation of matrix entries:
`A a b = ∑ i, (hA.eigenvalues i : ℂ) * hermEigVec hA i a * star (hermEigVec hA i b)`. -/
theorem herm_eq_spectral_sum {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) (a b : α) :
    A a b = ∑ i : α, (hA.eigenvalues i : ℂ) * hermEigVec hA i a * star (hermEigVec hA i b) := by
  have hspec := hA.spectral_theorem
  have hentry := congrFun (congrFun hspec a) b
  rw [hentry]
  simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Function.comp_apply, Complex.coe_algebraMap]
  have hinner : ∀ x : α,
      (∑ i : α, (hA.eigenvectorUnitary : Matrix α α ℂ) a i *
        if i = x then (hA.eigenvalues i : ℂ) else 0) =
      (hA.eigenvectorUnitary : Matrix α α ℂ) a x * (hA.eigenvalues x : ℂ) := by
    intro x
    rw [Finset.sum_eq_single x]
    · simp
    · intro i _ hix; simp [hix]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  simp_rw [hinner]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (hA.eigenvectorUnitary : Matrix α α ℂ) a i * (hA.eigenvalues i : ℂ) *
      star ((hA.eigenvectorUnitary : Matrix α α ℂ) b i) =
    (hA.eigenvalues i : ℂ) * hermEigVec hA i a * star (hermEigVec hA i b)
  have hcol : ∀ c : α, (hA.eigenvectorUnitary : Matrix α α ℂ) c i = hermEigVec hA i c := fun _ => rfl
  rw [hcol a, hcol b]
  ring

/-- Eigenvalue action on a single eigenvector: `A *ᵥ hermEigVec hA i = (hA.eigenvalues i : ℂ) • hermEigVec hA i`. -/
theorem herm_mulVec_eigVec {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) (i : α) :
    A *ᵥ hermEigVec hA i = (hA.eigenvalues i : ℂ) • hermEigVec hA i := by
  ext a
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  calc ∑ b : α, A a b * hermEigVec hA i b
      = ∑ b : α, (∑ j : α, (hA.eigenvalues j : ℂ) * hermEigVec hA j a *
          star (hermEigVec hA j b)) * hermEigVec hA i b := by
          refine Finset.sum_congr rfl fun b _ => by rw [herm_eq_spectral_sum hA a b]
    _ = ∑ j : α, (hA.eigenvalues j : ℂ) * hermEigVec hA j a *
          (star (hermEigVec hA j) ⬝ᵥ hermEigVec hA i) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          unfold dotProduct
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by
            simp only [Pi.star_apply]; ring
    _ = (hA.eigenvalues i : ℂ) * hermEigVec hA i a := by
          rw [Finset.sum_eq_single i]
          · rw [hermEigVec_orthonormal hA i i]; simp
          · intro j _ hji; rw [hermEigVec_orthonormal hA j i]; simp [hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Parseval identity for any complete family `v : β → α → ℂ`:
`∑ i, Complex.normSq (star u ⬝ᵥ v i) = (star u ⬝ᵥ u).re`. -/
theorem parseval_sum_normSq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (v : β → α → ℂ) (hv_comp : ∀ a b, ∑ i : β, v i a * star (v i b) = if a = b then 1 else 0)
    (u : α → ℂ) :
    ∑ i : β, Complex.normSq (star u ⬝ᵥ v i) = (star u ⬝ᵥ u).re := by
  have hc : (∑ i : β, (Complex.normSq (star u ⬝ᵥ v i) : ℂ)) = star u ⬝ᵥ u := by
    have hpt : ∀ i : β, (Complex.normSq (star u ⬝ᵥ v i) : ℂ) =
        (star u ⬝ᵥ v i) * starRingEnd ℂ (star u ⬝ᵥ v i) := fun i => (Complex.mul_conj _).symm
    simp_rw [hpt]
    unfold dotProduct
    simp_rw [map_sum, map_mul, Pi.star_apply, Complex.star_def, Complex.conj_conj,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    have hterm : ∀ b : α, (∑ i : β, starRingEnd ℂ (u a) * v i a * (u b * starRingEnd ℂ (v i b))) =
        starRingEnd ℂ (u a) * u b * (∑ i : β, v i a * star (v i b)) := fun b => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by simp only [Complex.star_def]; ring
    simp_rw [hterm, hv_comp]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [Ne.symm hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hre := congrArg Complex.re hc
  simpa only [Complex.re_sum, Complex.ofReal_re] using hre

/-- Conjugate Parseval identity: `∑ i, Complex.normSq (star (v i) ⬝ᵥ u) = (star u ⬝ᵥ u).re`. -/
theorem parseval_sum_normSq_left {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (v : β → α → ℂ) (hv_comp : ∀ a b, ∑ i : β, v i a * star (v i b) = if a = b then 1 else 0)
    (u : α → ℂ) :
    ∑ i : β, Complex.normSq (star (v i) ⬝ᵥ u) = (star u ⬝ᵥ u).re := by
  have hconj : ∀ i : β, Complex.normSq (star (v i) ⬝ᵥ u) = Complex.normSq (star u ⬝ᵥ v i) := by
    intro i
    have h : star (v i) ⬝ᵥ u = starRingEnd ℂ (star u ⬝ᵥ v i) := by
      unfold dotProduct
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => by
        simp only [Pi.star_apply, map_mul, Complex.star_def, Complex.conj_conj, mul_comm]
    rw [h, Complex.normSq_conj]
  simp_rw [hconj]
  exact parseval_sum_normSq v hv_comp u

/-- Spectral quadratic form identity:
`(star w ⬝ᵥ (ρ.mat *ᵥ w)).re = ∑ i, Complex.normSq (star (hermEigVec hA i) ⬝ᵥ w) * eigenvalues i`. -/
theorem quad_herm_spectral {α : Type*} [Fintype α] [DecidableEq α]
    (ρ : DensityMat α) (w : α → ℂ) :
    (star w ⬝ᵥ (ρ.mat *ᵥ w)).re =
      ∑ i : α, Complex.normSq (star (hermEigVec ρ.psd.isHermitian i) ⬝ᵥ w) *
        ρ.psd.isHermitian.eigenvalues i := by
  let hA := ρ.psd.isHermitian
  have hc : star w ⬝ᵥ (ρ.mat *ᵥ w) =
      ∑ i : α, (hA.eigenvalues i : ℂ) * (star (hermEigVec hA i) ⬝ᵥ w) *
        starRingEnd ℂ (star (hermEigVec hA i) ⬝ᵥ w) := by
    unfold Matrix.mulVec dotProduct
    simp_rw [herm_eq_spectral_sum hA, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [map_sum, map_mul, Pi.star_apply, Complex.star_def, Complex.conj_conj,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hpt : ∀ i : α, (hA.eigenvalues i : ℂ) * (star (hermEigVec hA i) ⬝ᵥ w) *
        starRingEnd ℂ (star (hermEigVec hA i) ⬝ᵥ w) =
      ((Complex.normSq (star (hermEigVec hA i) ⬝ᵥ w) * hA.eigenvalues i : ℝ) : ℂ) := fun i => by
    rw [mul_assoc, Complex.mul_conj]
    push_cast; ring
  simp_rw [hpt] at hc
  have hre := congrArg Complex.re hc
  simpa only [Complex.re_sum, Complex.ofReal_re] using hre

/-- General spectral sum invariance: if `v` is an orthonormal eigenbasis of `ρ.mat` with
eigenvalues `d`, then `∑ a, f (eigenvalues a) = ∑ i, f (d i)` for any `f : ℝ → ℝ`. -/
theorem sum_eig_fn_eq_of_ortho_eigensystem {α ι : Type*}
    [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (ρ : DensityMat α) (v : ι → α → ℂ) (d : ι → ℝ) (f : ℝ → ℝ)
    (hv_orth : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0)
    (hv_comp : ∀ a₁ a₂, ∑ i : ι, v i a₁ * star (v i a₂) = if a₁ = a₂ then 1 else 0)
    (heig : ∀ i, ρ.mat *ᵥ v i = ((d i : ℝ) : ℂ) • v i) :
    ∑ a : α, f (ρ.psd.isHermitian.eigenvalues a) = ∑ i : ι, f (d i) := by
  let hA := ρ.psd.isHermitian; let u : α → α → ℂ := hermEigVec hA; let μ : α → ℝ := hA.eigenvalues
  let A : α → ι → ℝ := fun a i => Complex.normSq (star (u a) ⬝ᵥ v i)
  have hrow : ∀ a : α, ∑ i : ι, A a i = 1 := fun a => by
    dsimp only [A]; rw [parseval_sum_normSq v hv_comp (u a), hermEigVec_orthonormal hA a a]; simp
  have hcol : ∀ i : ι, ∑ a : α, A a i = 1 := fun i => by
    dsimp only [A]; rw [parseval_sum_normSq_left (hermEigVec hA) (hermEigVec_complete hA) (v i), hv_orth i i]; simp
  have hmatch : ∀ a : α, ∀ i : ι, f (μ a) * A a i = f (d i) * A a i := fun a i => by
    by_cases hc : star (u a) ⬝ᵥ v i = 0; · simp [A, hc]
    · have hu_eig : ρ.mat *ᵥ u a = ((μ a : ℝ) : ℂ) • u a := herm_mulVec_eigVec hA a
      have hl : star (u a) ⬝ᵥ (ρ.mat *ᵥ v i) = ((d i : ℝ) : ℂ) * (star (u a) ⬝ᵥ v i) := by
        rw [heig i, dotProduct_smul, smul_eq_mul]
      have hconj : star (u a) ⬝ᵥ (ρ.mat *ᵥ v i) = star (ρ.mat *ᵥ u a) ⬝ᵥ v i := by
        calc star (u a) ⬝ᵥ (ρ.mat *ᵥ v i)
            = ∑ x : α, star (u a x) * ∑ y : α, ρ.mat x y * v i y := rfl
          _ = ∑ x : α, ∑ y : α, star (u a x) * (ρ.mat x y * v i y) :=
                Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
          _ = ∑ y : α, ∑ x : α, star (ρ.mat y x * u a x) * v i y := by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
                have hij : starRingEnd ℂ (ρ.mat y x) = ρ.mat x y := congrFun (congrFun hA.eq x) y
                rw [star_mul, Complex.star_def, hij]; ring
          _ = ∑ y : α, star (∑ x : α, ρ.mat y x * u a x) * v i y :=
                Finset.sum_congr rfl fun _ _ => by rw [star_sum, Finset.sum_mul]
          _ = star (ρ.mat *ᵥ u a) ⬝ᵥ v i := rfl
      have hr : star (u a) ⬝ᵥ (ρ.mat *ᵥ v i) = ((μ a : ℝ) : ℂ) * (star (u a) ⬝ᵥ v i) := by
        rw [hconj, hu_eig]; unfold dotProduct
        simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      have hdiff : ((μ a - d i : ℝ) : ℂ) * (star (u a) ⬝ᵥ v i) = 0 := by
        push_cast; linear_combination hr.symm - hl.symm
      have hmu : μ a = d i := by
        rcases mul_eq_zero.mp hdiff with hz | h0
        · exact sub_eq_zero.mp (Complex.ofReal_injective hz)
        · exact absurd h0 hc
      rw [hmu]
  calc ∑ a : α, f (μ a) = ∑ a : α, f (μ a) * ∑ i : ι, A a i :=
        Finset.sum_congr rfl fun a _ => by rw [hrow a, mul_one]
    _ = ∑ a : α, ∑ i : ι, f (μ a) * A a i := Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    _ = ∑ a : α, ∑ i : ι, f (d i) * A a i :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => hmatch a i
    _ = ∑ i : ι, ∑ a : α, f (d i) * A a i := Finset.sum_comm
    _ = ∑ i : ι, f (d i) * ∑ a : α, A a i := Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ i : ι, f (d i) := Finset.sum_congr rfl fun i _ => by rw [hcol i, mul_one]

/-- Specialization of `sum_eig_fn_eq_of_ortho_eigensystem` to von Neumann entropy. -/
theorem vnEntropy_eq_of_ortho_eigensystem {α ι : Type*}
    [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (ρ : DensityMat α) (v : ι → α → ℂ) (d : ι → ℝ)
    (hv_orth : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0)
    (hv_comp : ∀ a₁ a₂, ∑ i : ι, v i a₁ * star (v i a₂) = if a₁ = a₂ then 1 else 0)
    (heig : ∀ i, ρ.mat *ᵥ v i = ((d i : ℝ) : ℂ) • v i) :
    vnEntropy ρ = ∑ i : ι, negMulLog (d i) :=
  sum_eig_fn_eq_of_ortho_eigensystem ρ v d negMulLog hv_orth hv_comp heig

/-- Unitary-basis entropy equivalence: if `ρ.mat = ∑ i : β, (d i : ℂ) • |v i⟩⟨v i|` where
`v : β → α → ℂ` is orthonormal and complete (`∑ i, |v i⟩⟨v i| = 1`), and `d i ≥ 0`, then
`vnEntropy ρ = ∑ i : β, negMulLog (d i)`. -/
theorem vnEntropy_eq_sum_of_ortho_decomp {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (ρ : DensityMat α) (v : β → (α → ℂ)) (d : β → ℝ)
    (hd0 : ∀ i, 0 ≤ d i)
    (hv_orth : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0)
    (hv_comp : ∀ a b, ∑ i : β, v i a * star (v i b) = if a = b then 1 else 0)
    (hdecomp : ∀ a b, ρ.mat a b = ∑ i : β, (d i : ℂ) * v i a * star (v i b)) :
    vnEntropy ρ = ∑ i : β, negMulLog (d i) := by
  let _ := hd0
  refine vnEntropy_eq_of_ortho_eigensystem ρ v d hv_orth hv_comp fun i => ?_
  ext a
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  calc ∑ b : α, ρ.mat a b * v i b
      = ∑ b : α, (∑ j : β, (d j : ℂ) * v j a * star (v j b)) * v i b :=
          Finset.sum_congr rfl fun b _ => by rw [hdecomp a b]
    _ = ∑ j : β, (d j : ℂ) * v j a * (star (v j) ⬝ᵥ v i) := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => by
            unfold dotProduct; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by simp only [Pi.star_apply]; ring
    _ = (d i : ℂ) * v i a := by
          rw [Finset.sum_eq_single i]
          · rw [hv_orth i i]; simp
          · intro j _ hji; rw [hv_orth j i]; simp [hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **Schmidt Spectral Entropy Duality (`vnEntropy_mul_conjTranspose_eq_conjTranspose_mul`):**
For any rectangular complex matrix `M : Matrix β ε ℂ` with `(M * Mᴴ).trace = 1`, the density
matrices `M * Mᴴ` and `Mᴴ * M` have the exact same von Neumann entropy. -/
theorem vnEntropy_mul_conjTranspose_eq_conjTranspose_mul {β ε : Type*}
    [Fintype β] [Fintype ε] [DecidableEq β] [DecidableEq ε]
    (M : Matrix β ε ℂ) (ρB : DensityMat β) (hρB : ρB.mat = M * Mᴴ)
    (ρE : DensityMat ε) (hρE : ρE.mat = Mᴴ * M) : vnEntropy ρB = vnEntropy ρE := by
  let hB := ρB.psd.isHermitian; let hE := ρE.psd.isHermitian
  let A : β → ε → ℝ := fun i j => Complex.normSq (star (hermEigVec hB i) ⬝ᵥ (M *ᵥ hermEigVec hE j))
  have hrow : ∀ i : β, ∑ j : ε, A i j = hB.eigenvalues i := fun i => by
    let w : ε → ℂ := Mᴴ *ᵥ hermEigVec hB i
    have hA_eq : ∀ j : ε, A i j = Complex.normSq (star w ⬝ᵥ hermEigVec hE j) := fun j => by
      dsimp only [A, w]; congr 1
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.conjTranspose_conjTranspose]
    simp_rw [hA_eq]; rw [parseval_sum_normSq (hermEigVec hE) (hermEigVec_complete hE) w]
    have hww : star w ⬝ᵥ w = star (hermEigVec hB i) ⬝ᵥ (ρB.mat *ᵥ hermEigVec hB i) := by
      rw [congrArg (· *ᵥ hermEigVec hB i) hρB]; dsimp only [w]
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    rw [congrArg Complex.re hww, hB.eigenvalues_eq i, RCLike.re_to_complex]; rfl
  have hcol : ∀ j : ε, ∑ i : β, A i j = hE.eigenvalues j := fun j => by
    let z : β → ℂ := M *ᵥ hermEigVec hE j
    dsimp only [A]; rw [parseval_sum_normSq_left (hermEigVec hB) (hermEigVec_complete hB) z]
    have hzz : star z ⬝ᵥ z = star (hermEigVec hE j) ⬝ᵥ (ρE.mat *ᵥ hermEigVec hE j) := by
      rw [congrArg (· *ᵥ hermEigVec hE j) hρE]; dsimp only [z]
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    rw [congrArg Complex.re hzz, hE.eigenvalues_eq j, RCLike.re_to_complex]; rfl
  have hmatch : ∀ i : β, ∀ j : ε, hB.eigenvalues i ≠ hE.eigenvalues j → A i j = 0 := fun i j hne => by
    have hleft : (hB.eigenvalues i : ℂ) * (star (hermEigVec hB i) ⬝ᵥ (M *ᵥ hermEigVec hE j)) =
        (hE.eigenvalues j : ℂ) * (star (hermEigVec hB i) ⬝ᵥ (M *ᵥ hermEigVec hE j)) := by
      have h1 : (hB.eigenvalues i : ℂ) * (star (hermEigVec hB i) ⬝ᵥ (M *ᵥ hermEigVec hE j)) =
          star (ρB.mat *ᵥ hermEigVec hB i) ⬝ᵥ (M *ᵥ hermEigVec hE j) := by
        rw [herm_mulVec_eigVec hB i, star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def,
          Complex.conj_ofReal]
      have h2 : star (ρB.mat *ᵥ hermEigVec hB i) ⬝ᵥ (M *ᵥ hermEigVec hE j) =
          star (hermEigVec hB i) ⬝ᵥ (M *ᵥ (ρE.mat *ᵥ hermEigVec hE j)) := by
        have h1' : star ((M * Mᴴ) *ᵥ hermEigVec hB i) = star (hermEigVec hB i) ᵥ* (M * Mᴴ) := by
          rw [Matrix.star_mulVec, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        rw [congrArg (· *ᵥ hermEigVec hB i) hρB, congrArg (· *ᵥ hermEigVec hE j) hρE, h1',
          Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.mul_assoc, ← Matrix.vecMul_vecMul,
          ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec]
      have h3 : star (hermEigVec hB i) ⬝ᵥ (M *ᵥ (ρE.mat *ᵥ hermEigVec hE j)) =
          (hE.eigenvalues j : ℂ) * (star (hermEigVec hB i) ⬝ᵥ (M *ᵥ hermEigVec hE j)) := by
        rw [herm_mulVec_eigVec hE j, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      exact h1.trans (h2.trans h3)
    have hdiff : ((hB.eigenvalues i - hE.eigenvalues j : ℝ) : ℂ) *
        (star (hermEigVec hB i) ⬝ᵥ (M *ᵥ hermEigVec hE j)) = 0 := by
      push_cast; linear_combination hleft
    rcases mul_eq_zero.mp hdiff with hzero | hzero
    · exfalso; apply hne; have hre := congrArg Complex.re hzero
      simp only [Complex.ofReal_re, Complex.zero_re, sub_eq_zero] at hre; exact hre
    · dsimp only [A]; rw [hzero, Complex.normSq_zero]
  have hL : vnEntropy ρB = ∑ i : β, ∑ j : ε, A i j * (-Real.log (hB.eigenvalues i)) := by
    unfold vnEntropy; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, hrow i]; unfold negMulLog; ring
  have hR : vnEntropy ρE = ∑ j : ε, ∑ i : β, A i j * (-Real.log (hE.eigenvalues j)) := by
    unfold vnEntropy; refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, hcol j]; unfold negMulLog; ring
  rw [hL, hR, Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases heq : hB.eigenvalues i = hE.eigenvalues j
  · rw [heq]
  · rw [hmatch i j heq, zero_mul, zero_mul]

/-- Every pure density matrix `|ψ⟩⟨ψ|` has zero von Neumann entropy: `S(|ψ⟩⟨ψ|) = 0`. -/
theorem vnEntropy_pure {α : Type*} [Fintype α] [DecidableEq α]
    (ψ : α → ℂ) (hψ : IsUnitState ψ) :
    vnEntropy (pureDensity ψ hψ) = 0 := by
  let M : Matrix α Unit ℂ := Matrix.of fun a _ => ψ a
  have hMM : (pureDensity ψ hψ).mat = M * Mᴴ := by
    ext a b
    simp [pureDensity, M, Matrix.mul_apply, Matrix.conjTranspose_apply]
  let ρUnit : DensityMat Unit :=
    { mat := 1
      psd := Matrix.PosSemidef.one
      trace_one := by simp [Matrix.trace] }
  have hMHM : ρUnit.mat = Mᴴ * M := by
    ext _ _
    simp only [ρUnit, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.conjTranspose_apply, M,
      Matrix.of_apply]
    have hnorm : (∑ a : α, star (ψ a) * ψ a) = (stateNormSq ψ : ℂ) := by
      rw [← stateInner_self]; rfl
    rw [hnorm, hψ, Complex.ofReal_one]
  rw [vnEntropy_mul_conjTranspose_eq_conjTranspose_mul M (pureDensity ψ hψ) hMM ρUnit hMHM]
  unfold vnEntropy
  have hlam : ρUnit.psd.isHermitian.eigenvalues () = 1 := by
    have htr := density_eigenvalues_sum_one ρUnit
    simpa using htr
  simp [hlam]

/-- Transpose invariance: `(ρ.mat)ᵀ` is a density matrix with the same von Neumann entropy. -/
noncomputable def transposeDensity {α : Type*} [Fintype α] [DecidableEq α]
    (ρ : DensityMat α) : DensityMat α where
  mat := ρ.matᵀ
  psd := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
      have h := congrFun (congrFun ρ.psd.isHermitian.eq j) i
      simpa [Matrix.conjTranspose_apply] using h
    · have hx := ρ.psd.dotProduct_mulVec_nonneg (fun i => star (x i))
      have heq : star x ⬝ᵥ (ρ.matᵀ *ᵥ x) =
          starRingEnd ℂ (star (fun i => star (x i)) ⬝ᵥ (ρ.mat *ᵥ fun i => star (x i))) := by
        unfold Matrix.mulVec dotProduct
        simp only [Matrix.transpose_apply, Pi.star_apply, map_sum, map_mul, Complex.star_def,
          Complex.conj_conj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hij : starRingEnd ℂ (ρ.mat i j) = ρ.mat j i := by
          simpa [Matrix.conjTranspose_apply, Complex.star_def] using
            congrFun (congrFun ρ.psd.isHermitian.eq j) i
        rw [hij]
      have hre_im := Complex.nonneg_iff.mp hx
      rw [heq]
      exact Complex.nonneg_iff.mpr
        ⟨by rw [Complex.conj_re]; exact hre_im.1,
         by rw [Complex.conj_im]; exact (neg_eq_zero.mpr hre_im.2.symm).symm⟩
  trace_one := by
    rw [Matrix.trace_transpose, ρ.trace_one]

/-- Transpose preserves von Neumann entropy: `vnEntropy (transposeDensity ρ) = vnEntropy ρ`. -/
theorem vnEntropy_transpose {α : Type*} [Fintype α] [DecidableEq α] (ρ : DensityMat α) :
    vnEntropy (transposeDensity ρ) = vnEntropy ρ := by
  let hA := ρ.psd.isHermitian
  let v : α → α → ℂ := fun i a => star (hermEigVec hA i a)
  refine vnEntropy_eq_sum_of_ortho_decomp (transposeDensity ρ) v hA.eigenvalues
    (density_eigenvalues_nonneg ρ) ?_ ?_ ?_
  · intro i j
    have ho := hermEigVec_orthonormal hA j i
    have hconj : star (v i) ⬝ᵥ v j = star (hermEigVec hA j) ⬝ᵥ hermEigVec hA i := by
      unfold dotProduct v
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [mul_comm]
    rw [hconj, ho]
    by_cases hij : i = j <;> simp [hij, Ne.symm]
  · intro a b
    have hc := hermEigVec_complete hA b a
    have hsum : ∑ i : α, v i a * star (v i b) =
        ∑ i : α, hermEigVec hA i b * star (hermEigVec hA i a) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [v, Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
    rw [hsum, hc]
    by_cases hab : a = b <;> simp [hab, Ne.symm]
  · intro a b
    change ρ.mat b a = _
    rw [herm_eq_spectral_sum hA b a]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [v, Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring

/-- Unitary conjugation of a density matrix `U * ρ.mat * Uᴴ` (`U * Uᴴ = 1`, `Uᴴ * U = 1`). -/
noncomputable def unitaryConjDensity {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (hUU' : Uᴴ * U = 1) (ρ : DensityMat α) : DensityMat α where
  mat := U * ρ.mat * Uᴴ
  psd := ρ.psd.mul_mul_conjTranspose_same U
  trace_one := by
    rw [Matrix.trace_mul_cycle, hUU', Matrix.one_mul, ρ.trace_one]

/-- Unitary conjugation preserves von Neumann entropy: `S(U ρ Uᴴ) = S(ρ)`. -/
theorem vnEntropy_unitary_conj {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (hUU' : Uᴴ * U = 1) (ρ : DensityMat α) :
    vnEntropy (unitaryConjDensity U hUU' ρ) = vnEntropy ρ := by
  let hA := ρ.psd.isHermitian
  let M0 : Matrix α α ℂ := Matrix.of fun a i =>
    (Real.sqrt (hA.eigenvalues i) : ℂ) * hermEigVec hA i a
  have hM0_mul : M0 * M0ᴴ = ρ.mat := by
    ext a b
    simp only [M0, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [herm_eq_spectral_sum hA a b]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsq : (Real.sqrt (hA.eigenvalues i) : ℂ) * star (Real.sqrt (hA.eigenvalues i) : ℂ) =
        (hA.eigenvalues i : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
      norm_cast
      exact Real.mul_self_sqrt (density_eigenvalues_nonneg ρ i)
    calc ((Real.sqrt (hA.eigenvalues i) : ℂ) * hermEigVec hA i a) *
          star ((Real.sqrt (hA.eigenvalues i) : ℂ) * hermEigVec hA i b)
        = ((Real.sqrt (hA.eigenvalues i) : ℂ) * star (Real.sqrt (hA.eigenvalues i) : ℂ)) *
            hermEigVec hA i a * star (hermEigVec hA i b) := by
            rw [star_mul]; ring
      _ = (hA.eigenvalues i : ℂ) * hermEigVec hA i a * star (hermEigVec hA i b) := by rw [hsq]
  let ρDiag : DensityMat α :=
    { mat := M0ᴴ * M0
      psd := Matrix.posSemidef_conjTranspose_mul_self M0
      trace_one := by
        rw [Matrix.trace_mul_comm, hM0_mul, ρ.trace_one] }
  have h1 : vnEntropy ρ = vnEntropy ρDiag :=
    vnEntropy_mul_conjTranspose_eq_conjTranspose_mul M0 ρ hM0_mul.symm ρDiag rfl
  have hUM : (unitaryConjDensity U hUU' ρ).mat = (U * M0) * (U * M0)ᴴ := by
    change U * ρ.mat * Uᴴ = (U * M0) * (U * M0)ᴴ
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U M0 M0ᴴ, hM0_mul]
  have hUM' : ρDiag.mat = (U * M0)ᴴ * (U * M0) := by
    change M0ᴴ * M0 = (U * M0)ᴴ * (U * M0)
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U M0, hUU', Matrix.one_mul]
  have h2 : vnEntropy (unitaryConjDensity U hUU' ρ) = vnEntropy ρDiag :=
    vnEntropy_mul_conjTranspose_eq_conjTranspose_mul (U * M0) (unitaryConjDensity U hUU' ρ) hUM ρDiag hUM'
  exact h2.trans h1.symm

/-- Tensor product of two density matrices `ρ ⊗ σ` on `α × β`. -/
noncomputable def tensorDensity {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (ρ : DensityMat α) (σ : DensityMat β) : DensityMat (α × β) where
  mat := Matrix.kroneckerMap (· * ·) ρ.mat σ.mat
  psd := by
    let hA := ρ.psd.isHermitian
    let hB := σ.psd.isHermitian
    let M : Matrix (α × β) (α × β) ℂ := Matrix.of fun (a, b) (i, j) =>
      (Real.sqrt (hA.eigenvalues i) : ℂ) * hermEigVec hA i a *
      ((Real.sqrt (hB.eigenvalues j) : ℂ) * hermEigVec hB j b)
    have hMM : Matrix.kroneckerMap (· * ·) ρ.mat σ.mat = M * Mᴴ := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [Matrix.kroneckerMap, M, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Fintype.sum_prod_type]
      rw [herm_eq_spectral_sum hA a₁ a₂, herm_eq_spectral_sum hB b₁ b₂, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsqA : (Real.sqrt (hA.eigenvalues i) : ℂ) * star (Real.sqrt (hA.eigenvalues i) : ℂ) =
          (hA.eigenvalues i : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
        norm_cast; exact Real.mul_self_sqrt (density_eigenvalues_nonneg ρ i)
      have hsqB : (Real.sqrt (hB.eigenvalues j) : ℂ) * star (Real.sqrt (hB.eigenvalues j) : ℂ) =
          (hB.eigenvalues j : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
        norm_cast; exact Real.mul_self_sqrt (density_eigenvalues_nonneg σ j)
      calc (hA.eigenvalues i : ℂ) * hermEigVec hA i a₁ * star (hermEigVec hA i a₂) *
            ((hB.eigenvalues j : ℂ) * hermEigVec hB j b₁ * star (hermEigVec hB j b₂))
          = ((Real.sqrt (hA.eigenvalues i) : ℂ) * star (Real.sqrt (hA.eigenvalues i) : ℂ)) *
              ((Real.sqrt (hB.eigenvalues j) : ℂ) * star (Real.sqrt (hB.eigenvalues j) : ℂ)) *
              (hermEigVec hA i a₁ * star (hermEigVec hA i a₂) *
                (hermEigVec hB j b₁ * star (hermEigVec hB j b₂))) := by
              rw [hsqA, hsqB]; ring
        _ = (Real.sqrt (hA.eigenvalues i) : ℂ) * hermEigVec hA i a₁ *
              ((Real.sqrt (hB.eigenvalues j) : ℂ) * hermEigVec hB j b₁) *
              star ((Real.sqrt (hA.eigenvalues i) : ℂ) * hermEigVec hA i a₂ *
                ((Real.sqrt (hB.eigenvalues j) : ℂ) * hermEigVec hB j b₂)) := by
              simp only [star_mul]; ring
    rw [hMM]
    exact Matrix.posSemidef_self_mul_conjTranspose M
  trace_one := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    simp only [Matrix.diag_apply, Matrix.kroneckerMap, Matrix.of_apply]
    have hsum : (∑ x : α, ∑ y : β, ρ.mat x x * σ.mat y y) =
        (∑ x : α, ρ.mat x x) * (∑ y : β, σ.mat y y) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    rw [hsum]
    change ρ.mat.trace * σ.mat.trace = 1
    rw [ρ.trace_one, σ.trace_one, one_mul]

/-- Tensor additivity of von Neumann entropy: `S(ρ ⊗ σ) = S(ρ) + S(σ)`. -/
theorem vnEntropy_tensor {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (ρ : DensityMat α) (σ : DensityMat β) :
    vnEntropy (tensorDensity ρ σ) = vnEntropy ρ + vnEntropy σ := by
  let hA := ρ.psd.isHermitian; let hB := σ.psd.isHermitian
  let v : (α × β) → (α × β) → ℂ := fun (i, j) (a, b) => hermEigVec hA i a * hermEigVec hB j b
  let d : α × β → ℝ := fun (i, j) => hA.eigenvalues i * hB.eigenvalues j
  have heq : vnEntropy (tensorDensity ρ σ) = ∑ p : α × β, negMulLog (d p) := by
    refine vnEntropy_eq_sum_of_ortho_decomp (tensorDensity ρ σ) v d
      (fun (i, j) => mul_nonneg (density_eigenvalues_nonneg ρ i) (density_eigenvalues_nonneg σ j)) ?_ ?_ ?_
    · intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp only [dotProduct, v, Fintype.sum_prod_type, Pi.star_apply, star_mul]
      have hfac : (∑ a : α, ∑ b : β, (star (hermEigVec hB j₁ b) * star (hermEigVec hA i₁ a)) *
            (hermEigVec hA i₂ a * hermEigVec hB j₂ b)) =
          (star (hermEigVec hA i₁) ⬝ᵥ hermEigVec hA i₂) * (star (hermEigVec hB j₁) ⬝ᵥ hermEigVec hB j₂) := by
        unfold dotProduct; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.star_apply]; ring
      rw [hfac, hermEigVec_orthonormal hA i₁ i₂, hermEigVec_orthonormal hB j₁ j₂]
      by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]
    · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; dsimp only [v]; rw [Fintype.sum_prod_type]
      have hfac : (∑ i : α, ∑ j : β, (hermEigVec hA i a₁ * hermEigVec hB j b₁) *
            star (hermEigVec hA i a₂ * hermEigVec hB j b₂)) =
          (∑ i : α, hermEigVec hA i a₁ * star (hermEigVec hA i a₂)) *
            (∑ j : β, hermEigVec hB j b₁ * star (hermEigVec hB j b₂)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp only [star_mul]; ring
      rw [hfac, hermEigVec_complete hA a₁ a₂, hermEigVec_complete hB b₁ b₂]
      by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
    · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; dsimp only [tensorDensity, Matrix.kroneckerMap, Matrix.of_apply, v, d]
      rw [herm_eq_spectral_sum hA a₁ a₂, herm_eq_spectral_sum hB b₁ b₂, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by simp only [Complex.ofReal_mul, star_mul]; ring
  rw [heq, Fintype.sum_prod_type]
  have hterm : ∀ i j, negMulLog (d (i, j)) =
      hB.eigenvalues j * negMulLog (hA.eigenvalues i) + hA.eigenvalues i * negMulLog (hB.eigenvalues j) := fun i j => by
    dsimp only [d]
    rcases eq_or_lt_of_le (density_eigenvalues_nonneg ρ i) with hi0 | hipos
    · simp [← hi0]
    · rcases eq_or_lt_of_le (density_eigenvalues_nonneg σ j) with hj0 | hjpos
      · simp [← hj0]
      · unfold negMulLog; rw [Real.log_mul hipos.ne' hjpos.ne']; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]; unfold vnEntropy
  have h2 : ∑ i : α, hA.eigenvalues i * ∑ j : β, negMulLog (hB.eigenvalues j) =
      ∑ j : β, negMulLog (hB.eigenvalues j) := by rw [← Finset.sum_mul, density_eigenvalues_sum_one, one_mul]
  rw [density_eigenvalues_sum_one, one_mul, h2]

/-- Complex eigenbasis overlap squared `T_{ij} = |⟨u_i, v_j⟩|^2` between two density matrices. -/
noncomputable def complexOverlapSq {α : Type*} [Fintype α] [DecidableEq α]
    (ρ σ : DensityMat α) (i j : α) : ℝ :=
  Complex.normSq (star (hermEigVec ρ.psd.isHermitian i) ⬝ᵥ hermEigVec σ.psd.isHermitian j)

/-- Row sums of `complexOverlapSq ρ σ` equal `1`. -/
theorem complexOverlapSq_row_sum {α : Type*} [Fintype α] [DecidableEq α]
    (ρ σ : DensityMat α) (i : α) : ∑ j : α, complexOverlapSq ρ σ i j = 1 := by
  let u := hermEigVec ρ.psd.isHermitian i; let hB := σ.psd.isHermitian
  change ∑ j : α, Complex.normSq (star u ⬝ᵥ hermEigVec hB j) = 1
  rw [parseval_sum_normSq (hermEigVec hB) (hermEigVec_complete hB) u,
    hermEigVec_orthonormal ρ.psd.isHermitian i i]; simp

/-- Column sums of `complexOverlapSq ρ σ` equal `1`. -/
theorem complexOverlapSq_col_sum {α : Type*} [Fintype α] [DecidableEq α]
    (ρ σ : DensityMat α) (j : α) : ∑ i : α, complexOverlapSq ρ σ i j = 1 := by
  have hsymm : ∀ i : α, complexOverlapSq ρ σ i j = complexOverlapSq σ ρ j i := fun i => by
    unfold complexOverlapSq
    have hconj : star (hermEigVec ρ.psd.isHermitian i) ⬝ᵥ hermEigVec σ.psd.isHermitian j =
        starRingEnd ℂ (star (hermEigVec σ.psd.isHermitian j) ⬝ᵥ hermEigVec ρ.psd.isHermitian i) := by
      unfold dotProduct; rw [map_sum]; exact Finset.sum_congr rfl fun _ _ => by
        simp only [Pi.star_apply, map_mul, Complex.star_def, RingHomCompTriple.comp_apply,
          RingHom.id_apply, mul_comm]
    rw [hconj, Complex.normSq_conj]
  simp_rw [hsymm]; exact complexOverlapSq_row_sum σ ρ j

/-- Complex quantum support domination: `μ_j = 0 → T_{ij} * λ_i = 0`. -/
def ComplexAbsCont {α : Type*} [Fintype α] [DecidableEq α] (ρ σ : DensityMat α) : Prop :=
  ∀ i j : α, σ.psd.isHermitian.eigenvalues j = 0 →
    complexOverlapSq ρ σ i j * ρ.psd.isHermitian.eigenvalues i = 0

/-- Umegaki quantum relative entropy `D(ρ || σ)` via the complex Nussbaum–Szkola formula. -/
noncomputable def complexRelEntropy {α : Type*} [Fintype α] [DecidableEq α]
    (ρ σ : DensityMat α) : ℝ :=
  ∑ i : α, ∑ j : α, complexOverlapSq ρ σ i j * ρ.psd.isHermitian.eigenvalues i *
    Real.log (ρ.psd.isHermitian.eigenvalues i / σ.psd.isHermitian.eigenvalues j)

/-- **Complex Klein's Inequality (`complexRelEntropy_nonneg`):**
`0 ≤ D(ρ || σ)` whenever `ComplexAbsCont ρ σ`. -/
theorem complexRelEntropy_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    {ρ σ : DensityMat α} (hac : ComplexAbsCont ρ σ) : 0 ≤ complexRelEntropy ρ σ := by
  have hpt : ∀ i j : α, complexOverlapSq ρ σ i j * ρ.psd.isHermitian.eigenvalues i -
      complexOverlapSq ρ σ i j * σ.psd.isHermitian.eigenvalues j ≤
      complexOverlapSq ρ σ i j * ρ.psd.isHermitian.eigenvalues i *
        Real.log (ρ.psd.isHermitian.eigenvalues i / σ.psd.isHermitian.eigenvalues j) := fun i j => by
    rcases eq_or_lt_of_le (density_eigenvalues_nonneg σ j) with hj0 | hjpos
    · simp [← hj0, hac i j hj0.symm]
    · by_cases hT : complexOverlapSq ρ σ i j = 0; · simp [hT]
      · have hTpos : 0 < complexOverlapSq ρ σ i j := lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm hT)
        linarith [mul_le_mul_of_nonneg_left (sub_le_mul_log_div (density_eigenvalues_nonneg ρ i) hjpos) hTpos.le]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hpt i j
  have hlhs : ∑ i : α, ∑ j : α, (complexOverlapSq ρ σ i j * ρ.psd.isHermitian.eigenvalues i -
      complexOverlapSq ρ σ i j * σ.psd.isHermitian.eigenvalues j) = 0 := by
    simp_rw [Finset.sum_sub_distrib]
    have h1 : ∑ i : α, ∑ j : α, complexOverlapSq ρ σ i j * ρ.psd.isHermitian.eigenvalues i = 1 := by
      simp_rw [← Finset.sum_mul, complexOverlapSq_row_sum, one_mul, density_eigenvalues_sum_one]
    have h2 : ∑ i : α, ∑ j : α, complexOverlapSq ρ σ i j * σ.psd.isHermitian.eigenvalues j = 1 := by
      rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, complexOverlapSq_col_sum, one_mul, density_eigenvalues_sum_one]
    linarith
  unfold complexRelEntropy; linarith

/-- Helper: expectation `⟨v_j, ρ v_j⟩` equals `∑_i T_{ij} λ_i`. -/
theorem quad_eigVec_eq_sum_overlapSq {α : Type*} [Fintype α] [DecidableEq α]
    (ρ σ : DensityMat α) (j : α) :
    (star (hermEigVec σ.psd.isHermitian j) ⬝ᵥ (ρ.mat *ᵥ hermEigVec σ.psd.isHermitian j)).re =
      ∑ i : α, complexOverlapSq ρ σ i j * ρ.psd.isHermitian.eigenvalues i := by
  let hA := ρ.psd.isHermitian; let v := hermEigVec σ.psd.isHermitian j
  have hc : star v ⬝ᵥ (ρ.mat *ᵥ v) = ∑ i : α, (hA.eigenvalues i : ℂ) *
      (star (hermEigVec hA i) ⬝ᵥ v) * starRingEnd ℂ (star (hermEigVec hA i) ⬝ᵥ v) := by
    unfold Matrix.mulVec dotProduct; simp_rw [herm_eq_spectral_sum hA, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [map_sum, map_mul, Pi.star_apply, Complex.star_def, Complex.conj_conj, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hpt : ∀ i : α, (hA.eigenvalues i : ℂ) * (star (hermEigVec hA i) ⬝ᵥ v) *
        starRingEnd ℂ (star (hermEigVec hA i) ⬝ᵥ v) = ((complexOverlapSq ρ σ i j * hA.eigenvalues i : ℝ) : ℂ) :=
    fun i => by unfold complexOverlapSq; rw [mul_assoc, Complex.mul_conj]; push_cast; ring
  simp_rw [hpt] at hc; simpa only [Complex.re_sum, Complex.ofReal_re] using congrArg Complex.re hc

/-- Klein identity: `D(ρ || σ) = -S(ρ) - ∑_j ⟨v_j, ρ v_j⟩ log μ_j` when `ComplexAbsCont ρ σ`. -/
theorem complexRelEntropy_eq_neg_vnEntropy_sub {α : Type*} [Fintype α] [DecidableEq α]
    {ρ σ : DensityMat α} (hac : ComplexAbsCont ρ σ) :
    complexRelEntropy ρ σ = -vnEntropy ρ -
      ∑ j : α, (star (hermEigVec σ.psd.isHermitian j) ⬝ᵥ (ρ.mat *ᵥ hermEigVec σ.psd.isHermitian j)).re *
        Real.log (σ.psd.isHermitian.eigenvalues j) := by
  unfold complexRelEntropy
  have hterm : ∀ i j : α, complexOverlapSq ρ σ i j * ρ.psd.isHermitian.eigenvalues i *
        Real.log (ρ.psd.isHermitian.eigenvalues i / σ.psd.isHermitian.eigenvalues j) =
      complexOverlapSq ρ σ i j * (-negMulLog (ρ.psd.isHermitian.eigenvalues i)) -
        (complexOverlapSq ρ σ i j * ρ.psd.isHermitian.eigenvalues i) *
          Real.log (σ.psd.isHermitian.eigenvalues j) := fun i j => by
    rcases eq_or_lt_of_le (density_eigenvalues_nonneg ρ i) with hi0 | hipos
    · simp [← hi0]
    · rcases eq_or_lt_of_le (density_eigenvalues_nonneg σ j) with hj0 | hjpos
      · have hT0 : complexOverlapSq ρ σ i j = 0 := by
          rcases mul_eq_zero.mp (hac i j hj0.symm) with hT | hi'; exact hT; linarith
        simp [hT0]
      · unfold negMulLog; rw [Real.log_div hipos.ne' hjpos.ne']; ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hleft : ∑ i : α, ∑ j : α,
      complexOverlapSq ρ σ i j * (-negMulLog (ρ.psd.isHermitian.eigenvalues i)) = -vnEntropy ρ := by
    simp_rw [← Finset.sum_mul, complexOverlapSq_row_sum, one_mul]; unfold vnEntropy; rw [Finset.sum_neg_distrib]
  have hright : ∑ i : α, ∑ j : α, (complexOverlapSq ρ σ i j * ρ.psd.isHermitian.eigenvalues i) *
        Real.log (σ.psd.isHermitian.eigenvalues j) =
      ∑ j : α, (star (hermEigVec σ.psd.isHermitian j) ⬝ᵥ (ρ.mat *ᵥ hermEigVec σ.psd.isHermitian j)).re *
        Real.log (σ.psd.isHermitian.eigenvalues j) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, quad_eigVec_eq_sum_overlapSq]
  rw [hleft, hright]

/-- Convex mixture of a finite ensemble of density matrices `∑ k, w_k ρ_k`. -/
noncomputable def mixDensity {α : Type*} [Fintype α] [DecidableEq α] {m : Nat}
    (w : ProbDist m) (states : Fin m → DensityMat α) : DensityMat α where
  mat := ∑ k : Fin m, (w.val k : ℂ) • (states k).mat
  psd := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · ext a b
      simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk := congrFun (congrFun (states k).psd.isHermitian.eq a) b
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at hk
      rw [hk]
    · simp_rw [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]
      refine Finset.sum_nonneg fun k _ => ?_
      have hk := (states k).psd.dotProduct_mulVec_nonneg x
      have hw : (0 : ℂ) ≤ (w.val k : ℂ) := Complex.nonneg_iff.mpr ⟨w.nonneg k, rfl⟩
      exact mul_nonneg hw hk
  trace_one := by
    simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    have htr : ∀ k : Fin m, (w.val k : ℂ) * (states k).mat.trace = (w.val k : ℂ) := fun k => by
      rw [(states k).trace_one, mul_one]
    simp_rw [htr, ← Complex.ofReal_sum, w.sum_one, Complex.ofReal_one]

/-- **Concavity of Von Neumann Entropy (`vnEntropy_concave`):**
For any finite ensemble `(w, states)`, `∑ k, w_k S(ρ_k) ≤ S(∑ k, w_k ρ_k)`. -/
theorem vnEntropy_concave {α : Type*} [Fintype α] [DecidableEq α] {m : Nat}
    (w : ProbDist m) (states : Fin m → DensityMat α) :
    ∑ k : Fin m, w.val k * vnEntropy (states k) ≤ vnEntropy (mixDensity w states) := by
  let σ := mixDensity w states
  have hsum_q : ∀ j : α, (star (hermEigVec σ.psd.isHermitian j) ⬝ᵥ
        (σ.mat *ᵥ hermEigVec σ.psd.isHermitian j)).re =
      ∑ r : Fin m, w.val r * (star (hermEigVec σ.psd.isHermitian j) ⬝ᵥ
        ((states r).mat *ᵥ hermEigVec σ.psd.isHermitian j)).re := fun j => by
    dsimp only [σ, mixDensity]
    simp_rw [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul,
      Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hdom : ∀ k : Fin m, 0 < w.val k → ComplexAbsCont (states k) σ := fun k hwk i j hj0 => by
    have hquad0 : (star (hermEigVec σ.psd.isHermitian j) ⬝ᵥ (σ.mat *ᵥ hermEigVec σ.psd.isHermitian j)).re = 0 := by
      have hev := σ.psd.isHermitian.eigenvalues_eq j; rw [hj0, RCLike.re_to_complex] at hev; exact hev.symm
    have hterm_nn : ∀ r : Fin m, 0 ≤ w.val r * (star (hermEigVec σ.psd.isHermitian j) ⬝ᵥ
        ((states r).mat *ᵥ hermEigVec σ.psd.isHermitian j)).re := fun r =>
      mul_nonneg (w.nonneg r) (Complex.nonneg_iff.mp ((states r).psd.dotProduct_mulVec_nonneg _)).1
    have hle := Finset.single_le_sum (fun r _ => hterm_nn r) (Finset.mem_univ k)
    have hge := (Complex.nonneg_iff.mp ((states k).psd.dotProduct_mulVec_nonneg (hermEigVec σ.psd.isHermitian j))).1
    have hk_eq0 : (star (hermEigVec σ.psd.isHermitian j) ⬝ᵥ
        ((states k).mat *ᵥ hermEigVec σ.psd.isHermitian j)).re = 0 := by
      have hk_le : w.val k * (star (hermEigVec σ.psd.isHermitian j) ⬝ᵥ
          ((states k).mat *ᵥ hermEigVec σ.psd.isHermitian j)).re ≤ 0 := by linarith [hsum_q j]
      nlinarith
    rw [quad_eigVec_eq_sum_overlapSq (states k) σ j] at hk_eq0
    have hpt_nn : ∀ r : α, 0 ≤ complexOverlapSq (states k) σ r j * (states k).psd.isHermitian.eigenvalues r :=
      fun r => mul_nonneg (Complex.normSq_nonneg _) (density_eigenvalues_nonneg _ r)
    linarith [Finset.single_le_sum (fun r _ => hpt_nn r) (Finset.mem_univ i), hpt_nn i]
  have hper : ∀ k : Fin m, w.val k * vnEntropy (states k) ≤ -w.val k * ∑ j : α,
      (star (hermEigVec σ.psd.isHermitian j) ⬝ᵥ ((states k).mat *ᵥ hermEigVec σ.psd.isHermitian j)).re *
        Real.log (σ.psd.isHermitian.eigenvalues j) := fun k => by
    rcases eq_or_lt_of_le (w.nonneg k) with hk0 | hkpos
    · simp [← hk0]
    · have hkl := complexRelEntropy_nonneg (hdom k hkpos)
      rw [complexRelEntropy_eq_neg_vnEntropy_sub (hdom k hkpos)] at hkl
      linarith [mul_le_mul_of_nonneg_left hkl hkpos.le]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hper k
  have hrhs : ∑ k : Fin m, (-w.val k * ∑ j : α, (star (hermEigVec σ.psd.isHermitian j) ⬝ᵥ
      ((states k).mat *ᵥ hermEigVec σ.psd.isHermitian j)).re * Real.log (σ.psd.isHermitian.eigenvalues j)) =
      vnEntropy σ := by
    have hrewrite : ∀ k : Fin m, (-w.val k * ∑ j : α, (star (hermEigVec σ.psd.isHermitian j) ⬝ᵥ
          ((states k).mat *ᵥ hermEigVec σ.psd.isHermitian j)).re * Real.log (σ.psd.isHermitian.eigenvalues j)) =
        ∑ j : α, (w.val k * (star (hermEigVec σ.psd.isHermitian j) ⬝ᵥ
          ((states k).mat *ᵥ hermEigVec σ.psd.isHermitian j)).re) * (-Real.log (σ.psd.isHermitian.eigenvalues j)) :=
      fun k => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hrewrite]; rw [Finset.sum_comm]; unfold vnEntropy; refine Finset.sum_congr rfl fun j _ => ?_
    have hev : (star (hermEigVec σ.psd.isHermitian j) ⬝ᵥ
        (σ.mat *ᵥ hermEigVec σ.psd.isHermitian j)).re = σ.psd.isHermitian.eigenvalues j := by
      have h := σ.psd.isHermitian.eigenvalues_eq j; rw [RCLike.re_to_complex] at h; exact h.symm
    rw [← Finset.sum_mul, ← hsum_q j, hev]; unfold negMulLog; ring
  linarith

/-- Partial trace over the second subsystem `β`: `(Tr_β ρ)_{a₁, a₂} = ∑ b, ρ_{(a₁, b), (a₂, b)}`. -/
noncomputable def partialTraceRight {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (ρ : DensityMat (α × β)) : DensityMat α where
  mat := Matrix.of fun a₁ a₂ => ∑ b : β, ρ.mat (a₁, b) (a₂, b)
  psd := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · ext a₁ a₂
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have h := congrFun (congrFun ρ.psd.isHermitian.eq (a₁, b)) (a₂, b)
      simpa [Matrix.conjTranspose_apply] using h
    · have heq : star x ⬝ᵥ ((Matrix.of fun a₁ a₂ => ∑ b : β, ρ.mat (a₁, b) (a₂, b)) *ᵥ x) =
          ∑ b : β, star (fun (a, b') => if b' = b then x a else 0) ⬝ᵥ
            (ρ.mat *ᵥ fun (a, b') => if b' = b then x a else 0) := by
        unfold Matrix.mulVec dotProduct
        simp_rw [Matrix.of_apply, Pi.star_apply, Fintype.sum_prod_type]
        have hrhs : ∀ b : β,
            (∑ a₁ : α, ∑ b₁ : β, star (if b₁ = b then x a₁ else 0) *
              ∑ a₂ : α, ∑ b₂ : β, ρ.mat (a₁, b₁) (a₂, b₂) * (if b₂ = b then x a₂ else 0)) =
            ∑ a₁ : α, star (x a₁) * ∑ a₂ : α, ρ.mat (a₁, b) (a₂, b) * x a₂ := fun b => by
          refine Finset.sum_congr rfl fun a₁ _ => ?_; rw [Finset.sum_eq_single b]
          · simp only [↓reduceIte]; congr 1; refine Finset.sum_congr rfl fun a₂ _ => ?_
            rw [Finset.sum_eq_single b]
            · simp
            · intro b₂ _ hb2; simp [hb2]
            · intro hb; exact absurd (Finset.mem_univ b) hb
          · intro b₁ _ hb1; simp [hb1]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        simp_rw [hrhs]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a₁ _ => ?_
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₂ _ => ?_; rw [Finset.sum_mul, Finset.mul_sum]
      rw [heq]; exact Finset.sum_nonneg fun b _ => ρ.psd.dotProduct_mulVec_nonneg _
  trace_one := by
    rw [Matrix.trace]; simp only [Matrix.diag_apply, Matrix.of_apply]
    have hsum : (∑ a : α, ∑ b : β, ρ.mat (a, b) (a, b)) = ∑ p : α × β, ρ.mat p p :=
      (Fintype.sum_prod_type (fun p : α × β => ρ.mat p p)).symm
    rw [hsum]; exact ρ.trace_one

/-- Partial trace over the first subsystem `α`: `(Tr_α ρ)_{b₁, b₂} = ∑ a, ρ_{(a, b₁), (a, b₂)}`. -/
noncomputable def partialTraceLeft {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (ρ : DensityMat (α × β)) : DensityMat β where
  mat := Matrix.of fun b₁ b₂ => ∑ a : α, ρ.mat (a, b₁) (a, b₂)
  psd := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨?_, fun y => ?_⟩
    · ext b₁ b₂; simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun ρ.psd.isHermitian.eq (a, b₁)) (a, b₂)
    · have heq : star y ⬝ᵥ ((Matrix.of fun b₁ b₂ => ∑ a : α, ρ.mat (a, b₁) (a, b₂)) *ᵥ y) =
          ∑ a : α, star (fun (a', b) => if a' = a then y b else 0) ⬝ᵥ
            (ρ.mat *ᵥ fun (a', b) => if a' = a then y b else 0) := by
        unfold Matrix.mulVec dotProduct; simp_rw [Matrix.of_apply, Pi.star_apply, Fintype.sum_prod_type]
        have hrhs : ∀ a : α,
            (∑ a₁ : α, ∑ b₁ : β, star (if a₁ = a then y b₁ else 0) *
              ∑ a₂ : α, ∑ b₂ : β, ρ.mat (a₁, b₁) (a₂, b₂) * (if a₂ = a then y b₂ else 0)) =
            ∑ b₁ : β, star (y b₁) * ∑ b₂ : β, ρ.mat (a, b₁) (a, b₂) * y b₂ := fun a => by
          rw [Finset.sum_eq_single a]
          · simp only [↓reduceIte]; refine Finset.sum_congr rfl fun b₁ _ => ?_; congr 1
            rw [Finset.sum_eq_single a]
            · simp
            · intro a₂ _ ha2; simp [ha2]
            · intro ha; exact absurd (Finset.mem_univ a) ha
          · intro a₁ _ ha1; simp [ha1]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        simp_rw [hrhs]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b₁ _ => ?_
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₂ _ => ?_; rw [Finset.sum_mul, Finset.mul_sum]
      rw [heq]; exact Finset.sum_nonneg fun a _ => ρ.psd.dotProduct_mulVec_nonneg _
  trace_one := by
    rw [Matrix.trace]; simp only [Matrix.diag_apply, Matrix.of_apply]; rw [Finset.sum_comm]
    have hsum : (∑ a : α, ∑ b : β, ρ.mat (a, b) (a, b)) = ∑ p : α × β, ρ.mat p p :=
      (Fintype.sum_prod_type (fun p : α × β => ρ.mat p p)).symm
    rw [hsum]; exact ρ.trace_one

/-- Pure `Tr(ρ^2)` lower bound on von Neumann entropy:
for any `ρ : DensityMat α` (`0 < |α|`), `log |α| - (|α| * Re Tr(ρ^2) - 1) ≤ S(ρ)`. -/
theorem vnEntropy_ge_log_sub_dim_purity {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (ρ : DensityMat α) :
    Real.log (Fintype.card α : ℝ) -
      ((Fintype.card α : ℝ) * ((ρ.mat * ρ.mat).trace).re - 1) ≤ vnEntropy ρ := by
  let d : ℝ := Fintype.card α; have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have htr_sq : ((ρ.mat * ρ.mat).trace).re = ∑ i : α, (ρ.psd.isHermitian.eigenvalues i) ^ 2 := by
    let hA := ρ.psd.isHermitian
    let U : Matrix α α ℂ := (hA.eigenvectorUnitary : Matrix α α ℂ)
    let D : Matrix α α ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
    have hUU' : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    have hAeq : ρ.mat = U * D * Uᴴ := hA.spectral_theorem
    have hsq : ρ.mat * ρ.mat = U * (D * D) * Uᴴ := by
      calc ρ.mat * ρ.mat = (U * D * Uᴴ) * (U * D * Uᴴ) := by rw [hAeq]
        _ = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (D * D) * Uᴴ := by rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have htr : (ρ.mat * ρ.mat).trace = ∑ i : α, ((hA.eigenvalues i) ^ 2 : ℂ) := by
      rw [hsq, Matrix.trace_mul_cycle, hUU', Matrix.one_mul, Matrix.trace]
      simp only [D, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Function.comp_apply, Complex.coe_algebraMap]
      refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_eq_single i]
      · simp [sq]
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hpt_re : ∀ i : α, ((hA.eigenvalues i : ℂ) ^ 2).re = (hA.eigenvalues i) ^ 2 := fun i => by norm_cast
    simpa only [Complex.re_sum, hpt_re] using congrArg Complex.re htr
  have hpt : ∀ i : α, ρ.psd.isHermitian.eigenvalues i * Real.log (d * ρ.psd.isHermitian.eigenvalues i) ≤
      d * (ρ.psd.isHermitian.eigenvalues i) ^ 2 - ρ.psd.isHermitian.eigenvalues i := fun i => by
    rcases eq_or_lt_of_le (density_eigenvalues_nonneg ρ i) with hi0 | hipos
    · simp [← hi0]
    · have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (mul_pos hd_pos hipos)) hipos.le
      have halg : ρ.psd.isHermitian.eigenvalues i * (d * ρ.psd.isHermitian.eigenvalues i - 1) =
          d * (ρ.psd.isHermitian.eigenvalues i) ^ 2 - ρ.psd.isHermitian.eigenvalues i := by ring
      linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
  have hlhs : ∑ i : α, ρ.psd.isHermitian.eigenvalues i * Real.log (d * ρ.psd.isHermitian.eigenvalues i) =
      Real.log d - vnEntropy ρ := by
    have hterm : ∀ i : α, ρ.psd.isHermitian.eigenvalues i * Real.log (d * ρ.psd.isHermitian.eigenvalues i) =
        ρ.psd.isHermitian.eigenvalues i * Real.log d - negMulLog (ρ.psd.isHermitian.eigenvalues i) := fun i => by
      rcases eq_or_lt_of_le (density_eigenvalues_nonneg ρ i) with hi0 | hipos
      · simp [← hi0]
      · rw [Real.log_mul hd_pos.ne' hipos.ne']; unfold negMulLog; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, density_eigenvalues_sum_one, one_mul]; rfl
  have hrhs : ∑ i : α, (d * (ρ.psd.isHermitian.eigenvalues i) ^ 2 - ρ.psd.isHermitian.eigenvalues i) =
      d * ((ρ.mat * ρ.mat).trace).re - 1 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, density_eigenvalues_sum_one, htr_sq]
  linarith

/-- Fano-type eigenvalue entropy upper bound: if a single eigenvalue satisfies
`1 / |α| ≤ q < 1`, then `S(ρ) ≤ H₂(q) + (1 - q) * log (|α| - 1)`. -/
theorem vnEntropy_le_of_eig_ge {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) (ρ : DensityMat α) {q : ℝ}
    (hq_lo : 1 / (Fintype.card α : ℝ) ≤ q) (hq_hi : q < 1)
    {i₀ : α} (hi₀ : q ≤ ρ.psd.isHermitian.eigenvalues i₀) :
    vnEntropy ρ ≤ binEntropy q + (1 - q) * Real.log ((Fintype.card α : ℝ) - 1) := by
  let hA := ρ.psd.isHermitian
  have hm_pos : (0 : ℝ) < (Fintype.card α : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card α : ℝ) := Nat.cast_le.mpr hcard; linarith
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hq_lo
  let p0 : ℝ := hA.eigenvalues i₀; have hp0_le1 : p0 ≤ 1 := density_eigenvalues_le_one ρ i₀
  let rest := Finset.univ.erase i₀
  have hrest_card : (rest.card : ℝ) = (Fintype.card α : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
    have h1 : 1 ≤ Fintype.card α := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]
  have hrest_sum : ∑ i ∈ rest, hA.eigenvalues i = 1 - p0 := by
    have := Finset.add_sum_erase Finset.univ (fun i => hA.eigenvalues i) (Finset.mem_univ i₀)
    linarith [density_eigenvalues_sum_one ρ]
  have hrest_ent : ∑ i ∈ rest, negMulLog (hA.eigenvalues i) ≤
      negMulLog (1 - p0) + (1 - p0) * Real.log ((Fintype.card α : ℝ) - 1) := by
    let u : ℝ := (1 - p0) / ((Fintype.card α : ℝ) - 1)
    rcases eq_or_lt_of_le (show 0 ≤ 1 - p0 by linarith) with h1p0 | h1p0_pos
    · have hz : ∀ i ∈ rest, hA.eigenvalues i = 0 := fun i hi => by
        have hle := Finset.single_le_sum (fun j _ => density_eigenvalues_nonneg ρ j) hi
        linarith [density_eigenvalues_nonneg ρ i]
      rw [Finset.sum_eq_zero fun i hi => by simp [hz i hi], ← h1p0]; simp
    · have hu_pos : 0 < u := div_pos h1p0_pos hm_pos
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ rest) => sub_le_mul_log_div (density_eigenvalues_nonneg ρ i) hu_pos
      have hlhs : ∑ i ∈ rest, (hA.eigenvalues i - u) = 0 := by
        rw [Finset.sum_sub_distrib, hrest_sum, Finset.sum_const, nsmul_eq_mul, hrest_card]
        dsimp only [u]; field_simp [hm_pos.ne']; ring
      have hrhs : ∑ i ∈ rest, hA.eigenvalues i * Real.log (hA.eigenvalues i / u) =
          -(∑ i ∈ rest, negMulLog (hA.eigenvalues i)) + (1 - p0) * Real.log ((Fintype.card α : ℝ) - 1) +
            negMulLog (1 - p0) := by
        have hterm : ∀ i ∈ rest, hA.eigenvalues i * Real.log (hA.eigenvalues i / u) =
            -negMulLog (hA.eigenvalues i) +
              hA.eigenvalues i * (Real.log ((Fintype.card α : ℝ) - 1) - Real.log (1 - p0)) := fun i _ => by
          rcases eq_or_lt_of_le (density_eigenvalues_nonneg ρ i) with hi0 | hipos
          · simp [← hi0]
          · have hdiv : hA.eigenvalues i / u = hA.eigenvalues i * (((Fintype.card α : ℝ) - 1) / (1 - p0)) := by
              dsimp only [u]; field_simp [hm_pos.ne', h1p0_pos.ne']
            rw [hdiv, Real.log_mul hipos.ne' (div_pos hm_pos h1p0_pos).ne', Real.log_div hm_pos.ne' h1p0_pos.ne']
            unfold negMulLog; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, hrest_sum]
        unfold negMulLog; ring
      linarith
  have hvn_split : vnEntropy ρ = negMulLog p0 + ∑ i ∈ rest, negMulLog (hA.eigenvalues i) :=
    (Finset.add_sum_erase Finset.univ (fun i => negMulLog (hA.eigenvalues i)) (Finset.mem_univ i₀)).symm
  have hmono : binEntropy p0 + (1 - p0) * Real.log ((Fintype.card α : ℝ) - 1) ≤
      binEntropy q + (1 - q) * Real.log ((Fintype.card α : ℝ) - 1) := by
    rcases eq_or_lt_of_le hp0_le1 with hp1 | hp_lt
    · rw [hp1]
      have hlog_nn : 0 ≤ Real.log ((Fintype.card α : ℝ) - 1) := by
        apply Real.log_nonneg; have : (2 : ℝ) ≤ (Fintype.card α : ℝ) := Nat.cast_le.mpr hcard; linarith
      have hbn := binEntropy_nonneg hq_pos.le hq_hi.le
      have h1mq := mul_nonneg (show 0 ≤ 1 - q by linarith) hlog_nn
      have hbe1 : binEntropy 1 = 0 := by unfold binEntropy; simp
      rw [hbe1]; linarith
    · let f : ℝ → ℝ := fun t => binEntropy t + (1 - t) * Real.log ((Fintype.card α : ℝ) - 1)
      let fp : ℝ → ℝ := fun t => Real.log (1 - t) - Real.log t - Real.log ((Fintype.card α : ℝ) - 1)
      have hdf : ∀ t, 0 < t → t < 1 → HasDerivAt f (fp t) t := fun t ht0 ht1 => by
        have h1 : HasDerivAt (fun s => -(s * Real.log s)) (-(1 * Real.log t + t * t⁻¹)) t :=
          ((hasDerivAt_id t).fun_mul (Real.hasDerivAt_log ht0.ne')).neg
        have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1 : ℝ) t := (hasDerivAt_id t).const_sub 1
        have h2 : HasDerivAt (fun s => (1 - s) * Real.log (1 - s))
            ((-1) * Real.log (1 - t) + (1 - t) * ((1 - t)⁻¹ * (-1))) t :=
          hsub.fun_mul ((Real.hasDerivAt_log (sub_pos.mpr ht1).ne').comp t hsub)
        have h3 := hsub.mul_const (Real.log ((Fintype.card α : ℝ) - 1))
        have hcomb : HasDerivAt f (-(1 * Real.log t + t * t⁻¹) -
            ((-1) * Real.log (1 - t) + (1 - t) * ((1 - t)⁻¹ * (-1))) +
            (-1) * Real.log ((Fintype.card α : ℝ) - 1)) t := by
          unfold f binEntropy negMulLog; exact (h1.fun_add h2.neg).fun_add h3
        convert hcomb using 1; unfold fp; field_simp [ht0.ne', (sub_pos.mpr ht1).ne']; ring
      have hcont : ContinuousOn f (Set.Ico q 1) := fun t ht =>
        (hdf t (lt_of_lt_of_le hq_pos ht.1) ht.2).continuousAt.continuousWithinAt
      have hanti : AntitoneOn f (Set.Ico q 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ico q 1) hcont
          (fun t ht => by
            rw [interior_Ico] at ht
            exact (hdf t (lt_trans hq_pos ht.1) ht.2).differentiableAt.differentiableWithinAt)
          fun t ht => by
            rw [interior_Ico] at ht; have ht0 : 0 < t := lt_trans hq_pos ht.1; have ht1 : t < 1 := ht.2
            rw [(hdf t ht0 ht1).deriv]; unfold fp
            have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by linarith
            have hmul := (div_le_iff₀ hcard_pos).mp (le_trans hq_lo ht.1.le)
            have hdiv : (1 - t) / t ≤ (Fintype.card α : ℝ) - 1 := (div_le_iff₀ ht0).mpr (by linarith)
            have hlog_le := Real.log_le_log (div_pos (sub_pos.mpr ht1) ht0) hdiv
            rw [Real.log_div (sub_pos.mpr ht1).ne' ht0.ne'] at hlog_le; linarith
      exact hanti ⟨le_rfl, hq_hi⟩ ⟨hi₀, hp_lt⟩ hi₀
  have hcomb : vnEntropy ρ ≤ binEntropy p0 + (1 - p0) * Real.log ((Fintype.card α : ℝ) - 1) := by
    unfold binEntropy; linarith
  exact le_trans hcomb hmono

/-- **Pinching / Max-Eigenvalue Entropy Upper Bound (`vnEntropy_le_of_max_eig_ge`):**
If `2 ≤ |α|`, `1 / |α| ≤ q < 1`, and some unit vector `φ` has `q ≤ Re ⟨φ, ρ φ⟩`, then
`S(ρ) ≤ H_2(q) + (1 - q) * log (|α| - 1)`. -/
theorem vnEntropy_le_of_max_eig_ge {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) (ρ : DensityMat α) {q : ℝ}
    (hq_lo : 1 / (Fintype.card α : ℝ) ≤ q) (hq_hi : q < 1)
    {φ : α → ℂ} (hφ : IsUnitState φ)
    (hquad : q ≤ (star φ ⬝ᵥ (ρ.mat *ᵥ φ)).re) :
    vnEntropy ρ ≤ binEntropy q + (1 - q) * Real.log ((Fintype.card α : ℝ) - 1) := by
  let hA := ρ.psd.isHermitian
  have hmax_eig : ∃ i₀ : α, q ≤ hA.eigenvalues i₀ := by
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
    rw [quad_herm_spectral ρ φ] at hquad
    linarith
  obtain ⟨i₀, hi₀⟩ := hmax_eig
  exact vnEntropy_le_of_eig_ge hcard ρ hq_lo hq_hi hi₀

/-- Generalized Klein inequality relative to any orthonormal diagonalizing basis `(v, d)` of `σ`:
if `d p ≥ 0`, `∑ p, d p = 1`, and `(d p = 0 → Re ⟨v p, ρ (v p)⟩ = 0)`, then
`vnEntropy ρ ≤ - ∑ p, Re ⟨v p, ρ (v p)⟩ * log (d p)`. -/
theorem vnEntropy_le_neg_sum_log_of_ortho_basis {α γ : Type*} [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] (ρ : DensityMat α) (v : γ → α → ℂ) (d : γ → ℝ)
    (hd0 : ∀ p, 0 ≤ d p) (hd1 : ∑ p : γ, d p = 1)
    (hv_orth : ∀ p q, star (v p) ⬝ᵥ v q = if p = q then 1 else 0)
    (hv_comp : ∀ a b, ∑ p : γ, v p a * star (v p b) = if a = b then 1 else 0)
    (hdom : ∀ p, d p = 0 → (star (v p) ⬝ᵥ (ρ.mat *ᵥ v p)).re = 0) :
    vnEntropy ρ ≤ -∑ p : γ, (star (v p) ⬝ᵥ (ρ.mat *ᵥ v p)).re * Real.log (d p) := by
  let hA := ρ.psd.isHermitian
  let T : α → γ → ℝ := fun i p => Complex.normSq (star (hermEigVec hA i) ⬝ᵥ v p)
  have hT0 : ∀ i p, 0 ≤ T i p := fun i p => Complex.normSq_nonneg _
  have hrow : ∀ i : α, ∑ p : γ, T i p = 1 := fun i => by
    dsimp only [T]; rw [parseval_sum_normSq v hv_comp (hermEigVec hA i), hermEigVec_orthonormal hA i i]; simp
  have hcol : ∀ p : γ, ∑ i : α, T i p = 1 := fun p => by
    dsimp only [T]; rw [parseval_sum_normSq_left (hermEigVec hA) (hermEigVec_complete hA) (v p), hv_orth p p]; simp
  have hquad : ∀ p : γ, (star (v p) ⬝ᵥ (ρ.mat *ᵥ v p)).re = ∑ i : α, T i p * hA.eigenvalues i :=
    fun p => quad_herm_spectral ρ (v p)
  have hpt : ∀ i p, T i p * hA.eigenvalues i - T i p * d p ≤
      T i p * hA.eigenvalues i * Real.log (hA.eigenvalues i / d p) := fun i p => by
    rcases eq_or_lt_of_le (hd0 p) with hp0 | hp_pos
    · have hq0 := hdom p hp0.symm; rw [hquad p] at hq0
      have hnn : ∀ r : α, 0 ≤ T r p * hA.eigenvalues r := fun r => mul_nonneg (hT0 r p) (density_eigenvalues_nonneg ρ r)
      have hterm0 : T i p * hA.eigenvalues i = 0 :=
        le_antisymm (hq0 ▸ Finset.single_le_sum (fun r _ => hnn r) (Finset.mem_univ i)) (hnn i)
      simp [← hp0, hterm0]
    · by_cases hT : T i p = 0; · simp [hT]
      · have hTpos : 0 < T i p := lt_of_le_of_ne (hT0 i p) (Ne.symm hT)
        linarith [mul_le_mul_of_nonneg_left (sub_le_mul_log_div (density_eigenvalues_nonneg ρ i) hp_pos) hTpos.le]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hpt i p
  have hlhs : ∑ i : α, ∑ p : γ, (T i p * hA.eigenvalues i - T i p * d p) = 0 := by
    simp_rw [Finset.sum_sub_distrib]
    have h1 : ∑ i : α, ∑ p : γ, T i p * hA.eigenvalues i = 1 := by
      simp_rw [← Finset.sum_mul, hrow, one_mul, density_eigenvalues_sum_one]
    have h2 : ∑ i : α, ∑ p : γ, T i p * d p = 1 := by
      rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, hcol, one_mul, hd1]
    linarith
  have hrhs : ∑ i : α, ∑ p : γ, T i p * hA.eigenvalues i * Real.log (hA.eigenvalues i / d p) =
      -vnEntropy ρ - ∑ p : γ, (star (v p) ⬝ᵥ (ρ.mat *ᵥ v p)).re * Real.log (d p) := by
    have hsplit : ∀ i p, T i p * hA.eigenvalues i * Real.log (hA.eigenvalues i / d p) =
        T i p * (-negMulLog (hA.eigenvalues i)) - (T i p * hA.eigenvalues i) * Real.log (d p) := fun i p => by
      rcases eq_or_lt_of_le (density_eigenvalues_nonneg ρ i) with hi0 | hipos; · simp [← hi0]
      · rcases eq_or_lt_of_le (hd0 p) with hp0 | hp_pos
        · have hq0 := hdom p hp0.symm; rw [hquad p] at hq0
          have hnn : ∀ r : α, 0 ≤ T r p * hA.eigenvalues r :=
            fun r => mul_nonneg (hT0 r p) (density_eigenvalues_nonneg ρ r)
          have hzero : T i p * hA.eigenvalues i = 0 :=
            le_antisymm (hq0 ▸ Finset.single_le_sum (fun r _ => hnn r) (Finset.mem_univ i)) (hnn i)
          have hTi : T i p = 0 := by rcases mul_eq_zero.mp hzero with hT | hi'; exact hT; linarith
          simp [hTi]
        · unfold negMulLog; rw [Real.log_div hipos.ne' hp_pos.ne']; ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hL : ∑ i : α, ∑ p : γ, T i p * (-negMulLog (hA.eigenvalues i)) = -vnEntropy ρ := by
      simp_rw [← Finset.sum_mul, hrow, one_mul]; unfold vnEntropy; rw [Finset.sum_neg_distrib]
    have hR : ∑ i : α, ∑ p : γ, (T i p * hA.eigenvalues i) * Real.log (d p) =
        ∑ p : γ, (star (v p) ⬝ᵥ (ρ.mat *ᵥ v p)).re * Real.log (d p) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ => by rw [← Finset.sum_mul, hquad p]
    rw [hL, hR]
  linarith

/-- **Subadditivity of Von Neumann Entropy (`vnEntropy_subadd`):**
For any bipartite density matrix `ρ : DensityMat (α × β)`,
`S(ρ_{AB}) ≤ S(Tr_B ρ_{AB}) + S(Tr_A ρ_{AB})`. -/
theorem vnEntropy_subadd {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (ρ : DensityMat (α × β)) :
    vnEntropy ρ ≤ vnEntropy (partialTraceRight ρ) + vnEntropy (partialTraceLeft ρ) := by
  let ρA := partialTraceRight ρ; let ρB := partialTraceLeft ρ
  let hA := ρA.psd.isHermitian; let hB := ρB.psd.isHermitian
  let v : α × β → α × β → ℂ := fun (i, j) (a, b) => hermEigVec hA i a * hermEigVec hB j b
  let d : α × β → ℝ := fun (i, j) => hA.eigenvalues i * hB.eigenvalues j
  have hd0 : ∀ p, 0 ≤ d p := fun (i, j) =>
    mul_nonneg (density_eigenvalues_nonneg ρA i) (density_eigenvalues_nonneg ρB j)
  have hd1 : ∑ p : α × β, d p = 1 := by
    rw [Fintype.sum_prod_type]
    have hfac : (∑ i : α, ∑ j : β, hA.eigenvalues i * hB.eigenvalues j) =
        (∑ i : α, hA.eigenvalues i) * (∑ j : β, hB.eigenvalues j) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    rw [hfac, density_eigenvalues_sum_one ρA, density_eigenvalues_sum_one ρB, one_mul]
  have hv_orth : ∀ p q, star (v p) ⬝ᵥ v q = if p = q then 1 else 0 := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ => by
    unfold dotProduct v; rw [Fintype.sum_prod_type]; simp only [Pi.star_apply]
    have hfac : (∑ a : α, ∑ b : β, star (hermEigVec hA i₁ a * hermEigVec hB j₁ b) *
          (hermEigVec hA i₂ a * hermEigVec hB j₂ b)) =
        (star (hermEigVec hA i₁) ⬝ᵥ hermEigVec hA i₂) * (star (hermEigVec hB j₁) ⬝ᵥ hermEigVec hB j₂) := by
      unfold dotProduct; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.star_apply, star_mul]; ring
    rw [hfac, hermEigVec_orthonormal hA i₁ i₂, hermEigVec_orthonormal hB j₁ j₂]
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]
  have hv_comp : ∀ x y, ∑ p : α × β, v p x * star (v p y) = if x = y then 1 else 0 :=
    fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => by
      dsimp only [v]; rw [Fintype.sum_prod_type]
      have hfac : (∑ i : α, ∑ j : β, (hermEigVec hA i a₁ * hermEigVec hB j b₁) *
            star (hermEigVec hA i a₂ * hermEigVec hB j b₂)) =
          (∑ i : α, hermEigVec hA i a₁ * star (hermEigVec hA i a₂)) *
            (∑ j : β, hermEigVec hB j b₁ * star (hermEigVec hB j b₂)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp only [star_mul]; ring
      rw [hfac, hermEigVec_complete hA a₁ a₂, hermEigVec_complete hB b₁ b₂]
      by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
  have hmargA : ∀ i : α, ∑ j : β, (star (v (i, j)) ⬝ᵥ (ρ.mat *ᵥ v (i, j))).re = hA.eigenvalues i := fun i => by
    have hq : ∑ j : β, star (v (i, j)) ⬝ᵥ (ρ.mat *ᵥ v (i, j)) =
        star (hermEigVec hA i) ⬝ᵥ (ρA.mat *ᵥ hermEigVec hA i) := by
      have hL : ∀ j : β, star (v (i, j)) ⬝ᵥ (ρ.mat *ᵥ v (i, j)) =
          ∑ p : (α × β) × (α × β), (star (hermEigVec hA i p.1.1) * hermEigVec hA i p.2.1 * ρ.mat p.1 p.2) *
            (hermEigVec hB j p.2.2 * star (hermEigVec hB j p.1.2)) := fun j => by
        unfold Matrix.mulVec; simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, v, star_mul]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [hL]; rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hermEigVec_complete hB, Fintype.sum_prod_type]
      unfold Matrix.mulVec dotProduct
      refine (Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm).trans ?_
      calc ∑ a₁ : α, ∑ a₂ : α, ∑ b₁ : β, ∑ b₂ : β,
            (star (hermEigVec hA i a₁) * hermEigVec hA i a₂ * ρ.mat (a₁, b₁) (a₂, b₂)) * (if b₂ = b₁ then 1 else 0)
          = ∑ a₁ : α, ∑ a₂ : α, ∑ b₁ : β,
              star (hermEigVec hA i a₁) * hermEigVec hA i a₂ * ρ.mat (a₁, b₁) (a₂, b₁) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp
        _ = ∑ a₁ : α, star (hermEigVec hA i a₁) * ∑ a₂ : α, ρA.mat a₁ a₂ * hermEigVec hA i a₂ := by
            simp only [ρA, partialTraceRight, Matrix.of_apply]
            refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
    rw [← Complex.re_sum, hq, hA.eigenvalues_eq i, RCLike.re_to_complex]; rfl
  have hmargB : ∀ j : β, ∑ i : α, (star (v (i, j)) ⬝ᵥ (ρ.mat *ᵥ v (i, j))).re = hB.eigenvalues j := fun j => by
    rw [hB.eigenvalues_eq j, RCLike.re_to_complex, ← Complex.re_sum]; congr 1
    have hL : ∀ i : α, star (v (i, j)) ⬝ᵥ (ρ.mat *ᵥ v (i, j)) =
        ∑ p : (α × β) × (α × β), (star (hermEigVec hB j p.1.2) * hermEigVec hB j p.2.2 * ρ.mat p.1 p.2) *
          (hermEigVec hA i p.2.1 * star (hermEigVec hA i p.1.1)) := fun i => by
      unfold Matrix.mulVec; simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, v, star_mul]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [hL]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hermEigVec_complete hA, Fintype.sum_prod_type]
    have hswap2 : ∑ a₁ : α, ∑ b₁ : β, ∑ a₂ : α, ∑ b₂ : β,
          (star (hermEigVec hB j b₁) * hermEigVec hB j b₂ * ρ.mat (a₁, b₁) (a₂, b₂)) * (if a₂ = a₁ then 1 else 0) =
        ∑ b₁ : β, ∑ b₂ : β, ∑ a₁ : α, star (hermEigVec hB j b₁) * hermEigVec hB j b₂ * ρ.mat (a₁, b₁) (a₁, b₂) := by
      calc ∑ a₁ : α, ∑ b₁ : β, ∑ a₂ : α, ∑ b₂ : β, _
          = ∑ a₁ : α, ∑ b₁ : β, ∑ b₂ : β, star (hermEigVec hB j b₁) * hermEigVec hB j b₂ * ρ.mat (a₁, b₁) (a₁, b₂) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by simp
        _ = ∑ b₁ : β, ∑ a₁ : α, ∑ b₂ : β, _ := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap2]; unfold Matrix.mulVec dotProduct
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    simp only [ρB, partialTraceLeft, Matrix.of_apply, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [hermEigVec]; ring
  have hdom : ∀ p : α × β, d p = 0 → (star (v p) ⬝ᵥ (ρ.mat *ᵥ v p)).re = 0 := fun ⟨i, j⟩ hdij => by
    have hnn : ∀ i' j', 0 ≤ (star (v (i', j')) ⬝ᵥ (ρ.mat *ᵥ v (i', j'))).re := fun i' j' =>
      (Complex.nonneg_iff.mp (ρ.psd.dotProduct_mulVec_nonneg (v (i', j')))).1
    rcases mul_eq_zero.mp hdij with hi0 | hj0
    · have hsum0 : ∑ j' : β, (star (v (i, j')) ⬝ᵥ (ρ.mat *ᵥ v (i, j'))).re = 0 := by rw [hmargA i, hi0]
      have hle := Finset.single_le_sum (fun j' _ => hnn i j') (Finset.mem_univ j); linarith [hnn i j]
    · have hsum0 : ∑ i' : α, (star (v (i', j)) ⬝ᵥ (ρ.mat *ᵥ v (i', j))).re = 0 := by rw [hmargB j, hj0]
      have hle := Finset.single_le_sum (fun i' _ => hnn i' j) (Finset.mem_univ i); linarith [hnn i j]
  have hkl := vnEntropy_le_neg_sum_log_of_ortho_basis ρ v d hd0 hd1 hv_orth hv_comp hdom
  have hrhs : -∑ p : α × β, (star (v p) ⬝ᵥ (ρ.mat *ᵥ v p)).re * Real.log (d p) = vnEntropy ρA + vnEntropy ρB := by
    rw [Fintype.sum_prod_type]
    have hterm : ∀ i : α, ∀ j : β, (star (v (i, j)) ⬝ᵥ (ρ.mat *ᵥ v (i, j))).re * Real.log (d (i, j)) =
        (star (v (i, j)) ⬝ᵥ (ρ.mat *ᵥ v (i, j))).re * Real.log (hA.eigenvalues i) +
        (star (v (i, j)) ⬝ᵥ (ρ.mat *ᵥ v (i, j))).re * Real.log (hB.eigenvalues j) := fun i j => by
      rcases eq_or_lt_of_le (density_eigenvalues_nonneg ρA i) with hi0 | hipos
      · simp [hdom (i, j) (by simp [d, ← hi0])]
      · rcases eq_or_lt_of_le (density_eigenvalues_nonneg ρB j) with hj0 | hjpos
        · simp [hdom (i, j) (by simp [d, ← hj0])]
        · dsimp only [d]; rw [Real.log_mul hipos.ne' hjpos.ne']; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hA_eq : ∑ i : α, ∑ j : β,
          (star (v (i, j)) ⬝ᵥ (ρ.mat *ᵥ v (i, j))).re * Real.log (hA.eigenvalues i) = -vnEntropy ρA := by
      have hr : ∀ i : α, ∑ j : β, (star (v (i, j)) ⬝ᵥ (ρ.mat *ᵥ v (i, j))).re * Real.log (hA.eigenvalues i) =
          -negMulLog (hA.eigenvalues i) := fun i => by rw [← Finset.sum_mul, hmargA i]; unfold negMulLog; ring
      simp_rw [hr]; unfold vnEntropy; rw [Finset.sum_neg_distrib]
    have hB_eq : ∑ i : α, ∑ j : β,
          (star (v (i, j)) ⬝ᵥ (ρ.mat *ᵥ v (i, j))).re * Real.log (hB.eigenvalues j) = -vnEntropy ρB := by
      rw [Finset.sum_comm]
      have hc : ∀ j : β, ∑ i : α, (star (v (i, j)) ⬝ᵥ (ρ.mat *ᵥ v (i, j))).re * Real.log (hB.eigenvalues j) =
          -negMulLog (hB.eigenvalues j) := fun j => by rw [← Finset.sum_mul, hmargB j]; unfold negMulLog; ring
      simp_rw [hc]; unfold vnEntropy; rw [Finset.sum_neg_distrib]
    rw [hA_eq, hB_eq]; ring
  linarith

/-! ## Section 2: CPTP Channels, Stinespring Dilations, Complementary Channels, & Weyl Twirling -/

/-- A finite-dimensional completely positive trace-preserving (CPTP) quantum channel in Kraus
form `Φ(ρ) = ∑ i, K_i ρ K_iᴴ` with completeness `∑ i, K_iᴴ K_i = I`. -/
structure KrausChannel (α β γ : Type*) [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] where
  -- Family of Kraus operators `K_i : ℂ^α → ℂ^β`.
  K : γ → Matrix β α ℂ
  -- Trace-preserving completeness relation `∑ i, K_iᴴ K_i = 1`.
  complete : ∑ i : γ, (K i)ᴴ * K i = 1

/-- Maximally mixed density state `I_α / |α|` on a nonempty finite index type `α`. -/
noncomputable def maxMixedDensity (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α] :
    DensityMat α where
  mat := ((1 / (Fintype.card α : ℝ) : ℝ) : ℂ) • (1 : Matrix α α ℂ)
  psd := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · ext i j
      by_cases h : i = j
      · subst h; simp
      · simp [Matrix.conjTranspose_apply, h, Ne.symm h]
    · simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hinv : (0 : ℂ) ≤ ((1 / (Fintype.card α : ℝ) : ℝ) : ℂ) :=
        Complex.nonneg_iff.mpr ⟨div_nonneg zero_le_one hcard.le, rfl⟩
      have hnorm : (0 : ℂ) ≤ star x ⬝ᵥ x := by
        have h1 := Matrix.PosSemidef.one.dotProduct_mulVec_nonneg x
        rwa [Matrix.one_mulVec] at h1
      exact mul_nonneg hinv hnorm
  trace_one := by
    simp only [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    have hcard : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    push_cast
    field_simp [hcard]

/-- Von Neumann entropy of the maximally mixed state `I_α / |α|` equals `log |α|`. -/
theorem vnEntropy_maxMixed {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] :
    vnEntropy (maxMixedDensity α) = Real.log (Fintype.card α : ℝ) := by
  let hA := (maxMixedDensity α).psd.isHermitian
  let q : ℝ := 1 / (Fintype.card α : ℝ)
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have heig : ∀ i : α, hA.eigenvalues i = q := by
    intro i
    rw [hA.eigenvalues_eq i, RCLike.re_to_complex]
    have hmul : (maxMixedDensity α).mat *ᵥ hermEigVec hA i =
        ((q : ℝ) : ℂ) • hermEigVec hA i := by
      simp only [maxMixedDensity, q, Matrix.smul_mulVec, Matrix.one_mulVec]
    change (star (hermEigVec hA i) ⬝ᵥ ((maxMixedDensity α).mat *ᵥ hermEigVec hA i)).re = q
    rw [hmul, dotProduct_smul, smul_eq_mul, hermEigVec_orthonormal hA i i]
    simp [q]
  unfold vnEntropy
  simp_rw [heig, negMulLog]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hlog : Real.log q = -Real.log (Fintype.card α : ℝ) := by
    dsimp only [q]
    rw [one_div, Real.log_inv]
  rw [hlog]
  dsimp only [q]
  field_simp [hcard.ne']

/-- Action of a Kraus channel `Φ` on a density matrix `ρ`, preserving PSD and unit trace. -/
noncomputable def KrausChannel.apply {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (Φ : KrausChannel α β γ) (ρ : DensityMat α) : DensityMat β where
  mat := ∑ i : γ, Φ.K i * ρ.mat * (Φ.K i)ᴴ
  psd := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · ext a b
      simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, star_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := congrFun (congrFun (ρ.psd.mul_mul_conjTranspose_same (Φ.K i)).isHermitian.eq a) b
      simpa [Matrix.conjTranspose_apply] using hi
    · simp_rw [Matrix.sum_mulVec, dotProduct_sum]
      exact Finset.sum_nonneg fun i _ =>
        (ρ.psd.mul_mul_conjTranspose_same (Φ.K i)).dotProduct_mulVec_nonneg x
  trace_one := by
    simp only [Matrix.trace_sum]
    have hterm : ∀ i : γ, (Φ.K i * ρ.mat * (Φ.K i)ᴴ).trace =
        ((Φ.K i)ᴴ * Φ.K i * ρ.mat).trace := fun i => Matrix.trace_mul_cycle _ _ _
    simp_rw [hterm, ← Matrix.trace_sum, ← Matrix.sum_mul, Φ.complete, Matrix.one_mul]
    exact ρ.trace_one

/-- Linearity of `KrausChannel.apply` on convex mixtures `mixDensity w states`. -/
theorem KrausChannel.apply_mix {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (Φ : KrausChannel α β γ) {m : Nat} (w : ProbDist m) (states : Fin m → DensityMat α) :
    (Φ.apply (mixDensity w states)).mat = (mixDensity w (fun r => Φ.apply (states r))).mat := by
  simp only [KrausChannel.apply, mixDensity]
  simp_rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.smul_sum]

/-- Tensor product `Φ ⊗ Ψ` of two Kraus channels. -/
noncomputable def KrausChannel.tensor {α₁ β₁ γ₁ α₂ β₂ γ₂ : Type*}
    [Fintype α₁] [Fintype β₁] [Fintype γ₁] [Fintype α₂] [Fintype β₂] [Fintype γ₂]
    [DecidableEq α₁] [DecidableEq β₁] [DecidableEq γ₁]
    [DecidableEq α₂] [DecidableEq β₂] [DecidableEq γ₂]
    (Φ : KrausChannel α₁ β₁ γ₁) (Ψ : KrausChannel α₂ β₂ γ₂) :
    KrausChannel (α₁ × α₂) (β₁ × β₂) (γ₁ × γ₂) where
  K := fun (i, j) => Matrix.kroneckerMap (· * ·) (Φ.K i) (Ψ.K j)
  complete := by
    ext ⟨a₁, a₂⟩ ⟨a₁', a₂'⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap,
      Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
    have hfac : ∀ (i : γ₁) (j : γ₂),
        (∑ b₁ : β₁, ∑ b₂ : β₂,
          star (Φ.K i b₁ a₁ * Ψ.K j b₂ a₂) * (Φ.K i b₁ a₁' * Ψ.K j b₂ a₂')) =
        ((Φ.K i)ᴴ * Φ.K i) a₁ a₁' * ((Ψ.K j)ᴴ * Ψ.K j) a₂ a₂' := by
      intro i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_mul]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₂ _ => by ring
    have hsum1 : (∑ i : γ₁, ∑ j : γ₂, ∑ b₁ : β₁, ∑ b₂ : β₂,
          star (Φ.K i b₁ a₁ * Ψ.K j b₂ a₂) * (Φ.K i b₁ a₁' * Ψ.K j b₂ a₂')) =
        (∑ i : γ₁, ((Φ.K i)ᴴ * Φ.K i) a₁ a₁') * (∑ j : γ₂, ((Ψ.K j)ᴴ * Ψ.K j) a₂ a₂') := by
      have hpt : ∀ i : γ₁, ∀ j : γ₂,
          (∑ b₁ : β₁, ∑ b₂ : β₂,
            star (Φ.K i b₁ a₁ * Ψ.K j b₂ a₂) * (Φ.K i b₁ a₁' * Ψ.K j b₂ a₂')) =
          ((Φ.K i)ᴴ * Φ.K i) a₁ a₁' * ((Ψ.K j)ᴴ * Ψ.K j) a₂ a₂' := hfac
      simp_rw [hpt]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [hsum1]
    have hc1 := congrFun (congrFun Φ.complete a₁) a₁'
    have hc2 := congrFun (congrFun Ψ.complete a₂) a₂'
    simp only [Matrix.sum_apply, Matrix.one_apply] at hc1 hc2
    rw [hc1, hc2]
    by_cases h1 : a₁ = a₁' <;> by_cases h2 : a₂ = a₂' <;> simp [h1, h2]

/-- Product-state factorization `(Φ ⊗ Ψ)(ρ ⊗ σ) = Φ(ρ) ⊗ Ψ(σ)`. -/
theorem KrausChannel.tensor_apply_tensor {α₁ β₁ γ₁ α₂ β₂ γ₂ : Type*}
    [Fintype α₁] [Fintype β₁] [Fintype γ₁] [Fintype α₂] [Fintype β₂] [Fintype γ₂]
    [DecidableEq α₁] [DecidableEq β₁] [DecidableEq γ₁]
    [DecidableEq α₂] [DecidableEq β₂] [DecidableEq γ₂]
    (Φ : KrausChannel α₁ β₁ γ₁) (Ψ : KrausChannel α₂ β₂ γ₂)
    (ρ : DensityMat α₁) (σ : DensityMat α₂) :
    ((Φ.tensor Ψ).apply (tensorDensity ρ σ)).mat = (tensorDensity (Φ.apply ρ) (Ψ.apply σ)).mat := by
  ext ⟨b₁, b₂⟩ ⟨b₁', b₂'⟩
  simp only [KrausChannel.apply, KrausChannel.tensor, tensorDensity, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap, Matrix.of_apply,
    Fintype.sum_prod_type, star_mul]
  have hterm : ∀ (i : γ₁) (j : γ₂),
      (∑ x₁ : α₁, ∑ x₂ : α₂, (∑ y₁ : α₁, ∑ y₂ : α₂,
          Φ.K i b₁ y₁ * Ψ.K j b₂ y₂ * (ρ.mat y₁ x₁ * σ.mat y₂ x₂)) *
          (star (Ψ.K j b₂' x₂) * star (Φ.K i b₁' x₁))) =
      (∑ x₁ : α₁, (∑ y₁ : α₁, Φ.K i b₁ y₁ * ρ.mat y₁ x₁) * star (Φ.K i b₁' x₁)) *
        (∑ x₂ : α₂, (∑ y₂ : α₂, Ψ.K j b₂ y₂ * σ.mat y₂ x₂) * star (Ψ.K j b₂' x₂)) := fun i j => by
    have hL : (∑ x₁ : α₁, ∑ x₂ : α₂, (∑ y₁ : α₁, ∑ y₂ : α₂,
          Φ.K i b₁ y₁ * Ψ.K j b₂ y₂ * (ρ.mat y₁ x₁ * σ.mat y₂ x₂)) *
          (star (Ψ.K j b₂' x₂) * star (Φ.K i b₁' x₁))) =
        ∑ x₁ : α₁, ∑ y₁ : α₁, ∑ x₂ : α₂, ∑ y₂ : α₂,
          (Φ.K i b₁ y₁ * ρ.mat y₁ x₁ * star (Φ.K i b₁' x₁)) *
            (Ψ.K j b₂ y₂ * σ.mat y₂ x₂ * star (Ψ.K j b₂' x₂)) := by
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      have h1 : ∀ x₂ : α₂, (∑ y₁ : α₁, ∑ y₂ : α₂, Φ.K i b₁ y₁ * Ψ.K j b₂ y₂ * (ρ.mat y₁ x₁ * σ.mat y₂ x₂)) *
            (star (Ψ.K j b₂' x₂) * star (Φ.K i b₁' x₁)) = ∑ y₁ : α₁, ∑ y₂ : α₂,
            (Φ.K i b₁ y₁ * ρ.mat y₁ x₁ * star (Φ.K i b₁' x₁)) *
              (Ψ.K j b₂ y₂ * σ.mat y₂ x₂ * star (Ψ.K j b₂' x₂)) := fun x₂ => by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [h1]; exact Finset.sum_comm
    rw [hL]; symm; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [mul_assoc, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hterm]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm

/-- A Stinespring isometric dilation `V : ℂ^α → ℂ^β ⊗ ℂ^ε` (`Vᴴ V = I_α`). -/
structure StinespringRep (α β ε : Type*) [Fintype α] [Fintype β] [Fintype ε]
    [DecidableEq α] [DecidableEq β] [DecidableEq ε] where
  -- Isometric matrix `V : Matrix (β × ε) α ℂ`.
  V : Matrix (β × ε) α ℂ
  -- Isometry condition `Vᴴ V = 1`.
  isometry : Vᴴ * V = 1

/-- Primary Kraus channel induced by a Stinespring dilation `V` (tracing out `ε`). -/
noncomputable def StinespringRep.toChannel {α β ε : Type*} [Fintype α] [Fintype β] [Fintype ε]
    [DecidableEq α] [DecidableEq β] [DecidableEq ε]
    (S : StinespringRep α β ε) : KrausChannel α β ε where
  K := fun e => Matrix.of fun b a => S.V (b, e) a
  complete := by
    ext a₁ a₂
    have h := congrFun (congrFun S.isometry a₁) a₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Matrix.one_apply] at h
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_comm]
    exact h

/-- Complementary Kraus channel `Φ^c` induced by a Stinespring dilation `V` (tracing out `β`). -/
noncomputable def StinespringRep.complementary {α β ε : Type*} [Fintype α] [Fintype β] [Fintype ε]
    [DecidableEq α] [DecidableEq β] [DecidableEq ε]
    (S : StinespringRep α β ε) : KrausChannel α ε β where
  K := fun b => Matrix.of fun e a => S.V (b, e) a
  complete := by
    ext a₁ a₂
    have h := congrFun (congrFun S.isometry a₁) a₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Matrix.one_apply] at h
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    exact h

/-- Stinespring dilation induced by a Kraus channel `Φ`. -/
noncomputable def KrausChannel.toStinespring {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (Φ : KrausChannel α β γ) : StinespringRep α β γ where
  V := Matrix.of fun (b, e) a => Φ.K e b a
  isometry := by
    ext a₁ a₂
    have h := congrFun (congrFun Φ.complete a₁) a₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply] at h
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply]
    rw [Finset.sum_comm]
    exact h

/-- `Φ.toStinespring.toChannel` recovers `Φ` identically. -/
theorem KrausChannel.toStinespring_toChannel_eq {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (Φ : KrausChannel α β γ) (ρ : DensityMat α) :
    (Φ.toStinespring.toChannel.apply ρ).mat = (Φ.apply ρ).mat := by
  rfl

/-- Tensor product of two Stinespring dilations `V₁ ⊗ V₂` reordered to `(β₁ × β₂) × (ε₁ × ε₂)`. -/
noncomputable def StinespringRep.tensor {α₁ β₁ ε₁ α₂ β₂ ε₂ : Type*}
    [Fintype α₁] [Fintype β₁] [Fintype ε₁] [Fintype α₂] [Fintype β₂] [Fintype ε₂]
    [DecidableEq α₁] [DecidableEq β₁] [DecidableEq ε₁]
    [DecidableEq α₂] [DecidableEq β₂] [DecidableEq ε₂]
    (S₁ : StinespringRep α₁ β₁ ε₁) (S₂ : StinespringRep α₂ β₂ ε₂) :
    StinespringRep (α₁ × α₂) (β₁ × β₂) (ε₁ × ε₂) where
  V := Matrix.of fun ((b₁, b₂), (e₁, e₂)) (a₁, a₂) => S₁.V (b₁, e₁) a₁ * S₂.V (b₂, e₂) a₂
  isometry := by
    ext ⟨a₁, a₂⟩ ⟨a₁', a₂'⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    have h1 := congrFun (congrFun S₁.isometry a₁) a₁'
    have h2 := congrFun (congrFun S₂.isometry a₂) a₂'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fintype.sum_prod_type] at h1 h2
    have hfac : (∑ b₁ : β₁, ∑ b₂ : β₂, ∑ e₁ : ε₁, ∑ e₂ : ε₂,
          star (S₁.V (b₁, e₁) a₁ * S₂.V (b₂, e₂) a₂) *
            (S₁.V (b₁, e₁) a₁' * S₂.V (b₂, e₂) a₂')) =
        (∑ b₁ : β₁, ∑ e₁ : ε₁, star (S₁.V (b₁, e₁) a₁) * S₁.V (b₁, e₁) a₁') *
          (∑ b₂ : β₂, ∑ e₂ : ε₂, star (S₂.V (b₂, e₂) a₂) * S₂.V (b₂, e₂) a₂') := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      have hswap2 : (∑ b₂ : β₂, ∑ e₁ : ε₁, ∑ e₂ : ε₂,
            star (S₁.V (b₁, e₁) a₁ * S₂.V (b₂, e₂) a₂) *
              (S₁.V (b₁, e₁) a₁' * S₂.V (b₂, e₂) a₂')) =
          ∑ e₁ : ε₁, (star (S₁.V (b₁, e₁) a₁) * S₁.V (b₁, e₁) a₁') *
            ∑ b₂ : β₂, ∑ e₂ : ε₂, star (S₂.V (b₂, e₂) a₂) * S₂.V (b₂, e₂) a₂' := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e₂ _ => by simp only [star_mul]; ring
      exact hswap2.trans (Finset.sum_mul _ _ _).symm
    rw [hfac, h1, h2]
    by_cases ha1 : a₁ = a₁' <;> by_cases ha2 : a₂ = a₂' <;> simp [ha1, ha2]

/-- **Stinespring Complementary Pure-State Output Duality (`stinespring_complementary_pure_entropy_eq`):**
For any Stinespring isometry `V` and any pure input `|ψ⟩`, the primary channel output
`Φ(|ψ⟩⟨ψ|)` and complementary channel output `Φ^c(|ψ⟩⟨ψ|)` have identical von Neumann entropy. -/
theorem stinespring_complementary_pure_entropy_eq {α β ε : Type*}
    [Fintype α] [Fintype β] [Fintype ε] [DecidableEq α] [DecidableEq β] [DecidableEq ε]
    (S : StinespringRep α β ε) (ψ : α → ℂ) (hψ : IsUnitState ψ) :
    vnEntropy (S.toChannel.apply (pureDensity ψ hψ)) =
      vnEntropy (S.complementary.apply (pureDensity ψ hψ)) := by
  let M : Matrix β ε ℂ := Matrix.of fun b e => (S.V *ᵥ ψ) (b, e)
  have hB : (S.toChannel.apply (pureDensity ψ hψ)).mat = M * Mᴴ := by
    ext b₁ b₂
    simp only [KrausChannel.apply, StinespringRep.toChannel, pureDensity,
      Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    change ∑ a₂ : α, (∑ a₁ : α, S.V (b₁, e) a₁ * (ψ a₁ * star (ψ a₂))) * star (S.V (b₂, e) a₂) =
      (∑ a₁ : α, S.V (b₁, e) a₁ * ψ a₁) * star (∑ a₂ : α, S.V (b₂, e) a₂ * ψ a₂)
    rw [star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₁ _ => by rw [star_mul]; ring
  have hE : (transposeDensity (S.complementary.apply (pureDensity ψ hψ))).mat = Mᴴ * M := by
    ext e₁ e₂
    simp only [transposeDensity, Matrix.transpose_apply, KrausChannel.apply,
      StinespringRep.complementary, pureDensity, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    change ∑ a₁ : α, (∑ a₂ : α, S.V (b, e₂) a₂ * (ψ a₂ * star (ψ a₁))) * star (S.V (b, e₁) a₁) =
      star (∑ a₁ : α, S.V (b, e₁) a₁ * ψ a₁) * (∑ a₂ : α, S.V (b, e₂) a₂ * ψ a₂)
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₂ _ => by rw [star_mul]; ring
  have hduality := vnEntropy_mul_conjTranspose_eq_conjTranspose_mul M
    (S.toChannel.apply (pureDensity ψ hψ)) hB
    (transposeDensity (S.complementary.apply (pureDensity ψ hψ))) hE
  rw [hduality, vnEntropy_transpose]

/-- Generalized discrete Weyl–Heisenberg unitary operator `W_{a,b} = X^a Z^b` on `Fin d`. -/
noncomputable def weylOp (d : Nat) [NeZero d] (a b : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun x y =>
    if x = y + a then
      Complex.exp (2 * Real.pi * Complex.I * ((b.val * y.val : ℕ) : ℂ) / (d : ℂ))
    else 0

/-- Every discrete Weyl–Heisenberg operator `W_{a,b}` is unitary (`Wᴴ W = 1` and `W Wᴴ = 1`). -/
theorem weylOp_unitary (d : Nat) [NeZero d] (a b : Fin d) :
    (weylOp d a b)ᴴ * weylOp d a b = 1 ∧ weylOp d a b * (weylOp d a b)ᴴ = 1 := by
  have hexp_conj : ∀ y : Fin d,
      starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * ((b.val * y.val : ℕ) : ℂ) / (d : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * ((b.val * y.val : ℕ) : ℂ) / (d : ℂ)) = 1 := fun y => by
    rw [← Complex.exp_conj]
    have harg : starRingEnd ℂ (2 * Real.pi * Complex.I * ((b.val * y.val : ℕ) : ℂ) / (d : ℂ)) =
        -(2 * Real.pi * Complex.I * ((b.val * y.val : ℕ) : ℂ) / (d : ℂ)) := by
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]; ring
    rw [harg, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  constructor
  · ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, weylOp, Matrix.of_apply,
      Matrix.one_apply, Complex.star_def]
    by_cases hxy : x = y
    · subst hxy; rw [Finset.sum_eq_single (x + a)]
      · simp only [↓reduceIte]; exact hexp_conj x
      · intro z _ hz; simp [hz]
      · intro hz; exact absurd (Finset.mem_univ (x + a)) hz
    · simp only [hxy, ↓reduceIte]; refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hzx : z = x + a
      · have hzy : z ≠ y + a := fun h => hxy (add_right_cancel (hzx.symm.trans h))
        simp [hzy]
      · simp [hzx]
  · ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, weylOp, Matrix.of_apply,
      Matrix.one_apply, Complex.star_def]
    by_cases hxy : x = y
    · subst hxy; rw [Finset.sum_eq_single (x - a)]
      · simp only [sub_add_cancel, ↓reduceIte]; rw [mul_comm]; exact hexp_conj (x - a)
      · intro z _ hz; have hne : x ≠ z + a := fun h => hz (eq_sub_of_add_eq h.symm); simp [hne]
      · intro hz; exact absurd (Finset.mem_univ (x - a)) hz
    · simp only [hxy, ↓reduceIte]; refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hxz : x = z + a
      · simp [show y ≠ z + a from fun h => hxy (hxz.trans h.symm)]
      · simp [hxz]

/-- **Exact Weyl–Heisenberg Matrix Twirl Identity (`weylTwirl_matrix_identity`):**
For any `0 < d` and any matrix `M : Matrix (Fin d) (Fin d) ℂ`, uniform conjugation over the
`d^2` Weyl–Heisenberg unitaries yields `(M.trace / d) • I_d`. -/
theorem weylTwirl_matrix_identity (d : Nat) (hd : 0 < d) (M : Matrix (Fin d) (Fin d) ℂ) :
    letI : NeZero d := ⟨hd.ne'⟩
    ((1 / ((d : ℂ) ^ 2)) • ∑ a : Fin d, ∑ b : Fin d,
      weylOp d a b * M * (weylOp d a b)ᴴ) = (M.trace / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  let _inst : NeZero d := ⟨hd.ne'⟩; have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  ext x y
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    weylOp, Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
  have hterm : ∀ (a b : Fin d), (∑ z₂ : Fin d, (∑ z₁ : Fin d, (if x = z₁ + a then Complex.exp
          (2 * Real.pi * Complex.I * ((b.val * z₁.val : ℕ) : ℂ) / (d : ℂ)) else 0) * M z₁ z₂) *
        star (if y = z₂ + a then Complex.exp
          (2 * Real.pi * Complex.I * ((b.val * z₂.val : ℕ) : ℂ) / (d : ℂ)) else 0)) =
      Complex.exp (2 * Real.pi * Complex.I *
        ((b.val : ℂ) * (((x - a).val : ℂ) - ((y - a).val : ℂ))) / (d : ℂ)) * M (x - a) (y - a) := fun a b => by
    rw [Finset.sum_eq_single (y - a)]
    · rw [Finset.sum_eq_single (x - a)]
      · simp only [sub_add_cancel, ↓reduceIte]; rw [Complex.star_def, ← Complex.exp_conj]
        have harg : starRingEnd ℂ (2 * Real.pi * Complex.I * ((b.val * (y - a).val : ℕ) : ℂ) / (d : ℂ)) =
            -(2 * Real.pi * Complex.I * ((b.val * (y - a).val : ℕ) : ℂ) / (d : ℂ)) := by
          simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]; ring
        rw [harg, mul_right_comm, ← Complex.exp_add]; congr 2; push_cast; ring
      · intro z₁ _ hz1; simp [show x ≠ z₁ + a from fun h => hz1 (eq_sub_of_add_eq h.symm)]
      · intro hz; exact absurd (Finset.mem_univ (x - a)) hz
    · intro z₂ _ hz2; simp [show y ≠ z₂ + a from fun h => hz2 (eq_sub_of_add_eq h.symm)]
    · intro hz; exact absurd (Finset.mem_univ (y - a)) hz
  simp_rw [hterm]
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, ↓reduceIte, mul_zero, zero_div, Complex.exp_zero, one_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hbij : ∑ a : Fin d, M (x - a) (x - a) = M.trace := by
      simpa [Matrix.trace] using Equiv.sum_comp (Equiv.subLeft x) (fun t => M t t)
    rw [← Finset.mul_sum, hbij]; field_simp [hd_ne]
  · simp only [hxy, ↓reduceIte, mul_zero]
    have hsum_a : ∀ a : Fin d, ∑ b : Fin d, Complex.exp (2 * Real.pi * Complex.I *
          ((b.val : ℂ) * (((x - a).val : ℂ) - ((y - a).val : ℂ))) / (d : ℂ)) * M (x - a) (y - a) = 0 := fun a => by
      rw [← Finset.sum_mul]
      let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((x - a).val : ℂ) - ((y - a).val : ℂ)) / (d : ℂ))
      have hζ_pow : ∀ b : Fin d, Complex.exp (2 * Real.pi * Complex.I *
          ((b.val : ℂ) * (((x - a).val : ℂ) - ((y - a).val : ℂ))) / (d : ℂ)) = ζ ^ b.val := fun b => by
        dsimp only [ζ]; rw [← Complex.exp_nat_mul]; congr 1; ring
      have hζ_d : ζ ^ d = 1 := by
        dsimp only [ζ]; rw [← Complex.exp_nat_mul]
        have harg : (d : ℂ) * (2 * Real.pi * Complex.I * (((x - a).val : ℂ) - ((y - a).val : ℂ)) / (d : ℂ)) =
            (((x - a).val : ℤ) - ((y - a).val : ℤ) : ℤ) * (2 * Real.pi * Complex.I) := by
          field_simp [hd_ne]; push_cast; ring
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      have hζ_ne1 : ζ ≠ 1 := by
        intro h1; rw [Complex.exp_eq_one_iff] at h1; obtain ⟨k, hk⟩ := h1
        have hdiff_ne : ((x - a).val : ℤ) - ((y - a).val : ℤ) ≠ 0 := fun h0 =>
          hxy (by simpa using congrArg (· + a) (Fin.ext (by omega) : x - a = y - a))
        have hlt : |((x - a).val : ℤ) - ((y - a).val : ℤ)| < (d : ℤ) := by
          have hx := (x - a).isLt; have hy := (y - a).isLt; exact abs_lt.mpr ⟨by omega, by omega⟩
        have hk_mul : 2 * Real.pi * Complex.I * (((x - a).val : ℂ) - ((y - a).val : ℂ)) =
            (k : ℂ) * (2 * Real.pi * Complex.I) * (d : ℂ) := by
          calc 2 * Real.pi * Complex.I * (((x - a).val : ℂ) - ((y - a).val : ℂ))
              = (2 * Real.pi * Complex.I * (((x - a).val : ℂ) - ((y - a).val : ℂ)) / (d : ℂ)) * (d : ℂ) := by
                  field_simp [hd_ne]
            _ = (k : ℂ) * (2 * Real.pi * Complex.I) * (d : ℂ) := congrArg (· * (d : ℂ)) hk
        have hdiv_re : 2 * Real.pi * (((x - a).val : ℝ) - ((y - a).val : ℝ)) = (k : ℝ) * (2 * Real.pi) * (d : ℝ) := by
          simpa [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.I_im,
            Complex.I_re] using congrArg Complex.im hk_mul
        have hpi : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
        have hz : ((x - a).val : ℤ) - ((y - a).val : ℤ) = k * (d : ℤ) := by
          exact_mod_cast (show ((x - a).val : ℝ) - ((y - a).val : ℝ) = (k : ℝ) * (d : ℝ) by
            field_simp [hpi] at hdiv_re ⊢; linarith)
        exact hdiff_ne (Int.eq_zero_of_abs_lt_dvd ⟨k, by linarith⟩ hlt)
      rcases mul_eq_zero.mp (by rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k) d, geom_sum_mul, hζ_d, sub_self] :
          (∑ b : Fin d, ζ ^ b.val) * (ζ - 1) = 0) with hs | h1
      · simp_rw [hζ_pow]; rw [hs, zero_mul]
      · exact absurd (sub_eq_zero.mp h1) hζ_ne1
    simp_rw [hsum_a, Finset.sum_const_zero, mul_zero]

/-- **Exact Weyl–Heisenberg Twirl Identity (`weylTwirl_identity`):**
For any `0 < d` and any density matrix `ρ : DensityMat (Fin d)`, uniform conjugation over the
`d^2` Weyl–Heisenberg unitaries produces the maximally mixed state `I_d / d`. -/
theorem weylTwirl_identity (d : Nat) (hd : 0 < d) (ρ : DensityMat (Fin d)) :
    letI : NeZero d := ⟨hd.ne'⟩
    ((1 / ((d : ℂ) ^ 2)) • ∑ a : Fin d, ∑ b : Fin d,
      weylOp d a b * ρ.mat * (weylOp d a b)ᴴ) = (maxMixedDensity (Fin d)).mat := by
  have hm := weylTwirl_matrix_identity d hd ρ.mat
  rw [ρ.trace_one] at hm
  convert hm using 1
  simp [maxMixedDensity]

/-! ## Section 3: Eigenbasis Transport, MOE, Holevo Capacity, & Entanglement of Formation -/

/-- Transport a density matrix across a bijection `e : α ≃ β`. -/
noncomputable def densityEquiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (ρ : DensityMat α) : DensityMat β where
  mat := Matrix.of fun b₁ b₂ => ρ.mat (e.symm b₁) (e.symm b₂)
  psd := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · ext b₁ b₂
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
      exact congrFun (congrFun ρ.psd.isHermitian.eq (e.symm b₁)) (e.symm b₂)
    · let y : α → ℂ := fun a => x (e a)
      have heq : star x ⬝ᵥ ((Matrix.of fun b₁ b₂ => ρ.mat (e.symm b₁) (e.symm b₂)) *ᵥ x) =
          star y ⬝ᵥ (ρ.mat *ᵥ y) := by
        unfold dotProduct Matrix.mulVec
        calc ∑ b₁ : β, star (x b₁) * ∑ b₂ : β, (Matrix.of fun c₁ c₂ => ρ.mat (e.symm c₁) (e.symm c₂)) b₁ b₂ * x b₂
            = ∑ b₁ : β, ∑ b₂ : β, star (y (e.symm b₁)) * (ρ.mat (e.symm b₁) (e.symm b₂) * y (e.symm b₂)) := by
                refine Finset.sum_congr rfl fun b₁ _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b₂ _ => by simp [y]
          _ = ∑ b₁ : β, ∑ a₂ : α, star (y (e.symm b₁)) * (ρ.mat (e.symm b₁) a₂ * y a₂) :=
                Finset.sum_congr rfl fun b₁ _ =>
                  Equiv.sum_comp e.symm (fun a₂ => star (y (e.symm b₁)) * (ρ.mat (e.symm b₁) a₂ * y a₂))
          _ = ∑ a₁ : α, ∑ a₂ : α, star (y a₁) * (ρ.mat a₁ a₂ * y a₂) :=
                Equiv.sum_comp e.symm (fun a₁ => ∑ a₂ : α, star (y a₁) * (ρ.mat a₁ a₂ * y a₂))
          _ = ∑ a₁ : α, star (y a₁) * ∑ a₂ : α, ρ.mat a₁ a₂ * y a₂ :=
                Finset.sum_congr rfl fun a₁ _ => (Finset.mul_sum _ _ _).symm
      rw [heq]
      exact ρ.psd.dotProduct_mulVec_nonneg y
  trace_one := by
    have ht : (Matrix.of fun b₁ b₂ => ρ.mat (e.symm b₁) (e.symm b₂)).trace = ρ.mat.trace := by
      simpa [Matrix.trace] using Equiv.sum_comp e.symm (fun a => ρ.mat a a)
    rw [ht, ρ.trace_one]

/-- Transporting a density matrix across an equivalence `e : α ≃ β` preserves `vnEntropy`. -/
theorem vnEntropy_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (ρ : DensityMat α) : vnEntropy (densityEquiv e ρ) = vnEntropy ρ := by
  let hA := ρ.psd.isHermitian
  let v : α → β → ℂ := fun i b => hermEigVec hA i (e.symm b)
  refine vnEntropy_eq_of_ortho_eigensystem (densityEquiv e ρ) v hA.eigenvalues ?_ ?_ ?_
  · intro i j
    unfold dotProduct v
    simp only [Pi.star_apply]
    rw [Equiv.sum_comp e.symm (fun a => star (hermEigVec hA i a) * hermEigVec hA j a)]
    exact hermEigVec_orthonormal hA i j
  · intro b₁ b₂
    rw [hermEigVec_complete hA (e.symm b₁) (e.symm b₂)]
    by_cases h : b₁ = b₂
    · subst h; simp
    · have hne : e.symm b₁ ≠ e.symm b₂ := fun hs => h (e.symm.injective hs)
      simp [h, hne]
  · intro i
    ext b
    simp only [Matrix.mulVec, dotProduct, densityEquiv, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul, v]
    rw [Equiv.sum_comp e.symm (fun a => ρ.mat (e.symm b) a * hermEigVec hA i a)]
    exact congrFun (herm_mulVec_eigVec hA i) (e.symm b)

/-- Standard unit vector `|a₀⟩` on a nonempty finite index type `α`. -/
def stdUnitVec {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) : α → ℂ :=
  fun a => if a = a₀ then 1 else 0

/-- `stdUnitVec a₀` has unit `ℓ₂`-norm. -/
theorem stdUnitVec_unit {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) :
    IsUnitState (stdUnitVec a₀) := by
  unfold IsUnitState stateNormSq stdUnitVec
  rw [Finset.sum_eq_single a₀]
  · simp
  · intro a _ ha; simp [ha]
  · intro ha; exact absurd (Finset.mem_univ a₀) ha

/-- Unit pure-state input type `PureInput α`. -/
abbrev PureInput (α : Type*) [Fintype α] := { ψ : α → ℂ // IsUnitState ψ }

/-- Any nonempty finite Hilbert space admits a unit pure input. -/
instance PureInput.instNonempty {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] :
    Nonempty (PureInput α) :=
  ⟨⟨stdUnitVec (Classical.arbitrary α), stdUnitVec_unit _⟩⟩

/-- Minimum output von Neumann entropy `S_min(Φ) := inf_{|ψ⟩} S(Φ(|ψ⟩⟨ψ|))`. -/
noncomputable def minOutputEntropy {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] (Φ : KrausChannel α β γ) : ℝ :=
  ⨅ (x : PureInput α), vnEntropy (Φ.apply (pureDensity x.1 x.2))

/-- Minimum output entropy is nonnegative. -/
theorem minOutputEntropy_nonneg {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Nonempty α] (Φ : KrausChannel α β γ) :
    0 ≤ minOutputEntropy Φ :=
  le_ciInf fun x => vnEntropy_nonneg (Φ.apply (pureDensity x.1 x.2))

/-- `minOutputEntropy Φ` is bounded above by the entropy on any pure input `ψ`. -/
theorem minOutputEntropy_le_pure {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (Φ : KrausChannel α β γ) (ψ : α → ℂ) (hψ : IsUnitState ψ) :
    minOutputEntropy Φ ≤ vnEntropy (Φ.apply (pureDensity ψ hψ)) := by
  have hbdd : BddBelow (Set.range fun x : PureInput α => vnEntropy (Φ.apply (pureDensity x.1 x.2))) :=
    ⟨0, fun _ ⟨x, hx⟩ => hx ▸ vnEntropy_nonneg _⟩
  exact ciInf_le hbdd ⟨ψ, hψ⟩

/-- Concavity extension: `minOutputEntropy Φ ≤ S(Φ(ρ))` for EVERY mixed input `ρ`. -/
theorem minOutputEntropy_le_density {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (Φ : KrausChannel α β γ) (ρ : DensityMat α) :
    minOutputEntropy Φ ≤ vnEntropy (Φ.apply ρ) := by
  have hne : Nonempty α := densityMat_nonempty ρ
  let n := Fintype.card α
  let e : α ≃ Fin n := Fintype.equivFin α
  let hA := ρ.psd.isHermitian
  let w : ProbDist n :=
    { val := fun r => hA.eigenvalues (e.symm r)
      nonneg := fun r => density_eigenvalues_nonneg ρ (e.symm r)
      sum_one := by
        rw [Equiv.sum_comp e.symm (fun a => hA.eigenvalues a)]
        exact density_eigenvalues_sum_one ρ }
  let states : Fin n → DensityMat α := fun r =>
    pureDensity (hermEigVec hA (e.symm r)) (hermEigVec_unit hA (e.symm r))
  have hρ_mix : ρ = mixDensity w states := by
    apply densityMat_ext; ext a b
    simp only [mixDensity, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, states, pureDensity,
      Matrix.of_apply, w]
    have hcomp := Equiv.sum_comp e.symm (fun i =>
      (hA.eigenvalues i : ℂ) * (hermEigVec hA i a * star (hermEigVec hA i b)))
    change ρ.mat a b = ∑ r : Fin n, (hA.eigenvalues (e.symm r) : ℂ) *
      (hermEigVec hA (e.symm r) a * star (hermEigVec hA (e.symm r) b))
    rw [hcomp, herm_eq_spectral_sum hA a b]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hΦ_eq : Φ.apply ρ = mixDensity w (fun r => Φ.apply (states r)) :=
    densityMat_ext (by rw [hρ_mix, Φ.apply_mix])
  have hconc := vnEntropy_concave w (fun r => Φ.apply (states r))
  have hlb : ∑ r : Fin n, w.val r * minOutputEntropy Φ ≤
      ∑ r : Fin n, w.val r * vnEntropy (Φ.apply (states r)) :=
    Finset.sum_le_sum fun r _ =>
      mul_le_mul_of_nonneg_left (minOutputEntropy_le_pure Φ _ _) (w.nonneg r)
  have hw1 : ∑ r : Fin n, w.val r * minOutputEntropy Φ = minOutputEntropy Φ := by
    rw [← Finset.sum_mul, w.sum_one, one_mul]
  rw [hΦ_eq]; linarith

/-- Minimum output entropy is bounded above by `log |β|`. -/
theorem minOutputEntropy_le_log_card {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Nonempty α] [Nonempty β]
    (Φ : KrausChannel α β γ) :
    minOutputEntropy Φ ≤ Real.log (Fintype.card β : ℝ) :=
  (minOutputEntropy_le_pure Φ (stdUnitVec (Classical.arbitrary α)) (stdUnitVec_unit _)).trans
    (vnEntropy_le_log_card _)

/-- Minimum output entropy is subadditive under tensor products:
`S_min(Φ₁ ⊗ Φ₂) ≤ S_min(Φ₁) + S_min(Φ₂)`. -/
theorem minOutputEntropy_subadd {α₁ β₁ γ₁ α₂ β₂ γ₂ : Type*}
    [Fintype α₁] [Fintype β₁] [Fintype γ₁] [Fintype α₂] [Fintype β₂] [Fintype γ₂]
    [DecidableEq α₁] [DecidableEq β₁] [DecidableEq γ₁]
    [DecidableEq α₂] [DecidableEq β₂] [DecidableEq γ₂]
    [Nonempty α₁] [Nonempty α₂]
    (Φ₁ : KrausChannel α₁ β₁ γ₁) (Φ₂ : KrausChannel α₂ β₂ γ₂) :
    minOutputEntropy (Φ₁.tensor Φ₂) ≤ minOutputEntropy Φ₁ + minOutputEntropy Φ₂ := by
  have h1 : ∀ (x₁ : PureInput α₁) (x₂ : PureInput α₂),
      minOutputEntropy (Φ₁.tensor Φ₂) ≤
        vnEntropy (Φ₁.apply (pureDensity x₁.1 x₁.2)) +
          vnEntropy (Φ₂.apply (pureDensity x₂.1 x₂.2)) := by
    intro ⟨ψ₁, hψ₁⟩ ⟨ψ₂, hψ₂⟩
    let ψ : α₁ × α₂ → ℂ := fun (a₁, a₂) => ψ₁ a₁ * ψ₂ a₂
    have hψ : IsUnitState ψ := by
      unfold IsUnitState stateNormSq ψ
      rw [Fintype.sum_prod_type]
      have hfac : (∑ x : α₁, ∑ y : α₂, Complex.normSq (ψ₁ x * ψ₂ y)) =
          (∑ x : α₁, Complex.normSq (ψ₁ x)) * ∑ y : α₂, Complex.normSq (ψ₂ y) := by
        simp_rw [Complex.normSq_mul]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      have hu1 : ∑ x : α₁, Complex.normSq (ψ₁ x) = 1 := hψ₁
      have hu2 : ∑ y : α₂, Complex.normSq (ψ₂ y) = 1 := hψ₂
      rw [hfac, hu1, hu2, mul_one]
    have hp : pureDensity ψ hψ = tensorDensity (pureDensity ψ₁ hψ₁) (pureDensity ψ₂ hψ₂) := by
      apply densityMat_ext; ext ⟨a₁, a₂⟩ ⟨a₁', a₂'⟩
      simp only [pureDensity, tensorDensity, Matrix.kroneckerMap, Matrix.of_apply, ψ, map_mul]
      ring
    have he : (Φ₁.tensor Φ₂).apply (pureDensity ψ hψ) =
        tensorDensity (Φ₁.apply (pureDensity ψ₁ hψ₁)) (Φ₂.apply (pureDensity ψ₂ hψ₂)) :=
      densityMat_ext (by rw [hp, Φ₁.tensor_apply_tensor])
    exact (minOutputEntropy_le_pure (Φ₁.tensor Φ₂) ψ hψ).trans (by rw [he, vnEntropy_tensor])
  have h2 : ∀ (x₁ : PureInput α₁),
      minOutputEntropy (Φ₁.tensor Φ₂) - vnEntropy (Φ₁.apply (pureDensity x₁.1 x₁.2)) ≤
        minOutputEntropy Φ₂ :=
    fun x₁ => le_ciInf fun x₂ => sub_le_iff_le_add'.mpr (h1 x₁ x₂)
  have h3 : minOutputEntropy (Φ₁.tensor Φ₂) - minOutputEntropy Φ₂ ≤ minOutputEntropy Φ₁ :=
    le_ciInf fun x₁ => sub_le_iff_le_add.mpr (by linarith [h2 x₁])
  linarith

/-- Product of two finite probability distributions via `finProdFinEquiv`. -/
def prodProbDist {m n : Nat} (w₁ : ProbDist m) (w₂ : ProbDist n) : ProbDist (m * n) where
  val := fun r => w₁.val (finProdFinEquiv.symm r).1 * w₂.val (finProdFinEquiv.symm r).2
  nonneg := fun r => mul_nonneg (w₁.nonneg _) (w₂.nonneg _)
  sum_one := by
    rw [Equiv.sum_comp finProdFinEquiv.symm (fun q => w₁.val q.1 * w₂.val q.2), Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, w₂.sum_one, mul_one, w₁.sum_one]

/-- Left-marginal weighted sum over a `prodProbDist`. -/
theorem sum_prodProbDist_left {m n : Nat} (w₁ : ProbDist m) (w₂ : ProbDist n) (f : Fin m → ℝ) :
    ∑ r : Fin (m * n), (prodProbDist w₁ w₂).val r * f (finProdFinEquiv.symm r).1 =
      ∑ x : Fin m, w₁.val x * f x := by
  dsimp only [prodProbDist]
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun q => (w₁.val q.1 * w₂.val q.2) * f q.1), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  calc ∑ y : Fin n, w₁.val x * w₂.val y * f x = (w₁.val x * f x) * ∑ y : Fin n, w₂.val y := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
    _ = w₁.val x * f x := by rw [w₂.sum_one, mul_one]

/-- Right-marginal weighted sum over a `prodProbDist`. -/
theorem sum_prodProbDist_right {m n : Nat} (w₁ : ProbDist m) (w₂ : ProbDist n) (g : Fin n → ℝ) :
    ∑ r : Fin (m * n), (prodProbDist w₁ w₂).val r * g (finProdFinEquiv.symm r).2 =
      ∑ y : Fin n, w₂.val y * g y := by
  dsimp only [prodProbDist]
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun q => (w₁.val q.1 * w₂.val q.2) * g q.2),
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  calc ∑ x : Fin m, w₁.val x * w₂.val y * g y = (w₂.val y * g y) * ∑ x : Fin m, w₁.val x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    _ = w₂.val y * g y := by rw [w₁.sum_one, mul_one]

/-- Finite ensemble `{w_r, ρ_r}` of input states for Holevo capacity. -/
structure ChannelEnsemble (α : Type*) [Fintype α] [DecidableEq α] where
  size : Nat
  size_pos : 0 < size
  w : ProbDist size
  states : Fin size → DensityMat α

/-- Any nonempty finite space admits a trivial 1-state ensemble. -/
instance ChannelEnsemble.instNonempty {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] :
    Nonempty (ChannelEnsemble α) :=
  ⟨⟨1, Nat.one_pos, { val := fun _ => 1, nonneg := fun _ => zero_le_one, sum_one := by simp },
    fun _ => maxMixedDensity α⟩⟩

/-- Holevo `χ`-quantity of a channel `Φ` on an ensemble `e`:
`χ(Φ; e) := S(Φ(∑_r w_r ρ_r)) - ∑_r w_r S(Φ(ρ_r))`. -/
noncomputable def holevoQuantity {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (Φ : KrausChannel α β γ) (e : ChannelEnsemble α) : ℝ :=
  vnEntropy (Φ.apply (mixDensity e.w e.states)) -
    ∑ r : Fin e.size, e.w.val r * vnEntropy (Φ.apply (e.states r))

/-- Nonnegativity of `holevoQuantity` by concavity of von Neumann entropy. -/
theorem holevoQuantity_nonneg {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (Φ : KrausChannel α β γ) (e : ChannelEnsemble α) :
    0 ≤ holevoQuantity Φ e := by
  unfold holevoQuantity
  have heq : Φ.apply (mixDensity e.w e.states) =
      mixDensity e.w (fun r => Φ.apply (e.states r)) :=
    densityMat_ext (Φ.apply_mix e.w e.states)
  rw [heq]
  linarith [vnEntropy_concave e.w (fun r => Φ.apply (e.states r))]

/-- Uniform output upper bound `χ(Φ; e) ≤ log |β|`. -/
theorem holevoQuantity_le_log_card {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Nonempty β]
    (Φ : KrausChannel α β γ) (e : ChannelEnsemble α) :
    holevoQuantity Φ e ≤ Real.log (Fintype.card β : ℝ) := by
  unfold holevoQuantity
  have h1 := vnEntropy_le_log_card (Φ.apply (mixDensity e.w e.states))
  have h2 : 0 ≤ ∑ r : Fin e.size, e.w.val r * vnEntropy (Φ.apply (e.states r)) :=
    Finset.sum_nonneg fun r _ =>
      mul_nonneg (e.w.nonneg r) (vnEntropy_nonneg (Φ.apply (e.states r)))
  linarith

/-- Holevo (1-shot) capacity `χ(Φ) := sup_e χ(Φ; e)` of a CPTP channel `Φ`. -/
noncomputable def holevoCapacity {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] (Φ : KrausChannel α β γ) : ℝ :=
  ⨆ (e : ChannelEnsemble α), holevoQuantity Φ e

/-- Output space of any Kraus channel on a nonempty input space is nonempty. -/
theorem KrausChannel.nonempty_out {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Nonempty α]
    (Φ : KrausChannel α β γ) : Nonempty β := by
  by_contra h
  rw [not_nonempty_iff] at h
  let a := Classical.arbitrary α
  have hc := congrFun (congrFun Φ.complete a) a
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, ↓reduceIte] at hc
  have h0 : (∑ i : γ, ∑ x : β, (Φ.K i)ᴴ a x * Φ.K i x a) = 0 := by simp
  rw [h0] at hc
  exact zero_ne_one hc

/-- Helper `BddAbove` for `holevoQuantity Φ`. -/
theorem holevoQuantity_bddAbove {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Nonempty α]
    (Φ : KrausChannel α β γ) :
    BddAbove (Set.range (holevoQuantity Φ)) := by
  have : Nonempty β := Φ.nonempty_out
  exact ⟨Real.log (Fintype.card β : ℝ), fun _ ⟨e, he⟩ => he ▸ holevoQuantity_le_log_card Φ e⟩

/-- Every ensemble's Holevo quantity is bounded above by `holevoCapacity Φ`. -/
theorem le_holevoCapacity {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Nonempty α]
    (Φ : KrausChannel α β γ) (e : ChannelEnsemble α) :
    holevoQuantity Φ e ≤ holevoCapacity Φ :=
  le_ciSup (holevoQuantity_bddAbove Φ) e

/-- Upper-bound introduction for `holevoCapacity Φ`. -/
theorem holevoCapacity_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Nonempty α]
    (Φ : KrausChannel α β γ) {B : ℝ} (hB : ∀ e : ChannelEnsemble α, holevoQuantity Φ e ≤ B) :
    holevoCapacity Φ ≤ B :=
  ciSup_le hB

/-- Holevo capacity is nonnegative (`0 ≤ χ(Φ)`). -/
theorem holevoCapacity_nonneg {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Nonempty α]
    (Φ : KrausChannel α β γ) : 0 ≤ holevoCapacity Φ :=
  (holevoQuantity_nonneg Φ (Classical.arbitrary _)).trans (le_holevoCapacity Φ _)

/-- Superadditivity of Holevo capacity: `χ(Φ₁) + χ(Φ₂) ≤ χ(Φ₁ ⊗ Φ₂)`. -/
theorem holevoCapacity_superadd {α₁ β₁ γ₁ α₂ β₂ γ₂ : Type*}
    [Fintype α₁] [Fintype β₁] [Fintype γ₁] [Fintype α₂] [Fintype β₂] [Fintype γ₂]
    [DecidableEq α₁] [DecidableEq β₁] [DecidableEq γ₁]
    [DecidableEq α₂] [DecidableEq β₂] [DecidableEq γ₂]
    [Nonempty α₁] [Nonempty α₂]
    (Φ₁ : KrausChannel α₁ β₁ γ₁) (Φ₂ : KrausChannel α₂ β₂ γ₂) :
    holevoCapacity Φ₁ + holevoCapacity Φ₂ ≤ holevoCapacity (Φ₁.tensor Φ₂) := by
  have h1 : ∀ (e₁ : ChannelEnsemble α₁) (e₂ : ChannelEnsemble α₂),
      holevoQuantity Φ₁ e₁ + holevoQuantity Φ₂ e₂ ≤ holevoCapacity (Φ₁.tensor Φ₂) := fun e₁ e₂ => by
    let eqv := finProdFinEquiv (m := e₁.size) (n := e₂.size)
    let e : ChannelEnsemble (α₁ × α₂) :=
      { size := e₁.size * e₂.size, size_pos := Nat.mul_pos e₁.size_pos e₂.size_pos, w := prodProbDist e₁.w e₂.w
        states := fun r => tensorDensity (e₁.states (eqv.symm r).1) (e₂.states (eqv.symm r).2) }
    have hmix_eq : (Φ₁.tensor Φ₂).apply (mixDensity e.w e.states) =
        tensorDensity (Φ₁.apply (mixDensity e₁.w e₁.states)) (Φ₂.apply (mixDensity e₂.w e₂.states)) := by
      have hin : mixDensity e.w e.states =
          tensorDensity (mixDensity e₁.w e₁.states) (mixDensity e₂.w e₂.states) := by
        apply densityMat_ext; ext ⟨a₁, a₂⟩ ⟨a₁', a₂'⟩
        simp only [mixDensity, tensorDensity, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.kroneckerMap, Matrix.of_apply, e, prodProbDist]
        rw [Equiv.sum_comp eqv.symm (fun q => ((e₁.w.val q.1 * e₂.w.val q.2 : ℝ) : ℂ) *
            ((e₁.states q.1).mat a₁ a₁' * (e₂.states q.2).mat a₂ a₂')), Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r₁ _ => ?_; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r₂ _ => by push_cast; ring
      rw [hin]; exact densityMat_ext (Φ₁.tensor_apply_tensor Φ₂ _ _)
    have havg_eq : (∑ r : Fin e.size, e.w.val r * vnEntropy ((Φ₁.tensor Φ₂).apply (e.states r))) =
        (∑ r₁ : Fin e₁.size, e₁.w.val r₁ * vnEntropy (Φ₁.apply (e₁.states r₁))) +
          (∑ r₂ : Fin e₂.size, e₂.w.val r₂ * vnEntropy (Φ₂.apply (e₂.states r₂))) := by
      have hterm : ∀ r : Fin e.size, vnEntropy ((Φ₁.tensor Φ₂).apply (e.states r)) =
            vnEntropy (Φ₁.apply (e₁.states (eqv.symm r).1)) +
              vnEntropy (Φ₂.apply (e₂.states (eqv.symm r).2)) :=
        fun r => by rw [densityMat_ext (Φ₁.tensor_apply_tensor Φ₂ _ _), vnEntropy_tensor]
      simp_rw [hterm, mul_add, Finset.sum_add_distrib]
      rw [sum_prodProbDist_left e₁.w e₂.w (fun x => vnEntropy (Φ₁.apply (e₁.states x))),
        sum_prodProbDist_right e₁.w e₂.w (fun y => vnEntropy (Φ₂.apply (e₂.states y)))]
    have hq_eq : holevoQuantity (Φ₁.tensor Φ₂) e = holevoQuantity Φ₁ e₁ + holevoQuantity Φ₂ e₂ := by
      unfold holevoQuantity; rw [hmix_eq, vnEntropy_tensor, havg_eq]; ring
    exact hq_eq ▸ le_holevoCapacity (Φ₁.tensor Φ₂) e
  have h2 : ∀ e₁ : ChannelEnsemble α₁, holevoQuantity Φ₁ e₁ ≤ holevoCapacity (Φ₁.tensor Φ₂) - holevoCapacity Φ₂ :=
    fun e₁ => le_sub_iff_add_le.mpr (add_le_of_le_sub_left (holevoCapacity_le Φ₂ fun e₂ =>
      le_sub_iff_add_le'.mpr (h1 e₁ e₂)))
  exact le_sub_iff_add_le.mp (holevoCapacity_le Φ₁ h2)

/-- Pure-state convex decomposition `{w_r, |ψ_r⟩⟨ψ_r|}` of a bipartite density matrix `ρ`. -/
structure PureDecomp {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (ρ : DensityMat (α × β)) where
  -- Number of pure components.
  size : Nat
  -- Strict positivity of decomposition size.
  size_pos : 0 < size
  -- Probability distribution over components.
  w : ProbDist size
  -- Component state vectors on `α × β`.
  vecs : Fin size → (α × β → ℂ)
  -- Unit normalization of every component vector.
  unit : ∀ r, IsUnitState (vecs r)
  -- Convex mixture identity `ρ = ∑ w_r |ψ_r⟩⟨ψ_r|`.
  eq_mix : ρ.mat = (mixDensity w (fun r => pureDensity (vecs r) (unit r))).mat

/-- Every bipartite density matrix admits a pure decomposition (its spectral decomposition). -/
instance PureDecomp.instNonempty {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (ρ : DensityMat (α × β)) :
    Nonempty (PureDecomp ρ) := by
  have : Nonempty (α × β) := densityMat_nonempty ρ
  let n := Fintype.card (α × β)
  let e : (α × β) ≃ Fin n := Fintype.equivFin (α × β)
  let hA := ρ.psd.isHermitian
  exact ⟨⟨n, Fintype.card_pos,
    { val := fun r => hA.eigenvalues (e.symm r)
      nonneg := fun r => density_eigenvalues_nonneg ρ (e.symm r)
      sum_one := by
        rw [Equiv.sum_comp e.symm (fun p => hA.eigenvalues p)]
        exact density_eigenvalues_sum_one ρ },
    fun r => hermEigVec hA (e.symm r),
    fun r => hermEigVec_unit hA (e.symm r),
    by
      ext x y
      simp only [mixDensity, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pureDensity,
        Matrix.of_apply]
      have hcomp := Equiv.sum_comp e.symm (fun i =>
        (hA.eigenvalues i : ℂ) * (hermEigVec hA i x * star (hermEigVec hA i y)))
      change ρ.mat x y = ∑ c : Fin n, (hA.eigenvalues (e.symm c) : ℂ) *
        (hermEigVec hA (e.symm c) x * star (hermEigVec hA (e.symm c) y))
      rw [hcomp, herm_eq_spectral_sum hA x y]
      refine Finset.sum_congr rfl fun i _ => by ring⟩⟩

/-- Average entanglement `∑_r w_r S(Tr_B |ψ_r⟩⟨ψ_r|)` of a pure decomposition. -/
noncomputable def avgEntanglement {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {ρ : DensityMat (α × β)} (d : PureDecomp ρ) : ℝ :=
  ∑ r : Fin d.size, d.w.val r * vnEntropy (partialTraceRight (pureDensity (d.vecs r) (d.unit r)))

/-- Average entanglement of any pure decomposition is nonnegative. -/
theorem avgEntanglement_nonneg {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {ρ : DensityMat (α × β)} (d : PureDecomp ρ) :
    0 ≤ avgEntanglement d :=
  Finset.sum_nonneg fun r _ =>
    mul_nonneg (d.w.nonneg r) (vnEntropy_nonneg _)

/-- Entanglement of Formation `E_F(ρ) := inf_{d : PureDecomp ρ} ∑ w_r S(Tr_B |ψ_r⟩⟨ψ_r|)`. -/
noncomputable def entanglementOfFormation {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (ρ : DensityMat (α × β)) : ℝ :=
  ⨅ (d : PureDecomp ρ), avgEntanglement d

/-- `E_F(ρ)` is nonnegative. -/
theorem entanglementOfFormation_nonneg {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (ρ : DensityMat (α × β)) :
    0 ≤ entanglementOfFormation ρ :=
  le_ciInf fun d => avgEntanglement_nonneg d

/-- `E_F(ρ)` is bounded above by the average entanglement of any pure decomposition. -/
theorem entanglementOfFormation_le_avg {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {ρ : DensityMat (α × β)} (d : PureDecomp ρ) :
    entanglementOfFormation ρ ≤ avgEntanglement d :=
  ciInf_le ⟨0, fun _ ⟨d', hd'⟩ => hd' ▸ avgEntanglement_nonneg d'⟩ d

/-- Lower-bound introduction for `entanglementOfFormation ρ`. -/
theorem le_entanglementOfFormation {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {ρ : DensityMat (α × β)} {L : ℝ}
    (hL : ∀ d : PureDecomp ρ, L ≤ avgEntanglement d) :
    L ≤ entanglementOfFormation ρ :=
  le_ciInf hL

/-- `E_F` is bounded above by the marginal entropy `S(ρ_A)`. -/
theorem entanglementOfFormation_le_marginalA {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (ρ : DensityMat (α × β)) :
    entanglementOfFormation ρ ≤ vnEntropy (partialTraceRight ρ) := by
  let d : PureDecomp ρ := Classical.arbitrary _
  have htr : partialTraceRight ρ =
      mixDensity d.w (fun r => partialTraceRight (pureDensity (d.vecs r) (d.unit r))) := by
    apply densityMat_ext; ext a₁ a₂
    simp only [partialTraceRight, Matrix.of_apply, mixDensity, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    have hmix : ∀ b : β, ρ.mat (a₁, b) (a₂, b) =
        ∑ r : Fin d.size, (d.w.val r : ℂ) * (pureDensity (d.vecs r) (d.unit r)).mat (a₁, b) (a₂, b) :=
      fun b => by
        simpa only [mixDensity, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
          congrFun (congrFun d.eq_mix (a₁, b)) (a₂, b)
    simp_rw [hmix]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
  exact (entanglementOfFormation_le_avg d).trans (htr ▸ vnEntropy_concave d.w _)

/-- Coordinate equivalence swapping middle factors `(α₁ × β₁) × (α₂ × β₂) ≃ (α₁ × α₂) × (β₁ × β₂)`. -/
def swapMidEquiv (α₁ β₁ α₂ β₂ : Type*) : (α₁ × β₁) × (α₂ × β₂) ≃ (α₁ × α₂) × (β₁ × β₂) where
  toFun := fun ((a₁, b₁), (a₂, b₂)) => ((a₁, a₂), (b₁, b₂))
  invFun := fun ((a₁, a₂), (b₁, b₂)) => ((a₁, b₁), (a₂, b₂))
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl

/-- Tensor product of two bipartite states arranged on `(α₁ × α₂) × (β₁ × β₂)`. -/
noncomputable def bipartiteTensor {α₁ β₁ α₂ β₂ : Type*}
    [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
    [DecidableEq α₁] [DecidableEq β₁] [DecidableEq α₂] [DecidableEq β₂]
    (ρ₁ : DensityMat (α₁ × β₁)) (ρ₂ : DensityMat (α₂ × β₂)) :
    DensityMat ((α₁ × α₂) × (β₁ × β₂)) :=
  densityEquiv (swapMidEquiv α₁ β₁ α₂ β₂) (tensorDensity ρ₁ ρ₂)

/-- `A₁ B₁` marginal of a 4-party state `ρ : DensityMat ((α₁ × α₂) × (β₁ × β₂))`. -/
noncomputable def marginal13 {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq β₁] [DecidableEq β₂]
    (ρ : DensityMat ((α₁ × α₂) × (β₁ × β₂))) : DensityMat (α₁ × β₁) :=
  partialTraceRight (densityEquiv (swapMidEquiv α₁ β₁ α₂ β₂).symm ρ)

/-- `A₂ B₂` marginal of a 4-party state `ρ : DensityMat ((α₁ × α₂) × (β₁ × β₂))`. -/
noncomputable def marginal24 {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq β₁] [DecidableEq β₂]
    (ρ : DensityMat ((α₁ × α₂) × (β₁ × β₂))) : DensityMat (α₂ × β₂) :=
  partialTraceLeft (densityEquiv (swapMidEquiv α₁ β₁ α₂ β₂).symm ρ)

/-- `marginal13 (bipartiteTensor ρ₁ ρ₂) = ρ₁`. -/
theorem marginal13_bipartiteTensor {α₁ β₁ α₂ β₂ : Type*}
    [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
    [DecidableEq α₁] [DecidableEq β₁] [DecidableEq α₂] [DecidableEq β₂]
    (ρ₁ : DensityMat (α₁ × β₁)) (ρ₂ : DensityMat (α₂ × β₂)) :
    marginal13 (bipartiteTensor ρ₁ ρ₂) = ρ₁ := by
  apply densityMat_ext; ext p₁ p₂
  simp only [marginal13, bipartiteTensor, partialTraceRight, densityEquiv, tensorDensity,
    Matrix.of_apply, Matrix.kroneckerMap, Equiv.symm_symm, Equiv.symm_apply_apply, swapMidEquiv]
  rw [← Finset.mul_sum]
  have htr : ∑ b : α₂ × β₂, ρ₂.mat b b = 1 := ρ₂.trace_one
  rw [htr, mul_one]

/-- `marginal24 (bipartiteTensor ρ₁ ρ₂) = ρ₂`. -/
theorem marginal24_bipartiteTensor {α₁ β₁ α₂ β₂ : Type*}
    [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
    [DecidableEq α₁] [DecidableEq β₁] [DecidableEq α₂] [DecidableEq β₂]
    (ρ₁ : DensityMat (α₁ × β₁)) (ρ₂ : DensityMat (α₂ × β₂)) :
    marginal24 (bipartiteTensor ρ₁ ρ₂) = ρ₂ := by
  apply densityMat_ext; ext q₁ q₂
  simp only [marginal24, bipartiteTensor, partialTraceLeft, densityEquiv, tensorDensity,
    Matrix.of_apply, Matrix.kroneckerMap, Equiv.symm_symm, Equiv.symm_apply_apply, swapMidEquiv]
  rw [← Finset.sum_mul]
  have htr : ∑ a : α₁ × β₁, ρ₁.mat a a = 1 := ρ₁.trace_one
  rw [htr, one_mul]

/-- Subadditivity of Entanglement of Formation: `E_F(ρ₁ ⊗ ρ₂) ≤ E_F(ρ₁) + E_F(ρ₂)`. -/
theorem entanglementOfFormation_subadd {α₁ β₁ α₂ β₂ : Type*}
    [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
    [DecidableEq α₁] [DecidableEq β₁] [DecidableEq α₂] [DecidableEq β₂]
    (ρ₁ : DensityMat (α₁ × β₁)) (ρ₂ : DensityMat (α₂ × β₂)) :
    entanglementOfFormation (bipartiteTensor ρ₁ ρ₂) ≤
      entanglementOfFormation ρ₁ + entanglementOfFormation ρ₂ := by
  have h1 : ∀ (d₁ : PureDecomp ρ₁) (d₂ : PureDecomp ρ₂),
      entanglementOfFormation (bipartiteTensor ρ₁ ρ₂) ≤ avgEntanglement d₁ + avgEntanglement d₂ := fun d₁ d₂ => by
    let eqv := finProdFinEquiv (m := d₁.size) (n := d₂.size)
    let vecs : Fin (d₁.size * d₂.size) → ((α₁ × α₂) × (β₁ × β₂) → ℂ) := fun r ((a₁, a₂), (b₁, b₂)) =>
      d₁.vecs (eqv.symm r).1 (a₁, b₁) * d₂.vecs (eqv.symm r).2 (a₂, b₂)
    have hunit : ∀ r, IsUnitState (vecs r) := fun r => by
      unfold IsUnitState stateNormSq vecs; rw [Fintype.sum_prod_type]
      have hswap : (∑ x : α₁ × α₂, ∑ y : β₁ × β₂, Complex.normSq
            (d₁.vecs (eqv.symm r).1 (x.1, y.1) * d₂.vecs (eqv.symm r).2 (x.2, y.2))) =
          (∑ x : α₁ × β₁, Complex.normSq (d₁.vecs (eqv.symm r).1 x)) *
            (∑ y : α₂ × β₂, Complex.normSq (d₂.vecs (eqv.symm r).2 y)) := by
        simp_rw [Fintype.sum_prod_type, Complex.normSq_mul]; rw [Finset.sum_mul]
        calc ∑ a₁ : α₁, ∑ a₂ : α₂, ∑ b₁ : β₁, ∑ b₂ : β₂, _
            = ∑ a₁ : α₁, ∑ b₁ : β₁, ∑ a₂ : α₂, ∑ b₂ : β₂, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      have hu1 : IsUnitState (d₁.vecs (eqv.symm r).1) := d₁.unit _
      have hu2 : IsUnitState (d₂.vecs (eqv.symm r).2) := d₂.unit _
      unfold IsUnitState stateNormSq at hu1 hu2; rw [hswap, hu1, hu2, mul_one]
    let d : PureDecomp (bipartiteTensor ρ₁ ρ₂) :=
      { size := d₁.size * d₂.size, size_pos := Nat.mul_pos d₁.size_pos d₂.size_pos,
        w := prodProbDist d₁.w d₂.w, vecs := vecs, unit := hunit,
        eq_mix := by
          ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩
          simp only [bipartiteTensor, densityEquiv, tensorDensity, swapMidEquiv, Matrix.of_apply,
            Matrix.kroneckerMap, Equiv.coe_fn_symm_mk, mixDensity, Matrix.sum_apply, Matrix.smul_apply,
            smul_eq_mul, pureDensity, prodProbDist]
          rw [d₁.eq_mix, d₂.eq_mix]; simp only [mixDensity, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
            pureDensity, Matrix.of_apply]
          change (∑ r₁, (d₁.w.val r₁ : ℂ) * (d₁.vecs r₁ (a₁, b₁) * star (d₁.vecs r₁ (a₁', b₁')))) *
              (∑ r₂, (d₂.w.val r₂ : ℂ) * (d₂.vecs r₂ (a₂, b₂) * star (d₂.vecs r₂ (a₂', b₂')))) =
            ∑ r, ((d₁.w.val (eqv.symm r).1 * d₂.w.val (eqv.symm r).2 : ℝ) : ℂ) *
              (vecs r ((a₁, a₂), (b₁, b₂)) * star (vecs r ((a₁', a₂'), (b₁', b₂'))))
          rw [← Equiv.sum_comp eqv (fun r => ((d₁.w.val (eqv.symm r).1 * d₂.w.val (eqv.symm r).2 : ℝ) : ℂ) *
              (vecs r ((a₁, a₂), (b₁, b₂)) * star (vecs r ((a₁', a₂'), (b₁', b₂'))))),
            Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by simp only [vecs, Equiv.symm_apply_apply, star_mul]; push_cast; ring }
    have havg : avgEntanglement d = avgEntanglement d₁ + avgEntanglement d₂ := by
      unfold avgEntanglement
      have hterm : ∀ r : Fin d.size, vnEntropy (partialTraceRight (pureDensity (d.vecs r) (d.unit r))) =
          vnEntropy (partialTraceRight (pureDensity (d₁.vecs (eqv.symm r).1) (d₁.unit (eqv.symm r).1))) +
          vnEntropy (partialTraceRight (pureDensity (d₂.vecs (eqv.symm r).2) (d₂.unit (eqv.symm r).2))) := fun r => by
        have hmat : partialTraceRight (pureDensity (d.vecs r) (d.unit r)) = tensorDensity
            (partialTraceRight (pureDensity (d₁.vecs (eqv.symm r).1) (d₁.unit (eqv.symm r).1)))
            (partialTraceRight (pureDensity (d₂.vecs (eqv.symm r).2) (d₂.unit (eqv.symm r).2))) := by
          apply densityMat_ext; ext ⟨a₁, a₂⟩ ⟨a₁', a₂'⟩
          simp only [partialTraceRight, pureDensity, tensorDensity, Matrix.of_apply,
            Matrix.kroneckerMap, d, vecs, Fintype.sum_prod_type, map_mul]
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hmat, vnEntropy_tensor]
      simp_rw [hterm, mul_add, Finset.sum_add_distrib]
      dsimp only [d]
      rw [sum_prodProbDist_left d₁.w d₂.w
          (fun x => vnEntropy (partialTraceRight (pureDensity (d₁.vecs x) (d₁.unit x)))),
        sum_prodProbDist_right d₁.w d₂.w
          (fun y => vnEntropy (partialTraceRight (pureDensity (d₂.vecs y) (d₂.unit y))))]
    exact (entanglementOfFormation_le_avg d).trans havg.le
  have h2 : ∀ d₁ : PureDecomp ρ₁, entanglementOfFormation (bipartiteTensor ρ₁ ρ₂) - avgEntanglement d₁ ≤
      entanglementOfFormation ρ₂ := fun d₁ => le_ciInf fun d₂ => sub_le_iff_le_add'.mpr (h1 d₁ d₂)
  have h3 : entanglementOfFormation (bipartiteTensor ρ₁ ρ₂) - entanglementOfFormation ρ₂ ≤
      entanglementOfFormation ρ₁ := le_ciInf fun d₁ => sub_le_iff_le_add.mpr (by linarith [h2 d₁])
  linarith

/-! ## Section 4: Shor (2004) Global Existential Additivity Equivalence -/

/-- Global additivity of minimum output von Neumann entropy `S_min` across all finite-dimensional
CPTP channels. -/
def GlobalMOEAdditivity : Prop :=
  ∀ {α₁ β₁ γ₁ α₂ β₂ γ₂ : Type} [Fintype α₁] [Fintype β₁] [Fintype γ₁]
    [Fintype α₂] [Fintype β₂] [Fintype γ₂] [DecidableEq α₁] [DecidableEq β₁] [DecidableEq γ₁]
    [DecidableEq α₂] [DecidableEq β₂] [DecidableEq γ₂] [Nonempty α₁] [Nonempty α₂]
    (Φ₁ : KrausChannel α₁ β₁ γ₁) (Φ₂ : KrausChannel α₂ β₂ γ₂),
    minOutputEntropy (Φ₁.tensor Φ₂) = minOutputEntropy Φ₁ + minOutputEntropy Φ₂

/-- Global additivity of Holevo capacity `χ` across all finite-dimensional CPTP channels. -/
def GlobalHolevoAdditivity : Prop :=
  ∀ {α₁ β₁ γ₁ α₂ β₂ γ₂ : Type} [Fintype α₁] [Fintype β₁] [Fintype γ₁]
    [Fintype α₂] [Fintype β₂] [Fintype γ₂] [DecidableEq α₁] [DecidableEq β₁] [DecidableEq γ₁]
    [DecidableEq α₂] [DecidableEq β₂] [DecidableEq γ₂] [Nonempty α₁] [Nonempty α₂]
    (Φ₁ : KrausChannel α₁ β₁ γ₁) (Φ₂ : KrausChannel α₂ β₂ γ₂),
    holevoCapacity (Φ₁.tensor Φ₂) = holevoCapacity Φ₁ + holevoCapacity Φ₂

/-- Global additivity of entanglement of formation `E_F` across all finite bipartite states. -/
def GlobalEFAdditivity : Prop :=
  ∀ {α₁ β₁ α₂ β₂ : Type} [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
    [DecidableEq α₁] [DecidableEq β₁] [DecidableEq α₂] [DecidableEq β₂]
    (ρ₁ : DensityMat (α₁ × β₁)) (ρ₂ : DensityMat (α₂ × β₂)),
    entanglementOfFormation (bipartiteTensor ρ₁ ρ₂) =
      entanglementOfFormation ρ₁ + entanglementOfFormation ρ₂

/-- Global strong superadditivity of entanglement of formation `E_F` across all 4-party states. -/
def GlobalEFStrongSuperadditivity : Prop :=
  ∀ {α₁ α₂ β₁ β₂ : Type} [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq β₁] [DecidableEq β₂]
    (ρ : DensityMat ((α₁ × α₂) × (β₁ × β₂))),
    entanglementOfFormation (marginal13 ρ) + entanglementOfFormation (marginal24 ρ) ≤
      entanglementOfFormation ρ

/-- **Shor (2004), Step 1 (Unconditional):** Strong superadditivity of `E_F` implies global
additivity of `E_F`. -/
theorem shor04_ef_strong_superadd_implies_ef_additivity :
    GlobalEFStrongSuperadditivity → GlobalEFAdditivity := by
  intro hSS α₁ β₁ α₂ β₂ _ _ _ _ _ _ _ _ ρ₁ ρ₂
  have hle := entanglementOfFormation_subadd ρ₁ ρ₂
  have hge := hSS (bipartiteTensor ρ₁ ρ₂)
  rw [marginal13_bipartiteTensor, marginal24_bipartiteTensor] at hge
  exact le_antisymm hle hge

/-- Real inner-product self-norm equals `stateNormSq`: `Re (star z ⬝ᵥ z) = stateNormSq z`. -/
theorem dotProduct_re_eq_stateNormSq {δ : Type*} [Fintype δ] (z : δ → ℂ) :
    (star z ⬝ᵥ z).re = stateNormSq z := by
  unfold dotProduct stateNormSq
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

/-- Isometric Stinespring lift `V ρ Vᴴ` of an input state `ρ` onto `β × ε`. -/
noncomputable def stinespringLift {α β ε : Type*} [Fintype α] [Fintype β] [Fintype ε]
    [DecidableEq α] [DecidableEq β] [DecidableEq ε]
    (S : StinespringRep α β ε) (ρ : DensityMat α) : DensityMat (β × ε) where
  mat := S.V * ρ.mat * S.Vᴴ
  psd := ρ.psd.mul_mul_conjTranspose_same S.V
  trace_one := by
    rw [Matrix.trace_mul_cycle, S.isometry, Matrix.one_mul, ρ.trace_one]

/-- Pure-state Stinespring lift: `V |ψ⟩⟨ψ| Vᴴ = |Vψ⟩⟨Vψ|`. -/
theorem stinespringLift_pure {α β ε : Type*} [Fintype α] [Fintype β] [Fintype ε]
    [DecidableEq α] [DecidableEq β] [DecidableEq ε]
    (S : StinespringRep α β ε) (ψ : α → ℂ) (hψ : IsUnitState ψ) (hSψ : IsUnitState (S.V *ᵥ ψ)) :
    (stinespringLift S (pureDensity ψ hψ)).mat = (pureDensity (S.V *ᵥ ψ) hSψ).mat := by
  ext x₁ x₂
  simp only [stinespringLift, pureDensity, Matrix.of_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a₂ _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [map_mul]; simp only [Complex.star_def]; ring

/-- Marginal `13` of a tensor Stinespring lift `(V₁ ⊗ V₂) ρ (V₁ ⊗ V₂)ᴴ` equals `V₁ (Tr₂ ρ) V₁ᴴ`. -/
theorem stinespringLift_marginal13 {α₁ β₁ ε₁ α₂ β₂ ε₂ : Type*}
    [Fintype α₁] [Fintype β₁] [Fintype ε₁] [Fintype α₂] [Fintype β₂] [Fintype ε₂]
    [DecidableEq α₁] [DecidableEq β₁] [DecidableEq ε₁]
    [DecidableEq α₂] [DecidableEq β₂] [DecidableEq ε₂]
    (S₁ : StinespringRep α₁ β₁ ε₁) (S₂ : StinespringRep α₂ β₂ ε₂)
    (ρ : DensityMat (α₁ × α₂)) :
    marginal13 (stinespringLift (S₁.tensor S₂) ρ) = stinespringLift S₁ (partialTraceRight ρ) := by
  apply densityMat_ext; ext ⟨b₁, e₁⟩ ⟨b₁', e₁'⟩
  simp only [marginal13, partialTraceRight, densityEquiv, stinespringLift, StinespringRep.tensor,
    Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Equiv.symm_symm, swapMidEquiv, Equiv.coe_fn_mk]
  have hiso : ∀ a₂ a₂' : α₂,
      (∑ p : β₂ × ε₂, star (S₂.V p a₂') * S₂.V p a₂) = if a₂' = a₂ then 1 else 0 := fun a₂ a₂' => by
    have h := congrFun (congrFun S₂.isometry a₂') a₂
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  have h1 : ∀ (p : β₂ × ε₂) (x₂ : α₁ × α₂), (∑ x₁ : α₁ × α₂, (S₁.V (b₁, e₁) x₁.1 * S₂.V p x₁.2) * ρ.mat x₁ x₂) *
        star (S₁.V (b₁', e₁') x₂.1 * S₂.V p x₂.2) =
      ∑ x₁ : α₁ × α₂, (S₁.V (b₁, e₁) x₁.1 * ρ.mat x₁ x₂ * star (S₁.V (b₁', e₁') x₂.1)) *
        (star (S₂.V p x₂.2) * S₂.V p x₁.2) := fun p x₂ => by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x₁ _ => by rw [star_mul]; ring
  change (∑ p : β₂ × ε₂, ∑ x₂ : α₁ × α₂, (∑ x₁ : α₁ × α₂, (S₁.V (b₁, e₁) x₁.1 * S₂.V p x₁.2) * ρ.mat x₁ x₂) *
      star (S₁.V (b₁', e₁') x₂.1 * S₂.V p x₂.2)) = _
  simp_rw [h1]; rw [Finset.sum_comm]
  have hcoll : (∑ x₂ : α₁ × α₂, ∑ p : β₂ × ε₂, ∑ x₁ : α₁ × α₂,
        (S₁.V (b₁, e₁) x₁.1 * ρ.mat x₁ x₂ * star (S₁.V (b₁', e₁') x₂.1)) * (star (S₂.V p x₂.2) * S₂.V p x₁.2)) =
      ∑ x₂ : α₁ × α₂, ∑ x₁ : α₁ × α₂, (S₁.V (b₁, e₁) x₁.1 * ρ.mat x₁ x₂ * star (S₁.V (b₁', e₁') x₂.1)) *
        (if x₂.2 = x₁.2 then 1 else 0) :=
    Finset.sum_congr rfl fun x₂ _ => by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x₁ _ => by rw [← Finset.mul_sum, hiso x₁.2 x₂.2]
  rw [hcoll]; simp only [Fintype.sum_prod_type]
  calc ∑ a₁' : α₁, ∑ a₂' : α₂, ∑ a₁ : α₁, ∑ a₂ : α₂,
        (S₁.V (b₁, e₁) a₁ * ρ.mat (a₁, a₂) (a₁', a₂') * star (S₁.V (b₁', e₁') a₁')) * (if a₂' = a₂ then 1 else 0)
      = ∑ a₁' : α₁, ∑ a₂' : α₂, ∑ a₁ : α₁, S₁.V (b₁, e₁) a₁ * ρ.mat (a₁, a₂') (a₁', a₂') *
          star (S₁.V (b₁', e₁') a₁') := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by simp
    _ = _ := by
          refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.mul_sum, Finset.sum_mul]

/-- Marginal `24` of a tensor Stinespring lift `(V₁ ⊗ V₂) ρ (V₁ ⊗ V₂)ᴴ` equals `V₂ (Tr₁ ρ) V₂ᴴ`. -/
theorem stinespringLift_marginal24 {α₁ β₁ ε₁ α₂ β₂ ε₂ : Type*}
    [Fintype α₁] [Fintype β₁] [Fintype ε₁] [Fintype α₂] [Fintype β₂] [Fintype ε₂]
    [DecidableEq α₁] [DecidableEq β₁] [DecidableEq ε₁]
    [DecidableEq α₂] [DecidableEq β₂] [DecidableEq ε₂]
    (S₁ : StinespringRep α₁ β₁ ε₁) (S₂ : StinespringRep α₂ β₂ ε₂)
    (ρ : DensityMat (α₁ × α₂)) :
    marginal24 (stinespringLift (S₁.tensor S₂) ρ) = stinespringLift S₂ (partialTraceLeft ρ) := by
  apply densityMat_ext; ext ⟨b₂, e₂⟩ ⟨b₂', e₂'⟩
  simp only [marginal24, partialTraceLeft, densityEquiv, stinespringLift, StinespringRep.tensor,
    Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Equiv.symm_symm, swapMidEquiv, Equiv.coe_fn_mk]
  have hiso : ∀ a₁ a₁' : α₁,
      (∑ p : β₁ × ε₁, star (S₁.V p a₁') * S₁.V p a₁) = if a₁' = a₁ then 1 else 0 := fun a₁ a₁' => by
    have h := congrFun (congrFun S₁.isometry a₁') a₁
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  have h1 : ∀ (p : β₁ × ε₁) (x₂ : α₁ × α₂), (∑ x₁ : α₁ × α₂, (S₁.V p x₁.1 * S₂.V (b₂, e₂) x₁.2) * ρ.mat x₁ x₂) *
        star (S₁.V p x₂.1 * S₂.V (b₂', e₂') x₂.2) =
      ∑ x₁ : α₁ × α₂, (S₂.V (b₂, e₂) x₁.2 * ρ.mat x₁ x₂ * star (S₂.V (b₂', e₂') x₂.2)) *
        (star (S₁.V p x₂.1) * S₁.V p x₁.1) := fun p x₂ => by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x₁ _ => by rw [star_mul]; ring
  change (∑ p : β₁ × ε₁, ∑ x₂ : α₁ × α₂, (∑ x₁ : α₁ × α₂, (S₁.V p x₁.1 * S₂.V (b₂, e₂) x₁.2) * ρ.mat x₁ x₂) *
      star (S₁.V p x₂.1 * S₂.V (b₂', e₂') x₂.2)) = _
  simp_rw [h1]; rw [Finset.sum_comm]
  have hcoll : (∑ x₂ : α₁ × α₂, ∑ p : β₁ × ε₁, ∑ x₁ : α₁ × α₂,
        (S₂.V (b₂, e₂) x₁.2 * ρ.mat x₁ x₂ * star (S₂.V (b₂', e₂') x₂.2)) * (star (S₁.V p x₂.1) * S₁.V p x₁.1)) =
      ∑ x₂ : α₁ × α₂, ∑ x₁ : α₁ × α₂, (S₂.V (b₂, e₂) x₁.2 * ρ.mat x₁ x₂ * star (S₂.V (b₂', e₂') x₂.2)) *
        (if x₂.1 = x₁.1 then 1 else 0) :=
    Finset.sum_congr rfl fun x₂ _ => by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x₁ _ => by rw [← Finset.mul_sum, hiso x₁.1 x₂.1]
  rw [hcoll]; simp only [Fintype.sum_prod_type]
  calc ∑ a₁' : α₁, ∑ a₂' : α₂, ∑ a₁ : α₁, ∑ a₂ : α₂,
        (S₂.V (b₂, e₂) a₂ * ρ.mat (a₁, a₂) (a₁', a₂') * star (S₂.V (b₂', e₂') a₂')) * (if a₁' = a₁ then 1 else 0)
      = ∑ a₁' : α₁, ∑ a₂' : α₂, ∑ a₂ : α₂, S₂.V (b₂, e₂) a₂ * ρ.mat (a₁', a₂) (a₁', a₂') *
          star (S₂.V (b₂', e₂') a₂') := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by simp
    _ = _ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]

/-- Isometric Stinespring lift `V ρ Vᴴ` onto `β × ε` gives `Φ.apply ρ` upon tracing `ε`. -/
theorem partialTraceRight_stinespringLift {α β ε : Type*} [Fintype α] [Fintype β] [Fintype ε]
    [DecidableEq α] [DecidableEq β] [DecidableEq ε]
    (S : StinespringRep α β ε) (ρ : DensityMat α) :
    partialTraceRight (stinespringLift S ρ) = S.toChannel.apply ρ := by
  apply densityMat_ext; ext b₁ b₂
  simp only [partialTraceRight, stinespringLift, KrausChannel.apply, StinespringRep.toChannel,
    Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Left channel marginal commutes with tensor application: `Tr₂ ((Φ₁ ⊗ Φ₂)(ρ)) = Φ₁(Tr₂ ρ)`. -/
theorem partialTraceRight_tensor_apply {α₁ β₁ γ₁ α₂ β₂ γ₂ : Type*}
    [Fintype α₁] [Fintype β₁] [Fintype γ₁] [Fintype α₂] [Fintype β₂] [Fintype γ₂]
    [DecidableEq α₁] [DecidableEq β₁] [DecidableEq γ₁]
    [DecidableEq α₂] [DecidableEq β₂] [DecidableEq γ₂]
    (Φ₁ : KrausChannel α₁ β₁ γ₁) (Φ₂ : KrausChannel α₂ β₂ γ₂) (ρ : DensityMat (α₁ × α₂)) :
    partialTraceRight ((Φ₁.tensor Φ₂).apply ρ) = Φ₁.apply (partialTraceRight ρ) := by
  have hs := congrArg partialTraceRight (stinespringLift_marginal13 Φ₁.toStinespring Φ₂.toStinespring ρ)
  rw [partialTraceRight_stinespringLift] at hs
  have hL : partialTraceRight (marginal13 (stinespringLift (Φ₁.toStinespring.tensor Φ₂.toStinespring) ρ)) =
      partialTraceRight ((Φ₁.tensor Φ₂).apply ρ) := by
    apply densityMat_ext; ext b₁ b₁'
    simp only [partialTraceRight, marginal13, densityEquiv, stinespringLift, StinespringRep.tensor,
      KrausChannel.tensor, KrausChannel.apply, KrausChannel.toStinespring, Matrix.of_apply,
      Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap,
      Equiv.symm_symm, swapMidEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  rw [← hL, hs]; rfl

/-- Right channel marginal commutes with tensor application: `Tr₁ ((Φ₁ ⊗ Φ₂)(ρ)) = Φ₂(Tr₁ ρ)`. -/
theorem partialTraceLeft_tensor_apply {α₁ β₁ γ₁ α₂ β₂ γ₂ : Type*}
    [Fintype α₁] [Fintype β₁] [Fintype γ₁] [Fintype α₂] [Fintype β₂] [Fintype γ₂]
    [DecidableEq α₁] [DecidableEq β₁] [DecidableEq γ₁]
    [DecidableEq α₂] [DecidableEq β₂] [DecidableEq γ₂]
    (Φ₁ : KrausChannel α₁ β₁ γ₁) (Φ₂ : KrausChannel α₂ β₂ γ₂) (ρ : DensityMat (α₁ × α₂)) :
    partialTraceLeft ((Φ₁.tensor Φ₂).apply ρ) = Φ₂.apply (partialTraceLeft ρ) := by
  have hs := congrArg partialTraceRight (stinespringLift_marginal24 Φ₁.toStinespring Φ₂.toStinespring ρ)
  rw [partialTraceRight_stinespringLift] at hs
  have hL : partialTraceRight (marginal24 (stinespringLift (Φ₁.toStinespring.tensor Φ₂.toStinespring) ρ)) =
      partialTraceLeft ((Φ₁.tensor Φ₂).apply ρ) := by
    apply densityMat_ext; ext b₂ b₂'
    simp only [partialTraceRight, partialTraceLeft, marginal24, densityEquiv, stinespringLift,
      StinespringRep.tensor, KrausChannel.tensor, KrausChannel.apply, KrausChannel.toStinespring,
      Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap, Equiv.symm_symm, swapMidEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [← hL, hs]; rfl

/-- Concavity reduction of `holevoQuantity` to an ensemble of pure states. -/
theorem holevoQuantity_pure_reduction {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Nonempty α]
    (Φ : KrausChannel α β γ) (e : ChannelEnsemble α) :
    ∃ (e' : ChannelEnsemble α) (ψs : Fin e'.size → α → ℂ) (hψs : ∀ q, IsUnitState (ψs q)),
      (∀ q, e'.states q = pureDensity (ψs q) (hψs q)) ∧ holevoQuantity Φ e ≤ holevoQuantity Φ e' := by
  let n := Fintype.card α; let fin := Fintype.equivFin α; let eqv := finProdFinEquiv (m := e.size) (n := n)
  let hspec : ∀ r : Fin e.size, (e.states r).mat.IsHermitian := fun r => (e.states r).psd.isHermitian
  let evs : Fin e.size → Fin n → ℝ := fun r k => (hspec r).eigenvalues (fin.symm k)
  let ψk : Fin e.size → Fin n → α → ℂ := fun r k => hermEigVec (hspec r) (fin.symm k)
  have hψk : ∀ r k, IsUnitState (ψk r k) := fun r k => hermEigVec_unit (hspec r) (fin.symm k)
  let ψs : Fin (e.size * n) → α → ℂ := fun q => ψk (eqv.symm q).1 (eqv.symm q).2
  have hψs : ∀ q, IsUnitState (ψs q) := fun q => hψk _ _
  have hev_sum : ∀ r, ∑ k : Fin n, evs r k = 1 := fun r => by
    dsimp only [evs]; rw [Equiv.sum_comp fin.symm (fun a => (hspec r).eigenvalues a)]
    exact density_eigenvalues_sum_one (e.states r)
  let wr : Fin e.size → ProbDist n := fun r =>
    { val := evs r, nonneg := fun k => density_eigenvalues_nonneg _ _, sum_one := hev_sum r }
  let w' : ProbDist (e.size * n) :=
    { val := fun q => e.w.val (eqv.symm q).1 * evs (eqv.symm q).1 (eqv.symm q).2
      nonneg := fun q => mul_nonneg (e.w.nonneg _) (density_eigenvalues_nonneg _ _)
      sum_one := by
        rw [Equiv.sum_comp eqv.symm (fun p : Fin e.size × Fin n => e.w.val p.1 * evs p.1 p.2), Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, hev_sum, mul_one, e.w.sum_one] }
  let e' : ChannelEnsemble α :=
    { size := e.size * n, size_pos := Nat.mul_pos e.size_pos Fintype.card_pos, w := w'
      states := fun q => pureDensity (ψs q) (hψs q) }
  refine ⟨e', ψs, hψs, fun _ => rfl, ?_⟩
  have hspec_decomp : ∀ r : Fin e.size,
      e.states r = mixDensity (wr r) (fun k => pureDensity (ψk r k) (hψk r k)) := fun r => by
    apply densityMat_ext; ext a b
    simp only [mixDensity, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pureDensity, Matrix.of_apply, wr, evs, ψk]
    have hc := Equiv.sum_comp fin.symm (fun i =>
      ((hspec r).eigenvalues i : ℂ) * (hermEigVec (hspec r) i a * star (hermEigVec (hspec r) i b)))
    change (e.states r).mat a b = ∑ k : Fin n, ((hspec r).eigenvalues (fin.symm k) : ℂ) *
      (hermEigVec (hspec r) (fin.symm k) a * star (hermEigVec (hspec r) (fin.symm k) b))
    rw [hc, herm_eq_spectral_sum (hspec r) a b]; exact Finset.sum_congr rfl fun i _ => by ring
  have hmix_eq : mixDensity e'.w e'.states = mixDensity e.w e.states := by
    apply densityMat_ext; ext a b
    simp only [mixDensity, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, e', w', ψs]
    rw [Equiv.sum_comp eqv.symm (fun p : Fin e.size × Fin n =>
      ((e.w.val p.1 * evs p.1 p.2 : ℝ) : ℂ) * (pureDensity (ψk p.1 p.2) (hψk p.1 p.2)).mat a b), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hd := congrFun (congrFun (congrArg DensityMat.mat (hspec_decomp r)) a) b
    simp only [mixDensity, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, wr] at hd
    calc ∑ k : Fin n, ((e.w.val r * evs r k : ℝ) : ℂ) * (pureDensity (ψk r k) (hψk r k)).mat a b
        = (e.w.val r : ℂ) * ∑ k : Fin n, (evs r k : ℂ) * (pureDensity (ψk r k) (hψk r k)).mat a b := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by push_cast; ring
      _ = (e.w.val r : ℂ) * (e.states r).mat a b := by rw [← hd]
  have havg_le : ∑ q : Fin e'.size, e'.w.val q * vnEntropy (Φ.apply (e'.states q)) ≤
      ∑ r : Fin e.size, e.w.val r * vnEntropy (Φ.apply (e.states r)) := by
    simp only [e', w', ψs]
    rw [Equiv.sum_comp eqv.symm (fun p : Fin e.size × Fin n =>
      (e.w.val p.1 * evs p.1 p.2) * vnEntropy (Φ.apply (pureDensity (ψk p.1 p.2) (hψk p.1 p.2)))),
      Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun r _ => ?_
    have hconc : ∑ k : Fin n, evs r k * vnEntropy (Φ.apply (pureDensity (ψk r k) (hψk r k))) ≤
        vnEntropy (Φ.apply (e.states r)) :=
      (densityMat_ext (by rw [hspec_decomp r, Φ.apply_mix]) : Φ.apply (e.states r) =
        mixDensity (wr r) (fun k => Φ.apply (pureDensity (ψk r k) (hψk r k)))) ▸
        vnEntropy_concave (wr r) _
    have hmul : ∑ k : Fin n, e.w.val r * evs r k * vnEntropy (Φ.apply (pureDensity (ψk r k) (hψk r k))) =
        e.w.val r * ∑ k : Fin n, evs r k * vnEntropy (Φ.apply (pureDensity (ψk r k) (hψk r k))) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [hmul]; exact mul_le_mul_of_nonneg_left hconc (e.w.nonneg r)
  unfold holevoQuantity; rw [hmix_eq]; linarith

/-- Stinespring range projection bound: for any dilation `S` (`Φ = S.toChannel`) and `ρ`,
`S(Φ(ρ)) - E_F(V ρ Vᴴ) ≤ χ(Φ)`. -/
theorem stinespring_range_holevo_bound {α β ε : Type*}
    [Fintype α] [Fintype β] [Fintype ε] [DecidableEq α] [DecidableEq β] [DecidableEq ε]
    [Nonempty α] (S : StinespringRep α β ε) (ρ : DensityMat α) :
    vnEntropy (S.toChannel.apply ρ) - entanglementOfFormation (stinespringLift S ρ) ≤
      holevoCapacity S.toChannel := by
  suffices h : ∀ d : PureDecomp (stinespringLift S ρ),
      vnEntropy (S.toChannel.apply ρ) - holevoCapacity S.toChannel ≤ avgEntanglement d by
    linarith [le_entanglementOfFormation h]
  intro d
  have hpyth : ∀ φ : β × ε → ℂ, IsUnitState φ →
      stateNormSq (φ - S.V *ᵥ (S.Vᴴ *ᵥ φ)) + stateNormSq (S.Vᴴ *ᵥ φ) = 1 := fun φ hφ => by
    let u := φ - S.V *ᵥ (S.Vᴴ *ᵥ φ); let w := S.V *ᵥ (S.Vᴴ *ᵥ φ)
    have hiso_norm : star w ⬝ᵥ w = star (S.Vᴴ *ᵥ φ) ⬝ᵥ (S.Vᴴ *ᵥ φ) := by
      dsimp only [w]
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, S.isometry, Matrix.one_mulVec]
    have horth : star w ⬝ᵥ u = 0 := by
      dsimp only [u, w]
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
        S.isometry, Matrix.one_mulVec, sub_self, dotProduct_zero]
    have horth2 : star u ⬝ᵥ w = 0 := by
      have hc : star u ⬝ᵥ w = starRingEnd ℂ (star w ⬝ᵥ u) := by
        unfold dotProduct; rw [map_sum]; exact Finset.sum_congr rfl fun x _ => by
          simp only [Pi.star_apply, map_mul, Complex.star_def, Complex.conj_conj, mul_comm]
      rw [hc, horth, map_zero]
    have hsplit : star φ ⬝ᵥ φ = star u ⬝ᵥ u + star w ⬝ᵥ w := by
      calc star φ ⬝ᵥ φ = star (u + w) ⬝ᵥ (u + w) := by rw [show u + w = φ from sub_add_cancel _ _]
        _ = star u ⬝ᵥ u + star u ⬝ᵥ w + star w ⬝ᵥ u + star w ⬝ᵥ w := by
            rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add]; ring
        _ = star u ⬝ᵥ u + star w ⬝ᵥ w := by rw [horth, horth2, add_zero, add_zero]
    rw [hiso_norm] at hsplit
    have hre := congrArg Complex.re hsplit
    change (star φ ⬝ᵥ φ).re = (star u ⬝ᵥ u).re + (star (S.Vᴴ *ᵥ φ) ⬝ᵥ (S.Vᴴ *ᵥ φ)).re at hre
    rw [dotProduct_re_eq_stateNormSq φ, dotProduct_re_eq_stateNormSq u, dotProduct_re_eq_stateNormSq, hφ] at hre
    exact hre.symm
  have hnorm_avg : ∑ r : Fin d.size, d.w.val r * stateNormSq (S.Vᴴ *ᵥ d.vecs r) = 1 := by
    have htr_vec : ∀ (v : β × ε → ℂ) (hv : IsUnitState v),
        star (S.Vᴴ *ᵥ v) ⬝ᵥ (S.Vᴴ *ᵥ v) = (S.Vᴴ * (pureDensity v hv).mat * S.V).trace := fun v hv => by
      unfold Matrix.mulVec Matrix.trace
      simp only [dotProduct, Pi.star_apply, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, pureDensity, Matrix.of_apply]
      refine Finset.sum_congr rfl fun _ _ => ?_; rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by rw [star_mul, star_star, ← Complex.star_def]; ring
    have htrC : ∑ r : Fin d.size, (d.w.val r : ℂ) * (star (S.Vᴴ *ᵥ d.vecs r) ⬝ᵥ (S.Vᴴ *ᵥ d.vecs r)) = 1 := by
      have hsub : (∑ r : Fin d.size, (d.w.val r : ℂ) * (star (S.Vᴴ *ᵥ d.vecs r) ⬝ᵥ (S.Vᴴ *ᵥ d.vecs r))) =
          ∑ r : Fin d.size, (d.w.val r : ℂ) * (S.Vᴴ * (pureDensity (d.vecs r) (d.unit r)).mat * S.V).trace :=
        Finset.sum_congr rfl fun r _ => by rw [htr_vec (d.vecs r) (d.unit r)]
      have hsum_tr : (∑ r : Fin d.size, (d.w.val r : ℂ) *
            (S.Vᴴ * (pureDensity (d.vecs r) (d.unit r)).mat * S.V).trace) =
          (S.Vᴴ * (stinespringLift S ρ).mat * S.V).trace := by
        rw [d.eq_mix]; simp only [mixDensity, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
      have hred : S.Vᴴ * (stinespringLift S ρ).mat * S.V = ρ.mat := by
        calc S.Vᴴ * (stinespringLift S ρ).mat * S.V = (S.Vᴴ * S.V) * ρ.mat * (S.Vᴴ * S.V) := by
              simp only [stinespringLift, Matrix.mul_assoc]
          _ = ρ.mat := by rw [S.isometry, Matrix.one_mul, Matrix.mul_one]
      rw [hsub, hsum_tr, hred, ρ.trace_one]
    simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.one_re, dotProduct_re_eq_stateNormSq] using congrArg Complex.re htrC
  have hdiff_sum0 : ∑ r : Fin d.size, d.w.val r * stateNormSq (d.vecs r - S.V *ᵥ (S.Vᴴ *ᵥ d.vecs r)) = 0 := by
    have hsum1 : ∑ r : Fin d.size, (d.w.val r * stateNormSq (d.vecs r - S.V *ᵥ (S.Vᴴ *ᵥ d.vecs r)) +
        d.w.val r * stateNormSq (S.Vᴴ *ᵥ d.vecs r)) = 1 := by
      simp_rw [← mul_add, fun r => hpyth (d.vecs r) (d.unit r), mul_one, d.w.sum_one]
    rw [Finset.sum_add_distrib, hnorm_avg] at hsum1; linarith
  have hrange : ∀ r : Fin d.size, d.w.val r ≠ 0 →
      d.vecs r = S.V *ᵥ (S.Vᴴ *ᵥ d.vecs r) ∧ IsUnitState (S.Vᴴ *ᵥ d.vecs r) := fun r hr => by
    have hnn : ∀ j : Fin d.size, 0 ≤ d.w.val j * stateNormSq (d.vecs j - S.V *ᵥ (S.Vᴴ *ᵥ d.vecs j)) := fun j =>
      mul_nonneg (d.w.nonneg j) (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    have hle := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ r)
    have hr_pos : 0 < d.w.val r := lt_of_le_of_ne (d.w.nonneg r) (Ne.symm hr)
    have hns0 : stateNormSq (d.vecs r - S.V *ᵥ (S.Vᴴ *ᵥ d.vecs r)) = 0 := by nlinarith [hnn r]
    have hvec0 : d.vecs r = S.V *ᵥ (S.Vᴴ *ᵥ d.vecs r) := by
      ext x
      have hle2 := Finset.single_le_sum (fun y _ =>
        Complex.normSq_nonneg ((d.vecs r - S.V *ᵥ (S.Vᴴ *ᵥ d.vecs r)) y)) (Finset.mem_univ x)
      have hnn2 := Complex.normSq_nonneg ((d.vecs r - S.V *ᵥ (S.Vᴴ *ᵥ d.vecs r)) x)
      have hx0 : Complex.normSq ((d.vecs r - S.V *ᵥ (S.Vᴴ *ᵥ d.vecs r)) x) = 0 := by
        unfold stateNormSq at hns0; linarith
      exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hx0)
    have hpy := hpyth (d.vecs r) (d.unit r); rw [hns0, zero_add] at hpy; exact ⟨hvec0, hpy⟩
  let αv : Fin d.size → α → ℂ := fun r =>
    if hr : d.w.val r = 0 then stdUnitVec (Classical.arbitrary α) else S.Vᴴ *ᵥ d.vecs r
  have hαv : ∀ r : Fin d.size, IsUnitState (αv r) := fun r => by
    dsimp only [αv]; split_ifs with hr
    · exact stdUnitVec_unit _
    · exact (hrange r hr).2
  let e : ChannelEnsemble α :=
    { size := d.size, size_pos := d.size_pos, w := d.w, states := fun r => pureDensity (αv r) (hαv r) }
  have hmix_ρ : mixDensity e.w e.states = ρ := by
    apply densityMat_ext; ext a₁ a₂
    have hred : ρ.mat = S.Vᴴ * (stinespringLift S ρ).mat * S.V := by
      calc ρ.mat = (S.Vᴴ * S.V) * ρ.mat * (S.Vᴴ * S.V) := by rw [S.isometry, Matrix.one_mul, Matrix.mul_one]
        _ = S.Vᴴ * (stinespringLift S ρ).mat * S.V := by simp only [stinespringLift, Matrix.mul_assoc]
    rw [hred, d.eq_mix]
    simp only [mixDensity, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, e]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : d.w.val r = 0
    · simp [hr]
    · have hαr : αv r = S.Vᴴ *ᵥ d.vecs r := dite_eq_right_iff.mpr fun h => absurd h hr
      congr 1; simp only [pureDensity, Matrix.of_apply, hαr, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.mulVec, dotProduct, map_sum, map_mul, Complex.star_def, Complex.conj_conj]
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => ?_; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
  have havg_eq : avgEntanglement d = ∑ r : Fin e.size, e.w.val r * vnEntropy (S.toChannel.apply (e.states r)) := by
    unfold avgEntanglement; refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : d.w.val r = 0
    · simp [hr, e]
    · congr 2; have hv_eq := (hrange r hr).1
      have hαr : αv r = S.Vᴴ *ᵥ d.vecs r := dite_eq_right_iff.mpr fun h => absurd h hr
      have hpure_mat : (pureDensity (d.vecs r) (d.unit r)).mat =
          (stinespringLift S (pureDensity (αv r) (hαv r))).mat := by
        rw [stinespringLift_pure S (αv r) (hαv r) (by rw [hαr, ← hv_eq]; exact d.unit r)]
        ext x₁ x₂; simp only [pureDensity, Matrix.of_apply, hαr, ← hv_eq]
      rw [congrArg partialTraceRight (densityMat_ext hpure_mat), partialTraceRight_stinespringLift]
  have hq : holevoQuantity S.toChannel e = vnEntropy (S.toChannel.apply ρ) - avgEntanglement d := by
    unfold holevoQuantity; rw [hmix_ρ, havg_eq]
  linarith [le_holevoCapacity S.toChannel e]

/-- **Shor (2004), Step 2 (Unconditional):** Strong superadditivity of `E_F` implies global
additivity of Holevo capacity `χ`. -/
theorem shor04_ef_strong_superadd_implies_holevo_additivity :
    GlobalEFStrongSuperadditivity → GlobalHolevoAdditivity := by
  intro hSS α₁ β₁ γ₁ α₂ β₂ γ₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Φ₁ Φ₂
  refine le_antisymm ?_ (holevoCapacity_superadd Φ₁ Φ₂)
  refine holevoCapacity_le (Φ₁.tensor Φ₂) fun e => ?_
  obtain ⟨e', ψs, hψs, hstates, hle⟩ := holevoQuantity_pure_reduction (Φ₁.tensor Φ₂) e
  let ρbar := mixDensity e'.w e'.states
  let S₁ := Φ₁.toStinespring
  let S₂ := Φ₂.toStinespring
  let S := S₁.tensor S₂
  let σ := stinespringLift S ρbar
  have hsubadd : vnEntropy ((Φ₁.tensor Φ₂).apply ρbar) ≤
      vnEntropy (Φ₁.apply (partialTraceRight ρbar)) +
        vnEntropy (Φ₂.apply (partialTraceLeft ρbar)) := by
    have h1 := vnEntropy_subadd ((Φ₁.tensor Φ₂).apply ρbar)
    rwa [partialTraceRight_tensor_apply, partialTraceLeft_tensor_apply] at h1
  have havg_ef : entanglementOfFormation σ ≤
      ∑ q : Fin e'.size, e'.w.val q * vnEntropy ((Φ₁.tensor Φ₂).apply (e'.states q)) := by
    let vecs : Fin e'.size → ((β₁ × β₂) × (γ₁ × γ₂) → ℂ) := fun q => S.V *ᵥ ψs q
    have hvecs_unit : ∀ q, IsUnitState (vecs q) := fun q => by
      unfold IsUnitState
      have hnorm : star (S.V *ᵥ ψs q) ⬝ᵥ (S.V *ᵥ ψs q) = star (ψs q) ⬝ᵥ ψs q := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, S.isometry,
          Matrix.one_mulVec]
      have hre := congrArg Complex.re hnorm
      rw [dotProduct_re_eq_stateNormSq (S.V *ᵥ ψs q), dotProduct_re_eq_stateNormSq (ψs q)] at hre
      exact hre.trans (hψs q)
    let dσ : PureDecomp σ :=
      { size := e'.size, size_pos := e'.size_pos, w := e'.w, vecs := vecs, unit := hvecs_unit
        eq_mix := by
          ext x₁ x₂
          simp only [σ, stinespringLift, ρbar, mixDensity, Matrix.sum_mul, Matrix.mul_sum,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun q _ => ?_
          congr 1; rw [hstates q]
          exact congrFun (congrFun (stinespringLift_pure S (ψs q) (hψs q) (hvecs_unit q)) x₁) x₂ }
    have havg : avgEntanglement dσ =
        ∑ q : Fin e'.size, e'.w.val q * vnEntropy ((Φ₁.tensor Φ₂).apply (e'.states q)) := by
      unfold avgEntanglement
      refine Finset.sum_congr rfl fun q _ => ?_
      congr 2
      have htr : partialTraceRight (pureDensity (vecs q) (hvecs_unit q)) =
          partialTraceRight (stinespringLift S (pureDensity (ψs q) (hψs q))) :=
        congrArg partialTraceRight
          (densityMat_ext (stinespringLift_pure S (ψs q) (hψs q) (hvecs_unit q)).symm)
      rw [htr, partialTraceRight_stinespringLift, hstates q]; rfl
    exact havg ▸ entanglementOfFormation_le_avg dσ
  have hss := hSS σ
  rw [stinespringLift_marginal13 S₁ S₂ ρbar, stinespringLift_marginal24 S₁ S₂ ρbar] at hss
  have hb1 : vnEntropy (Φ₁.apply (partialTraceRight ρbar)) -
      entanglementOfFormation (stinespringLift S₁ (partialTraceRight ρbar)) ≤
      holevoCapacity Φ₁ := by
    have h := stinespring_range_holevo_bound S₁ (partialTraceRight ρbar)
    rwa [densityMat_ext (Φ₁.toStinespring_toChannel_eq (partialTraceRight ρbar))] at h
  have hb2 : vnEntropy (Φ₂.apply (partialTraceLeft ρbar)) -
      entanglementOfFormation (stinespringLift S₂ (partialTraceLeft ρbar)) ≤
      holevoCapacity Φ₂ := by
    have h := stinespring_range_holevo_bound S₂ (partialTraceLeft ρbar)
    rwa [densityMat_ext (Φ₂.toStinespring_toChannel_eq (partialTraceLeft ρbar))] at h
  have hq' : holevoQuantity (Φ₁.tensor Φ₂) e' =
      vnEntropy ((Φ₁.tensor Φ₂).apply ρbar) -
        ∑ q : Fin e'.size, e'.w.val q * vnEntropy ((Φ₁.tensor Φ₂).apply (e'.states q)) := rfl
  linarith

/-- **Shor (2004) Projection Slice `P_c` (`a ↦ (a, c)`):** selects block `c : γ` from `α × γ`. -/
def projSlice {α γ : Type*} [DecidableEq α] [DecidableEq γ] (c : γ) : Matrix α (α × γ) ℂ :=
  Matrix.of fun a (a', c') => if a = a' ∧ c' = c then 1 else 0

private theorem projSlice_mul_conjTranspose {α γ : Type*} [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] (c c' : γ) :
    projSlice (α := α) c * (projSlice (α := α) c')ᴴ = if c = c' then 1 else 0 := by
  ext a₁ a₂; simp only [projSlice, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type]
  by_cases hc : c = c'
  · subst hc; simp only [↓reduceIte, Matrix.one_apply]
    rw [Finset.sum_eq_single a₁]
    · rw [Finset.sum_eq_single c]
      · by_cases ha : a₁ = a₂ <;> simp [ha, eq_comm]
      · intro d _ hd; simp [hd]
      · intro h; exact absurd (Finset.mem_univ c) h
    · intro x _ hx; exact Finset.sum_eq_zero fun _ _ => by simp [hx.symm]
    · intro h; exact absurd (Finset.mem_univ a₁) h
  · simp only [hc, ↓reduceIte, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun d _ => by
      by_cases hdc : d = c
      · subst hdc; simp [hc]
      · simp [hdc]

private theorem sum_projSlice_conjTranspose_mul {α γ : Type*} [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] :
    ∑ c : γ, (projSlice (α := α) c)ᴴ * projSlice c = 1 := by
  ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
  simp only [projSlice, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single c₁]
  · rw [Finset.sum_eq_single a₁]
    · by_cases h1 : a₁ = a₂ <;> by_cases h2 : c₁ = c₂ <;> simp [h1, h2, Prod.ext_iff, eq_comm]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ a₁) h
  · intro c _ hc; exact Finset.sum_eq_zero fun _ _ => by simp [hc.symm]
  · intro h; exact absurd (Finset.mem_univ c₁) h

/-- Discrete Weyl–Heisenberg unitary `W_{a,b}` transported along `eβ : β ≃ Fin d`. -/
noncomputable def weylOpOn {β : Type*} {d : Nat} [NeZero d] (eβ : β ≃ Fin d) (a b : Fin d) :
    Matrix β β ℂ := (weylOp d a b).submatrix eβ eβ

private theorem submatrix_mul_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : β ≃ α) (A B : Matrix α α ℂ) :
    A.submatrix e e * B.submatrix e e = (A * B).submatrix e e := by
  ext x y; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e fun z => A (e x) z * B z (e y)

/-- Every transported Weyl–Heisenberg operator `weylOpOn eβ a b` is unitary. -/
theorem weylOpOn_unitary {β : Type*} [Fintype β] [DecidableEq β] {d : Nat} [NeZero d]
    (eβ : β ≃ Fin d) (a b : Fin d) :
    (weylOpOn eβ a b)ᴴ * weylOpOn eβ a b = 1 ∧ weylOpOn eβ a b * (weylOpOn eβ a b)ᴴ = 1 := by
  have hu := weylOp_unitary d a b
  have h1 : ((1 : Matrix (Fin d) (Fin d) ℂ).submatrix eβ eβ : Matrix β β ℂ) = 1 := by
    ext x y; simp [Matrix.one_apply]
  have hconj : (weylOpOn eβ a b)ᴴ = ((weylOp d a b)ᴴ).submatrix eβ eβ := rfl
  refine ⟨?_, ?_⟩ <;> rw [hconj, weylOpOn, submatrix_mul_equiv] <;> simp [hu.1, hu.2, h1]

/-- Transported Weyl twirl identity on `Matrix β β ℂ`. -/
theorem weylTwirlOn_matrix_identity {β : Type*} [Fintype β] [DecidableEq β] {d : Nat}
    (eβ : β ≃ Fin d) (hd : 0 < d) (M : Matrix β β ℂ) :
    letI : NeZero d := ⟨hd.ne'⟩
    ((1 / ((d : ℂ) ^ 2)) • ∑ c : Fin d × Fin d,
      weylOpOn eβ c.1 c.2 * M * (weylOpOn eβ c.1 c.2)ᴴ) =
    (M.trace / (d : ℂ)) • (1 : Matrix β β ℂ) := by
  let _inst : NeZero d := ⟨hd.ne'⟩
  let M0 : Matrix (Fin d) (Fin d) ℂ := M.submatrix eβ.symm eβ.symm
  have hM : M = M0.submatrix eβ eβ := by ext x y; simp [M0, Matrix.submatrix_apply]
  have htr : M0.trace = M.trace := by
    simp only [Matrix.trace, Matrix.diag, M0, Matrix.submatrix_apply]
    exact Equiv.sum_comp eβ.symm fun x => M x x
  have htw := congrArg (fun X : Matrix (Fin d) (Fin d) ℂ => X.submatrix eβ eβ)
    (weylTwirl_matrix_identity d hd M0)
  rw [htr] at htw; ext x y
  have hxy := congrFun (congrFun htw x) y
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.submatrix_apply, Matrix.one_apply,
    eβ.apply_eq_iff_eq, smul_eq_mul] at hxy ⊢
  rw [← hxy, Fintype.sum_prod_type]; congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hsub : weylOpOn eβ a b * M * (weylOpOn eβ a b)ᴴ =
      (weylOp d a b * M0 * (weylOp d a b)ᴴ).submatrix eβ eβ := by
    rw [hM, show (weylOpOn eβ a b)ᴴ = ((weylOp d a b)ᴴ).submatrix eβ eβ from rfl,
      weylOpOn, submatrix_mul_equiv, submatrix_mul_equiv]
  exact congrFun (congrFun hsub x) y

private theorem weylTwirlOn_single {β : Type*} [Fintype β] [DecidableEq β] {d : Nat}
    (eβ : β ≃ Fin d) (hd : 0 < d) (x y b b' : β) :
    letI : NeZero d := ⟨hd.ne'⟩
    ((1 / ((d : ℂ) ^ 2)) * ∑ c : Fin d × Fin d,
      weylOpOn eβ c.1 c.2 b x * star (weylOpOn eβ c.1 c.2 b' y)) =
    if x = y ∧ b = b' then 1 / (d : ℂ) else 0 := by
  let _inst : NeZero d := ⟨hd.ne'⟩
  let E : Matrix β β ℂ := Matrix.of fun i j => if i = x ∧ j = y then 1 else 0
  have h := congrFun (congrFun (weylTwirlOn_matrix_identity eβ hd E) b) b'
  have htr : E.trace = if x = y then 1 else 0 := by
    simp only [Matrix.trace, Matrix.diag, E, Matrix.of_apply]
    by_cases hxy : x = y
    · subst hxy; simp [Finset.sum_ite_eq']
    · simp only [hxy, ↓reduceIte]
      exact Finset.sum_eq_zero fun t _ => by simp [show ¬(t = x ∧ t = y) from fun q => hxy (q.1.symm.trans q.2)]
  have hL : (∑ c : Fin d × Fin d, (weylOpOn eβ c.1 c.2 * E * (weylOpOn eβ c.1 c.2)ᴴ) b b') =
      ∑ c : Fin d × Fin d, weylOpOn eβ c.1 c.2 b x * star (weylOpOn eβ c.1 c.2 b' y) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, E, Matrix.of_apply]
    rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single x]
      · simp
      · intro z _ hz; simp [hz]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    · intro z _ hz; rw [Finset.sum_eq_zero (fun w _ => by simp [hz]), zero_mul]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.one_apply, smul_eq_mul, htr] at h
  rw [hL] at h; rw [h]; by_cases hxy : x = y <;> by_cases hbb : b = b' <;> simp [hxy, hbb]

/-- Shor's Weyl–Heisenberg flagged channel `Ψ(ρ ⊗ |c⟩⟨c|) = W_c Φ(ρ) W_cᴴ`. -/
noncomputable def twirlFlagChannel {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] {d : Nat} [NeZero d]
    (Φ : KrausChannel α β γ) (eβ : β ≃ Fin d) :
    KrausChannel (α × (Fin d × Fin d)) β (γ × (Fin d × Fin d)) where
  K := fun (g, c) => (weylOpOn eβ c.1 c.2 * Φ.K g) * projSlice c
  complete := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hcell : ∀ c : Fin d × Fin d, ∑ g : γ, ((weylOpOn eβ c.1 c.2 * Φ.K g * projSlice c)ᴴ *
        (weylOpOn eβ c.1 c.2 * Φ.K g * projSlice c)) = (projSlice c)ᴴ * projSlice c := fun c => by
      have hterm : ∀ g : γ, (weylOpOn eβ c.1 c.2 * Φ.K g * projSlice c)ᴴ *
            (weylOpOn eβ c.1 c.2 * Φ.K g * projSlice c) =
          (projSlice c)ᴴ * ((Φ.K g)ᴴ * Φ.K g) * projSlice c := fun g => by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
        calc (projSlice c)ᴴ * ((Φ.K g)ᴴ * (weylOpOn eβ c.1 c.2)ᴴ) * (weylOpOn eβ c.1 c.2 * Φ.K g * projSlice c)
            = (projSlice c)ᴴ * ((Φ.K g)ᴴ * ((weylOpOn eβ c.1 c.2)ᴴ * weylOpOn eβ c.1 c.2) * Φ.K g) *
                projSlice c := by simp only [Matrix.mul_assoc]
          _ = (projSlice c)ᴴ * ((Φ.K g)ᴴ * Φ.K g) * projSlice c := by
              rw [(weylOpOn_unitary eβ c.1 c.2).1, Matrix.mul_one]
      simp_rw [hterm, ← Matrix.sum_mul, ← Matrix.mul_sum, Φ.complete, Matrix.mul_one]
    simp_rw [hcell]; exact sum_projSlice_conjTranspose_mul

private theorem psd_eq_zero_of_trace_re_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {B : Matrix α α ℂ} (hB : B.PosSemidef) (htr : B.trace.re = 0) : B = 0 := by
  have hsum : ∑ i : α, hB.isHermitian.eigenvalues i = 0 := by
    have h := congrArg Complex.re hB.isHermitian.trace_eq_sum_eigenvalues; rw [htr] at h; simpa using h.symm
  have hev0 : ∀ i : α, hB.isHermitian.eigenvalues i = 0 := fun i =>
    le_antisymm (hsum ▸ Finset.single_le_sum (fun j _ => hB.eigenvalues_nonneg j) (Finset.mem_univ i))
      (hB.eigenvalues_nonneg i)
  ext a b; rw [herm_eq_spectral_sum hB.isHermitian a b]; simp [hev0]

private theorem projSlice_mul_mat_conjTranspose {α γ : Type*} [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] (c : γ) (M : Matrix (α × γ) (α × γ) ℂ) (a₁ a₂ : α) :
    (projSlice (α := α) c * M * (projSlice (α := α) c)ᴴ) a₁ a₂ = M (a₁, c) (a₂, c) := by
  simp only [projSlice, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (a₂, c)]
  · rw [Finset.sum_eq_single (a₁, c)]
    · simp
    · rintro ⟨a', c'⟩ _ hne
      have h0 : ¬(a₁ = a' ∧ c' = c) := fun h => hne (Prod.ext h.1.symm h.2)
      simp only [h0, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rintro ⟨a', c'⟩ _ hne
    have h0 : ¬(a₂ = a' ∧ c' = c) := fun h => hne (Prod.ext h.1.symm h.2)
    simp only [h0, ↓reduceIte, star_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Holevo upper bound on Shor's Weyl-flagged channel: `χ(Ψ_Φ) ≤ log |β| - S_min(Φ)`. -/
theorem holevoCapacity_twirlFlagChannel_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [Nonempty α]
    {d : Nat} (Φ : KrausChannel α β γ) (eβ : β ≃ Fin d) (hd : 0 < d) :
    letI : NeZero d := ⟨hd.ne'⟩
    holevoCapacity (twirlFlagChannel Φ eβ) ≤ Real.log (d : ℝ) - minOutputEntropy Φ := by
  let _inst : NeZero d := ⟨hd.ne'⟩; have : Nonempty β := ⟨eβ.symm ⟨0, hd⟩⟩
  let Ψ := twirlFlagChannel Φ eβ; refine holevoCapacity_le Ψ fun e => ?_
  have htop : vnEntropy (Ψ.apply (mixDensity e.w e.states)) ≤ Real.log (d : ℝ) := by
    have h := vnEntropy_le_log_card (Ψ.apply (mixDensity e.w e.states))
    rwa [Fintype.card_congr eβ, Fintype.card_fin] at h
  have hbot : ∀ r : Fin e.size, minOutputEntropy Φ ≤ vnEntropy (Ψ.apply (e.states r)) := fun r => by
    let σ := e.states r; let eqc := finProdFinEquiv (m := d) (n := d)
    let Bc (c : Fin d × Fin d) : Matrix α α ℂ := projSlice (α := α) c * σ.mat * (projSlice (α := α) c)ᴴ
    have hBc_psd : ∀ c, (Bc c).PosSemidef := fun c => σ.psd.mul_mul_conjTranspose_same (projSlice c)
    have hBc_entry : ∀ c a₁ a₂, Bc c a₁ a₂ = σ.mat (a₁, c) (a₂, c) :=
      fun c a₁ a₂ => projSlice_mul_mat_conjTranspose c σ.mat a₁ a₂
    let w : ProbDist (d * d) :=
      { val := fun k => (Bc (eqc.symm k)).trace.re
        nonneg := fun k => by
          have h := congrArg Complex.re (hBc_psd (eqc.symm k)).isHermitian.trace_eq_sum_eigenvalues
          simp only [Complex.re_sum] at h
          rw [h]; exact Finset.sum_nonneg fun i _ => (hBc_psd _).eigenvalues_nonneg i
        sum_one := by
          rw [Equiv.sum_comp eqc.symm (fun c : Fin d × Fin d => (Bc c).trace.re)]
          simp only [Matrix.trace, Matrix.diag, Complex.re_sum, hBc_entry]
          have h1 := congrArg Complex.re σ.trace_one
          rw [Matrix.trace, Complex.one_re] at h1
          simp only [Matrix.diag, Complex.re_sum] at h1
          have h1' : (∑ i : α, ∑ c : Fin d × Fin d, (σ.mat (i, c) (i, c)).re) = 1 :=
            (Fintype.sum_prod_type (fun p : α × (Fin d × Fin d) => (σ.mat p p).re)).symm.trans h1
          rw [Finset.sum_comm]; exact h1' }
    have hBc_tr : ∀ c, (Bc c).trace = ((Bc c).trace.re : ℂ) := fun c => by
      refine Complex.ext rfl ?_; simp only [Matrix.trace, Matrix.diag, Complex.im_sum, Complex.ofReal_im]
      refine Finset.sum_eq_zero fun a _ => ?_
      have hh := congrArg Complex.im (congrFun (congrFun (hBc_psd c).isHermitian.eq a) a)
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at hh; linarith
    let ρdef : DensityMat α := pureDensity (stdUnitVec (Classical.arbitrary α)) (stdUnitVec_unit _)
    let ρs : Fin (d * d) → DensityMat α := fun k =>
      if hk : w.val k = 0 then ρdef else
        { mat := ((w.val k)⁻¹ : ℝ) • Bc (eqc.symm k),
          psd := (hBc_psd _).smul (inv_nonneg.mpr (w.nonneg k)),
          trace_one := by
            rw [Matrix.trace_smul, Complex.real_smul, hBc_tr (eqc.symm k)]; exact_mod_cast inv_mul_cancel₀ hk }
    let states : Fin (d * d) → DensityMat β := fun k =>
      unitaryConjDensity (weylOpOn eβ (eqc.symm k).1 (eqc.symm k).2)
        (weylOpOn_unitary eβ _ _).1 (Φ.apply (ρs k))
    have hmix : Ψ.apply σ = mixDensity w states := by
      apply densityMat_ext; simp only [Ψ, twirlFlagChannel, KrausChannel.apply, mixDensity]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hLHS : (∑ c : Fin d × Fin d, ∑ g : γ,
            (weylOpOn eβ c.1 c.2 * Φ.K g * projSlice (α := α) c) * σ.mat *
              (weylOpOn eβ c.1 c.2 * Φ.K g * projSlice (α := α) c)ᴴ) =
          ∑ c : Fin d × Fin d, weylOpOn eβ c.1 c.2 * (∑ g : γ, Φ.K g * Bc c * (Φ.K g)ᴴ) *
            (weylOpOn eβ c.1 c.2)ᴴ := by
        refine Finset.sum_congr rfl fun c _ => ?_
        have hg : ∀ g : γ, (weylOpOn eβ c.1 c.2 * Φ.K g * projSlice (α := α) c) * σ.mat *
              (weylOpOn eβ c.1 c.2 * Φ.K g * projSlice (α := α) c)ᴴ =
            weylOpOn eβ c.1 c.2 * (Φ.K g * Bc c * (Φ.K g)ᴴ) * (weylOpOn eβ c.1 c.2)ᴴ := fun g => by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]; simp only [Bc, Matrix.mul_assoc]
        simp_rw [hg, ← Matrix.sum_mul, ← Matrix.mul_sum]
      rw [hLHS, ← Equiv.sum_comp eqc.symm]; refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : w.val k = 0
      · have hB0 : Bc (eqc.symm k) = 0 := psd_eq_zero_of_trace_re_eq_zero (hBc_psd _) hk
        simp [hk, hB0]
      · have hρk_mat : (ρs k).mat = ((w.val k : ℂ)⁻¹) • Bc (eqc.symm k) := by
          have hd : ρs k = { mat := ((w.val k)⁻¹ : ℝ) • Bc (eqc.symm k),
                             psd := (hBc_psd _).smul (inv_nonneg.mpr (w.nonneg k)),
                             trace_one := by
                               rw [Matrix.trace_smul, Complex.real_smul, hBc_tr (eqc.symm k)]
                               exact_mod_cast inv_mul_cancel₀ hk } := by
            dsimp only [ρs]; split_ifs; rfl
          rw [hd]; ext i j; simp [Complex.real_smul, Complex.ofReal_inv]
        simp only [states, unitaryConjDensity, KrausChannel.apply, hρk_mat, Matrix.mul_smul,
          Matrix.smul_mul, ← Finset.smul_sum, smul_smul]
        rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hk), one_smul]
    rw [hmix]
    have hconc := vnEntropy_concave w states
    have hlow : minOutputEntropy Φ ≤ ∑ k : Fin (d * d), w.val k * vnEntropy (states k) := by
      calc minOutputEntropy Φ = ∑ k : Fin (d * d), w.val k * minOutputEntropy Φ := by
            rw [← Finset.sum_mul, w.sum_one, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
            (by simpa [states, vnEntropy_unitary_conj] using minOutputEntropy_le_density Φ (ρs k)) (w.nonneg k)
    linarith
  have havg : minOutputEntropy Φ ≤ ∑ r : Fin e.size, e.w.val r * vnEntropy (Ψ.apply (e.states r)) := by
    calc minOutputEntropy Φ = ∑ r : Fin e.size, e.w.val r * minOutputEntropy Φ := by
          rw [← Finset.sum_mul, e.w.sum_one, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hbot r) (e.w.nonneg r)
  unfold holevoQuantity; linarith

private theorem kronecker_mul {α₁ α₂ β₁ β₂ γ₁ γ₂ : Type*} [Fintype β₁] [Fintype β₂]
    (A₁ : Matrix α₁ β₁ ℂ) (B₁ : Matrix β₁ γ₁ ℂ) (A₂ : Matrix α₂ β₂ ℂ) (B₂ : Matrix β₂ γ₂ ℂ) :
    Matrix.kroneckerMap (· * ·) (A₁ * B₁) (A₂ * B₂) =
      Matrix.kroneckerMap (· * ·) A₁ A₂ * Matrix.kroneckerMap (· * ·) B₁ B₂ := by
  ext ⟨a₁, a₂⟩ ⟨c₁, c₂⟩
  simp only [Matrix.kroneckerMap, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

private theorem kronecker_conjTranspose {α₁ α₂ β₁ β₂ : Type*}
    (A₁ : Matrix α₁ β₁ ℂ) (A₂ : Matrix α₂ β₂ ℂ) :
    (Matrix.kroneckerMap (· * ·) A₁ A₂)ᴴ = Matrix.kroneckerMap (· * ·) A₁ᴴ A₂ᴴ := by
  ext ⟨b₁, b₂⟩ ⟨a₁, a₂⟩; simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap, star_mul, mul_comm]

private theorem weylTwirlOn_tensor_identity {β₁ β₂ : Type*} [Fintype β₁] [Fintype β₂]
    [DecidableEq β₁] [DecidableEq β₂] [Nonempty β₁] [Nonempty β₂] {d₁ d₂ : Nat}
    (e₁ : β₁ ≃ Fin d₁) (e₂ : β₂ ≃ Fin d₂) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (M : DensityMat (β₁ × β₂)) :
    letI : NeZero d₁ := ⟨hd₁.ne'⟩; letI : NeZero d₂ := ⟨hd₂.ne'⟩
    ((1 / (d₁ : ℂ) ^ 2) * (1 / (d₂ : ℂ) ^ 2)) •
      ∑ c₁ : Fin d₁ × Fin d₁, ∑ c₂ : Fin d₂ × Fin d₂,
        Matrix.kroneckerMap (· * ·) (weylOpOn e₁ c₁.1 c₁.2) (weylOpOn e₂ c₂.1 c₂.2) * M.mat *
          (Matrix.kroneckerMap (· * ·) (weylOpOn e₁ c₁.1 c₁.2) (weylOpOn e₂ c₂.1 c₂.2))ᴴ =
      (maxMixedDensity (β₁ × β₂)).mat := by
  let _i1 : NeZero d₁ := ⟨hd₁.ne'⟩; let _i2 : NeZero d₂ := ⟨hd₂.ne'⟩
  ext ⟨b₁, b₂⟩ ⟨b₁', b₂'⟩
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, maxMixedDensity, Matrix.one_apply]
  have hexp : ∀ (c₁ : Fin d₁ × Fin d₁) (c₂ : Fin d₂ × Fin d₂),
      (Matrix.kroneckerMap (· * ·) (weylOpOn e₁ c₁.1 c₁.2) (weylOpOn e₂ c₂.1 c₂.2) * M.mat *
        (Matrix.kroneckerMap (· * ·) (weylOpOn e₁ c₁.1 c₁.2) (weylOpOn e₂ c₂.1 c₂.2))ᴴ) (b₁, b₂) (b₁', b₂') =
      ∑ p₁ : β₁ × β₂, ∑ p₂ : β₁ × β₂, M.mat p₁ p₂ *
        (weylOpOn e₁ c₁.1 c₁.2 b₁ p₁.1 * star (weylOpOn e₁ c₁.1 c₁.2 b₁' p₂.1)) *
        (weylOpOn e₂ c₂.1 c₂.2 b₂ p₁.2 * star (weylOpOn e₂ c₂.1 c₂.2 b₂' p₂.2)) := fun c₁ c₂ => by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap, Matrix.of_apply, star_mul]
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hexp, Finset.mul_sum]
  have hswap : (∑ c₁ : Fin d₁ × Fin d₁, ∑ c₂ : Fin d₂ × Fin d₂, ∑ p₁ : β₁ × β₂, ∑ p₂ : β₁ × β₂,
        (1 / (d₁ : ℂ) ^ 2) * (1 / (d₂ : ℂ) ^ 2) * (M.mat p₁ p₂ *
          (weylOpOn e₁ c₁.1 c₁.2 b₁ p₁.1 * star (weylOpOn e₁ c₁.1 c₁.2 b₁' p₂.1)) *
          (weylOpOn e₂ c₂.1 c₂.2 b₂ p₁.2 * star (weylOpOn e₂ c₂.1 c₂.2 b₂' p₂.2)))) =
      ∑ p₁ : β₁ × β₂, ∑ p₂ : β₁ × β₂, ∑ c₁ : Fin d₁ × Fin d₁, ∑ c₂ : Fin d₂ × Fin d₂,
        (1 / (d₁ : ℂ) ^ 2) * (1 / (d₂ : ℂ) ^ 2) * (M.mat p₁ p₂ *
          (weylOpOn e₁ c₁.1 c₁.2 b₁ p₁.1 * star (weylOpOn e₁ c₁.1 c₁.2 b₁' p₂.1)) *
          (weylOpOn e₂ c₂.1 c₂.2 b₂ p₁.2 * star (weylOpOn e₂ c₂.1 c₂.2 b₂' p₂.2))) := by
    calc _ = ∑ c₁ : Fin d₁ × Fin d₁, ∑ p₁ : β₁ × β₂, ∑ p₂ : β₁ × β₂, ∑ c₂ : Fin d₂ × Fin d₂, _ :=
            Finset.sum_congr rfl fun _ _ => by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p₁ : β₁ × β₂, ∑ c₁ : Fin d₁ × Fin d₁, ∑ p₂ : β₁ × β₂, ∑ c₂ : Fin d₂ × Fin d₂, _ := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap]
  have hterm : ∀ p₁ p₂ : β₁ × β₂, (∑ c₁ : Fin d₁ × Fin d₁, ∑ c₂ : Fin d₂ × Fin d₂,
        (1 / (d₁ : ℂ) ^ 2) * (1 / (d₂ : ℂ) ^ 2) * (M.mat p₁ p₂ *
          (weylOpOn e₁ c₁.1 c₁.2 b₁ p₁.1 * star (weylOpOn e₁ c₁.1 c₁.2 b₁' p₂.1)) *
          (weylOpOn e₂ c₂.1 c₂.2 b₂ p₁.2 * star (weylOpOn e₂ c₂.1 c₂.2 b₂' p₂.2)))) =
      M.mat p₁ p₂ * ((if p₁.1 = p₂.1 ∧ b₁ = b₁' then 1 / (d₁ : ℂ) else 0) *
        (if p₁.2 = p₂.2 ∧ b₂ = b₂' then 1 / (d₂ : ℂ) else 0)) := fun p₁ p₂ => by
    calc ∑ c₁ : Fin d₁ × Fin d₁, ∑ c₂ : Fin d₂ × Fin d₂,
          (1 / (d₁ : ℂ) ^ 2) * (1 / (d₂ : ℂ) ^ 2) * (M.mat p₁ p₂ *
            (weylOpOn e₁ c₁.1 c₁.2 b₁ p₁.1 * star (weylOpOn e₁ c₁.1 c₁.2 b₁' p₂.1)) *
            (weylOpOn e₂ c₂.1 c₂.2 b₂ p₁.2 * star (weylOpOn e₂ c₂.1 c₂.2 b₂' p₂.2)))
      _ = M.mat p₁ p₂ *
            (((1 / (d₁ : ℂ) ^ 2) * ∑ c₁ : Fin d₁ × Fin d₁,
                weylOpOn e₁ c₁.1 c₁.2 b₁ p₁.1 * star (weylOpOn e₁ c₁.1 c₁.2 b₁' p₂.1)) *
              ((1 / (d₂ : ℂ) ^ 2) * ∑ c₂ : Fin d₂ × Fin d₂,
                weylOpOn e₂ c₂.1 c₂.2 b₂ p₁.2 * star (weylOpOn e₂ c₂.1 c₂.2 b₂' p₂.2))) := by
            symm
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [weylTwirlOn_single e₁ hd₁, weylTwirlOn_single e₂ hd₂]
  simp_rw [hterm]
  have hcoll : ∀ p₁ : β₁ × β₂, (∑ p₂ : β₁ × β₂, M.mat p₁ p₂ *
        ((if p₁.1 = p₂.1 ∧ b₁ = b₁' then 1 / (d₁ : ℂ) else 0) *
          (if p₁.2 = p₂.2 ∧ b₂ = b₂' then 1 / (d₂ : ℂ) else 0))) =
      M.mat p₁ p₁ * ((if b₁ = b₁' then 1 / (d₁ : ℂ) else 0) * (if b₂ = b₂' then 1 / (d₂ : ℂ) else 0)) := fun p₁ => by
    rw [Finset.sum_eq_single p₁]
    · simp
    · intro p₂ _ hne
      by_cases h1 : p₁.1 = p₂.1 <;> by_cases h2 : p₁.2 = p₂.2
      · exact absurd (Prod.ext h1 h2) hne.symm
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    · intro h; exact absurd (Finset.mem_univ p₁) h
  simp_rw [hcoll, ← Finset.sum_mul]; have htr : ∑ p₁ : β₁ × β₂, M.mat p₁ p₁ = 1 := M.trace_one
  rw [htr, one_mul, Fintype.card_prod, Fintype.card_congr e₁, Fintype.card_congr e₂, Fintype.card_fin, Fintype.card_fin]
  by_cases h1 : b₁ = b₁' <;> by_cases h2 : b₂ = b₂' <;> simp [h1, h2]; ring

private theorem twirlFlag_tensor_pure_eq {α₁ β₁ γ₁ α₂ β₂ γ₂ : Type*}
    [Fintype α₁] [Fintype β₁] [Fintype γ₁] [Fintype α₂] [Fintype β₂] [Fintype γ₂]
    [DecidableEq α₁] [DecidableEq β₁] [DecidableEq γ₁]
    [DecidableEq α₂] [DecidableEq β₂] [DecidableEq γ₂]
    {d₁ d₂ : Nat} [NeZero d₁] [NeZero d₂]
    (Φ₁ : KrausChannel α₁ β₁ γ₁) (Φ₂ : KrausChannel α₂ β₂ γ₂)
    (e₁ : β₁ ≃ Fin d₁) (e₂ : β₂ ≃ Fin d₂)
    (ψ : α₁ × α₂ → ℂ) (hψ : IsUnitState ψ) (c : (Fin d₁ × Fin d₁) × (Fin d₂ × Fin d₂))
    (U : Matrix (β₁ × β₂) (β₁ × β₂) ℂ)
    (hU_def : U = Matrix.kroneckerMap (· * ·) (weylOpOn e₁ c.1.1 c.1.2) (weylOpOn e₂ c.2.1 c.2.2))
    (hU : Uᴴ * U = 1) :
    ((twirlFlagChannel Φ₁ e₁).tensor (twirlFlagChannel Φ₂ e₂)).apply
      (densityEquiv (swapMidEquiv α₁ (Fin d₁ × Fin d₁) α₂ (Fin d₂ × Fin d₂)).symm
        (tensorDensity (pureDensity ψ hψ) (pureDensity (stdUnitVec c) (stdUnitVec_unit c)))) =
    unitaryConjDensity U hU ((Φ₁.tensor Φ₂).apply (pureDensity ψ hψ)) := by
  let C₁ := Fin d₁ × Fin d₁; let C₂ := Fin d₂ × Fin d₂
  let Q := Matrix.kroneckerMap (· * ·) (projSlice (α := α₁) c.1) (projSlice (α := α₂) c.2)
  apply densityMat_ext
  have hstate : (densityEquiv (swapMidEquiv α₁ C₁ α₂ C₂).symm
      (tensorDensity (pureDensity ψ hψ) (pureDensity (stdUnitVec c) (stdUnitVec_unit c)))).mat =
      Qᴴ * (pureDensity ψ hψ).mat * Q := by
    ext ⟨⟨a₁, c₁'⟩, ⟨a₂, c₂'⟩⟩ ⟨⟨a₁', d₁'⟩, ⟨a₂', d₂'⟩⟩
    have hproj : ∀ (x₁ : α₁) (x₂ : α₂), Q (x₁, x₂) ((a₁', d₁'), (a₂', d₂')) =
        if x₁ = a₁' ∧ d₁' = c.1 ∧ x₂ = a₂' ∧ d₂' = c.2 then 1 else 0 := fun x₁ x₂ => by
      simp only [Q, projSlice, Matrix.kroneckerMap, Matrix.of_apply]
      by_cases hx1 : x₁ = a₁' <;> by_cases hd1 : d₁' = c.1 <;>
        by_cases hx2 : x₂ = a₂' <;> by_cases hd2 : d₂' = c.2 <;> simp [hx1, hd1, hx2, hd2]
    have hprojT : ∀ (y₁ : α₁) (y₂ : α₂), Qᴴ ((a₁, c₁'), (a₂, c₂')) (y₁, y₂) =
        if y₁ = a₁ ∧ c₁' = c.1 ∧ y₂ = a₂ ∧ c₂' = c.2 then 1 else 0 := fun y₁ y₂ => by
      simp only [Q, projSlice, Matrix.conjTranspose_apply, Matrix.kroneckerMap, Matrix.of_apply]
      by_cases hy1 : y₁ = a₁ <;> by_cases hc1 : c₁' = c.1 <;>
        by_cases hy2 : y₂ = a₂ <;> by_cases hc2 : c₂' = c.2 <;> simp [hy1, hc1, hy2, hc2]
    simp only [densityEquiv, tensorDensity, swapMidEquiv, pureDensity, stdUnitVec,
      Matrix.mul_apply, Matrix.kroneckerMap, Matrix.of_apply, Equiv.symm_symm, Equiv.coe_fn_mk, hproj, hprojT]
    rw [Finset.sum_eq_single (a₁', a₂')]
    · rw [Finset.sum_eq_single (a₁, a₂)]
      · by_cases h1 : c₁' = c.1 <;> by_cases h2 : c₂' = c.2 <;>
          by_cases h3 : d₁' = c.1 <;> by_cases h4 : d₂' = c.2 <;> simp [h1, h2, h3, h4, Prod.ext_iff]
      · rintro ⟨x₁, x₂⟩ _ hx
        have h0 : ¬(x₁ = a₁ ∧ c₁' = c.1 ∧ x₂ = a₂ ∧ c₂' = c.2) := fun q => hx (Prod.ext q.1 q.2.2.1)
        simp only [h0, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ (a₁, a₂)) h
    · rintro ⟨y₁, y₂⟩ _ hy
      have h0 : ¬(y₁ = a₁' ∧ d₁' = c.1 ∧ y₂ = a₂' ∧ d₂' = c.2) := fun q => hy (Prod.ext q.1 q.2.2.1)
      simp only [h0, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ (a₁', a₂')) h
  simp only [twirlFlagChannel, KrausChannel.tensor, KrausChannel.apply, unitaryConjDensity]; rw [hstate]
  rw [Fintype.sum_prod_type (f := fun p : (γ₁ × C₁) × (γ₂ × C₂) => _)]
  simp_rw [Fintype.sum_prod_type (f := fun p : γ₁ × C₁ => _), Fintype.sum_prod_type (f := fun p : γ₂ × C₂ => _)]
  have hterm : ∀ (g₁ : γ₁) (c₁' : C₁) (g₂ : γ₂) (c₂' : C₂),
      Matrix.kroneckerMap (· * ·) (weylOpOn e₁ c₁'.1 c₁'.2 * Φ₁.K g₁ * projSlice (α := α₁) c₁')
          (weylOpOn e₂ c₂'.1 c₂'.2 * Φ₂.K g₂ * projSlice (α := α₂) c₂') *
        (Qᴴ * (pureDensity ψ hψ).mat * Q) *
        (Matrix.kroneckerMap (· * ·) (weylOpOn e₁ c₁'.1 c₁'.2 * Φ₁.K g₁ * projSlice (α := α₁) c₁')
          (weylOpOn e₂ c₂'.1 c₂'.2 * Φ₂.K g₂ * projSlice (α := α₂) c₂'))ᴴ =
      if c₁' = c.1 ∧ c₂' = c.2 then U * (Matrix.kroneckerMap (· * ·) (Φ₁.K g₁) (Φ₂.K g₂) *
        (pureDensity ψ hψ).mat * (Matrix.kroneckerMap (· * ·) (Φ₁.K g₁) (Φ₂.K g₂))ᴴ) * Uᴴ else 0 :=
    fun g₁ c₁' g₂ c₂' => by
      have hPQ : Matrix.kroneckerMap (· * ·) (weylOpOn e₁ c₁'.1 c₁'.2 * Φ₁.K g₁ * projSlice (α := α₁) c₁')
            (weylOpOn e₂ c₂'.1 c₂'.2 * Φ₂.K g₂ * projSlice (α := α₂) c₂') * Qᴴ =
          Matrix.kroneckerMap (· * ·) ((weylOpOn e₁ c₁'.1 c₁'.2 * Φ₁.K g₁) *
              (projSlice (α := α₁) c₁' * (projSlice (α := α₁) c.1)ᴴ))
            ((weylOpOn e₂ c₂'.1 c₂'.2 * Φ₂.K g₂) * (projSlice (α := α₂) c₂' * (projSlice (α := α₂) c.2)ᴴ)) := by
        rw [show Qᴴ = Matrix.kroneckerMap (· * ·) (projSlice (α := α₁) c.1)ᴴ (projSlice (α := α₂) c.2)ᴴ from
          kronecker_conjTranspose _ _, ← kronecker_mul]; simp only [Matrix.mul_assoc]
      have hQP : Q * (Matrix.kroneckerMap (· * ·) (weylOpOn e₁ c₁'.1 c₁'.2 * Φ₁.K g₁ * projSlice (α := α₁) c₁')
            (weylOpOn e₂ c₂'.1 c₂'.2 * Φ₂.K g₂ * projSlice (α := α₂) c₂'))ᴴ =
          (Matrix.kroneckerMap (· * ·) (weylOpOn e₁ c₁'.1 c₁'.2 * Φ₁.K g₁ * projSlice (α := α₁) c₁')
            (weylOpOn e₂ c₂'.1 c₂'.2 * Φ₂.K g₂ * projSlice (α := α₂) c₂') * Qᴴ)ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      have hassoc : ∀ (A : Matrix (β₁ × β₂) ((α₁ × C₁) × (α₂ × C₂)) ℂ) (B : Matrix (α₁ × α₂) (α₁ × α₂) ℂ),
          A * (Qᴴ * B * Q) * Aᴴ = (A * Qᴴ) * B * (Q * Aᴴ) := fun A B => by simp only [Matrix.mul_assoc]
      rw [hassoc, hQP, hPQ, projSlice_mul_conjTranspose, projSlice_mul_conjTranspose]
      by_cases h1 : c₁' = c.1 <;> by_cases h2 : c₂' = c.2
      · subst h1 h2; simp only [↓reduceIte, Matrix.mul_one, true_and, hU_def]
        rw [kronecker_mul, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
  simp_rw [hterm]
  have hsum_c : (∑ g₁ : γ₁, ∑ c₁' : C₁, ∑ g₂ : γ₂, ∑ c₂' : C₂,
        if c₁' = c.1 ∧ c₂' = c.2 then U * (Matrix.kroneckerMap (· * ·) (Φ₁.K g₁) (Φ₂.K g₂) *
          (pureDensity ψ hψ).mat * (Matrix.kroneckerMap (· * ·) (Φ₁.K g₁) (Φ₂.K g₂))ᴴ) * Uᴴ else 0) =
      ∑ g₁ : γ₁, ∑ g₂ : γ₂, U * (Matrix.kroneckerMap (· * ·) (Φ₁.K g₁) (Φ₂.K g₂) *
        (pureDensity ψ hψ).mat * (Matrix.kroneckerMap (· * ·) (Φ₁.K g₁) (Φ₂.K g₂))ᴴ) * Uᴴ := by
    refine Finset.sum_congr rfl fun g₁ _ => ?_; rw [Finset.sum_eq_single c.1]
    · refine Finset.sum_congr rfl fun g₂ _ => ?_; rw [Finset.sum_eq_single c.2]
      · simp
      · intro c₂' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ c.2) h
    · intro c₁' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ c.1) h
  rw [hsum_c]; simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc]; rw [Fintype.sum_prod_type]

/-- **Shor (2004), Step 3 (Unconditional):** Global additivity of Holevo capacity `χ` implies
global additivity of minimum output von Neumann entropy `S_min`. -/
theorem shor04_holevo_additivity_implies_moe_additivity :
    GlobalHolevoAdditivity → GlobalMOEAdditivity := by
  intro hHolevo α₁ β₁ γ₁ α₂ β₂ γ₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Φ₁ Φ₂
  refine le_antisymm (minOutputEntropy_subadd Φ₁ Φ₂) ?_
  have : Nonempty β₁ := Φ₁.nonempty_out; have : Nonempty β₂ := Φ₂.nonempty_out
  let d₁ := Fintype.card β₁; let d₂ := Fintype.card β₂
  have hd₁ : 0 < d₁ := Fintype.card_pos; have hd₂ : 0 < d₂ := Fintype.card_pos
  have : NeZero d₁ := ⟨hd₁.ne'⟩; have : NeZero d₂ := ⟨hd₂.ne'⟩
  let e₁ := Fintype.equivFin β₁; let e₂ := Fintype.equivFin β₂
  let Ψ₁ := twirlFlagChannel Φ₁ e₁; let Ψ₂ := twirlFlagChannel Φ₂ e₂
  have hadd := hHolevo Ψ₁ Ψ₂
  have hb1 := holevoCapacity_twirlFlagChannel_le Φ₁ e₁ hd₁
  have hb2 := holevoCapacity_twirlFlagChannel_le Φ₂ e₂ hd₂
  refine le_ciInf fun ⟨ψ, hψ⟩ => ?_
  let C₁ := Fin d₁ × Fin d₁; let C₂ := Fin d₂ × Fin d₂
  let eqp := finProdFinEquiv (m := d₁ * d₁) (n := d₂ * d₂)
  let eq1 := finProdFinEquiv (m := d₁) (n := d₁); let eq2 := finProdFinEquiv (m := d₂) (n := d₂)
  let idx (k : Fin ((d₁ * d₁) * (d₂ * d₂))) : C₁ × C₂ :=
    (eq1.symm (eqp.symm k).1, eq2.symm (eqp.symm k).2)
  let ens : ChannelEnsemble ((α₁ × C₁) × (α₂ × C₂)) :=
    { size := (d₁ * d₁) * (d₂ * d₂), size_pos := Nat.mul_pos (Nat.mul_pos hd₁ hd₁) (Nat.mul_pos hd₂ hd₂),
      w := { val := fun _ => 1 / (((d₁ * d₁) * (d₂ * d₂) : ℕ) : ℝ), nonneg := fun _ => by positivity,
             sum_one := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                           have hpos : (0 : ℝ) < ((d₁ * d₁) * (d₂ * d₂) : ℕ) := by positivity
                           field_simp [hpos.ne'] },
      states := fun k => densityEquiv (swapMidEquiv α₁ C₁ α₂ C₂).symm
        (tensorDensity (pureDensity ψ hψ) (pureDensity (stdUnitVec (idx k)) (stdUnitVec_unit (idx k)))) }
  let Ufn (c : C₁ × C₂) : Matrix (β₁ × β₂) (β₁ × β₂) ℂ :=
    Matrix.kroneckerMap (· * ·) (weylOpOn e₁ c.1.1 c.1.2) (weylOpOn e₂ c.2.1 c.2.2)
  have hUfn : ∀ c, (Ufn c)ᴴ * Ufn c = 1 := fun c => by
    rw [show (Ufn c)ᴴ = Matrix.kroneckerMap (· * ·) (weylOpOn e₁ c.1.1 c.1.2)ᴴ (weylOpOn e₂ c.2.1 c.2.2)ᴴ from
        kronecker_conjTranspose _ _, ← kronecker_mul, (weylOpOn_unitary e₁ _ _).1, (weylOpOn_unitary e₂ _ _).1]
    ext ⟨b₁, b₂⟩ ⟨b₁', b₂'⟩
    simp only [Matrix.kroneckerMap, Matrix.of_apply, Matrix.one_apply]
    by_cases h1 : b₁ = b₁' <;> by_cases h2 : b₂ = b₂' <;> simp [h1, h2]
  have hcomp : ∀ k, (Ψ₁.tensor Ψ₂).apply (ens.states k) =
      unitaryConjDensity (Ufn (idx k)) (hUfn (idx k)) ((Φ₁.tensor Φ₂).apply (pureDensity ψ hψ)) :=
    fun k => twirlFlag_tensor_pure_eq Φ₁ Φ₂ e₁ e₂ ψ hψ (idx k) (Ufn (idx k)) rfl (hUfn (idx k))
  have hmix : (Ψ₁.tensor Ψ₂).apply (mixDensity ens.w ens.states) = maxMixedDensity (β₁ × β₂) := by
    let M : DensityMat (β₁ × β₂) := (Φ₁.tensor Φ₂).apply (pureDensity ψ hψ)
    apply densityMat_ext; rw [(Ψ₁.tensor Ψ₂).apply_mix]
    have hcomp_mat : ∀ k, ((Ψ₁.tensor Ψ₂).apply (ens.states k)).mat =
        Ufn (idx k) * M.mat * (Ufn (idx k))ᴴ := fun k => congrArg DensityMat.mat (hcomp k)
    calc (mixDensity ens.w fun k => (Ψ₁.tensor Ψ₂).apply (ens.states k)).mat
        = ∑ k : Fin ((d₁ * d₁) * (d₂ * d₂)), (ens.w.val k : ℂ) • (Ufn (idx k) * M.mat * (Ufn (idx k))ᴴ) := by
          simp only [mixDensity, hcomp_mat]; rfl
      _ = ((1 / (d₁ : ℂ) ^ 2) * (1 / (d₂ : ℂ) ^ 2)) •
            ∑ c₁ : C₁, ∑ c₂ : C₂, Ufn (c₁, c₂) * M.mat * (Ufn (c₁, c₂))ᴴ := by
          have hconst : ∀ k, (ens.w.val k : ℂ) = (1 / (d₁ : ℂ) ^ 2) * (1 / (d₂ : ℂ) ^ 2) := fun _ => by
            simp only [ens]; push_cast; ring
          simp_rw [hconst, ← Finset.smul_sum]; congr 1
          rw [Equiv.sum_comp eqp.symm (fun p => Ufn (eq1.symm p.1, eq2.symm p.2) * M.mat *
            (Ufn (eq1.symm p.1, eq2.symm p.2))ᴴ), Fintype.sum_prod_type]
          rw [Equiv.sum_comp eq1.symm (fun c₁ => ∑ j : Fin (d₂ * d₂),
            Ufn (c₁, eq2.symm j) * M.mat * (Ufn (c₁, eq2.symm j))ᴴ)]
          exact Finset.sum_congr rfl fun c₁ _ =>
            Equiv.sum_comp eq2.symm (fun c₂ => Ufn (c₁, c₂) * M.mat * (Ufn (c₁, c₂))ᴴ)
      _ = (maxMixedDensity (β₁ × β₂)).mat := weylTwirlOn_tensor_identity e₁ e₂ hd₁ hd₂ M
  have hlog_prod : vnEntropy (maxMixedDensity (β₁ × β₂)) = Real.log (d₁ : ℝ) + Real.log (d₂ : ℝ) := by
    rw [vnEntropy_maxMixed, Fintype.card_prod, Fintype.card_congr e₁, Fintype.card_congr e₂,
      Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  have havg_ent : ∑ k : Fin ens.size, ens.w.val k * vnEntropy ((Ψ₁.tensor Ψ₂).apply (ens.states k)) =
      vnEntropy ((Φ₁.tensor Φ₂).apply (pureDensity ψ hψ)) := by
    have ht : ∀ k, vnEntropy ((Ψ₁.tensor Ψ₂).apply (ens.states k)) =
        vnEntropy ((Φ₁.tensor Φ₂).apply (pureDensity ψ hψ)) := fun k => by rw [hcomp k, vnEntropy_unitary_conj]
    simp_rw [ht, ← Finset.sum_mul, ens.w.sum_one, one_mul]
  have hq : holevoQuantity (Ψ₁.tensor Ψ₂) ens =
      Real.log (d₁ : ℝ) + Real.log (d₂ : ℝ) - vnEntropy ((Φ₁.tensor Φ₂).apply (pureDensity ψ hψ)) := by
    unfold holevoQuantity; rw [hmix, hlog_prod, havg_ent]
  linarith [le_holevoCapacity (Ψ₁.tensor Ψ₂) ens]

/-- **Shor (2004) Penalty-Channel Continuity Bridge:**
(1) Any violation of `E_F` strong superadditivity on a 4-party state `ρ` is bounded within arbitrary
`ε > 0` by a violation of `S_min` additivity on penalty-flagged channels (via `δ → 0` Fannes–Audenaert
continuity); and (2) any violation of `S_min` additivity is bounded within `ε > 0` by a violation of
`E_F` additivity on flagged bipartite states. -/
def ShorConstrainedPenaltyHyp : Prop :=
  (∀ {α₁ α₂ β₁ β₂ : Type} [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
      [DecidableEq α₁] [DecidableEq α₂] [DecidableEq β₁] [DecidableEq β₂]
      (ρ : DensityMat ((α₁ × α₂) × (β₁ × β₂))) {ε : ℝ}, 0 < ε →
      ∃ (ι₁ κ₁ γ₁ ι₂ κ₂ γ₂ : Type) (_ : Fintype ι₁) (_ : Fintype κ₁) (_ : Fintype γ₁)
        (_ : Fintype ι₂) (_ : Fintype κ₂) (_ : Fintype γ₂) (_ : DecidableEq ι₁)
        (_ : DecidableEq κ₁) (_ : DecidableEq γ₁) (_ : DecidableEq ι₂) (_ : DecidableEq κ₂)
        (_ : DecidableEq γ₂) (_ : Nonempty ι₁) (_ : Nonempty ι₂)
        (Φ₁ : KrausChannel ι₁ κ₁ γ₁) (Φ₂ : KrausChannel ι₂ κ₂ γ₂),
        entanglementOfFormation (marginal13 ρ) + entanglementOfFormation (marginal24 ρ) -
            entanglementOfFormation ρ ≤
          (minOutputEntropy Φ₁ + minOutputEntropy Φ₂ - minOutputEntropy (Φ₁.tensor Φ₂)) + ε) ∧
  (∀ {α₁ β₁ γ₁ α₂ β₂ γ₂ : Type} [Fintype α₁] [Fintype β₁] [Fintype γ₁]
      [Fintype α₂] [Fintype β₂] [Fintype γ₂] [DecidableEq α₁] [DecidableEq β₁] [DecidableEq γ₁]
      [DecidableEq α₂] [DecidableEq β₂] [DecidableEq γ₂] [Nonempty α₁] [Nonempty α₂]
      (Φ₁ : KrausChannel α₁ β₁ γ₁) (Φ₂ : KrausChannel α₂ β₂ γ₂) {ε : ℝ}, 0 < ε →
      ∃ (μ₁ ν₁ μ₂ ν₂ : Type) (_ : Fintype μ₁) (_ : Fintype ν₁) (_ : Fintype μ₂) (_ : Fintype ν₂)
        (_ : DecidableEq μ₁) (_ : DecidableEq ν₁) (_ : DecidableEq μ₂) (_ : DecidableEq ν₂)
        (σ₁ : DensityMat (μ₁ × ν₁)) (σ₂ : DensityMat (μ₂ × ν₂)),
        minOutputEntropy Φ₁ + minOutputEntropy Φ₂ - minOutputEntropy (Φ₁.tensor Φ₂) ≤
          (entanglementOfFormation σ₁ + entanglementOfFormation σ₂ -
            entanglementOfFormation (bipartiteTensor σ₁ σ₂)) + ε)

/-- **Shor (2004), Step 4:** Global `S_min` additivity implies `E_F` strong superadditivity under
`ShorConstrainedPenaltyHyp`. -/
theorem shor04_moe_additivity_implies_ef_strong_superadd (hPen : ShorConstrainedPenaltyHyp) :
    GlobalMOEAdditivity → GlobalEFStrongSuperadditivity := fun hMOE α₁ α₂ β₁ β₂ _ _ _ _ _ _ _ _ ρ => by
  have hle : ∀ ε : ℝ, 0 < ε → entanglementOfFormation (marginal13 ρ) +
      entanglementOfFormation (marginal24 ρ) ≤ entanglementOfFormation ρ + ε := fun ε hε => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, Φ₁, Φ₂, hb⟩ := hPen.1 ρ hε
    have hadd := hMOE Φ₁ Φ₂; linarith
  linarith [le_of_forall_pos_le_add hle]

/-- **Shor (2004), Step 5:** Global `E_F` additivity implies global `S_min` additivity under
`ShorConstrainedPenaltyHyp`. -/
theorem shor04_ef_additivity_implies_moe_additivity (hPen : ShorConstrainedPenaltyHyp) :
    GlobalEFAdditivity → GlobalMOEAdditivity := fun hEF α₁ β₁ γ₁ α₂ β₂ γ₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Φ₁ Φ₂ => by
  refine le_antisymm (minOutputEntropy_subadd Φ₁ Φ₂) ?_
  have hle : ∀ ε : ℝ, 0 < ε → minOutputEntropy Φ₁ + minOutputEntropy Φ₂ ≤
      minOutputEntropy (Φ₁.tensor Φ₂) + ε := fun ε hε => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, σ₁, σ₂, hb⟩ := hPen.2 Φ₁ Φ₂ hε
    have hadd := hEF σ₁ σ₂; linarith
  linarith [le_of_forall_pos_le_add hle]

/-- **Shor (2004) Global Existential Additivity Equivalence (`shor04_global_additivity_equivalence`):**
Under `ShorConstrainedPenaltyHyp`, all four global additivity conjectures across finite-dimensional
CPTP quantum channels are equivalent: `S_min` additivity ↔ `χ` additivity ↔ `E_F` strong
superadditivity ↔ `E_F` additivity. -/
theorem shor04_global_additivity_equivalence (hPen : ShorConstrainedPenaltyHyp) :
    (GlobalMOEAdditivity ↔ GlobalHolevoAdditivity) ∧
      (GlobalHolevoAdditivity ↔ GlobalEFStrongSuperadditivity) ∧
      (GlobalEFStrongSuperadditivity ↔ GlobalEFAdditivity) :=
  ⟨⟨fun h => shor04_ef_strong_superadd_implies_holevo_additivity
      (shor04_moe_additivity_implies_ef_strong_superadd hPen h),
    shor04_holevo_additivity_implies_moe_additivity⟩,
   ⟨fun h => shor04_moe_additivity_implies_ef_strong_superadd hPen
      (shor04_holevo_additivity_implies_moe_additivity h),
    shor04_ef_strong_superadd_implies_holevo_additivity⟩,
   ⟨shor04_ef_strong_superadd_implies_ef_additivity,
    fun h => shor04_moe_additivity_implies_ef_strong_superadd hPen
      (shor04_ef_additivity_implies_moe_additivity hPen h)⟩⟩

end PNP.Shor04ChannelAdditivityEquivCore
