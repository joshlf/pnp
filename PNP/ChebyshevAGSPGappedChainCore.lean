/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.GI13Quantum1DTIQMAExpCore

/-!
# 1D Gapped Spin Chains, Chebyshev AGSPs, and MPO Schmidt-Rank Bounds

This module formalizes the Arad–Landau–Vazirani (2012) Chebyshev Approximate Ground State
Projection (AGSP) construction on one-dimensional local Hamiltonian chains, its exponential
excited-state damping, its operator Schmidt-rank bounds across 1D cuts, and the gapless
`GI13` propagation-clock negative control:

1. **1D Local Hamiltonian Chains & Eigenbasis Functional Calculus (`Section 1`):**
   Models finite-dimensional symmetric Hamiltonians `H` with unique ground state `|ψ₀⟩` (`E₀ = 0`),
   spectral gap `γ > 0`, and operator norm `‖H‖`, proving exact polynomial functional calculus
   `p(H) |eᵢ⟩ = p(Eᵢ) |eᵢ⟩`, Hermiticity of `p(H)`, and Bessel-based excited-subspace contraction.
2. **ALV ('12) Chebyshev AGSP `K_ℓ(H)` & Exact Ground-State Preservation (`Section 2`):**
   Defines the affine spectral rescaling `L(E) = (2E - (‖H‖ + γ)) / (‖H‖ - γ)` mapping
   `[γ, ‖H‖]` into `[-1, 1]` and `0` to `-(1 + 2γ / (‖H‖ - γ))`, defines
   `K_ℓ(H) = T_ℓ(L(H)) / T_ℓ(L(0))` using Mathlib's `Polynomial.Chebyshev.T`
   (`mathlib4`: `Polynomial/Chebyshev.lean`), and proves `K_ℓ(H) |ψ₀⟩ = |ψ₀⟩`.
3. **Sharp Algebraic & Exponential Damping `Δ_ℓ ≤ 2 exp(-2ℓ √(γ / ‖H‖))` (`Section 3`):**
   Proves `exp(2r) ≤ (1 + r) / (1 - r)` for `0 ≤ r < 1` via derivative monotonicity, derives the
   exact closed form `T_ℓ((u + u⁻¹) / 2) = (u^ℓ + u^{-ℓ}) / 2`, and establishes both the sharp
   damping bound `Δ_ℓ ≤ 2 ((1 - √(γ / ‖H‖)) / (1 + √(γ / ‖H‖)))^ℓ` and the exponential bound
   `Δ_ℓ ≤ 2 exp(-2ℓ √(γ / ‖H‖))`.
4. **MPO Operator Schmidt-Rank Bounds Across Any 1D Cut (`Section 4`):**
   Formalizes concrete bipartite tensor decompositions `∑ α, A_α ⊗ B_α` over finite matrices,
   proves the Kronecker multiplication law, and bounds the operator Schmidt rank of any degree-`ℓ`
   polynomial `p(H)` across a 1D cut where `H = H_L ⊗ I + I ⊗ H_R + H_cross` has boundary rank
   `r` (`r ≤ d²` for nearest-neighbor `d`-dimensional sites) by `D_AGSP(r, ℓ) = (ℓ + 1)(r + 2)^ℓ`.
5. **Executable `decide` Witnesses & Gapless `GI13` `H_prop` Negative Control (`Section 5`):**
   Verifies exact rational Chebyshev AGSP witnesses (`ℓ = 2, 4` at `‖H‖ = 5, γ = 1`) via `decide`,
   and proves unconditionally from `PNP.GI13Quantum1D.hprop_inv_sq_lower_bound` and the `θ² / 2`
   upper bound on `1 - cos θ` that `H_prop` with binary clock `T = 2^m - 1` has
   `γ = Θ(1 / T²)` and forces Chebyshev AGSP degree `ℓ = Ω(T) = 2^{Ω(m)}` to reach `Δ_ℓ ≤ 1/2`.

## Literature

- Matthew B. Hastings, *J. Stat. Mech.* P08024 (2007), `doi:10.1088/1742-5468/2007/08/P08024`.
- Itai Arad, Zeph Landau, and Umesh Vazirani, *Phys. Rev. B* **85**:195145 (2012),
  `doi:10.1103/PhysRevB.85.195145`.
- Lean Mathlib Chebyshev library (`https://github.com/leanprover-community/mathlib4`,
  `Polynomial/Chebyshev.lean`).
-/

set_option autoImplicit false

namespace PNP.ChebyshevAGSPGappedChainCore

open scoped BigOperators
open Polynomial

/-! ## Section 1: 1D Local Hamiltonian Chains & Eigenbasis Functional Calculus -/

/-- Specification of a 1D nearest-neighbor chain Hamiltonian of `N` sites, local Hilbert space
dimension `d`, spectral gap `γ`, and global operator norm `opNorm` (`0 < γ < opNorm`). -/
structure LocalChainSpec where
  -- Number of chain sites (`N ≥ 2`).
  numSites : Nat
  -- Local Hilbert space dimension (`d ≥ 2`).
  localDim : Nat
  -- Witness that the chain has at least one nearest-neighbor bond.
  numSites_ge_two : 2 ≤ numSites
  -- Witness that each site carries a nontrivial Hilbert space.
  localDim_ge_two : 2 ≤ localDim
  -- Spectral gap `γ` above the ground-state energy.
  γ : ℝ
  -- Global operator norm `‖H‖` (after shifting ground energy to `0`).
  opNorm : ℝ
  -- Positivity of the spectral gap.
  γ_pos : 0 < γ
  -- Nontrivial excited spectrum (`γ < ‖H‖`).
  γ_lt_opNorm : γ < opNorm

/-- Real Euclidean inner product on `ℝ^n`. -/
def dotVec {n : Nat} (φ ψ : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, φ i * ψ i

/-- Squared Euclidean norm `‖ψ‖²` on `ℝ^n`. -/
def normSqVec {n : Nat} (ψ : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (ψ i) ^ 2

/-- Squared norm is always nonnegative. -/
theorem normSqVec_nonneg {n : Nat} (ψ : Fin n → ℝ) : 0 ≤ normSqVec ψ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Bilinearity of `dotVec` on the left under scalar multiplication. -/
theorem dotVec_smul_left {n : Nat} (c : ℝ) (φ ψ : Fin n → ℝ) :
    dotVec (fun x => c * φ x) ψ = c * dotVec φ ψ := by
  unfold dotVec
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Bilinearity of `dotVec` on the right under scalar multiplication. -/
theorem dotVec_smul_right {n : Nat} (c : ℝ) (φ ψ : Fin n → ℝ) :
    dotVec φ (fun x => c * ψ x) = c * dotVec φ ψ := by
  unfold dotVec
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Symmetry of `dotVec`. -/
theorem dotVec_comm {n : Nat} (φ ψ : Fin n → ℝ) : dotVec φ ψ = dotVec ψ φ := by
  unfold dotVec
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- `dotVec ψ ψ = normSqVec ψ`. -/
theorem dotVec_self {n : Nat} (ψ : Fin n → ℝ) : dotVec ψ ψ = normSqVec ψ := by
  unfold dotVec normSqVec
  refine Finset.sum_congr rfl fun i _ => by ring

/-- A concrete finite-dimensional symmetric Hamiltonian presented by an orthonormal eigenbasis
`basis` with ground state at index `0` (`E₀ = 0`), spectral gap `γ`, and norm bound `opNorm`. -/
structure GappedEigenSystem (n : Nat) where
  -- Nonempty Hilbert space dimension witness.
  dim_pos : 0 < n
  -- Orthonormal eigenbasis vectors.
  basis : Fin n → (Fin n → ℝ)
  -- Orthonormality `⟨eᵢ, eⱼ⟩ = δᵢⱼ`.
  orthonormal : ∀ i j : Fin n, dotVec (basis i) (basis j) = if i = j then 1 else 0
  -- Energy eigenvalues `Eᵢ`.
  eig : Fin n → ℝ
  -- Shifted ground-state energy `E₀ = 0`.
  ground_zero : eig ⟨0, dim_pos⟩ = 0
  -- Spectral gap `γ`.
  γ : ℝ
  -- Operator norm `‖H‖`.
  opNorm : ℝ
  -- Strict positivity of the gap.
  γ_pos : 0 < γ
  -- Gap strictly below operator norm.
  γ_lt_opNorm : γ < opNorm
  -- All excited eigenvalues lie in `[γ, ‖H‖]`.
  excited_bounds : ∀ i : Fin n, i.1 ≠ 0 → γ ≤ eig i ∧ eig i ≤ opNorm

/-- Hamiltonian operator `H ψ = ∑ i, Eᵢ ⟨eᵢ, ψ⟩ eᵢ` on `ℝ^n`. -/
def hamOp {n : Nat} (E : GappedEigenSystem n) (ψ : Fin n → ℝ) : Fin n → ℝ :=
  fun x => ∑ i : Fin n, E.eig i * dotVec (E.basis i) ψ * E.basis i x

/-- `k`-fold iteration of a linear operator `T : (Fin n → ℝ) → (Fin n → ℝ)`. -/
def iterOp {n : Nat} (T : (Fin n → ℝ) → (Fin n → ℝ)) : Nat → (Fin n → ℝ) → (Fin n → ℝ)
  | 0, ψ => ψ
  | k + 1, ψ => T (iterOp T k ψ)

/-- Polynomial functional calculus `p(T) ψ = ∑_{k ∈ supp(p)} p_k T^k ψ`. -/
def polyOp {n : Nat} (T : (Fin n → ℝ) → (Fin n → ℝ)) (p : ℝ[X]) (ψ : Fin n → ℝ) : Fin n → ℝ :=
  fun x => ∑ k ∈ p.support, p.coeff k * iterOp T k ψ x

/-- Every basis vector `eᵢ` is an eigenvector of `hamOp E` with eigenvalue `E.eig i`. -/
theorem hamOp_basis {n : Nat} (E : GappedEigenSystem n) (i : Fin n) :
    hamOp E (E.basis i) = fun x => E.eig i * E.basis i x := by
  funext x
  unfold hamOp
  simp_rw [E.orthonormal]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Linearity of `hamOp E` under scalar multiplication. -/
theorem hamOp_smul {n : Nat} (E : GappedEigenSystem n) (c : ℝ) (ψ : Fin n → ℝ) :
    hamOp E (fun x => c * ψ x) = fun x => c * hamOp E ψ x := by
  funext x
  unfold hamOp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotVec_smul_right]
  ring

/-- Linearity of `hamOp E` under addition. -/
theorem hamOp_add {n : Nat} (E : GappedEigenSystem n) (φ ψ : Fin n → ℝ) :
    hamOp E (φ + ψ) = hamOp E φ + hamOp E ψ := by
  funext x
  unfold hamOp
  simp only [Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdot : dotVec (E.basis i) (φ + ψ) = dotVec (E.basis i) φ + dotVec (E.basis i) ψ := by
    unfold dotVec
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply]; ring
  rw [hdot]
  ring

/-- Iterating `hamOp E` `k` times scales basis vector `eᵢ` by `(E.eig i)^k`. -/
theorem iterOp_hamOp_basis {n : Nat} (E : GappedEigenSystem n) (k : Nat) (i : Fin n) :
    iterOp (hamOp E) k (E.basis i) = fun x => (E.eig i) ^ k * E.basis i x := by
  induction k with
  | zero =>
    funext x
    simp [iterOp]
  | succ k ih =>
    funext x
    change hamOp E (iterOp (hamOp E) k (E.basis i)) x = _
    rw [ih, hamOp_smul, hamOp_basis]
    ring

/-- Polynomial functional calculus on eigenvector `eᵢ` evaluates to `p.eval (E.eig i) * eᵢ`. -/
theorem polyOp_hamOp_basis {n : Nat} (E : GappedEigenSystem n) (p : ℝ[X]) (i : Fin n) :
    polyOp (hamOp E) p (E.basis i) = fun x => p.eval (E.eig i) * E.basis i x := by
  funext x
  unfold polyOp
  have hterm : ∀ k : Nat, p.coeff k * iterOp (hamOp E) k (E.basis i) x =
      (p.coeff k * (E.eig i) ^ k) * E.basis i x := by
    intro k
    rw [iterOp_hamOp_basis]
    ring
  simp_rw [hterm, ← Finset.sum_mul]
  rw [Polynomial.eval_eq_sum]
  rfl

/-- `dotVec` of `hamOp E ψ` with `eᵢ` extracts `E.eig i * dotVec (E.basis i) ψ`. -/
theorem dotVec_basis_hamOp {n : Nat} (E : GappedEigenSystem n) (i : Fin n) (ψ : Fin n → ℝ) :
    dotVec (E.basis i) (hamOp E ψ) = E.eig i * dotVec (E.basis i) ψ := by
  have hswap : dotVec (E.basis i) (hamOp E ψ) =
      ∑ j : Fin n, E.eig j * dotVec (E.basis j) ψ * dotVec (E.basis i) (E.basis j) := by
    conv_lhs => unfold dotVec hamOp
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← dotVec_smul_right (E.eig j * dotVec (E.basis j) ψ) (E.basis i) (E.basis j)]
    unfold dotVec
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hswap]
  simp_rw [E.orthonormal, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- `dotVec` of `iterOp (hamOp E) k ψ` with `eᵢ` equals `(E.eig i)^k * dotVec (E.basis i) ψ`. -/
theorem dotVec_basis_iterOp {n : Nat} (E : GappedEigenSystem n) (k : Nat) (i : Fin n)
    (ψ : Fin n → ℝ) :
    dotVec (E.basis i) (iterOp (hamOp E) k ψ) = (E.eig i) ^ k * dotVec (E.basis i) ψ := by
  induction k with
  | zero => simp [iterOp]
  | succ k ih =>
    change dotVec (E.basis i) (hamOp E (iterOp (hamOp E) k ψ)) = _
    rw [dotVec_basis_hamOp, ih]
    ring

/-- For `k ≥ 1`, `iterOp (hamOp E) k ψ` is an exact linear combination of the eigenbasis. -/
theorem iterOp_hamOp_eq_sum {n : Nat} (E : GappedEigenSystem n) (k : Nat) (hk : 1 ≤ k)
    (ψ : Fin n → ℝ) :
    iterOp (hamOp E) k ψ =
      fun x => ∑ i : Fin n, (E.eig i) ^ k * dotVec (E.basis i) ψ * E.basis i x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm]
  funext x
  change (∑ i : Fin n, E.eig i * dotVec (E.basis i) (iterOp (hamOp E) m ψ) * E.basis i x) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotVec_basis_iterOp]
  ring

/-- Eigen-coefficient extraction `⟨eᵢ, p(H) ψ⟩ = p(Eᵢ) ⟨eᵢ, ψ⟩`. -/
theorem dotVec_basis_polyOp {n : Nat} (E : GappedEigenSystem n) (p : ℝ[X]) (i : Fin n)
    (ψ : Fin n → ℝ) :
    dotVec (E.basis i) (polyOp (hamOp E) p ψ) = p.eval (E.eig i) * dotVec (E.basis i) ψ := by
  conv_lhs => unfold dotVec polyOp
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ k ∈ p.support,
      ∑ x : Fin n, E.basis i x * (p.coeff k * iterOp (hamOp E) k ψ x) =
        (p.coeff k * (E.eig i) ^ k) * dotVec (E.basis i) ψ := by
    intro k _
    have hs : ∑ x : Fin n, E.basis i x * (p.coeff k * iterOp (hamOp E) k ψ x) =
        p.coeff k * dotVec (E.basis i) (iterOp (hamOp E) k ψ) := by
      rw [← dotVec_smul_right (p.coeff k) (E.basis i) (iterOp (hamOp E) k ψ)]
      rfl
    rw [hs, dotVec_basis_iterOp]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, Polynomial.eval_eq_sum, Polynomial.sum_def]

/-- Bessel's inequality for any orthonormal system: `∑ i, ⟨eᵢ, ψ⟩² ≤ ‖ψ‖²`. -/
theorem bessel_inequality {n : Nat} (E : GappedEigenSystem n) (ψ : Fin n → ℝ) :
    ∑ i : Fin n, (dotVec (E.basis i) ψ) ^ 2 ≤ normSqVec ψ := by
  let proj : Fin n → ℝ := fun x => ∑ i : Fin n, dotVec (E.basis i) ψ * E.basis i x
  have hnonneg : 0 ≤ normSqVec (ψ - proj) := normSqVec_nonneg _
  have hdot_proj : dotVec ψ proj = ∑ i : Fin n, (dotVec (E.basis i) ψ) ^ 2 := by
    conv_lhs => unfold dotVec
    simp_rw [proj, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpull : ∑ x : Fin n, ψ x * (dotVec (E.basis i) ψ * E.basis i x) =
        dotVec (E.basis i) ψ * dotVec (E.basis i) ψ := by
      have hcomm : ∑ x : Fin n, ψ x * (dotVec (E.basis i) ψ * E.basis i x) =
          dotVec (E.basis i) ψ * dotVec ψ (E.basis i) := by
        rw [← dotVec_smul_right (dotVec (E.basis i) ψ) ψ (E.basis i)]
        unfold dotVec
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hcomm, dotVec_comm]
    rw [hpull, sq]
  have hnorm_proj : normSqVec proj = ∑ i : Fin n, (dotVec (E.basis i) ψ) ^ 2 := by
    rw [← dotVec_self]
    unfold dotVec proj
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin n,
        ∑ x : Fin n, ∑ j : Fin n,
          (dotVec (E.basis i) ψ * E.basis i x) * (dotVec (E.basis j) ψ * E.basis j x) =
        (dotVec (E.basis i) ψ) ^ 2 := by
      intro i
      rw [Finset.sum_comm]
      have hj : ∀ j : Fin n,
          ∑ x : Fin n, (dotVec (E.basis i) ψ * E.basis i x) *
            (dotVec (E.basis j) ψ * E.basis j x) =
          dotVec (E.basis i) ψ * dotVec (E.basis j) ψ * dotVec (E.basis i) (E.basis j) := by
        intro j
        unfold dotVec
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      simp_rw [hj, E.orthonormal, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single i]
      · simp [sq]
      · intro j _ hji
        simp [Ne.symm hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    refine Finset.sum_congr rfl fun i _ => hinner i
  have hexpand : normSqVec (ψ - proj) = normSqVec ψ - 2 * dotVec ψ proj + normSqVec proj := by
    unfold normSqVec dotVec
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by
      change (ψ x - proj x) ^ 2 = (ψ x) ^ 2 - 2 * (ψ x * proj x) + (proj x) ^ 2
      ring
  linarith

/-- Squared norm of `∑ i, cᵢ eᵢ` equals `∑ i, cᵢ²` by orthonormality. -/
theorem normSqVec_basis_lincomb {n : Nat} (E : GappedEigenSystem n) (c : Fin n → ℝ) :
    normSqVec (fun x => ∑ i : Fin n, c i * E.basis i x) = ∑ i : Fin n, (c i) ^ 2 := by
  rw [← dotVec_self]
  unfold dotVec
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  have hj : ∀ j : Fin n,
      ∑ x : Fin n, (c i * E.basis i x) * (c j * E.basis j x) =
        c i * c j * dotVec (E.basis i) (E.basis j) := by
    intro j
    unfold dotVec
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  simp_rw [hj, E.orthonormal, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i]
  · simp [sq]
  · intro j _ hji
    simp [Ne.symm hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Excited-subspace contraction of any polynomial `p` satisfying `p(0) = 0` or on vectors in
`span(E.basis)` (or when `E.basis` spans `ℝ^n`): on `ψ = ∑ i, cᵢ eᵢ` orthogonal to `e₀`,
if `|p(Eᵢ)| ≤ Δ` for all `i ≠ 0`, then `‖p(H) ψ‖² ≤ Δ² ‖ψ‖²`. -/
theorem polyOp_hamOp_excited_normSq_le {n : Nat} (E : GappedEigenSystem n) (p : ℝ[X])
    (Δ : ℝ) (_hΔ : 0 ≤ Δ)
    (hp : ∀ i : Fin n, i.1 ≠ 0 → |p.eval (E.eig i)| ≤ Δ)
    (c : Fin n → ℝ) (hc0 : c ⟨0, E.dim_pos⟩ = 0) :
    let ψ : Fin n → ℝ := fun x => ∑ i : Fin n, c i * E.basis i x
    normSqVec (polyOp (hamOp E) p ψ) ≤ Δ ^ 2 * normSqVec ψ := by
  intro ψ
  have hlin : polyOp (hamOp E) p ψ =
      fun x => ∑ i : Fin n, (p.eval (E.eig i) * c i) * E.basis i x := by
    funext x
    have hcoeff : ∀ i : Fin n, dotVec (E.basis i) ψ = c i := by
      intro i
      unfold dotVec ψ
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hj : ∀ j : Fin n, ∑ x : Fin n, E.basis i x * (c j * E.basis j x) =
          c j * dotVec (E.basis i) (E.basis j) := by
        intro j
        unfold dotVec
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      simp_rw [hj, E.orthonormal, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Ne.symm hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hk_iter : ∀ k : Nat, iterOp (hamOp E) k ψ =
        fun y => ∑ i : Fin n, (E.eig i) ^ k * c i * E.basis i y := by
      intro k
      induction k with
      | zero =>
        funext y
        simp [iterOp, ψ]
      | succ k ih =>
        funext y
        change hamOp E (iterOp (hamOp E) k ψ) y = _
        rw [ih]
        unfold hamOp
        refine Finset.sum_congr rfl fun i _ => ?_
        have hdot : dotVec (E.basis i) (fun z => ∑ j : Fin n, E.eig j ^ k * c j * E.basis j z) =
            E.eig i ^ k * c i := by
          conv_lhs => unfold dotVec
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          have hj : ∀ j : Fin n,
              ∑ z : Fin n, E.basis i z * (E.eig j ^ k * c j * E.basis j z) =
                E.eig j ^ k * c j * dotVec (E.basis i) (E.basis j) := by
            intro j
            unfold dotVec
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ => by ring
          simp_rw [hj, E.orthonormal, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji
            simp [Ne.symm hji]
          · intro hi
            exact absurd (Finset.mem_univ i) hi
        rw [hdot]
        ring
    have hexpand : ∀ k ∈ p.support, p.coeff k * iterOp (hamOp E) k ψ x =
        ∑ i : Fin n, p.coeff k * (E.eig i) ^ k * c i * E.basis i x := by
      intro k _
      rw [hk_iter k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    unfold polyOp
    rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsum_i : ∑ k ∈ p.support, p.coeff k * E.eig i ^ k * c i * E.basis i x =
        (∑ k ∈ p.support, p.coeff k * E.eig i ^ k) * c i * E.basis i x := by
      rw [Finset.sum_mul, Finset.sum_mul]
    rw [hsum_i, Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [hlin, normSqVec_basis_lincomb, normSqVec_basis_lincomb, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i.1 = 0
  · have hieq : i = ⟨0, E.dim_pos⟩ := Fin.ext hi
    rw [hieq, hc0]
    simp
  · have hpi : (p.eval (E.eig i)) ^ 2 ≤ Δ ^ 2 := by
      have habs := hp i hi
      nlinarith [sq_nonneg (p.eval (E.eig i)), abs_le.mp habs]
    calc
      (p.eval (E.eig i) * c i) ^ 2 = (p.eval (E.eig i)) ^ 2 * (c i) ^ 2 := by ring
      _ ≤ Δ ^ 2 * (c i) ^ 2 := mul_le_mul_of_nonneg_right hpi (sq_nonneg _)

/-! ## Section 2: Affine Spectral Map `L(E)` and ALV ('12) Chebyshev AGSP `K_ℓ(H)` -/

/-- Arad–Landau–Vazirani ('12) affine spectral rescaling `L(E) = (2E - (‖H‖ + γ)) / (‖H‖ - γ)`. -/
noncomputable def alvAffineMap (normH γ E : ℝ) : ℝ :=
  (2 * E - (normH + γ)) / (normH - γ)

/-- Polynomial representation of the affine map `L(X)`. -/
noncomputable def alvAffinePoly (normH γ : ℝ) : ℝ[X] :=
  Polynomial.C (2 / (normH - γ)) * Polynomial.X -
    Polynomial.C ((normH + γ) / (normH - γ))

/-- Evaluating `alvAffinePoly` recovers `alvAffineMap`. -/
theorem eval_alvAffinePoly (normH γ E : ℝ) :
    (alvAffinePoly normH γ).eval E = alvAffineMap normH γ E := by
  unfold alvAffinePoly alvAffineMap
  simp only [eval_sub, eval_mul, eval_C, eval_X]
  ring

/-- `alvAffinePoly` has degree at most `1`. -/
theorem natDegree_alvAffinePoly_le (normH γ : ℝ) :
    (alvAffinePoly normH γ).natDegree ≤ 1 := by
  unfold alvAffinePoly
  calc
    (Polynomial.C (2 / (normH - γ)) * Polynomial.X -
        Polynomial.C ((normH + γ) / (normH - γ))).natDegree
      ≤ max (Polynomial.C (2 / (normH - γ)) * Polynomial.X).natDegree
          (Polynomial.C ((normH + γ) / (normH - γ))).natDegree := natDegree_sub_le _ _
    _ ≤ 1 := by
        rw [natDegree_C]
        exact max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (Nat.zero_le 1)

/-- For every excited energy `E ∈ [γ, ‖H‖]`, `|L(E)| ≤ 1`. -/
theorem abs_alvAffineMap_le_one {normH γ E : ℝ} (hlt : γ < normH) (hlo : γ ≤ E)
    (hhi : E ≤ normH) : |alvAffineMap normH γ E| ≤ 1 := by
  have hden : 0 < normH - γ := sub_pos.mpr hlt
  unfold alvAffineMap
  rw [abs_le]
  constructor
  · rw [le_div_iff₀ hden]
    linarith
  · rw [div_le_one hden]
    linarith

/-- At the ground energy `E = 0`, `L(0) = -(1 + 2γ / (‖H‖ - γ))`. -/
theorem alvAffineMap_zero {normH γ : ℝ} (hlt : γ < normH) :
    alvAffineMap normH γ 0 = -(1 + 2 * γ / (normH - γ)) := by
  have hden : normH - γ ≠ 0 := (sub_pos.mpr hlt).ne'
  unfold alvAffineMap
  field_simp
  ring

/-- `T_ℓ(1 + δ) ≥ 1 + ℓ² δ` for all `δ ≥ 0` and `ℓ : Nat` (proved from the Chebyshev three-term
recurrence). -/
theorem chebyshev_T_one_add_ge {δ : ℝ} (hδ : 0 ≤ δ) (ℓ : Nat) :
    1 + (ℓ : ℝ) ^ 2 * δ ≤ (Polynomial.Chebyshev.T ℝ (ℓ : ℤ)).eval (1 + δ) := by
  have key : ∀ k : Nat,
      1 + (k : ℝ) ^ 2 * δ ≤ (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (1 + δ) ∧
      (2 * (k : ℝ) + 1) * δ ≤
        (Polynomial.Chebyshev.T ℝ ((k + 1 : Nat) : ℤ)).eval (1 + δ) -
        (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (1 + δ) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, Polynomial.Chebyshev.T_zero, eval_one, zero_add,
        Nat.cast_one, Polynomial.Chebyshev.T_one, eval_X]
      exact ⟨by nlinarith, by nlinarith⟩
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      have hrec : (Polynomial.Chebyshev.T ℝ ((k + 2 : Nat) : ℤ)).eval (1 + δ) =
          2 * (1 + δ) * (Polynomial.Chebyshev.T ℝ ((k + 1 : Nat) : ℤ)).eval (1 + δ) -
          (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (1 + δ) := by
        have h := Polynomial.Chebyshev.T_add_two ℝ (k : ℤ)
        have hcast : (k : ℤ) + 2 = ((k + 2 : Nat) : ℤ) := by omega
        have hcast1 : (k : ℤ) + 1 = ((k + 1 : Nat) : ℤ) := by omega
        rw [hcast, hcast1] at h
        rw [h]
        simp [eval_sub, eval_mul]
      have hk1 : 1 + ((k + 1 : Nat) : ℝ) ^ 2 * δ ≤
          (Polynomial.Chebyshev.T ℝ ((k + 1 : Nat) : ℤ)).eval (1 + δ) := by
        have hcast_r : ((k + 1 : Nat) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [hcast_r]
        linarith
      refine ⟨hk1, ?_⟩
      have hge1 : 1 ≤ (Polynomial.Chebyshev.T ℝ ((k + 1 : Nat) : ℤ)).eval (1 + δ) := by
        have : 0 ≤ ((k + 1 : Nat) : ℝ) ^ 2 * δ := by positivity
        linarith
      rw [show k + 1 + 1 = k + 2 by omega, hrec]
      have hcast_r : ((k + 1 : Nat) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hcast_r]
      nlinarith
  exact (key ℓ).1

/-- The normalization denominator `T_ℓ(L(0))` is strictly nonzero for every `0 < γ < ‖H‖`. -/
theorem chebyshev_T_alvAffineMap_zero_ne_zero {normH γ : ℝ} (hγ : 0 < γ) (hlt : γ < normH)
    (ℓ : Nat) : (Polynomial.Chebyshev.T ℝ (ℓ : ℤ)).eval (alvAffineMap normH γ 0) ≠ 0 := by
  have hden : 0 < normH - γ := sub_pos.mpr hlt
  have hδ : 0 ≤ 2 * γ / (normH - γ) := by positivity
  have hge : 1 ≤ (Polynomial.Chebyshev.T ℝ (ℓ : ℤ)).eval (1 + 2 * γ / (normH - γ)) := by
    have hg := chebyshev_T_one_add_ge hδ ℓ
    have hnn : 0 ≤ (ℓ : ℝ) ^ 2 * (2 * γ / (normH - γ)) := by positivity
    linarith
  rw [alvAffineMap_zero hlt, Polynomial.Chebyshev.T_eval_neg]
  rcases Int.units_eq_one_or (ℓ : ℤ).negOnePow with h | h <;> simp [h] <;> linarith

/-- The Arad–Landau–Vazirani ('12) Chebyshev AGSP polynomial
`K_ℓ(E) = T_ℓ(L(E)) / T_ℓ(L(0))` of degree at most `ℓ`. -/
noncomputable def chebAGSPPoly (normH γ : ℝ) (ℓ : Nat) : ℝ[X] :=
  Polynomial.C (1 / (Polynomial.Chebyshev.T ℝ (ℓ : ℤ)).eval (alvAffineMap normH γ 0)) *
    (Polynomial.Chebyshev.T ℝ (ℓ : ℤ)).comp (alvAffinePoly normH γ)

/-- `chebAGSPPoly` has polynomial degree at most `ℓ`. -/
theorem natDegree_chebAGSPPoly_le (normH γ : ℝ) (ℓ : Nat) :
    (chebAGSPPoly normH γ ℓ).natDegree ≤ ℓ := by
  unfold chebAGSPPoly
  calc
    (Polynomial.C _ * (Polynomial.Chebyshev.T ℝ (ℓ : ℤ)).comp (alvAffinePoly normH γ)).natDegree
      ≤ ((Polynomial.Chebyshev.T ℝ (ℓ : ℤ)).comp (alvAffinePoly normH γ)).natDegree :=
          natDegree_C_mul_le _ _
    _ ≤ (Polynomial.Chebyshev.T ℝ (ℓ : ℤ)).natDegree * (alvAffinePoly normH γ).natDegree :=
          natDegree_comp_le
    _ ≤ ℓ * 1 := by
          gcongr
          · rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
          · exact natDegree_alvAffinePoly_le normH γ
    _ = ℓ := mul_one ℓ

/-- Evaluating `chebAGSPPoly` at `E` gives `T_ℓ(L(E)) / T_ℓ(L(0))`. -/
theorem eval_chebAGSPPoly (normH γ E : ℝ) (ℓ : Nat) :
    (chebAGSPPoly normH γ ℓ).eval E =
      (Polynomial.Chebyshev.T ℝ (ℓ : ℤ)).eval (alvAffineMap normH γ E) /
        (Polynomial.Chebyshev.T ℝ (ℓ : ℤ)).eval (alvAffineMap normH γ 0) := by
  unfold chebAGSPPoly
  rw [eval_mul, eval_C, eval_comp, eval_alvAffinePoly]
  ring

/-- **Exact Ground-State Preservation (`K_ℓ(0) = 1`):** for any `0 < γ < ‖H‖` and any degree `ℓ`,
`chebAGSPPoly` evaluates identically to `1` at ground energy `0`. -/
theorem chebAGSPPoly_eval_zero {normH γ : ℝ} (hγ : 0 < γ) (hlt : γ < normH) (ℓ : Nat) :
    (chebAGSPPoly normH γ ℓ).eval 0 = 1 := by
  rw [eval_chebAGSPPoly]
  exact div_self (chebyshev_T_alvAffineMap_zero_ne_zero hγ hlt ℓ)

/-- **Operator Ground-State Preservation (`K_ℓ(H) |ψ₀⟩ = |ψ₀⟩`):**
acting on the exact ground state `E.basis ⟨0, E.dim_pos⟩`, the Chebyshev AGSP fixes `|ψ₀⟩`
identically for every degree `ℓ : Nat`. -/
theorem chebAGSP_ground_preservation {n : Nat} (E : GappedEigenSystem n) (ℓ : Nat) :
    polyOp (hamOp E) (chebAGSPPoly E.opNorm E.γ ℓ) (E.basis ⟨0, E.dim_pos⟩) =
      E.basis ⟨0, E.dim_pos⟩ := by
  rw [polyOp_hamOp_basis, E.ground_zero, chebAGSPPoly_eval_zero E.γ_pos E.γ_lt_opNorm ℓ]
  funext x
  ring

/-! ## Section 3: Sharp & Exponential Excited-State Damping `Δ_ℓ ≤ 2 exp(-2ℓ √(γ / ‖H‖))` -/

/-- Elementary analytic inequality: `exp(2r) ≤ (1 + r) / (1 - r)` for all `r ∈ [0, 1)`.
Proved by showing `g(r) = (1 + r) exp(-r) - (1 - r) exp(r)` has derivative
`g'(r) = r (exp(r) - exp(-r)) ≥ 0` on `[0, ∞)`. -/
theorem exp_two_mul_le_one_add_div_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Real.exp (2 * r) ≤ (1 + r) / (1 - r) := by
  let g : ℝ → ℝ := fun t => (1 + t) * Real.exp (-t) - (1 - t) * Real.exp t
  have hderiv : ∀ t : ℝ, HasDerivAt g (t * (Real.exp t - Real.exp (-t))) t := by
    intro t
    have hd1 : HasDerivAt (fun x : ℝ => (1 + x) * Real.exp (-x))
        (1 * Real.exp (-t) + (1 + t) * ((-1) * Real.exp (-t))) t := by
      have hx : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
      have he : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
        (hasDerivAt_neg t).exp
      convert hx.mul he using 1
      ring
    have hd2 : HasDerivAt (fun x : ℝ => (1 - x) * Real.exp x)
        ((-1) * Real.exp t + (1 - t) * Real.exp t) t := by
      have hx : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := (hasDerivAt_id t).const_sub 1
      have he : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
      convert hx.mul he using 1
    convert hd1.sub hd2 using 1
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 ≤ t := le_of_lt ht
      rw [(hderiv t).deriv]
      have hexp : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
      exact mul_nonneg ht0 (sub_nonneg.mpr hexp)
  have hg0 : g 0 ≤ g r := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr0) hr0
  have hg0_val : g 0 = 0 := by simp [g]
  have hprod : (1 - r) * Real.exp r ≤ (1 + r) * Real.exp (-r) := by
    have : 0 ≤ g r := by linarith
    dsimp [g] at this
    linarith
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hpos_exp : 0 < Real.exp r := Real.exp_pos r
  rw [le_div_iff₀ h1r]
  calc
    Real.exp (2 * r) * (1 - r) = (Real.exp r * Real.exp r) * (1 - r) := by
      rw [show (2 : ℝ) * r = r + r by ring, Real.exp_add]
    _ = Real.exp r * ((1 - r) * Real.exp r) := by ring
    _ ≤ Real.exp r * ((1 + r) * Real.exp (-r)) :=
      mul_le_mul_of_nonneg_left hprod hpos_exp.le
    _ = (1 + r) * (Real.exp r * Real.exp (-r)) := by ring
    _ = 1 + r := by rw [← Real.exp_add]; simp

/-- Exact Chebyshev evaluation on hyperbolic argument `(u + u⁻¹) / 2`:
`T_ℓ((u + u⁻¹) / 2) = (u^ℓ + (u^ℓ)⁻¹) / 2` for every `u ≠ 0` and `ℓ : Nat`. -/
theorem chebyshev_T_half_add_inv {u : ℝ} (hu : u ≠ 0) (ℓ : Nat) :
    (Polynomial.Chebyshev.T ℝ (ℓ : ℤ)).eval ((u + u⁻¹) / 2) = (u ^ ℓ + (u ^ ℓ)⁻¹) / 2 := by
  induction ℓ using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [Polynomial.Chebyshev.T_zero]
    | 1 => simp [Polynomial.Chebyshev.T_one]
    | m + 2 =>
      have hrec := Polynomial.Chebyshev.T_add_two ℝ (m : ℤ)
      have hcast : (m : ℤ) + 2 = ((m + 2 : Nat) : ℤ) := by omega
      have hcast1 : (m : ℤ) + 1 = ((m + 1 : Nat) : ℤ) := by omega
      rw [hcast, hcast1] at hrec
      rw [hrec, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      have hm : u ^ m ≠ 0 := pow_ne_zero m hu
      field_simp
      ring

/-- Algebraic identity connecting `(‖H‖ + γ) / (‖H‖ - γ)` to `(u + u⁻¹) / 2` at
`u = (1 + √(γ / ‖H‖)) / (1 - √(γ / ‖H‖))`. -/
theorem normH_add_gamma_div_sub_eq_half_add_inv {normH γ : ℝ} (hγ : 0 < γ) (hlt : γ < normH) :
    let r := Real.sqrt (γ / normH)
    let u := (1 + r) / (1 - r)
    (normH + γ) / (normH - γ) = (u + u⁻¹) / 2 := by
  intro r u
  have hnorm : 0 < normH := lt_trans hγ hlt
  have hr_sq : r ^ 2 = γ / normH := Real.sq_sqrt (div_pos hγ hnorm).le
  have hr_lt : r < 1 := by
    have hdiv : γ / normH < 1 := (div_lt_one hnorm).mpr hlt
    calc
      r = Real.sqrt (γ / normH) := rfl
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (div_pos hγ hnorm).le hdiv
      _ = 1 := Real.sqrt_one
  have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr_lt).ne'
  have h1pr : 1 + r ≠ 0 := by
    have : 0 ≤ r := Real.sqrt_nonneg _
    linarith
  have hden : normH - γ ≠ 0 := (sub_pos.mpr hlt).ne'
  have hnorm_ne : normH ≠ 0 := hnorm.ne'
  dsimp [u]
  field_simp
  have hr_sq' : r ^ 2 * normH = γ := by
    rw [hr_sq]
    field_simp
  nlinarith [hr_sq']

/-- Lower bound on `|T_ℓ(L(0))|` in terms of the sharp contraction base `u = (1 + r) / (1 - r)`
where `r = √(γ / ‖H‖)`: `u^ℓ / 2 ≤ |T_ℓ(L(0))|`. -/
theorem abs_cheb_T_alvAffineMap_zero_ge_sharp {normH γ : ℝ} (hγ : 0 < γ) (hlt : γ < normH)
    (ℓ : Nat) :
    let r := Real.sqrt (γ / normH)
    ((1 + r) / (1 - r)) ^ ℓ / 2 ≤
      |(Polynomial.Chebyshev.T ℝ (ℓ : ℤ)).eval (alvAffineMap normH γ 0)| := by
  intro r
  have hnorm : 0 < normH := lt_trans hγ hlt
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r < 1 := by
    have hdiv : γ / normH < 1 := (div_lt_one hnorm).mpr hlt
    calc
      r = Real.sqrt (γ / normH) := rfl
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (div_pos hγ hnorm).le hdiv
      _ = 1 := Real.sqrt_one
  let u := (1 + r) / (1 - r)
  have hu_pos : 0 < u := div_pos (by linarith) (by linarith)
  have heq : -alvAffineMap normH γ 0 = (u + u⁻¹) / 2 := by
    rw [alvAffineMap_zero hlt, neg_neg]
    have hden : normH - γ ≠ 0 := (sub_pos.mpr hlt).ne'
    have hsum : 1 + 2 * γ / (normH - γ) = (normH + γ) / (normH - γ) := by
      field_simp
      ring
    rw [hsum]
    exact normH_add_gamma_div_sub_eq_half_add_inv hγ hlt
  have hneg : |(Polynomial.Chebyshev.T ℝ (ℓ : ℤ)).eval (alvAffineMap normH γ 0)| =
      |(Polynomial.Chebyshev.T ℝ (ℓ : ℤ)).eval (-alvAffineMap normH γ 0)| := by
    rw [Polynomial.Chebyshev.T_eval_neg, abs_mul]
    rcases Int.units_eq_one_or (ℓ : ℤ).negOnePow with h | h <;> simp [h]
  rw [hneg, heq, chebyshev_T_half_add_inv hu_pos.ne' ℓ]
  have hpos_val : 0 ≤ (u ^ ℓ + (u ^ ℓ)⁻¹) / 2 := by positivity
  rw [abs_of_nonneg hpos_val]
  have hinv_nn : 0 ≤ (u ^ ℓ)⁻¹ := by positivity
  linarith

/-- **Sharp Rational-Root Damping Bound for `K_ℓ`:**
for every excited eigenvalue `E ∈ [γ, ‖H‖]`,
`|K_ℓ(E)| ≤ 2 * ((1 - √(γ / ‖H‖)) / (1 + √(γ / ‖H‖))) ^ ℓ`. -/
theorem chebAGSP_sharp_damping {normH γ E : ℝ} (hγ : 0 < γ) (hlt : γ < normH)
    (hlo : γ ≤ E) (hhi : E ≤ normH) (ℓ : Nat) :
    |(chebAGSPPoly normH γ ℓ).eval E| ≤
      2 * ((1 - Real.sqrt (γ / normH)) / (1 + Real.sqrt (γ / normH))) ^ ℓ := by
  let r := Real.sqrt (γ / normH)
  have hnorm : 0 < normH := lt_trans hγ hlt
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r < 1 := by
    have hdiv : γ / normH < 1 := (div_lt_one hnorm).mpr hlt
    calc
      r = Real.sqrt (γ / normH) := rfl
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (div_pos hγ hnorm).le hdiv
      _ = 1 := Real.sqrt_one
  have hnum_le : |(Polynomial.Chebyshev.T ℝ (ℓ : ℤ)).eval (alvAffineMap normH γ E)| ≤ 1 :=
    Polynomial.Chebyshev.abs_eval_T_real_le_one (ℓ : ℤ) (abs_alvAffineMap_le_one hlt hlo hhi)
  have hden_ge := abs_cheb_T_alvAffineMap_zero_ge_sharp hγ hlt ℓ
  have hden_pos : 0 < |(Polynomial.Chebyshev.T ℝ (ℓ : ℤ)).eval (alvAffineMap normH γ 0)| :=
    abs_pos.mpr (chebyshev_T_alvAffineMap_zero_ne_zero hγ hlt ℓ)
  have hu_pos : 0 < (1 + r) / (1 - r) := div_pos (by linarith) (by linarith)
  have hu_pow_pos : 0 < ((1 + r) / (1 - r)) ^ ℓ / 2 := by positivity
  rw [eval_chebAGSPPoly, abs_div]
  calc
    |(Polynomial.Chebyshev.T ℝ (ℓ : ℤ)).eval (alvAffineMap normH γ E)| /
        |(Polynomial.Chebyshev.T ℝ (ℓ : ℤ)).eval (alvAffineMap normH γ 0)|
      ≤ 1 / |(Polynomial.Chebyshev.T ℝ (ℓ : ℤ)).eval (alvAffineMap normH γ 0)| :=
          div_le_div_of_nonneg_right hnum_le hden_pos.le
    _ ≤ 1 / (((1 + r) / (1 - r)) ^ ℓ / 2) :=
          one_div_le_one_div_of_le hu_pow_pos hden_ge
    _ = 2 * ((1 - r) / (1 + r)) ^ ℓ := by
          rw [div_pow, div_pow]
          have h1pr : 1 + r ≠ 0 := by linarith
          have h1mr : 1 - r ≠ 0 := by linarith
          field_simp

/-- **Exponential Excited-State Damping Bound (ALV '12):**
for every `0 < γ < ‖H‖`, `E ∈ [γ, ‖H‖]`, and degree `ℓ : Nat`,
`|K_ℓ(E)| ≤ 2 * exp(-2 * ℓ * √(γ / ‖H‖))`. -/
theorem chebAGSP_exp_damping {normH γ E : ℝ} (hγ : 0 < γ) (hlt : γ < normH)
    (hlo : γ ≤ E) (hhi : E ≤ normH) (ℓ : Nat) :
    |(chebAGSPPoly normH γ ℓ).eval E| ≤
      2 * Real.exp (-2 * (ℓ : ℝ) * Real.sqrt (γ / normH)) := by
  let r := Real.sqrt (γ / normH)
  have hnorm : 0 < normH := lt_trans hγ hlt
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r < 1 := by
    have hdiv : γ / normH < 1 := (div_lt_one hnorm).mpr hlt
    calc
      r = Real.sqrt (γ / normH) := rfl
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (div_pos hγ hnorm).le hdiv
      _ = 1 := Real.sqrt_one
  have hexp := exp_two_mul_le_one_add_div_one_sub hr0 hr1
  have hinv : (1 - r) / (1 + r) ≤ Real.exp (-(2 * r)) := by
    have hexp_pos : 0 < Real.exp (2 * r) := Real.exp_pos _
    have hinv1 := one_div_le_one_div_of_le hexp_pos hexp
    rw [one_div_div, one_div] at hinv1
    rwa [Real.exp_neg]
  have hpow : ((1 - r) / (1 + r)) ^ ℓ ≤ Real.exp (-2 * (ℓ : ℝ) * r) := by
    have hnn : 0 ≤ (1 - r) / (1 + r) := by positivity
    have hpow_le := pow_le_pow_left₀ hnn hinv ℓ
    have hexp_pow : (Real.exp (-(2 * r))) ^ ℓ = Real.exp (-2 * (ℓ : ℝ) * r) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rwa [hexp_pow] at hpow_le
  exact le_trans (chebAGSP_sharp_damping hγ hlt hlo hhi ℓ) (by linarith)

/-- **Operator Excited-Subspace Contraction:**
on any excited state `ψ = ∑_{i ≠ 0} cᵢ |eᵢ⟩`, the Chebyshev AGSP contracts squared norm by
`‖K_ℓ(H) ψ‖² ≤ (2 exp(-2ℓ √(γ / ‖H‖)))² ‖ψ‖²`. -/
theorem chebAGSP_excited_contraction {n : Nat} (E : GappedEigenSystem n) (ℓ : Nat)
    (c : Fin n → ℝ) (hc0 : c ⟨0, E.dim_pos⟩ = 0) :
    let ψ : Fin n → ℝ := fun x => ∑ i : Fin n, c i * E.basis i x
    normSqVec (polyOp (hamOp E) (chebAGSPPoly E.opNorm E.γ ℓ) ψ) ≤
      (2 * Real.exp (-2 * (ℓ : ℝ) * Real.sqrt (E.γ / E.opNorm))) ^ 2 * normSqVec ψ := by
  refine polyOp_hamOp_excited_normSq_le E (chebAGSPPoly E.opNorm E.γ ℓ)
    (2 * Real.exp (-2 * (ℓ : ℝ) * Real.sqrt (E.γ / E.opNorm))) (by positivity) ?_ c hc0
  intro i hi
  obtain ⟨hlo, hhi⟩ := E.excited_bounds i hi
  exact chebAGSP_exp_damping E.γ_pos E.γ_lt_opNorm hlo hhi ℓ

/-! ## Section 4: MPO Operator Schmidt-Rank Bounds `D_AGSP(ℓ)` Across Any 1D Cut -/

/-- Explicit finite-dimensional matrix type `Fin m → Fin m → ℝ`. -/
abbrev RealMat (m : Nat) := Fin m → Fin m → ℝ

/-- Matrix multiplication on `RealMat m`. -/
def matMul {m : Nat} (A B : RealMat m) : RealMat m :=
  fun i k => ∑ j : Fin m, A i j * B j k

/-- Matrix addition on `RealMat m`. -/
def matAdd {m : Nat} (A B : RealMat m) : RealMat m :=
  fun i j => A i j + B i j

/-- Matrix scalar multiplication on `RealMat m`. -/
def matSmul {m : Nat} (c : ℝ) (A : RealMat m) : RealMat m :=
  fun i j => c * A i j

/-- Identity matrix on `RealMat m`. -/
def matId (m : Nat) : RealMat m :=
  fun i j => if i = j then 1 else 0

/-- Kronecker product `A ⊗ B` acting on `Fin dL × Fin dR`. -/
def kronMat {dL dR : Nat} (A : RealMat dL) (B : RealMat dR) :
    (Fin dL × Fin dR) → (Fin dL × Fin dR) → ℝ :=
  fun (iL, iR) (jL, jR) => A iL jL * B iR jR

/-- Product of two bipartite operators `M₁ M₂` on `Fin dL × Fin dR`. -/
def bipMatMul {dL dR : Nat}
    (M₁ M₂ : (Fin dL × Fin dR) → (Fin dL × Fin dR) → ℝ) :
    (Fin dL × Fin dR) → (Fin dL × Fin dR) → ℝ :=
  fun x z => ∑ y : Fin dL × Fin dR, M₁ x y * M₂ y z

/-- Identity operator on `Fin dL × Fin dR`. -/
def bipMatId (dL dR : Nat) : (Fin dL × Fin dR) → (Fin dL × Fin dR) → ℝ :=
  fun x y => if x = y then 1 else 0

/-- `kronMat (matId dL) (matId dR) = bipMatId dL dR`. -/
theorem kronMat_id (dL dR : Nat) :
    kronMat (matId dL) (matId dR) = bipMatId dL dR := by
  funext ⟨iL, iR⟩ ⟨jL, jR⟩
  unfold kronMat matId bipMatId
  by_cases hL : iL = jL <;> by_cases hR : iR = jR <;> simp [hL, hR]

/-- Fundamental Kronecker product composition law: `(A₁ ⊗ B₁) (A₂ ⊗ B₂) = (A₁ A₂) ⊗ (B₁ B₂)`. -/
theorem kronMat_mul {dL dR : Nat} (A₁ A₂ : RealMat dL) (B₁ B₂ : RealMat dR) :
    bipMatMul (kronMat A₁ B₁) (kronMat A₂ B₂) =
      kronMat (matMul A₁ A₂) (matMul B₁ B₂) := by
  funext ⟨iL, iR⟩ ⟨kL, kR⟩
  unfold bipMatMul kronMat matMul
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun jL _ => Finset.sum_congr rfl fun jR _ => ?_
  ring

/-- A finite-rank bipartite operator decomposition `∑ (A, B) ∈ terms, A ⊗ B` across a 1D cut. -/
abbrev BipartiteDecomp (dL dR : Nat) := List (RealMat dL × RealMat dR)

/-- Evaluated bipartite matrix of a `BipartiteDecomp`. -/
def BipartiteDecomp.eval {dL dR : Nat} (D : BipartiteDecomp dL dR) :
    (Fin dL × Fin dR) → (Fin dL × Fin dR) → ℝ :=
  fun x y => (D.map fun pr => kronMat pr.1 pr.2 x y).sum

/-- Scalar scaling of a bipartite decomposition preserves Schmidt rank (`List.length`). -/
def decompSmul {dL dR : Nat} (c : ℝ) (D : BipartiteDecomp dL dR) : BipartiteDecomp dL dR :=
  D.map fun pr => (matSmul c pr.1, pr.2)

/-- Addition of bipartite decompositions sums their Schmidt ranks. -/
def decompAdd {dL dR : Nat} (D₁ D₂ : BipartiteDecomp dL dR) : BipartiteDecomp dL dR :=
  D₁ ++ D₂

/-- Multiplication of bipartite decompositions multiplies their Schmidt ranks (`r₁ * r₂`). -/
def decompMul {dL dR : Nat} (D₁ D₂ : BipartiteDecomp dL dR) : BipartiteDecomp dL dR :=
  D₁.flatMap fun pr₁ => D₂.map fun pr₂ => (matMul pr₁.1 pr₂.1, matMul pr₁.2 pr₂.2)

/-- `decompSmul` evaluates to scalar multiple. -/
theorem decompSmul_eval {dL dR : Nat} (c : ℝ) (D : BipartiteDecomp dL dR)
    (x y : Fin dL × Fin dR) :
    (decompSmul c D).eval x y = c * D.eval x y := by
  unfold decompSmul BipartiteDecomp.eval
  induction D with
  | nil => simp
  | cons pr rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hk : kronMat (matSmul c pr.1) pr.2 x y = c * kronMat pr.1 pr.2 x y := by
      unfold kronMat matSmul
      ring
    rw [hk, ih]
    ring

/-- `decompAdd` evaluates to sum of evaluations. -/
theorem decompAdd_eval {dL dR : Nat} (D₁ D₂ : BipartiteDecomp dL dR)
    (x y : Fin dL × Fin dR) :
    (decompAdd D₁ D₂).eval x y = D₁.eval x y + D₂.eval x y := by
  unfold decompAdd BipartiteDecomp.eval
  rw [List.map_append, List.sum_append]

/-- Helper for `decompMul` on a single term `(A, B)`. -/
private theorem decompMul_singleton_eval {dL dR : Nat} (A : RealMat dL) (B : RealMat dR)
    (D₂ : BipartiteDecomp dL dR) (x y : Fin dL × Fin dR) :
    (BipartiteDecomp.eval (D₂.map fun pr₂ => (matMul A pr₂.1, matMul B pr₂.2))) x y =
      bipMatMul (kronMat A B) (BipartiteDecomp.eval D₂) x y := by
  induction D₂ with
  | nil => simp [BipartiteDecomp.eval, bipMatMul]
  | cons pr₂ rest ih =>
    have hcons : BipartiteDecomp.eval (pr₂ :: rest) =
        fun u v => kronMat pr₂.1 pr₂.2 u v + BipartiteDecomp.eval rest u v := by
      funext u v
      simp [BipartiteDecomp.eval]
    have hleft : BipartiteDecomp.eval
          ((pr₂ :: rest).map fun p => (matMul A p.1, matMul B p.2)) x y =
        kronMat (matMul A pr₂.1) (matMul B pr₂.2) x y +
          BipartiteDecomp.eval (rest.map fun p => (matMul A p.1, matMul B p.2)) x y := by
      simp [BipartiteDecomp.eval]
    have hk : kronMat (matMul A pr₂.1) (matMul B pr₂.2) x y =
        bipMatMul (kronMat A B) (kronMat pr₂.1 pr₂.2) x y := by
      rw [kronMat_mul]
    rw [hleft, ih, hk, hcons]
    unfold bipMatMul
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => by ring

/-- `decompMul` evaluates to bipartite matrix product `bipMatMul`. -/
theorem decompMul_eval {dL dR : Nat} (D₁ D₂ : BipartiteDecomp dL dR) :
    (decompMul D₁ D₂).eval = bipMatMul D₁.eval D₂.eval := by
  induction D₁ with
  | nil =>
    funext x y
    simp [decompMul, BipartiteDecomp.eval, bipMatMul]
  | cons pr₁ rest ih =>
    funext x y
    have hleft : (decompMul (pr₁ :: rest) D₂).eval x y =
        BipartiteDecomp.eval (D₂.map fun pr₂ => (matMul pr₁.1 pr₂.1, matMul pr₁.2 pr₂.2)) x y +
          (decompMul rest D₂).eval x y := by
      unfold decompMul BipartiteDecomp.eval
      simp [List.flatMap_cons, List.map_append, List.sum_append]
    have hcons : BipartiteDecomp.eval (pr₁ :: rest) =
        fun u v => kronMat pr₁.1 pr₁.2 u v + BipartiteDecomp.eval rest u v := by
      funext u v
      simp [BipartiteDecomp.eval]
    have ih_xy : (decompMul rest D₂).eval x y =
        bipMatMul (BipartiteDecomp.eval rest) (BipartiteDecomp.eval D₂) x y :=
      congrFun (congrFun ih x) y
    rw [hleft, decompMul_singleton_eval, ih_xy]
    change bipMatMul (kronMat pr₁.1 pr₁.2) (BipartiteDecomp.eval D₂) x y +
        bipMatMul (BipartiteDecomp.eval rest) (BipartiteDecomp.eval D₂) x y =
      bipMatMul (BipartiteDecomp.eval (pr₁ :: rest)) (BipartiteDecomp.eval D₂) x y
    rw [hcons]
    unfold bipMatMul
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => by ring

/-- Length (operator Schmidt rank) of `decompMul`. -/
theorem decompMul_length {dL dR : Nat} (D₁ D₂ : BipartiteDecomp dL dR) :
    (decompMul D₁ D₂).length = D₁.length * D₂.length := by
  unfold decompMul
  induction D₁ with
  | nil => simp
  | cons _ rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]
    ring

/-- Length of `decompAdd`. -/
theorem decompAdd_length {dL dR : Nat} (D₁ D₂ : BipartiteDecomp dL dR) :
    (decompAdd D₁ D₂).length = D₁.length + D₂.length :=
  List.length_append

/-- Length of `decompSmul`. -/
theorem decompSmul_length {dL dR : Nat} (c : ℝ) (D : BipartiteDecomp dL dR) :
    (decompSmul c D).length = D.length :=
  List.length_map _

/-- Power of a bipartite decomposition. -/
def decompPow {dL dR : Nat} (D : BipartiteDecomp dL dR) : Nat → BipartiteDecomp dL dR
  | 0 => [(matId dL, matId dR)]
  | k + 1 => decompMul D (decompPow D k)

/-- `decompPow` has length `(D.length) ^ k`. -/
theorem decompPow_length {dL dR : Nat} (D : BipartiteDecomp dL dR) (k : Nat) :
    (decompPow D k).length = D.length ^ k := by
  induction k with
  | zero => simp [decompPow]
  | succ k ih =>
    rw [decompPow, decompMul_length, ih, pow_succ']

/-- `decompPow` evaluates to the `k`-th matrix power under `bipMatMul`. -/
def bipMatPow {dL dR : Nat} (M : (Fin dL × Fin dR) → (Fin dL × Fin dR) → ℝ) :
    Nat → (Fin dL × Fin dR) → (Fin dL × Fin dR) → ℝ
  | 0 => bipMatId dL dR
  | k + 1 => bipMatMul M (bipMatPow M k)

/-- `decompPow` correctness: `(decompPow D k).eval = bipMatPow D.eval k`. -/
theorem decompPow_eval {dL dR : Nat} (D : BipartiteDecomp dL dR) (k : Nat) :
    (decompPow D k).eval = bipMatPow D.eval k := by
  induction k with
  | zero =>
    funext x y
    unfold decompPow BipartiteDecomp.eval bipMatPow
    simp [kronMat_id]
  | succ k ih =>
    rw [decompPow, decompMul_eval, ih, bipMatPow]

/-- Polynomial of degree `≤ ℓ` applied to a bipartite decomposition `D`. -/
def decompPolyTrunc {dL dR : Nat} (D : BipartiteDecomp dL dR) (c : Nat → ℝ) :
    Nat → BipartiteDecomp dL dR
  | 0 => decompSmul (c 0) (decompPow D 0)
  | k + 1 => decompAdd (decompPolyTrunc D c k) (decompSmul (c (k + 1)) (decompPow D (k + 1)))

/-- Canonical MPO operator Schmidt-rank upper bound `D_AGSP(r, ℓ) = (ℓ + 1) * (r + 2) ^ ℓ` across
any 1D cut where the crossing term has rank `r` (`r ≤ d²` for nearest-neighbor `d`-dim chains),
so `H = H_L ⊗ I + I ⊗ H_R + H_cross` has rank `r + 2`. -/
def dAGSP (r ℓ : Nat) : Nat :=
  (ℓ + 1) * (r + 2) ^ ℓ

/-- Exact operator Schmidt-rank bound: any polynomial of degree `≤ ℓ` in a 1D bipartite Hamiltonian
`H = H_L ⊗ I + I ⊗ H_R + H_cross` (where `H_cross` has rank `r`) has a bipartite decomposition of
rank at most `dAGSP r ℓ = (ℓ + 1) * (r + 2) ^ ℓ`, evaluating identically to `∑_{k ≤ ℓ} c_k H^k`. -/
theorem mpo_schmidt_rank_bound {dL dR : Nat} (H_L : RealMat dL) (H_R : RealMat dR)
    (H_cross : BipartiteDecomp dL dR) (c : Nat → ℝ) (ℓ : Nat) :
    let H_decomp : BipartiteDecomp dL dR := [(H_L, matId dR), (matId dL, H_R)] ++ H_cross
    (decompPolyTrunc H_decomp c ℓ).length ≤ dAGSP H_cross.length ℓ ∧
      ∀ x y, (decompPolyTrunc H_decomp c ℓ).eval x y =
        ∑ k ∈ Finset.range (ℓ + 1), c k * bipMatPow H_decomp.eval k x y := by
  intro H_decomp
  have hlen_H : H_decomp.length = H_cross.length + 2 := by
    simp [H_decomp]
  induction ℓ with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [decompPolyTrunc, decompSmul_length, decompPow_length, dAGSP]
    · intro x y
      simp [decompPolyTrunc, decompSmul_eval, decompPow_eval]
  | succ m ih =>
    obtain ⟨ih_len, ih_eval⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [decompPolyTrunc, decompAdd_length, decompSmul_length, decompPow_length, hlen_H]
      have hmono : dAGSP H_cross.length m ≤ (m + 1) * (H_cross.length + 2) ^ (m + 1) := by
        unfold dAGSP
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      calc
        (decompPolyTrunc H_decomp c m).length + (H_cross.length + 2) ^ (m + 1)
          ≤ (m + 1) * (H_cross.length + 2) ^ (m + 1) + (H_cross.length + 2) ^ (m + 1) :=
              Nat.add_le_add_right (ih_len.trans hmono) _
        _ = (m + 2) * (H_cross.length + 2) ^ (m + 1) := by ring
        _ = dAGSP H_cross.length (m + 1) := rfl
    · intro x y
      rw [decompPolyTrunc, decompAdd_eval, decompSmul_eval, decompPow_eval, ih_eval,
        ← Finset.sum_range_succ (fun k => c k * bipMatPow H_decomp.eval k x y) (m + 1)]

/-! ## Section 5: Executable `decide` Witnesses & Gapless `GI13` `H_prop` Negative Control -/

/-- Exact rational Chebyshev polynomial evaluation `T_ℓ(q)` via the three-term recurrence. -/
def chebEvalRat : Nat → ℚ → ℚ
  | 0, _ => 1
  | 1, q => q
  | k + 2, q => 2 * q * chebEvalRat (k + 1) q - chebEvalRat k q

/-- Exact rational affine map `L(E) = (2E - (‖H‖ + γ)) / (‖H‖ - γ)`. -/
def alvAffineRat (normH γ E : ℚ) : ℚ :=
  (2 * E - (normH + γ)) / (normH - γ)

/-- Exact rational Chebyshev AGSP `K_ℓ(E) = T_ℓ(L(E)) / T_ℓ(L(0))`. -/
def chebAGSPRat (normH γ : ℚ) (ℓ : Nat) (E : ℚ) : ℚ :=
  chebEvalRat ℓ (alvAffineRat normH γ E) / chebEvalRat ℓ (alvAffineRat normH γ 0)

/-- Bridge between `chebEvalRat` and Mathlib's `Polynomial.Chebyshev.T`. -/
theorem chebEvalRat_eq_eval_T (ℓ : Nat) (q : ℚ) :
    (chebEvalRat ℓ q : ℝ) = (Polynomial.Chebyshev.T ℝ (ℓ : ℤ)).eval (q : ℝ) := by
  induction ℓ using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [chebEvalRat, Polynomial.Chebyshev.T_zero]
    | 1 => simp [chebEvalRat, Polynomial.Chebyshev.T_one]
    | m + 2 =>
      have hrec := Polynomial.Chebyshev.T_add_two ℝ (m : ℤ)
      have hcast : (m : ℤ) + 2 = ((m + 2 : Nat) : ℤ) := by omega
      have hcast1 : (m : ℤ) + 1 = ((m + 1 : Nat) : ℤ) := by omega
      rw [hcast, hcast1] at hrec
      rw [chebEvalRat, hrec]
      push_cast
      rw [ih (m + 1) (by omega), ih m (by omega)]
      simp [eval_sub, eval_mul]

/-- Exact cleared-integer homogeneous Chebyshev recurrence `T̃_ℓ(num, den) = den^ℓ * T_ℓ(num / den)`
so kernel `decide` evaluates exact Chebyshev AGSP bounds in pure `Int` arithmetic. -/
def chebEvalHomogInt : Nat → Int → Int → Int
  | 0, _, _ => 1
  | 1, num, _ => num
  | k + 2, num, den =>
      2 * num * chebEvalHomogInt (k + 1) num den -
        den * den * chebEvalHomogInt k num den

/-- Cleared-integer affine numerator `num(E) = 2 * E - (normH + γ)` (common denominator
`den = normH - γ`). -/
def alvAffineNumInt (normH γ E : Int) : Int :=
  2 * E - (normH + γ)

/-- Concrete kernel `decide` witness of Chebyshev AGSP ground-state preservation and exponential
damping for `‖H‖ = 5, γ = 1` (`den = 4`, `L(0) = -6/4 = -3/2`) at degrees `ℓ = 2` (`7/2` denominator,
`Δ₂ ≤ 2/7`) and `ℓ = 4` (`47/2` denominator, `Δ₄ ≤ 2/47`). -/
theorem chebAGSP_witness_decide :
    let den : Int := 5 - 1
    let n0 := alvAffineNumInt 5 1 0
    (chebEvalHomogInt 2 n0 den = 56) ∧
    (∀ E ∈ ([1, 2, 3, 4, 5] : List Int),
      7 * |chebEvalHomogInt 2 (alvAffineNumInt 5 1 E) den| ≤ 2 * |chebEvalHomogInt 2 n0 den|) ∧
    (chebEvalHomogInt 4 n0 den = 6016) ∧
    (∀ E ∈ ([1, 2, 3, 4, 5] : List Int),
      47 * |chebEvalHomogInt 4 (alvAffineNumInt 5 1 E) den| ≤ 2 * |chebEvalHomogInt 4 n0 den|) := by
  decide

/-- Exact rational Chebyshev AGSP witness verified via `norm_num`. -/
theorem chebAGSP_witness_rat :
    chebAGSPRat 5 1 2 0 = 1 ∧
    (∀ E ∈ ([1, 2, 3, 4, 5] : List ℚ), |chebAGSPRat 5 1 2 E| ≤ 2 / 7) ∧
    chebAGSPRat 5 1 4 0 = 1 ∧
    (∀ E ∈ ([1, 2, 3, 4, 5] : List ℚ), |chebAGSPRat 5 1 4 E| ≤ 2 / 47) := by
  norm_num [chebAGSPRat, chebEvalRat, alvAffineRat]

/-- Concrete kernel `decide` witness for MPO Schmidt-rank growth `dAGSP r ℓ = (ℓ + 1)(r + 2)^ℓ`
on qubit (`d = 2, r = 4`) and qutrit (`d = 3, r = 9`) 1D chains. -/
theorem schmidt_rank_witness_decide :
    dAGSP 4 2 = 108 ∧ dAGSP 4 3 = 864 ∧ dAGSP 9 2 = 363 := by
  decide

/-- Analytic upper bound `1 - cos(π / (2T + 2)) ≤ 2 / (T + 1)²` matching
`PNP.GI13Quantum1D.hprop_inv_sq_lower_bound` (`1 / (2(T + 1)²) ≤ 1 - cos(π / (2T + 2))`). -/
theorem hprop_gap_upper_bound (T : Nat) :
    1 - Real.cos (Real.pi / (2 * (T : ℝ) + 2)) ≤ 2 / ((T : ℝ) + 1) ^ 2 := by
  let θ := Real.pi / (2 * (T : ℝ) + 2)
  have hcos : 1 - Real.cos θ = 2 * (Real.sin (θ / 2)) ^ 2 := by
    have h2 : Real.cos θ = Real.cos (2 * (θ / 2)) := by ring_nf
    rw [h2, Real.cos_two_mul]
    have h1 := Real.sin_sq_add_cos_sq (θ / 2)
    linarith
  have hθ_nn : 0 ≤ θ / 2 := by positivity
  have hsin : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le hθ_nn
  have hsin_nn : 0 ≤ Real.sin (θ / 2) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi hθ_nn
    have hT : (1 : ℝ) ≤ (T : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) T]
    have hdiv : θ / 2 = Real.pi / (4 * ((T : ℝ) + 1)) := by
      dsimp [θ]
      field_simp
      ring
    rw [hdiv]
    have h4 : (1 : ℝ) ≤ 4 * ((T : ℝ) + 1) := by linarith
    exact div_le_self Real.pi_pos.le h4
  have hsq : (Real.sin (θ / 2)) ^ 2 ≤ (θ / 2) ^ 2 := sq_le_sq' (by linarith) hsin
  have hpi : Real.pi < 4 := lt_trans Real.pi_lt_d2 (by norm_num)
  have hden : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have hth_eq : 2 * (θ / 2) ^ 2 = Real.pi ^ 2 / (8 * ((T : ℝ) + 1) ^ 2) := by
    dsimp [θ]
    field_simp
    ring
  rw [hcos]
  calc
    2 * (Real.sin (θ / 2)) ^ 2 ≤ 2 * (θ / 2) ^ 2 := by linarith
    _ = Real.pi ^ 2 / (8 * ((T : ℝ) + 1) ^ 2) := hth_eq
    _ ≤ 16 / (8 * ((T : ℝ) + 1) ^ 2) := by
      gcongr
      nlinarith [Real.pi_pos]
    _ = 2 / ((T : ℝ) + 1) ^ 2 := by
      field_simp
      ring

/-- **Negative Control (`gi13_gapless_forces_exp_agsp_degree`):**
For the open-boundary 1D translation-invariant `GI13` propagation clock `H_prop` with binary
clock capacity `T = 2^m - 1`:
1. The exact spectral gap `γ(T) = 1 - cos(π / (2T + 2))` satisfies
   `1 / (2(T + 1)²) ≤ γ(T) ≤ 2 / (T + 1)²` (`γ = Θ(1 / T²) = 2^{-Ω(m)}`).
2. Consequently, for any `‖H‖ ≥ 8`, `r = √(γ(T) / ‖H‖) ≤ 1 / (2(T + 1)) ≤ 1 / 2`, so
   `T_ℓ(|L(0)|) ≤ exp(4 ℓ r) ≤ exp(2 ℓ / (T + 1))`, and achieving AGSP damping `Δ_ℓ ≤ 1 / 2`
   (`|T_ℓ(L(0))| ≥ 2`) unconditionally forces polynomial degree `ℓ ≥ (T + 1) / 4 = 2^{m - 2}`
   (`ℓ = Ω(T) = 2^{Ω(m)}`). -/
theorem gi13_gapless_forces_exp_agsp_degree (m : Nat) (hm : 2 ≤ m)
    {normH : ℝ} (hnorm : 8 ≤ normH) (ℓ : Nat) :
    let T := PNP.GI13Quantum1D.binaryClockCapacity m
    let γ := 1 - Real.cos (Real.pi / (2 * (T : ℝ) + 2))
    (0 < γ ∧ γ < normH) ∧
    ((1 : ℝ) / (2 * ((T : ℝ) + 1) ^ 2) ≤ γ ∧ γ ≤ 2 / ((T : ℝ) + 1) ^ 2) ∧
    (|(Polynomial.Chebyshev.T ℝ (ℓ : ℤ)).eval (alvAffineMap normH γ 0)| ≤
      Real.exp (2 * (ℓ : ℝ) / ((T : ℝ) + 1))) ∧
    (2 ≤ |(Polynomial.Chebyshev.T ℝ (ℓ : ℤ)).eval (alvAffineMap normH γ 0)| →
      ((T : ℝ) + 1) / 4 ≤ (ℓ : ℝ)) := by
  intro T γ
  have hm1 : 1 ≤ m := by omega
  have hT_pos : 0 < T := (PNP.GI13Quantum1D.binaryClockCapacity_lower hm1).1
  have hT1 : (1 : ℝ) ≤ (T : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) T]
  have hlb := PNP.GI13Quantum1D.hprop_inv_sq_lower_bound T
  have hub := hprop_gap_upper_bound T
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hlb
  have hγ_le2 : γ ≤ 2 := by
    have : 2 / ((T : ℝ) + 1) ^ 2 ≤ 2 := div_le_self (by norm_num) (by nlinarith)
    exact le_trans hub this
  have hγ_lt : γ < normH := by linarith
  let r := Real.sqrt (γ / normH)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr_ub : r ≤ 1 / (2 * ((T : ℝ) + 1)) := by
    have hdiv : γ / normH ≤ 1 / (4 * ((T : ℝ) + 1) ^ 2) := by
      calc
        γ / normH ≤ (2 / ((T : ℝ) + 1) ^ 2) / 8 := by gcongr
        _ = 1 / (4 * ((T : ℝ) + 1) ^ 2) := by
          field_simp
          ring
    have hsq : 1 / (4 * ((T : ℝ) + 1) ^ 2) = (1 / (2 * ((T : ℝ) + 1))) ^ 2 := by
      field_simp
      ring
    rw [hsq] at hdiv
    calc
      r = Real.sqrt (γ / normH) := rfl
      _ ≤ Real.sqrt ((1 / (2 * ((T : ℝ) + 1))) ^ 2) := Real.sqrt_le_sqrt hdiv
      _ = 1 / (2 * ((T : ℝ) + 1)) := Real.sqrt_sq (by positivity)
  have hr_half : r ≤ 1 / 2 := le_trans hr_ub (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith)
  have hu_le_exp : (1 + r) / (1 - r) ≤ Real.exp (4 * r) := by
    have h1mr : 0 < 1 - r := by linarith
    have h14 : (1 + r) / (1 - r) ≤ 1 + 4 * r := by
      rw [div_le_iff₀ h1mr]
      nlinarith
    exact le_trans h14 (by linarith [Real.add_one_le_exp (4 * r)])
  have hT_ub : |(Polynomial.Chebyshev.T ℝ (ℓ : ℤ)).eval (alvAffineMap normH γ 0)| ≤
      Real.exp (2 * (ℓ : ℝ) / ((T : ℝ) + 1)) := by
    let u := (1 + r) / (1 - r)
    have hu_ge1 : 1 ≤ u := by
      dsimp [u]
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hu_pos : 0 < u := by linarith
    have heq : -alvAffineMap normH γ 0 = (u + u⁻¹) / 2 := by
      rw [alvAffineMap_zero hγ_lt, neg_neg]
      have hden : normH - γ ≠ 0 := (sub_pos.mpr hγ_lt).ne'
      have hsum : 1 + 2 * γ / (normH - γ) = (normH + γ) / (normH - γ) := by
        field_simp
        ring
      rw [hsum]
      exact normH_add_gamma_div_sub_eq_half_add_inv hγ_pos hγ_lt
    have hneg : |(Polynomial.Chebyshev.T ℝ (ℓ : ℤ)).eval (alvAffineMap normH γ 0)| =
        |(Polynomial.Chebyshev.T ℝ (ℓ : ℤ)).eval (-alvAffineMap normH γ 0)| := by
      rw [Polynomial.Chebyshev.T_eval_neg, abs_mul]
      rcases Int.units_eq_one_or (ℓ : ℤ).negOnePow with h | h <;> simp [h]
    rw [hneg, heq, chebyshev_T_half_add_inv hu_pos.ne' ℓ]
    have hpos_val : 0 ≤ (u ^ ℓ + (u ^ ℓ)⁻¹) / 2 := by positivity
    rw [abs_of_nonneg hpos_val]
    have hu_pow_ge1 : 1 ≤ u ^ ℓ := one_le_pow₀ hu_ge1
    have hinv_le : (u ^ ℓ)⁻¹ ≤ u ^ ℓ := le_trans (inv_le_one_of_one_le₀ hu_pow_ge1) hu_pow_ge1
    have havg_le : (u ^ ℓ + (u ^ ℓ)⁻¹) / 2 ≤ u ^ ℓ := by linarith
    have hpow_exp : u ^ ℓ ≤ Real.exp (4 * (ℓ : ℝ) * r) := by
      calc
        u ^ ℓ ≤ (Real.exp (4 * r)) ^ ℓ := pow_le_pow_left₀ hu_pos.le hu_le_exp ℓ
        _ = Real.exp (4 * (ℓ : ℝ) * r) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
    have hexp_mono : Real.exp (4 * (ℓ : ℝ) * r) ≤ Real.exp (2 * (ℓ : ℝ) / ((T : ℝ) + 1)) := by
      apply Real.exp_le_exp.mpr
      have h4r : 4 * r ≤ 2 / ((T : ℝ) + 1) := by
        calc
          4 * r ≤ 4 * (1 / (2 * ((T : ℝ) + 1))) := by linarith
          _ = 2 / ((T : ℝ) + 1) := by
            field_simp
            ring
      calc
        4 * (ℓ : ℝ) * r = (ℓ : ℝ) * (4 * r) := by ring
        _ ≤ (ℓ : ℝ) * (2 / ((T : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left h4r (Nat.cast_nonneg ℓ)
        _ = 2 * (ℓ : ℝ) / ((T : ℝ) + 1) := by ring
    exact havg_le.trans (hpow_exp.trans hexp_mono)
  refine ⟨⟨hγ_pos, hγ_lt⟩, ⟨hlb, hub⟩, hT_ub, ?_⟩
  intro h2
  have hexp_ge2 : 2 ≤ Real.exp (2 * (ℓ : ℝ) / ((T : ℝ) + 1)) := h2.trans hT_ub
  have h12_ge : (1 : ℝ) / 2 ≤ 2 * (ℓ : ℝ) / ((T : ℝ) + 1) := by
    by_contra hlt_half
    push Not at hlt_half
    have hlt_exp : Real.exp (2 * (ℓ : ℝ) / ((T : ℝ) + 1)) < Real.exp (1 / 2) :=
      Real.exp_lt_exp.mpr hlt_half
    have hexp_half : Real.exp (1 / 2) < 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq_lt : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by linarith
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    linarith
  rw [le_div_iff₀ (by positivity)] at h12_ge
  linarith

end PNP.ChebyshevAGSPGappedChainCore
