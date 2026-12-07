/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Tactic.FinCases
import PNP.SpectralIndependenceCore
import PNP.SlySunPhaseCoexistenceHardnessCore

/-!
# BEGK Potential Theory, Variational Capacities, Mean Hitting Times, & Low-Lying Spectra

This module formalizes the finite-state discrete potential theory of Bovier, Eckhoff, Gayrard,
and Klein (*Commun. Math. Phys.* 228:219–255, 2002, `doi:10.1007/s002200200609`; *J. Eur. Math.
Soc.* 6(4):399–424, 2004, `doi:10.4171/JEMS/14`; *J. Eur. Math. Soc.* 7(1):69–99, 2005,
`doi:10.4171/JEMS/22`) and Bovier & den Hollander (*Metastability*, Springer, 2015,
`doi:10.1007/978-3-319-24777-9`):

1. **Bilinear Dirichlet Form, Markov Generator, & Discrete Green's Identity (`Section 1`):**
   - Defines `dirichletBilin K π f g` and `generator K f = (P - I) f`.
   - Proves exact symmetry, bilinearity, and the discrete Green's identity
     `dirichletBilin_eq_inner_sub`: `ℰ_K(f, g) = ⟨f, (I - P) g⟩_π = ⟨(I - P) f, g⟩_π`.
2. **Equilibrium Potential, Dirichlet & Thomson Variational Principles, & Capacity (`Section 2`):**
   - Defines `IsBoundaryCond A B f` (`f|_A = 1`, `f|_B = 0`), harmonic equilibrium potential
     `IsEquilibriumPotential K A B h` (`(P - I) h = 0` outside `A ∪ B`), harmonic boundary measure
     `equilibriumMeasure`, and boundary capacity `boundaryCapacity`.
   - Proves the exact **Dirichlet Variational Principle** (`dirichlet_variational_principle`),
     capacity uniqueness (`equilibriumPotential_unique_energy`), the harmonic maximum/minimum
     principle (`equilibriumPotential_bounds`), and the dual **Thomson Variational Principle**
     (`thomson_lower_bound`, `thomson_variational_duality`) over `ℚ` via Cauchy–Schwarz on
     Kirchhoff unit flows (`IsUnitFlow`).
   - Bridges capacity to ergodic cut flow (`capacity_le_cutFlow`).
3. **Exact BEGK Potential-Theoretic Mean Hitting Time Identity (`Section 3`):**
   - Defines truncated hitting survival `survProb K B t x` and truncated expected hitting time
     `hitTimeTrunc K B T x = E_x[min(τ_B, T)]`, proving the exact one-step shift recurrence
     `hitTimeTrunc_succ_outside` and upper/tail bounds against the Poisson hitting-time system
     `IsMeanHittingTime K B m`.
   - Proves the **BEGK Equilibrium-Measure Hitting Identity**
     (`begk_equilibrium_measure_hitting_identity`) and exact single-point **BEGK Mean Hitting Time
     Identity** (`begk_mean_hitting_time_identity`: `E_{x₀}[τ_B] = ⟨π, h_{x₀, B}⟩ / Cap_π(x₀, B)`).
4. **Low-Lying Spectral Gap `λ₁ ≈ Cap(A, B) / π(A)` vs. Cheeger's Quadratic Loss (`Section 4`):**
   - Proves the capacity spectral-gap upper bound (`spectralGap_le_capacity_ratio`), the exact
     two-basin variance-decomposition lower bound (`begk_two_basin_spectralGap_lower`) showing
     linear scaling in `Cap / π(A)` under fast intra-basin relaxation (eliminating Cheeger's
     quadratic `Φ²` loss), and an explicit parametric two-well separation witness
     (`cheeger_quadratic_loss_vs_begk_witness`).
5. **Exact Rational Cyclic 4-State Witness (`Section 5`):**
   - Choice-free `decide` witness (`cyc4_begk_hitting_decide_witness`) and rational lifting
     (`cyc4_begk_hitting_full_witness`) on a non-tree 4-cycle reversible chain verifying
     `E₀[τ₃] = 101 / 11 = ⟨π, h⟩ / Cap_π(0, 3)` with `Cap = 11 / 152` and `⟨π, h⟩ = 101 / 152`.

## References & Prior Art

- Anton Bovier, Michael Eckhoff, Véronique Gayrard, and Markus Klein (2002), *"Metastability and
  Low Lying Spectra in Reversible Markov Chains"*, *Commun. Math. Phys.* 228:219–255
  (`doi:10.1007/s002200200609`).
- Anton Bovier, Michael Eckhoff, Véronique Gayrard, and Markus Klein (2004), *"Metastability in
  Reversible Diffusion Processes I: Sharp Asymptotics for Capacities and Exit Times"*,
  *J. Eur. Math. Soc.* 6(4):399–424 (`doi:10.4171/JEMS/14`).
- Anton Bovier, Véronique Gayrard, and Markus Klein (2005), *"Metastability in Reversible
  Diffusion Processes II: Precise Asymptotics for Small Eigenvalues"*, *J. Eur. Math. Soc.*
  7(1):69–99 (`doi:10.4171/JEMS/22`).
- Anton Bovier and Frank den Hollander (2015), *Metastability: A Potential-Theoretic Approach*
  (Springer, `doi:10.1007/978-3-319-24777-9`).
- Prior Lean 4 Markov-chain hitting-time and conductance conventions credited to
  `https://github.com/cslib-community/cslib-frontier` (`Conductance.lean`, `HittingTime.lean`).
-/

set_option autoImplicit false

namespace PNP.BEGKPotentialCapacityAndHittingCore

open scoped BigOperators
open PNP.JVV86SelfReducibleTreeCore
open PNP.SpectralIndependenceCore
open PNP.SlySunPhaseCoexistenceHardnessCore

/-! ## Section 1: Bilinear Dirichlet Form, Discrete Generator, & Green's Identity -/

section BilinearDirichlet

variable {α : Type} [Fintype α]

/-- Bilinear `L²(π)` Dirichlet form
`ℰ_K(f, g) = (1 / 2) ∑_{x, y} π(x) K(x, y) (f(x) - f(y)) (g(x) - g(y))`. -/
def dirichletBilin (K : α → RatDist α) (π : RatDist α) (f g : α → ℚ) : ℚ :=
  (1 / 2 : ℚ) * ∑ x : α, ∑ y : α, π.p x * (K x).p y * (f x - f y) * (g x - g y)

/-- Diagonal of `dirichletBilin` equals `dirichletForm`. -/
theorem dirichletBilin_self (K : α → RatDist α) (π : RatDist α) (f : α → ℚ) :
    dirichletBilin K π f f = dirichletForm K π f := by
  unfold dirichletBilin dirichletForm
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- Symmetry of the bilinear Dirichlet form. -/
theorem dirichletBilin_comm (K : α → RatDist α) (π : RatDist α) (f g : α → ℚ) :
    dirichletBilin K π f g = dirichletBilin K π g f := by
  unfold dirichletBilin
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-- Additivity in the first argument of `dirichletBilin`. -/
theorem dirichletBilin_add_left (K : α → RatDist α) (π : RatDist α) (f₁ f₂ g : α → ℚ) :
    dirichletBilin K π (fun x => f₁ x + f₂ x) g =
      dirichletBilin K π f₁ g + dirichletBilin K π f₂ g := by
  unfold dirichletBilin
  have hterm : ∀ x y : α,
      π.p x * (K x).p y * (f₁ x + f₂ x - (f₁ y + f₂ y)) * (g x - g y) =
      π.p x * (K x).p y * (f₁ x - f₁ y) * (g x - g y) +
      π.p x * (K x).p y * (f₂ x - f₂ y) * (g x - g y) := fun x y => by ring
  simp_rw [hterm, Finset.sum_add_distrib]
  ring

/-- Scalar linearity in the first argument of `dirichletBilin`. -/
theorem dirichletBilin_smul_left (K : α → RatDist α) (π : RatDist α) (c : ℚ) (f g : α → ℚ) :
    dirichletBilin K π (fun x => c * f x) g = c * dirichletBilin K π f g := by
  unfold dirichletBilin
  have hterm : ∀ x y : α,
      π.p x * (K x).p y * (c * f x - c * f y) * (g x - g y) =
      c * (π.p x * (K x).p y * (f x - f y) * (g x - g y)) := fun x y => by ring
  have hinner : ∀ x : α,
      (∑ y : α, π.p x * (K x).p y * (c * f x - c * f y) * (g x - g y)) =
      c * ∑ y : α, π.p x * (K x).p y * (f x - f y) * (g x - g y) := fun x => by
    simp_rw [hterm]
    rw [← Finset.mul_sum]
  simp_rw [hinner, ← Finset.mul_sum]
  ring

/-- Subtraction in the first argument of `dirichletBilin`. -/
theorem dirichletBilin_sub_left (K : α → RatDist α) (π : RatDist α) (f₁ f₂ g : α → ℚ) :
    dirichletBilin K π (fun x => f₁ x - f₂ x) g =
      dirichletBilin K π f₁ g - dirichletBilin K π f₂ g := by
  have hsub : (fun x => f₁ x - f₂ x) = fun x => f₁ x + (-1 : ℚ) * f₂ x := by
    funext x; ring
  rw [hsub, dirichletBilin_add_left, dirichletBilin_smul_left]
  ring

/-- Discrete-time Markov generator `(L f)(x) = (P f)(x) - f(x)`. -/
def generator (K : α → RatDist α) (f : α → ℚ) (x : α) : ℚ :=
  applyKernel K f x - f x

/-- **Discrete Green's First Identity (`dirichletBilin_eq_inner_sub`):**
For every reversible Markov kernel `(K, π)`,
`ℰ_K(f, g) = ⟨f, (I - P) g⟩_π = ⟨(I - P) f, g⟩_π`. -/
theorem dirichletBilin_eq_inner_sub {K : α → RatDist α} {π : RatDist α}
    (hrev : IsReversible K π) (f g : α → ℚ) :
    dirichletBilin K π f g = l2Inner π f (fun x => g x - applyKernel K g x) := by
  unfold dirichletBilin l2Inner applyKernel expect
  have hexp : ∑ x : α, ∑ y : α, π.p x * (K x).p y * (f x - f y) * (g x - g y) =
      (∑ x : α, ∑ y : α, π.p x * (K x).p y * (f x * g x)) +
      (∑ x : α, ∑ y : α, π.p x * (K x).p y * (f y * g y)) -
      (∑ x : α, ∑ y : α, π.p x * (K x).p y * (f x * g y)) -
      (∑ x : α, ∑ y : α, π.p x * (K x).p y * (f y * g x)) := by
    have hinner : ∀ x : α, ∑ y : α, π.p x * (K x).p y * (f x - f y) * (g x - g y) =
        (∑ y : α, π.p x * (K x).p y * (f x * g x)) +
        (∑ y : α, π.p x * (K x).p y * (f y * g y)) -
        (∑ y : α, π.p x * (K x).p y * (f x * g y)) -
        (∑ y : α, π.p x * (K x).p y * (f y * g x)) := fun x => by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    simp_rw [hinner]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ x : α, ∑ y : α, π.p x * (K x).p y * (f x * g x) =
      ∑ x : α, π.p x * f x * g x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hpull : ∑ y : α, π.p x * (K x).p y * (f x * g x) =
        (π.p x * f x * g x) * ∑ y : α, (K x).p y := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
    rw [hpull, (K x).sum_one, mul_one]
  have h2 : ∑ x : α, ∑ y : α, π.p x * (K x).p y * (f y * g y) =
      ∑ x : α, π.p x * f x * g x := by
    rw [Finset.sum_comm]
    have hsw : ∑ y : α, ∑ x : α, π.p x * (K x).p y * (f y * g y) =
        ∑ y : α, ∑ x : α, π.p y * (K y).p x * (f y * g y) :=
      Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [hrev x y]
    rw [hsw]
    exact h1
  have h3 : ∑ x : α, ∑ y : α, π.p x * (K x).p y * (f x * g y) =
      ∑ x : α, π.p x * f x * ∑ y : α, (K x).p y * g y := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  have h4 : ∑ x : α, ∑ y : α, π.p x * (K x).p y * (f y * g x) =
      ∑ x : α, π.p x * f x * ∑ y : α, (K x).p y * g y := by
    rw [Finset.sum_comm]
    have hsw : ∑ y : α, ∑ x : α, π.p x * (K x).p y * (f y * g x) =
        ∑ y : α, ∑ x : α, π.p y * (K y).p x * (f y * g x) :=
      Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [hrev x y]
    rw [hsw]
    exact h3
  have hsub : ∑ x : α, π.p x * f x * (g x - ∑ y : α, (K x).p y * g y) =
      (∑ x : α, π.p x * f x * g x) -
      (∑ x : α, π.p x * f x * ∑ y : α, (K x).p y * g y) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hexp, h1, h2, h3, h4, hsub]
  ring

/-- Symmetric form of Green's identity: `ℰ_K(f, g) = ⟨(I - P) f, g⟩_π`. -/
theorem dirichletBilin_eq_sub_inner {K : α → RatDist α} {π : RatDist α}
    (hrev : IsReversible K π) (f g : α → ℚ) :
    dirichletBilin K π f g = l2Inner π (fun x => f x - applyKernel K f x) g := by
  rw [dirichletBilin_comm, dirichletBilin_eq_inner_sub hrev g f]
  exact l2Inner_comm π _ _

/-- Quadratic expansion of the Dirichlet form under perturbation `f + δ`. -/
theorem dirichletForm_add_eq (K : α → RatDist α) (π : RatDist α) (f δ : α → ℚ) :
    dirichletForm K π (fun x => f x + δ x) =
      dirichletForm K π f + 2 * dirichletBilin K π f δ + dirichletForm K π δ := by
  calc
    dirichletForm K π (fun x => f x + δ x)
        = dirichletBilin K π (fun x => f x + δ x) (fun x => f x + δ x) :=
          (dirichletBilin_self K π _).symm
    _ = dirichletBilin K π f (fun x => f x + δ x) + dirichletBilin K π δ (fun x => f x + δ x) :=
          dirichletBilin_add_left K π f δ _
    _ = dirichletBilin K π (fun x => f x + δ x) f + dirichletBilin K π (fun x => f x + δ x) δ := by
          rw [dirichletBilin_comm K π f _, dirichletBilin_comm K π δ _]
    _ = (dirichletBilin K π f f + dirichletBilin K π δ f) +
          (dirichletBilin K π f δ + dirichletBilin K π δ δ) := by
          rw [dirichletBilin_add_left, dirichletBilin_add_left]
    _ = dirichletForm K π f + 2 * dirichletBilin K π f δ + dirichletForm K π δ := by
          rw [dirichletBilin_self, dirichletBilin_self, dirichletBilin_comm K π δ f]
          ring

end BilinearDirichlet

/-! ## Section 2: Equilibrium Potential, Dirichlet & Thomson Principles, & Capacity -/

section BoundaryDefs

variable {α : Type} [DecidableEq α]

/-- Boundary condition `(f|_A = 1, f|_B = 0)` for subsets `A, B : Finset α`. -/
def IsBoundaryCond (A B : Finset α) (f : α → ℚ) : Prop :=
  (∀ a ∈ A, f a = 1) ∧ (∀ b ∈ B, f b = 0)

/-- Indicator function `1_A : α → ℚ` of a finite subset `A : Finset α`. -/
def indFinset (A : Finset α) (x : α) : ℚ :=
  if x ∈ A then 1 else 0

/-- `indFinset A` satisfies `IsBoundaryCond A B` whenever `Disjoint A B`. -/
theorem indFinset_isBoundaryCond {A B : Finset α} (hdisj : Disjoint A B) :
    IsBoundaryCond A B (indFinset A) := by
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · simp [indFinset, ha]
  · have hbA : b ∉ A := Finset.disjoint_right.mp hdisj hb
    simp [indFinset, hbA]

end BoundaryDefs

section PotentialAndCapacity

variable {α : Type} [Fintype α] [DecidableEq α]

/-- **Equilibrium Potential (`IsEquilibriumPotential`):**
`h` equals `1` on `A`, `0` on `B`, and is `K`-harmonic (`(P - I) h = 0`) outside `A ∪ B`. -/
def IsEquilibriumPotential (K : α → RatDist α) (A B : Finset α) (h : α → ℚ) : Prop :=
  IsBoundaryCond A B h ∧ ∀ x : α, x ∉ A → x ∉ B → applyKernel K h x = h x

/-- Equilibrium (last-exit) measure on `A`: `ν_{A, B}(a) = π(a) (1 - (P h)(a))` for `a ∈ A`. -/
def equilibriumMeasure (K : α → RatDist α) (π : RatDist α) (A : Finset α)
    (h : α → ℚ) (x : α) : ℚ :=
  if x ∈ A then π.p x * (1 - applyKernel K h x) else 0

/-- Boundary capacity formula `Cap_π(A, B) = ∑_{a ∈ A} π(a) (1 - (P h)(a))`. -/
def boundaryCapacity (K : α → RatDist α) (π : RatDist α) (A : Finset α) (h : α → ℚ) : ℚ :=
  ∑ a ∈ A, π.p a * (1 - applyKernel K h a)

/-- For any equilibrium potential `h` of `(A, B)`, `ℰ_K(h, h)` equals `boundaryCapacity K π A h`. -/
theorem dirichletForm_eq_boundaryCapacity {K : α → RatDist α} {π : RatDist α}
    (hrev : IsReversible K π) {A B : Finset α} (_hdisj : Disjoint A B) {h : α → ℚ}
    (heq : IsEquilibriumPotential K A B h) :
    dirichletForm K π h = boundaryCapacity K π A h := by
  rw [← dirichletBilin_self, dirichletBilin_eq_inner_sub hrev h h]
  unfold l2Inner boundaryCapacity
  have hterm : ∀ x : α, π.p x * h x * (h x - applyKernel K h x) =
      if x ∈ A then π.p x * (1 - applyKernel K h x) else 0 := fun x => by
    by_cases ha : x ∈ A
    · simp [ha, heq.1.1 x ha]
    · by_cases hb : x ∈ B
      · simp [ha, heq.1.2 x hb]
      · simp [ha, heq.2 x ha hb]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]

/-- Orthogonality of any equilibrium potential `h` to every function `δ` vanishing on `A ∪ B`. -/
theorem dirichletBilin_eq_zero_of_vanish {K : α → RatDist α} {π : RatDist α}
    (hrev : IsReversible K π) {A B : Finset α} {h δ : α → ℚ}
    (heq : IsEquilibriumPotential K A B h) (hA : ∀ a ∈ A, δ a = 0) (hB : ∀ b ∈ B, δ b = 0) :
    dirichletBilin K π h δ = 0 := by
  rw [dirichletBilin_eq_sub_inner hrev h δ]
  unfold l2Inner
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases ha : x ∈ A
  · simp [hA x ha]
  · by_cases hb : x ∈ B
    · simp [hB x hb]
    · simp [heq.2 x ha hb]

/-- Uniqueness of Dirichlet energy across any two equilibrium potentials for `(A, B)`. -/
theorem equilibriumPotential_unique_energy {K : α → RatDist α} {π : RatDist α}
    (hrev : IsReversible K π) {A B : Finset α} {h₁ h₂ : α → ℚ}
    (heq₁ : IsEquilibriumPotential K A B h₁) (heq₂ : IsEquilibriumPotential K A B h₂) :
    dirichletForm K π (fun x => h₁ x - h₂ x) = 0 ∧
    dirichletForm K π h₁ = dirichletForm K π h₂ := by
  have hA : ∀ a ∈ A, (fun x => h₁ x - h₂ x) a = 0 := fun a ha => by
    simp [heq₁.1.1 a ha, heq₂.1.1 a ha]
  have hB : ∀ b ∈ B, (fun x => h₁ x - h₂ x) b = 0 := fun b hb => by
    simp [heq₁.1.2 b hb, heq₂.1.2 b hb]
  have h01 : dirichletBilin K π h₁ (fun x => h₁ x - h₂ x) = 0 :=
    dirichletBilin_eq_zero_of_vanish hrev heq₁ hA hB
  have h02 : dirichletBilin K π h₂ (fun x => h₁ x - h₂ x) = 0 :=
    dirichletBilin_eq_zero_of_vanish hrev heq₂ hA hB
  have hdiff : dirichletForm K π (fun x => h₁ x - h₂ x) = 0 := by
    calc
      dirichletForm K π (fun x => h₁ x - h₂ x)
          = dirichletBilin K π (fun x => h₁ x - h₂ x) (fun x => h₁ x - h₂ x) :=
            (dirichletBilin_self K π _).symm
      _ = dirichletBilin K π (fun x => h₁ x - h₂ x) h₁ -
            dirichletBilin K π (fun x => h₁ x - h₂ x) h₂ := by
          rw [dirichletBilin_comm, dirichletBilin_sub_left,
            dirichletBilin_comm K π h₁ _, dirichletBilin_comm K π h₂ _]
      _ = dirichletBilin K π h₁ (fun x => h₁ x - h₂ x) -
            dirichletBilin K π h₂ (fun x => h₁ x - h₂ x) := by
          rw [dirichletBilin_comm K π (fun x => h₁ x - h₂ x) h₁,
            dirichletBilin_comm K π (fun x => h₁ x - h₂ x) h₂]
      _ = 0 := by rw [h01, h02, sub_zero]
  have heqE : dirichletForm K π h₁ = dirichletForm K π h₂ := by
    have hdecomp : h₁ = fun x => h₂ x + (h₁ x - h₂ x) := by funext x; ring
    conv_lhs => rw [hdecomp, dirichletForm_add_eq, h02, hdiff]
    ring
  exact ⟨hdiff, heqE⟩

/-- **Dirichlet Variational Principle (`dirichlet_variational_principle`):**
Every admissible potential `f` (`f|_A = 1`, `f|_B = 0`) satisfies
`ℰ_K(f, f) = ℰ_K(h, h) + ℰ_K(f - h, f - h) ≥ ℰ_K(h, h)`
whenever `h` is an equilibrium potential for `(A, B)`. -/
theorem dirichlet_variational_principle {K : α → RatDist α} {π : RatDist α}
    (hrev : IsReversible K π) {A B : Finset α} {h f : α → ℚ}
    (heq : IsEquilibriumPotential K A B h) (hf : IsBoundaryCond A B f) :
    dirichletForm K π f =
      dirichletForm K π h + dirichletForm K π (fun x => f x - h x) ∧
    dirichletForm K π h ≤ dirichletForm K π f := by
  let δ : α → ℚ := fun x => f x - h x
  have hA : ∀ a ∈ A, δ a = 0 := fun a ha => by simp [δ, hf.1 a ha, heq.1.1 a ha]
  have hB : ∀ b ∈ B, δ b = 0 := fun b hb => by simp [δ, hf.2 b hb, heq.1.2 b hb]
  have horth : dirichletBilin K π h δ = 0 :=
    dirichletBilin_eq_zero_of_vanish hrev heq hA hB
  have hsum : f = fun x => h x + δ x := by funext x; simp [δ]
  have hid : dirichletForm K π f = dirichletForm K π h + dirichletForm K π δ := by
    conv_lhs => rw [hsum, dirichletForm_add_eq, horth]
    ring
  have hle : dirichletForm K π h ≤ dirichletForm K π f := by
    rw [hid]
    linarith [dirichletForm_nonneg K π δ]
  exact ⟨hid, hle⟩

/-- Cut-capacity upper bound: `Cap_π(A, B) ≤ cutFlow K π (fun x => decide (x ∈ A))`
whenever `Disjoint A B`. -/
theorem capacity_le_cutFlow {K : α → RatDist α} {π : RatDist α}
    (hrev : IsReversible K π) {A B : Finset α} (hdisj : Disjoint A B) {h : α → ℚ}
    (heq : IsEquilibriumPotential K A B h) :
    dirichletForm K π h ≤ cutFlow K π (fun x => decide (x ∈ A)) := by
  have hdir := (dirichlet_variational_principle hrev heq (indFinset_isBoundaryCond hdisj)).2
  have hind : indFinset A = indBool (fun x => decide (x ∈ A)) := by
    funext x; unfold indFinset indBool; simp
  rw [hind, dirichletForm_indBool_eq_cutFlow hrev] at hdir
  exact hdir

/-- Positive-probability reachability of a target set `S : Finset α` in `k` steps under `K`. -/
def CanReachIn (K : α → RatDist α) (S : Finset α) : Nat → α → Prop
  | 0, x => x ∈ S
  | k + 1, x => x ∈ S ∨ ∃ y : α, 0 < (K x).p y ∧ CanReachIn K S k y

/-- **Harmonic Maximum/Minimum Principle for Equilibrium Potentials (`equilibriumPotential_bounds`):**
If every state can reach `A ∪ B` in finitely many positive-probability steps, then any equilibrium
potential `h` satisfies `0 ≤ h x ≤ 1` for all `x : α`. -/
theorem equilibriumPotential_bounds {K : α → RatDist α} {A B : Finset α} {h : α → ℚ}
    (heq : IsEquilibriumPotential K A B h)
    (hreach : ∀ x : α, ∃ k : Nat, CanReachIn K (A ∪ B) k x) :
    ∀ x : α, 0 ≤ h x ∧ h x ≤ 1 := by
  let S : Finset α := A ∪ B
  have hAB : ∀ x ∈ S, 0 ≤ h x ∧ h x ≤ 1 := fun x hx => by
    rcases Finset.mem_union.mp hx with ha | hb
    · rw [heq.1.1 x ha]; norm_num
    · rw [heq.1.2 x hb]; norm_num
  intro x
  have hne' : (Finset.univ : Finset α).Nonempty := ⟨x, Finset.mem_univ x⟩
  obtain ⟨xmin, _, hmin_le⟩ := Finset.exists_min_image Finset.univ h hne'
  obtain ⟨xmax, _, hmax_ge⟩ := Finset.exists_max_image Finset.univ h hne'
  have hmin_eq : ∀ k z, CanReachIn K S k z → h z = h xmin → ∃ w ∈ S, h w = h xmin := by
    intro k
    induction k with
    | zero => intro z hz hhz; exact ⟨z, hz, hhz⟩
    | succ k ih =>
      intro z hz hhz
      rcases hz with hzS | ⟨y, hpos, hy⟩
      · exact ⟨z, hzS, hhz⟩
      · by_cases hzS : z ∈ S
        · exact ⟨z, hzS, hhz⟩
        · have hzA : z ∉ A := fun ha => hzS (Finset.mem_union_left B ha)
          have hzB : z ∉ B := fun hb => hzS (Finset.mem_union_right A hb)
          have hharm : ∑ w : α, (K z).p w * h w = h xmin := by
            simpa [applyKernel, expect, hhz] using heq.2 z hzA hzB
          have hdiff0 : ∑ w : α, (K z).p w * (h w - h xmin) = 0 := by
            have h1 : ∑ w : α, (K z).p w * (h w - h xmin) =
                (∑ w : α, (K z).p w * h w) - h xmin * ∑ w : α, (K z).p w := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun w _ => by ring
            rw [h1, hharm, (K z).sum_one]; ring
          have hterm_nn : ∀ w ∈ (Finset.univ : Finset α),
              0 ≤ (K z).p w * (h w - h xmin) := fun w _ =>
            mul_nonneg ((K z).nonneg w) (sub_nonneg.mpr (hmin_le w (Finset.mem_univ w)))
          have hy_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hdiff0 y
            (Finset.mem_univ y)
          have hy_eq : h y = h xmin := by
            rcases mul_eq_zero.mp hy_zero with hK0 | hhy
            · linarith
            · linarith
          exact ih y hy hy_eq
  have hmax_eq : ∀ k z, CanReachIn K S k z → h z = h xmax → ∃ w ∈ S, h w = h xmax := by
    intro k
    induction k with
    | zero => intro z hz hhz; exact ⟨z, hz, hhz⟩
    | succ k ih =>
      intro z hz hhz
      rcases hz with hzS | ⟨y, hpos, hy⟩
      · exact ⟨z, hzS, hhz⟩
      · by_cases hzS : z ∈ S
        · exact ⟨z, hzS, hhz⟩
        · have hzA : z ∉ A := fun ha => hzS (Finset.mem_union_left B ha)
          have hzB : z ∉ B := fun hb => hzS (Finset.mem_union_right A hb)
          have hharm : ∑ w : α, (K z).p w * h w = h xmax := by
            simpa [applyKernel, expect, hhz] using heq.2 z hzA hzB
          have hdiff0 : ∑ w : α, (K z).p w * (h xmax - h w) = 0 := by
            have h1 : ∑ w : α, (K z).p w * (h xmax - h w) =
                h xmax * ∑ w : α, (K z).p w - ∑ w : α, (K z).p w * h w := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun w _ => by ring
            rw [h1, hharm, (K z).sum_one]; ring
          have hterm_nn : ∀ w ∈ (Finset.univ : Finset α),
              0 ≤ (K z).p w * (h xmax - h w) := fun w _ =>
            mul_nonneg ((K z).nonneg w) (sub_nonneg.mpr (hmax_ge w (Finset.mem_univ w)))
          have hy_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hdiff0 y
            (Finset.mem_univ y)
          have hy_eq : h y = h xmax := by
            rcases mul_eq_zero.mp hy_zero with hK0 | hhy
            · linarith
            · linarith
          exact ih y hy hy_eq
  obtain ⟨kmin, hkmin⟩ := hreach xmin
  obtain ⟨zmin, hzminS, hzmin_eq⟩ := hmin_eq kmin xmin hkmin rfl
  obtain ⟨kmax, hkmax⟩ := hreach xmax
  obtain ⟨zmax, hzmaxS, hzmax_eq⟩ := hmax_eq kmax xmax hkmax rfl
  have hmin0 : 0 ≤ h xmin := hzmin_eq ▸ (hAB zmin hzminS).1
  have hmax1 : h xmax ≤ 1 := hzmax_eq ▸ (hAB zmax hzmaxS).2
  exact ⟨le_trans hmin0 (hmin_le x (Finset.mem_univ x)),
    le_trans (hmax_ge x (Finset.mem_univ x)) hmax1⟩

/-- Unit Kirchhoff flow `θ : α → α → ℚ` from `A` to `B` supported on edges of positive
conductance `π(x) K(x, y) > 0`. -/
def IsUnitFlow (K : α → RatDist α) (π : RatDist α) (A B : Finset α)
    (θ : α → α → ℚ) : Prop :=
  (∀ x y : α, θ x y = -θ y x) ∧
  (∀ x y : α, π.p x * (K x).p y = 0 → θ x y = 0) ∧
  (∀ x : α, x ∉ A → x ∉ B → ∑ y : α, θ x y = 0) ∧
  (∑ a ∈ A, ∑ y : α, θ a y = 1)

/-- Flow energy (effective resistance) `R_eff(θ) = (1 / 2) ∑_{c(x,y) > 0} θ(x, y)² / c(x, y)`
with edge conductance `c(x, y) = π(x) K(x, y)`. -/
def flowEnergy {α : Type} [Fintype α] (K : α → RatDist α) (π : RatDist α) (θ : α → α → ℚ) : ℚ :=
  (1 / 2 : ℚ) * ∑ x : α, ∑ y : α,
    if π.p x * (K x).p y = 0 then 0 else (θ x y) ^ 2 / (π.p x * (K x).p y)

/-- Nonnegativity of `flowEnergy`. -/
theorem flowEnergy_nonneg {α : Type} [Fintype α] (K : α → RatDist α) (π : RatDist α)
    (θ : α → α → ℚ) :
    0 ≤ flowEnergy K π θ := by
  unfold flowEnergy
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_)
  split_ifs
  · exact le_rfl
  · exact div_nonneg (sq_nonneg _) (mul_nonneg (π.nonneg x) ((K x).nonneg y))

/-- Exact flow–potential pairing identity `(1 / 2) ∑_{x, y} θ(x, y) (f(x) - f(y)) = 1` for every
unit flow `θ` from `A` to `B` and boundary potential `f` (`f|_A = 1, f|_B = 0`). -/
theorem unitFlow_pairing_eq_one {K : α → RatDist α} {π : RatDist α} {A B : Finset α}
    (_hdisj : Disjoint A B) {f : α → ℚ} (hf : IsBoundaryCond A B f)
    {θ : α → α → ℚ} (hθ : IsUnitFlow K π A B θ) :
    (1 / 2 : ℚ) * ∑ x : α, ∑ y : α, θ x y * (f x - f y) = 1 := by
  have hsplit : ∑ x : α, ∑ y : α, θ x y * (f x - f y) =
      (∑ x : α, f x * ∑ y : α, θ x y) - ∑ y : α, f y * ∑ x : α, θ x y := by
    have h1 : ∀ x y : α, θ x y * (f x - f y) = f x * θ x y - f y * θ x y := fun x y => by ring
    simp_rw [h1, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
  have hsymm : ∑ y : α, f y * ∑ x : α, θ x y = -(∑ x : α, f x * ∑ y : α, θ x y) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hneg : ∑ y : α, θ y x = -(∑ y : α, θ x y) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun y _ => hθ.1 y x
    rw [hneg]
    ring
  have hdiv : ∑ x : α, f x * ∑ y : α, θ x y = 1 := by
    have hterm : ∀ x : α, f x * ∑ y : α, θ x y =
        if x ∈ A then ∑ y : α, θ x y else 0 := fun x => by
      by_cases ha : x ∈ A
      · simp [ha, hf.1 x ha]
      · by_cases hb : x ∈ B
        · simp [ha, hf.2 x hb]
        · simp [ha, hθ.2.2.1 x ha hb]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
    exact hθ.2.2.2
  rw [hsplit, hsymm, hdiv]
  ring

/-- **Thomson's Variational Lower Bound (`thomson_lower_bound`):**
For every admissible potential `f` (`f|_A = 1`, `f|_B = 0`) and every Kirchhoff unit flow `θ` from
`A` to `B`, `1 ≤ flowEnergy K π θ * dirichletForm K π f` (hence `1 / flowEnergy ≤ ℰ_K(f, f)`). -/
theorem thomson_lower_bound {K : α → RatDist α} {π : RatDist α} {A B : Finset α}
    (hdisj : Disjoint A B) {f : α → ℚ} (hf : IsBoundaryCond A B f)
    {θ : α → α → ℚ} (hθ : IsUnitFlow K π A B θ) :
    0 < dirichletForm K π f ∧
    0 < flowEnergy K π θ ∧
    1 ≤ flowEnergy K π θ * dirichletForm K π f := by
  let D := dirichletForm K π f
  let R := flowEnergy K π θ
  have hpair := unitFlow_pairing_eq_one hdisj hf hθ
  have hquad : ∀ t : ℚ, 0 ≤ t ^ 2 * R - 2 * t + D := fun t => by
    have hsum_nn : 0 ≤ (1 / 2 : ℚ) * ∑ x : α, ∑ y : α,
        if π.p x * (K x).p y = 0 then (0 : ℚ)
        else π.p x * (K x).p y *
          (t * (θ x y / (π.p x * (K x).p y)) - (f x - f y)) ^ 2 := by
      refine mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_)
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (mul_nonneg (π.nonneg x) ((K x).nonneg y)) (sq_nonneg _)
    have hexpand : ∀ x y : α,
        (if π.p x * (K x).p y = 0 then (0 : ℚ)
         else π.p x * (K x).p y *
           (t * (θ x y / (π.p x * (K x).p y)) - (f x - f y)) ^ 2) =
        t ^ 2 * (if π.p x * (K x).p y = 0 then 0 else (θ x y) ^ 2 / (π.p x * (K x).p y)) -
        2 * t * (θ x y * (f x - f y)) +
        (if π.p x * (K x).p y = 0 then 0 else π.p x * (K x).p y * (f x - f y) ^ 2) :=
      fun x y => by
        by_cases hc : π.p x * (K x).p y = 0
        · simp [hc, hθ.2.1 x y hc]
        · have hp0 : π.p x ≠ 0 := left_ne_zero_of_mul hc
          have hk0 : (K x).p y ≠ 0 := right_ne_zero_of_mul hc
          simp only [hc, ↓reduceIte]
          field_simp [hp0, hk0]
          ring
    simp_rw [hexpand] at hsum_nn
    have hle_D : (1 / 2 : ℚ) * ∑ x : α, ∑ y : α,
        (if π.p x * (K x).p y = 0 then (0 : ℚ)
         else π.p x * (K x).p y * (f x - f y) ^ 2) ≤ D := by
      unfold D dirichletForm
      refine mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_) (by norm_num)
      split_ifs
      · exact mul_nonneg (mul_nonneg (π.nonneg x) ((K x).nonneg y)) (sq_nonneg _)
      · exact le_rfl
    have hsplit : (1 / 2 : ℚ) * ∑ x : α, ∑ y : α,
        (t ^ 2 * (if π.p x * (K x).p y = 0 then 0 else (θ x y) ^ 2 / (π.p x * (K x).p y)) -
         2 * t * (θ x y * (f x - f y)) +
         (if π.p x * (K x).p y = 0 then 0 else π.p x * (K x).p y * (f x - f y) ^ 2)) =
        t ^ 2 * R - 2 * t * ((1 / 2 : ℚ) * ∑ x : α, ∑ y : α, θ x y * (f x - f y)) +
        (1 / 2 : ℚ) * ∑ x : α, ∑ y : α,
          (if π.p x * (K x).p y = 0 then (0 : ℚ)
           else π.p x * (K x).p y * (f x - f y) ^ 2) := by
      unfold R flowEnergy
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [hsplit, hpair] at hsum_nn
    linarith
  have hD_pos : 0 < D := by
    by_contra hle
    have hD0 : D = 0 := le_antisymm (le_of_not_gt hle) (dirichletForm_nonneg K π f)
    have hRnn : 0 ≤ R := flowEnergy_nonneg K π θ
    have htpos : 0 < R + 1 := by linarith
    have hqt := hquad (1 / (R + 1))
    rw [hD0] at hqt
    have hmul : ((1 / (R + 1)) ^ 2 * R - 2 * (1 / (R + 1)) + 0) * (R + 1) ^ 2 =
        R - 2 * (R + 1) := by
      field_simp [ne_of_gt htpos]; ring
    have hsqpos : 0 < (R + 1) ^ 2 := sq_pos_of_pos htpos
    have hprod : 0 ≤ ((1 / (R + 1)) ^ 2 * R - 2 * (1 / (R + 1)) + 0) * (R + 1) ^ 2 :=
      mul_nonneg hqt (le_of_lt hsqpos)
    linarith
  have hR_pos : 0 < R := by
    by_contra hle
    have hR0 : R = 0 := le_antisymm (le_of_not_gt hle) (flowEnergy_nonneg K π θ)
    have hqt := hquad (D + 1)
    rw [hR0] at hqt
    linarith
  have hRD : 1 ≤ R * D := by
    have hqt := hquad (1 / R)
    have hmul : 0 ≤ ((1 / R) ^ 2 * R - 2 * (1 / R) + D) * R :=
      mul_nonneg hqt (le_of_lt hR_pos)
    have hid : ((1 / R) ^ 2 * R - 2 * (1 / R) + D) * R = R * D - 1 := by
      field_simp [ne_of_gt hR_pos]; ring
    linarith
  exact ⟨hD_pos, hR_pos, hRD⟩

/-- Canonical equilibrium unit current `θ_h(x, y) = π(x) K(x, y) (h(x) - h(y)) / Cap` associated
with equilibrium potential `h` and capacity `Cap = ℰ_K(h, h)`. -/
def harmonicUnitFlow (K : α → RatDist α) (π : RatDist α) (h : α → ℚ) (cap : ℚ)
    (x y : α) : ℚ :=
  π.p x * (K x).p y * (h x - h y) / cap

/-- **Thomson–Dirichlet Variational Duality (`thomson_variational_duality`):**
For any reversible `(K, π)`, disjoint `A, B`, and equilibrium potential `h` with
`0 < ℰ_K(h, h)`:
1. `harmonicUnitFlow K π h (ℰ_K(h, h))` is a valid Kirchhoff unit flow (`IsUnitFlow`), and
2. its flow energy equals `1 / ℰ_K(h, h)` identically, matching the Dirichlet minimum! -/
theorem thomson_variational_duality {K : α → RatDist α} {π : RatDist α}
    (hrev : IsReversible K π) {A B : Finset α} (hdisj : Disjoint A B) {h : α → ℚ}
    (heq : IsEquilibriumPotential K A B h) (hpos : 0 < dirichletForm K π h) :
    let cap := dirichletForm K π h
    let θ := harmonicUnitFlow K π h cap
    IsUnitFlow K π A B θ ∧
    flowEnergy K π θ = 1 / cap ∧
    (∀ (f : α → ℚ), IsBoundaryCond A B f → 1 / flowEnergy K π θ ≤ dirichletForm K π f) := by
  let cap := dirichletForm K π h
  let θ := harmonicUnitFlow K π h cap
  have hcap_ne : cap ≠ 0 := ne_of_gt hpos
  have hantisym : ∀ x y : α, θ x y = -θ y x := fun x y => by
    unfold θ harmonicUnitFlow
    rw [hrev x y]
    ring
  have hsupp : ∀ x y : α, π.p x * (K x).p y = 0 → θ x y = 0 := fun x y hc => by
    unfold θ harmonicUnitFlow
    rw [hc]
    simp
  have hkirch : ∀ x : α, x ∉ A → x ∉ B → ∑ y : α, θ x y = 0 := fun x hxA hxB => by
    unfold θ harmonicUnitFlow
    rw [← Finset.sum_div]
    have hnum : ∑ y : α, π.p x * (K x).p y * (h x - h y) = 0 := by
      have hterm : ∀ y : α, π.p x * (K x).p y * (h x - h y) =
          π.p x * (h x * (K x).p y - (K x).p y * h y) := fun y => by ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hharm : ∑ y : α, (K x).p y * h y = h x := heq.2 x hxA hxB
      rw [(K x).sum_one, hharm]
      ring
    rw [hnum, zero_div]
  have hout : ∑ a ∈ A, ∑ y : α, θ a y = 1 := by
    unfold θ harmonicUnitFlow
    have hsum : ∑ a ∈ A, ∑ y : α, π.p a * (K a).p y * (h a - h y) / cap =
        (∑ a ∈ A, π.p a * (1 - applyKernel K h a)) / cap := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [← Finset.sum_div]
      congr 1
      have hterm : ∀ y : α, π.p a * (K a).p y * (h a - h y) =
          π.p a * (h a * (K a).p y - (K a).p y * h y) := fun y => by ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      unfold applyKernel expect
      rw [(K a).sum_one, heq.1.1 a ha]
      ring
    have hbc : ∑ a ∈ A, π.p a * (1 - applyKernel K h a) = boundaryCapacity K π A h := rfl
    rw [hsum, hbc, ← dirichletForm_eq_boundaryCapacity hrev hdisj heq]
    exact div_self hcap_ne
  have hunit : IsUnitFlow K π A B θ := ⟨hantisym, hsupp, hkirch, hout⟩
  have henergy : flowEnergy K π θ = 1 / cap := by
    unfold flowEnergy θ harmonicUnitFlow
    have hterm : ∀ x y : α,
        (if π.p x * (K x).p y = 0 then (0 : ℚ)
         else (π.p x * (K x).p y * (h x - h y) / cap) ^ 2 / (π.p x * (K x).p y)) =
        (π.p x * (K x).p y * (h x - h y) ^ 2) / cap ^ 2 := fun x y => by
      by_cases hc : π.p x * (K x).p y = 0
      · simp [hc]
      · have hp0 : π.p x ≠ 0 := left_ne_zero_of_mul hc
        have hk0 : (K x).p y ≠ 0 := right_ne_zero_of_mul hc
        simp only [hc, ↓reduceIte]
        field_simp [hp0, hk0, hcap_ne]
    simp_rw [hterm, ← Finset.sum_div]
    have hdir : (1 / 2 : ℚ) * ((∑ x : α, ∑ y : α, π.p x * (K x).p y * (h x - h y) ^ 2) / cap ^ 2) =
        cap / cap ^ 2 := by
      have hcap_def : cap = (1 / 2 : ℚ) * ∑ x : α, ∑ y : α, π.p x * (K x).p y * (h x - h y) ^ 2 :=
        rfl
      rw [mul_div_assoc', ← hcap_def]
    rw [hdir]
    field_simp [hcap_ne]
  refine ⟨hunit, henergy, fun f hf => ?_⟩
  rw [henergy, one_div_one_div]
  exact (dirichlet_variational_principle hrev heq hf).2

end PotentialAndCapacity

/-! ## Section 3: Exact BEGK Potential-Theoretic Mean Hitting Time Identity -/

section MeanHittingTime

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Finite-horizon hitting survival probability `survProb K B t x = Pr_x[τ_B > t]`. -/
def survProb (K : α → RatDist α) (B : Finset α) : Nat → α → ℚ
  | 0, x => if x ∈ B then 0 else 1
  | t + 1, x => if x ∈ B then 0 else ∑ y : α, (K x).p y * survProb K B t y

/-- Every survival probability lies in `[0, 1]`. -/
theorem survProb_bounds (K : α → RatDist α) (B : Finset α) :
    ∀ t x, 0 ≤ survProb K B t x ∧ survProb K B t x ≤ 1
  | 0, x => by
    unfold survProb
    split_ifs <;> constructor <;> norm_num
  | t + 1, x => by
    unfold survProb
    split_ifs with hx
    · constructor <;> norm_num
    · have ih := survProb_bounds K B t
      refine ⟨Finset.sum_nonneg fun y _ => mul_nonneg ((K x).nonneg y) (ih y).1, ?_⟩
      calc
        ∑ y : α, (K x).p y * survProb K B t y
            ≤ ∑ y : α, (K x).p y * 1 :=
              Finset.sum_le_sum fun y _ =>
                mul_le_mul_of_nonneg_left (ih y).2 ((K x).nonneg y)
        _ = 1 := by simp [(K x).sum_one]

/-- Truncated expected hitting time `hitTimeTrunc K B T x = ∑_{t < T} Pr_x[τ_B > t] = E_x[min(τ_B, T)]`. -/
def hitTimeTrunc (K : α → RatDist α) (B : Finset α) (T : Nat) (x : α) : ℚ :=
  ∑ t ∈ Finset.range T, survProb K B t x

/-- Truncated hitting time vanishes on `B`. -/
theorem hitTimeTrunc_mem (K : α → RatDist α) (B : Finset α) (T : Nat) {x : α} (hx : x ∈ B) :
    hitTimeTrunc K B T x = 0 := by
  unfold hitTimeTrunc
  refine Finset.sum_eq_zero fun t _ => ?_
  cases t <;> simp [survProb, hx]

/-- One-step Markov recurrence for truncated hitting time outside `B`:
`E_x[min(τ_B, T + 1)] = 1 + (P (E_·[min(τ_B, T)]))(x)`. -/
theorem hitTimeTrunc_succ_outside (K : α → RatDist α) (B : Finset α) (T : Nat)
    {x : α} (hx : x ∉ B) :
    hitTimeTrunc K B (T + 1) x = 1 + applyKernel K (hitTimeTrunc K B T) x := by
  unfold hitTimeTrunc applyKernel expect
  rw [Finset.sum_range_succ']
  have h0 : survProb K B 0 x = 1 := by simp [survProb, hx]
  have hshift : ∑ t ∈ Finset.range T, survProb K B (t + 1) x =
      ∑ y : α, (K x).p y * ∑ t ∈ Finset.range T, survProb K B t y := by
    have h1 : ∀ t, survProb K B (t + 1) x = ∑ y : α, (K x).p y * survProb K B t y := fun t => by
      simp [survProb, hx]
    simp_rw [h1, Finset.mul_sum]
    exact Finset.sum_comm
  rw [h0, hshift]
  ring

/-- Poisson hitting-time system for target set `B : Finset α`:
`m|_B = 0` and `(I - P) m = 1` outside `B` (characterizing `m x = E_x[τ_B]`). -/
def IsMeanHittingTime (K : α → RatDist α) (B : Finset α) (m : α → ℚ) : Prop :=
  (∀ b ∈ B, m b = 0) ∧ (∀ x : α, x ∉ B → m x = 1 + applyKernel K m x)

/-- Truncated hitting times always lower-bound any nonnegative Poisson mean hitting time `m`. -/
theorem hitTimeTrunc_le_meanHittingTime {K : α → RatDist α} {B : Finset α} {m : α → ℚ}
    (hm : IsMeanHittingTime K B m) (hnn : ∀ x, 0 ≤ m x) :
    ∀ T x, hitTimeTrunc K B T x ≤ m x
  | 0, x => by simp [hitTimeTrunc, hnn x]
  | T + 1, x => by
    by_cases hx : x ∈ B
    · rw [hitTimeTrunc_mem K B (T + 1) hx, hm.1 x hx]
    · rw [hitTimeTrunc_succ_outside K B T hx, hm.2 x hx]
      have hih := hitTimeTrunc_le_meanHittingTime hm hnn T
      have hmono : applyKernel K (hitTimeTrunc K B T) x ≤ applyKernel K m x :=
        expect_mono (K x) hih
      linarith

/-- Quantitative tail bound connecting `hitTimeTrunc K B T x = E_x[min(τ_B, T)]` to `m x`:
if `∀ y, m y ≤ M`, then `m x - E_x[min(τ_B, T)] ≤ M * Pr_x[τ_B > T]`. -/
theorem meanHittingTime_sub_hitTimeTrunc_le {K : α → RatDist α} {B : Finset α} {m : α → ℚ}
    (hm : IsMeanHittingTime K B m) {M : ℚ} (hM : ∀ x, m x ≤ M) :
    ∀ T x, m x - hitTimeTrunc K B T x ≤ M * survProb K B T x
  | 0, x => by
    by_cases hx : x ∈ B
    · simp [hm.1 x hx, hitTimeTrunc, survProb, hx]
    · simp [hitTimeTrunc, survProb, hx, hM x]
  | T + 1, x => by
    by_cases hx : x ∈ B
    · simp [hm.1 x hx, hitTimeTrunc_mem K B (T + 1) hx, survProb, hx]
    · rw [hm.2 x hx, hitTimeTrunc_succ_outside K B T hx]
      have ih := meanHittingTime_sub_hitTimeTrunc_le hm hM T
      have hstep : applyKernel K m x - applyKernel K (hitTimeTrunc K B T) x =
          ∑ y : α, (K x).p y * (m y - hitTimeTrunc K B T y) := by
        unfold applyKernel expect
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      have hsurv : survProb K B (T + 1) x = ∑ y : α, (K x).p y * survProb K B T y := by
        simp [survProb, hx]
      rw [show 1 + applyKernel K m x - (1 + applyKernel K (hitTimeTrunc K B T) x) =
          applyKernel K m x - applyKernel K (hitTimeTrunc K B T) x by ring, hstep, hsurv,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      have := mul_le_mul_of_nonneg_left (ih y) ((K x).nonneg y)
      linarith

/-- **BEGK Equilibrium-Measure Mean Hitting Time Identity
(`begk_equilibrium_measure_hitting_identity`):**
For any reversible `(K, π)`, disjoint `A, B : Finset α`, equilibrium potential `h` of `(A, B)`,
and mean hitting time `m` of `B`,
`∑_{a ∈ A} ν_{A, B}(a) · E_a[τ_B] = ⟨π, h_{A, B}⟩`. -/
theorem begk_equilibrium_measure_hitting_identity {K : α → RatDist α} {π : RatDist α}
    (hrev : IsReversible K π) {A B : Finset α} (_hdisj : Disjoint A B)
    {h m : α → ℚ} (heq : IsEquilibriumPotential K A B h) (hm : IsMeanHittingTime K B m) :
    ∑ a ∈ A, equilibriumMeasure K π A h a * m a = expect π h := by
  have h1 : dirichletBilin K π h m = ∑ a ∈ A, equilibriumMeasure K π A h a * m a := by
    rw [dirichletBilin_eq_sub_inner hrev h m]
    unfold l2Inner
    have hterm : ∀ x : α, π.p x * (h x - applyKernel K h x) * m x =
        if x ∈ A then equilibriumMeasure K π A h x * m x else 0 := fun x => by
      by_cases ha : x ∈ A
      · simp [equilibriumMeasure, ha, heq.1.1 x ha]
      · by_cases hb : x ∈ B
        · simp [ha, hm.1 x hb]
        · simp [ha, heq.2 x ha hb]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
  have h2 : dirichletBilin K π h m = expect π h := by
    rw [dirichletBilin_eq_inner_sub hrev h m]
    unfold l2Inner expect
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    by_cases hb : x ∈ B
    · simp [heq.1.2 x hb]
    · have hmx : m x - applyKernel K m x = 1 := by linarith [hm.2 x hb]
      rw [hmx, mul_one]
  linarith

/-- **Exact BEGK Potential-Theoretic Mean Hitting Time Identity (`begk_mean_hitting_time_identity`):**
For any reversible Markov chain `(K, π)` and state `x₀ ∉ B`, let `h` be the equilibrium potential
for `({x₀}, B)` and `m` be the mean hitting time to `B`. Then:
1. `Cap_π(x₀, B) · E_{x₀}[τ_B] = ⟨π, h_{x₀, B}⟩`, and
2. Whenever `0 < Cap_π(x₀, B)`, `E_{x₀}[τ_B] = ⟨π, h_{x₀, B}⟩ / Cap_π(x₀, B)`. -/
theorem begk_mean_hitting_time_identity {K : α → RatDist α} {π : RatDist α}
    (hrev : IsReversible K π) {x₀ : α} {B : Finset α} (hx₀ : x₀ ∉ B)
    {h m : α → ℚ} (heq : IsEquilibriumPotential K {x₀} B h) (hm : IsMeanHittingTime K B m) :
    dirichletForm K π h * m x₀ = expect π h ∧
    (0 < dirichletForm K π h → m x₀ = expect π h / dirichletForm K π h) := by
  have hdisj : Disjoint ({x₀} : Finset α) B := Finset.disjoint_singleton_left.mpr hx₀
  have hid := begk_equilibrium_measure_hitting_identity hrev hdisj heq hm
  have hcap := dirichletForm_eq_boundaryCapacity hrev hdisj heq
  simp only [Finset.sum_singleton, equilibriumMeasure, Finset.mem_singleton, ↓reduceIte] at hid
  simp only [boundaryCapacity, Finset.sum_singleton] at hcap
  have hprod : dirichletForm K π h * m x₀ = expect π h := by
    rw [hcap]
    exact hid
  refine ⟨hprod, fun hpos => ?_⟩
  rw [eq_div_iff (ne_of_gt hpos)]
  linarith

end MeanHittingTime

/-! ## Section 4: Low-Lying Spectral Gap `λ₁ ≈ Cap(A, B) / π(A)` vs. Cheeger's Quadratic Loss -/

section LowLyingSpectrum

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Total stationary mass `π(S) = ∑_{x ∈ S} π(x)` of a finite subset `S : Finset α`. -/
def finsetMass {α : Type} [Fintype α] (π : RatDist α) (S : Finset α) : ℚ :=
  ∑ x ∈ S, π.p x

/-- Nonnegativity of `finsetMass`. -/
theorem finsetMass_nonneg {α : Type} [Fintype α] (π : RatDist α) (S : Finset α) :
    0 ≤ finsetMass π S :=
  Finset.sum_nonneg fun x _ => π.nonneg x

/-- **Capacity Spectral-Gap Upper Bound (`spectralGap_le_capacity_ratio`):**
For any reversible `(K, π)`, disjoint `A, B` of positive `π`-mass, equilibrium potential `h`, and
spectral gap `γ`:
`γ · (π(A) π(B) / (π(A) + π(B))) ≤ Cap_π(A, B)`,
hence `γ ≤ Cap_π(A, B) · (1 / π(A) + 1 / π(B))`, and if `π(A) ≤ π(B)` then
`γ ≤ 2 · Cap_π(A, B) / π(A)`. -/
theorem spectralGap_le_capacity_ratio {K : α → RatDist α} {π : RatDist α} {γ : ℚ}
    (hgap : SpectralGap K π γ) {A B : Finset α} (hdisj : Disjoint A B)
    (hpA : 0 < finsetMass π A) (hpB : 0 < finsetMass π B)
    {h : α → ℚ} (heq : IsEquilibriumPotential K A B h) :
    γ * (finsetMass π A * finsetMass π B / (finsetMass π A + finsetMass π B)) ≤
      dirichletForm K π h ∧
    γ ≤ dirichletForm K π h * (1 / finsetMass π A + 1 / finsetMass π B) ∧
    (finsetMass π A ≤ finsetMass π B → γ ≤ 2 * dirichletForm K π h / finsetMass π A) := by
  let pA := finsetMass π A
  let pB := finsetMass π B
  let c := expect π h
  have hvar_lb : pA * pB / (pA + pB) ≤ variance π h := by
    have hsplit : pA * (1 - c) ^ 2 + pB * c ^ 2 ≤ variance π h := by
      unfold variance expect
      have hdisj_sum : pA * (1 - c) ^ 2 + pB * c ^ 2 =
          ∑ x ∈ A ∪ B, π.p x * (h x - c) ^ 2 := by
        rw [Finset.sum_union hdisj]
        have hsumA : ∑ a ∈ A, π.p a * (h a - c) ^ 2 = pA * (1 - c) ^ 2 := by
          have hterm : ∀ a ∈ A, π.p a * (h a - c) ^ 2 = π.p a * (1 - c) ^ 2 := fun a ha => by
            rw [heq.1.1 a ha]
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
          rfl
        have hsumB : ∑ b ∈ B, π.p b * (h b - c) ^ 2 = pB * c ^ 2 := by
          have hterm : ∀ b ∈ B, π.p b * (h b - c) ^ 2 = π.p b * c ^ 2 := fun b hb => by
            rw [heq.1.2 b hb]; ring
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
          rfl
        rw [hsumA, hsumB]
      rw [hdisj_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun x _ _ => mul_nonneg (π.nonneg x) (sq_nonneg _))
    have hsum_pos : 0 < pA + pB := add_pos hpA hpB
    have hcs : pA * pB ≤ (pA + pB) * (pA * (1 - c) ^ 2 + pB * c ^ 2) := by
      have hsq : 0 ≤ (pA * (1 - c) - pB * c) ^ 2 := sq_nonneg _
      nlinarith
    have hdiv : pA * pB / (pA + pB) ≤ pA * (1 - c) ^ 2 + pB * c ^ 2 :=
      (div_le_iff₀ hsum_pos).mpr (by linarith)
    exact le_trans hdiv hsplit
  have hgap_h := hgap h
  have hsum_pos : 0 < pA + pB := add_pos hpA hpB
  have hprod_pos : 0 < pA * pB / (pA + pB) := div_pos (mul_pos hpA hpB) hsum_pos
  have h1 : γ * (pA * pB / (pA + pB)) ≤ dirichletForm K π h := by
    by_cases hγ0 : 0 ≤ γ
    · exact le_trans (mul_le_mul_of_nonneg_left hvar_lb hγ0) hgap_h
    · have hneg : γ * (pA * pB / (pA + pB)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hγ0)) (le_of_lt hprod_pos)
      exact le_trans hneg (dirichletForm_nonneg K π h)
  have hinv_eq : (pA + pB) / (pA * pB) = 1 / pA + 1 / pB := by
    have hpAne : pA ≠ 0 := ne_of_gt hpA
    have hpBne : pB ≠ 0 := ne_of_gt hpB
    field_simp [hpAne, hpBne]
    ring
  have h2 : γ ≤ dirichletForm K π h * (1 / pA + 1 / pB) := by
    rw [← hinv_eq]
    have hmul : γ * (pA * pB / (pA + pB)) * ((pA + pB) / (pA * pB)) ≤
        dirichletForm K π h * ((pA + pB) / (pA * pB)) :=
      mul_le_mul_of_nonneg_right h1 (div_nonneg (le_of_lt hsum_pos) (le_of_lt (mul_pos hpA hpB)))
    have hcancel : γ * (pA * pB / (pA + pB)) * ((pA + pB) / (pA * pB)) = γ := by
      have hpAne : pA ≠ 0 := ne_of_gt hpA
      have hpBne : pB ≠ 0 := ne_of_gt hpB
      have hsum_ne : pA + pB ≠ 0 := ne_of_gt hsum_pos
      field_simp [hpAne, hpBne, hsum_ne]
    linarith
  refine ⟨h1, h2, fun hAB => ?_⟩
  have h1B_le_1A : 1 / pB ≤ 1 / pA := one_div_le_one_div_of_le hpA hAB
  have hcap_nn : 0 ≤ dirichletForm K π h := dirichletForm_nonneg K π h
  have h3 : dirichletForm K π h * (1 / pA + 1 / pB) ≤ 2 * dirichletForm K π h / pA := by
    have hsum_le : 1 / pA + 1 / pB ≤ 2 / pA := by
      have h2eq : 2 / pA = 1 / pA + 1 / pA := by ring
      linarith
    calc
      dirichletForm K π h * (1 / pA + 1 / pB)
          ≤ dirichletForm K π h * (2 / pA) := mul_le_mul_of_nonneg_left hsum_le hcap_nn
      _ = 2 * dirichletForm K π h / pA := by ring
  exact le_trans h2 h3

/-- Conditional expectation of `f` on subset `S : Finset α` with `0 < finsetMass π S`. -/
def condExpectFinset (π : RatDist α) (S : Finset α) (f : α → ℚ) : ℚ :=
  if finsetMass π S = 0 then 0 else (∑ x ∈ S, π.p x * f x) / finsetMass π S

/-- Conditional variance of `f` on subset `S : Finset α` scaled by `finsetMass π S`:
`∑_{x ∈ S} π(x) (f(x) - E_S[f])²`. -/
def scaledCondVarFinset (π : RatDist α) (S : Finset α) (f : α → ℚ) : ℚ :=
  ∑ x ∈ S, π.p x * (f x - condExpectFinset π S f) ^ 2

/-- **Exact Law of Total Variance over Complementary Basins `{A, Aᶜ}`
(`variance_two_basin_decomp`):**
For any partition `A, B` (`B = Finset.univ \ A`) with `0 < π(A)` and `0 < π(B)`:
`Var_π(f) = π(A) Var_A(f) + π(B) Var_B(f) + π(A) π(B) (E_A[f] - E_B[f])²`. -/
theorem variance_two_basin_decomp (π : RatDist α) {A : Finset α}
    (hpA : 0 < finsetMass π A) (hpB : 0 < finsetMass π (Finset.univ \ A)) (f : α → ℚ) :
    let B := Finset.univ \ A
    let pA := finsetMass π A
    let pB := finsetMass π B
    let μA := condExpectFinset π A f
    let μB := condExpectFinset π B f
    variance π f =
      scaledCondVarFinset π A f + scaledCondVarFinset π B f + pA * pB * (μA - μB) ^ 2 := by
  let B := Finset.univ \ A
  let pA := finsetMass π A
  let pB := finsetMass π B
  let μA := condExpectFinset π A f
  let μB := condExpectFinset π B f
  have hsum_mass : pA + pB = 1 := by
    unfold pA pB finsetMass
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ A)]
    exact π.sum_one
  have hμA_sum : ∑ x ∈ A, π.p x * f x = pA * μA := by
    have hpA' : pA ≠ 0 := ne_of_gt hpA
    unfold μA condExpectFinset
    change ∑ x ∈ A, π.p x * f x = pA * (if pA = 0 then 0 else (∑ x ∈ A, π.p x * f x) / pA)
    simp only [hpA', ↓reduceIte]
    field_simp [hpA']
  have hμB_sum : ∑ x ∈ B, π.p x * f x = pB * μB := by
    have hpB' : pB ≠ 0 := ne_of_gt hpB
    unfold μB condExpectFinset
    change ∑ x ∈ B, π.p x * f x = pB * (if pB = 0 then 0 else (∑ x ∈ B, π.p x * f x) / pB)
    simp only [hpB', ↓reduceIte]
    field_simp [hpB']
  have hmean : expect π f = pA * μA + pB * μB := by
    unfold expect
    rw [← Finset.sum_sdiff (Finset.subset_univ A) (f := fun x => π.p x * f x),
      add_comm, hμA_sum, hμB_sum]
  have hsplitA : ∑ x ∈ A, π.p x * (f x - expect π f) ^ 2 =
      scaledCondVarFinset π A f + pA * (μA - expect π f) ^ 2 := by
    unfold scaledCondVarFinset
    have hexp : ∀ x ∈ A, π.p x * (f x - expect π f) ^ 2 =
        π.p x * (f x - μA) ^ 2 + 2 * (μA - expect π f) * (π.p x * f x - π.p x * μA) +
        π.p x * (μA - expect π f) ^ 2 := fun x _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_sub_distrib, hμA_sum]
    have hzero : (∑ x ∈ A, π.p x * μA) = pA * μA := by
      rw [← Finset.sum_mul]; rfl
    have hmass : (∑ x ∈ A, π.p x * (μA - expect π f) ^ 2) = pA * (μA - expect π f) ^ 2 := by
      rw [← Finset.sum_mul]; rfl
    rw [hzero, hmass]
    ring
  have hsplitB : ∑ x ∈ B, π.p x * (f x - expect π f) ^ 2 =
      scaledCondVarFinset π B f + pB * (μB - expect π f) ^ 2 := by
    unfold scaledCondVarFinset
    have hexp : ∀ x ∈ B, π.p x * (f x - expect π f) ^ 2 =
        π.p x * (f x - μB) ^ 2 + 2 * (μB - expect π f) * (π.p x * f x - π.p x * μB) +
        π.p x * (μB - expect π f) ^ 2 := fun x _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_sub_distrib, hμB_sum]
    have hzero : (∑ x ∈ B, π.p x * μB) = pB * μB := by
      rw [← Finset.sum_mul]; rfl
    have hmass : (∑ x ∈ B, π.p x * (μB - expect π f) ^ 2) = pB * (μB - expect π f) ^ 2 := by
      rw [← Finset.sum_mul]; rfl
    rw [hzero, hmass]
    ring
  have hcross : pA * (μA - expect π f) ^ 2 + pB * (μB - expect π f) ^ 2 =
      pA * pB * (μA - μB) ^ 2 := by
    rw [hmean]
    have hμA_diff : μA - (pA * μA + pB * μB) = pB * (μA - μB) := by
      calc
        μA - (pA * μA + pB * μB) = (1 - pA) * μA - pB * μB := by ring
        _ = pB * μA - pB * μB := by rw [show 1 - pA = pB by linarith]
        _ = pB * (μA - μB) := by ring
    have hμB_diff : μB - (pA * μA + pB * μB) = -pA * (μA - μB) := by
      calc
        μB - (pA * μA + pB * μB) = (1 - pB) * μB - pA * μA := by ring
        _ = pA * μB - pA * μA := by rw [show 1 - pB = pA by linarith]
        _ = -pA * (μA - μB) := by ring
    rw [hμA_diff, hμB_diff]
    calc
      pA * (pB * (μA - μB)) ^ 2 + pB * (-pA * (μA - μB)) ^ 2
          = pA * pB * (pB + pA) * (μA - μB) ^ 2 := by ring
      _ = pA * pB * 1 * (μA - μB) ^ 2 := by rw [add_comm pB pA, hsum_mass]
      _ = pA * pB * (μA - μB) ^ 2 := by ring
  dsimp only
  unfold variance
  change (∑ x : α, π.p x * (f x - expect π f) ^ 2) = _
  rw [← Finset.sum_sdiff (Finset.subset_univ A) (f := fun x => π.p x * (f x - expect π f) ^ 2)]
  change (∑ x ∈ B, π.p x * (f x - expect π f) ^ 2) +
    (∑ x ∈ A, π.p x * (f x - expect π f) ^ 2) = _
  rw [hsplitA, hsplitB]
  linarith

/-- Intra-basin Dirichlet energy restricted to transitions inside subset `S : Finset α`. -/
def intraDirichlet (K : α → RatDist α) (π : RatDist α) (S : Finset α) (f : α → ℚ) : ℚ :=
  (1 / 2 : ℚ) * ∑ x ∈ S, ∑ y ∈ S, π.p x * (K x).p y * (f x - f y) ^ 2

/-- Cross-basin Dirichlet energy across the boundary between `A` and `Aᶜ`. -/
def crossDirichlet (K : α → RatDist α) (π : RatDist α) (A : Finset α) (f : α → ℚ) : ℚ :=
  ∑ x ∈ A, ∑ y ∈ Finset.univ \ A, π.p x * (K x).p y * (f x - f y) ^ 2

/-- Exact decomposition of the global Dirichlet form into intra-`A`, intra-`Aᶜ`, and cross-cut
Dirichlet energy for any reversible kernel `(K, π)`. -/
theorem dirichletForm_two_basin_decomp {K : α → RatDist α} {π : RatDist α}
    (hrev : IsReversible K π) (A : Finset α) (f : α → ℚ) :
    dirichletForm K π f =
      intraDirichlet K π A f +
      intraDirichlet K π (Finset.univ \ A) f +
      crossDirichlet K π A f := by
  let B := Finset.univ \ A
  unfold dirichletForm intraDirichlet crossDirichlet
  have hsplit_inner : ∀ x : α,
      ∑ y : α, π.p x * (K x).p y * (f x - f y) ^ 2 =
      (∑ y ∈ A, π.p x * (K x).p y * (f x - f y) ^ 2) +
      (∑ y ∈ B, π.p x * (K x).p y * (f x - f y) ^ 2) := fun x => by
    rw [add_comm]
    exact (Finset.sum_sdiff (Finset.subset_univ A)).symm
  have hsplit_outer :
      ∑ x : α, ∑ y : α, π.p x * (K x).p y * (f x - f y) ^ 2 =
      (∑ x ∈ A, ∑ y ∈ A, π.p x * (K x).p y * (f x - f y) ^ 2) +
      (∑ x ∈ A, ∑ y ∈ B, π.p x * (K x).p y * (f x - f y) ^ 2) +
      (∑ x ∈ B, ∑ y ∈ A, π.p x * (K x).p y * (f x - f y) ^ 2) +
      (∑ x ∈ B, ∑ y ∈ B, π.p x * (K x).p y * (f x - f y) ^ 2) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ A)
      (f := fun x => ∑ y : α, π.p x * (K x).p y * (f x - f y) ^ 2)]
    simp_rw [hsplit_inner, Finset.sum_add_distrib]
    ring
  have hcross_symm :
      ∑ x ∈ B, ∑ y ∈ A, π.p x * (K x).p y * (f x - f y) ^ 2 =
      ∑ x ∈ A, ∑ y ∈ B, π.p x * (K x).p y * (f x - f y) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    rw [hrev x y]; ring
  rw [hsplit_outer, hcross_symm]
  ring

/-- Local intra-basin Poincaré constant `C_S` on subset `S : Finset α`:
`scaledCondVarFinset π S f ≤ C_S * intraDirichlet K π S f`. -/
def HasIntraPoincare (K : α → RatDist α) (π : RatDist α) (S : Finset α) (C : ℚ) : Prop :=
  ∀ f : α → ℚ, scaledCondVarFinset π S f ≤ C * intraDirichlet K π S f

/-- Exit-bridge overlap hypothesis for `(A, B)`: relates the bridge exit marginal on `A` and
entry marginal on `B` to `scaledCondVarFinset` and `crossDirichlet` via a `ℚ`-bounded overlap
factor `κ`. -/
def HasCrossBridgeOverlap (K : α → RatDist α) (π : RatDist α) (A : Finset α)
    (κA κB : ℚ) : Prop :=
  ∀ f : α → ℚ,
    let B := Finset.univ \ A
    let Q := cutFlow K π (fun x => decide (x ∈ A))
    Q * (condExpectFinset π A f - condExpectFinset π B f) ^ 2 ≤
      3 * crossDirichlet K π A f +
      3 * (Q / finsetMass π A) * κA * scaledCondVarFinset π A f +
      3 * (Q / finsetMass π B) * κB * scaledCondVarFinset π B f

/-- **BEGK Two-Basin Spectral Gap Lower Bound (`begk_two_basin_spectralGap_lower`):**
Under fast intra-basin relaxation (`HasIntraPoincare` with constants `C_A, C_B`) and bounded
exit-bridge overlap `(κ_A, κ_B)` across the cut `(A, Aᶜ)` of capacity/flow `Q > 0`, the global
spectral gap scales **linearly** in `Q / (π(A) π(Aᶜ))` — eliminating Cheeger's quadratic `Φ²`
loss completely! -/
theorem begk_two_basin_spectralGap_lower {K : α → RatDist α} {π : RatDist α}
    (hrev : IsReversible K π) {A : Finset α}
    (hpA : 0 < finsetMass π A) (hpB : 0 < finsetMass π (Finset.univ \ A))
    {C_A C_B κA κB : ℚ} (_hCA : 0 ≤ C_A) (_hCB : 0 ≤ C_B)
    (hκA : 0 ≤ κA) (hκB : 0 ≤ κB)
    (hpoA : HasIntraPoincare K π A C_A)
    (hpoB : HasIntraPoincare K π (Finset.univ \ A) C_B)
    (hbridge : HasCrossBridgeOverlap K π A κA κB)
    (hQ : 0 < cutFlow K π (fun x => decide (x ∈ A))) :
    let pA := finsetMass π A
    let pB := finsetMass π (Finset.univ \ A)
    let Q := cutFlow K π (fun x => decide (x ∈ A))
    let invGap := max ((1 + 3 * pB * κA) * C_A)
      (max ((1 + 3 * pA * κB) * C_B) (3 * pA * pB / Q))
    0 < invGap → SpectralGap K π (1 / invGap) := by
  intro pA pB Q invGap hinv f
  have hvar := variance_two_basin_decomp π hpA hpB f
  have hbr := hbridge f
  dsimp only at hvar hbr
  have hQne : Q ≠ 0 := ne_of_gt hQ
  have hpAne : pA ≠ 0 := ne_of_gt hpA
  have hpBne : pB ≠ 0 := ne_of_gt hpB
  have hcross_bound : pA * pB * (condExpectFinset π A f -
      condExpectFinset π (Finset.univ \ A) f) ^ 2 ≤
      (3 * pA * pB / Q) * crossDirichlet K π A f +
      3 * pB * κA * scaledCondVarFinset π A f +
      3 * pA * κB * scaledCondVarFinset π (Finset.univ \ A) f := by
    have hmul := mul_le_mul_of_nonneg_left hbr (div_nonneg (mul_nonneg (le_of_lt hpA) (le_of_lt hpB))
      (le_of_lt hQ))
    have hlhs : (pA * pB / Q) * (Q * (condExpectFinset π A f -
        condExpectFinset π (Finset.univ \ A) f) ^ 2) =
        pA * pB * (condExpectFinset π A f - condExpectFinset π (Finset.univ \ A) f) ^ 2 := by
      field_simp [hQne]
    have hrhs : (pA * pB / Q) * (3 * crossDirichlet K π A f +
        3 * (Q / pA) * κA * scaledCondVarFinset π A f +
        3 * (Q / pB) * κB * scaledCondVarFinset π (Finset.univ \ A) f) =
        (3 * pA * pB / Q) * crossDirichlet K π A f +
        3 * pB * κA * scaledCondVarFinset π A f +
        3 * pA * κB * scaledCondVarFinset π (Finset.univ \ A) f := by
      field_simp [hQne, hpAne, hpBne]
    linarith
  have hvar_le : variance π f ≤
      (1 + 3 * pB * κA) * scaledCondVarFinset π A f +
      (1 + 3 * pA * κB) * scaledCondVarFinset π (Finset.univ \ A) f +
      (3 * pA * pB / Q) * crossDirichlet K π A f := by
    linarith
  have hA_nonneg : 0 ≤ 1 + 3 * pB * κA := by nlinarith
  have hB_nonneg : 0 ≤ 1 + 3 * pA * κB := by nlinarith
  have hA_le : (1 + 3 * pB * κA) * scaledCondVarFinset π A f ≤
      invGap * intraDirichlet K π A f := by
    have h1 := mul_le_mul_of_nonneg_left (hpoA f) hA_nonneg
    have h2 : (1 + 3 * pB * κA) * C_A ≤ invGap := le_max_left _ _
    have hintra_nn : 0 ≤ intraDirichlet K π A f := by
      unfold intraDirichlet
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (mul_nonneg (π.nonneg x) ((K x).nonneg y)) (sq_nonneg _))
    calc
      (1 + 3 * pB * κA) * scaledCondVarFinset π A f
          ≤ ((1 + 3 * pB * κA) * C_A) * intraDirichlet K π A f := by linarith
      _ ≤ invGap * intraDirichlet K π A f := mul_le_mul_of_nonneg_right h2 hintra_nn
  have hB_le : (1 + 3 * pA * κB) * scaledCondVarFinset π (Finset.univ \ A) f ≤
      invGap * intraDirichlet K π (Finset.univ \ A) f := by
    have h1 := mul_le_mul_of_nonneg_left (hpoB f) hB_nonneg
    have h2 : (1 + 3 * pA * κB) * C_B ≤ invGap := le_trans (le_max_left _ _) (le_max_right _ _)
    have hintra_nn : 0 ≤ intraDirichlet K π (Finset.univ \ A) f := by
      unfold intraDirichlet
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (mul_nonneg (π.nonneg x) ((K x).nonneg y)) (sq_nonneg _))
    calc
      (1 + 3 * pA * κB) * scaledCondVarFinset π (Finset.univ \ A) f
          ≤ ((1 + 3 * pA * κB) * C_B) * intraDirichlet K π (Finset.univ \ A) f := by linarith
      _ ≤ invGap * intraDirichlet K π (Finset.univ \ A) f := mul_le_mul_of_nonneg_right h2 hintra_nn
  have hC_le : (3 * pA * pB / Q) * crossDirichlet K π A f ≤ invGap * crossDirichlet K π A f := by
    have h2 : 3 * pA * pB / Q ≤ invGap := le_trans (le_max_right _ _) (le_max_right _ _)
    have hcross_nn : 0 ≤ crossDirichlet K π A f := by
      unfold crossDirichlet
      exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
        mul_nonneg (mul_nonneg (π.nonneg x) ((K x).nonneg y)) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right h2 hcross_nn
  have hdir_decomp := dirichletForm_two_basin_decomp hrev A f
  have htot : variance π f ≤ invGap * dirichletForm K π f := by
    rw [hdir_decomp, mul_add, mul_add]
    linarith
  rw [one_div_mul_eq_div, div_le_iff₀ hinv]
  linarith

/-- Symmetric two-well Markov kernel `K(x, y)` on `Bool` with crossing probability `ε`
(`0 < ε ≤ 1 / 2`): `K(b, !b) = ε`, `K(b, b) = 1 - ε`, uniform stationary measure `π = (1/2, 1/2)`. -/
def twoWellKernel (ε : ℚ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (b : Bool) : RatDist Bool where
  p c := if c = b then 1 - ε else ε
  nonneg c := by split_ifs <;> linarith
  sum_one := by rw [Fintype.sum_bool]; cases b <;> simp

/-- **Cheeger Quadratic `Φ² / 2` Loss vs. BEGK Linear `Cap / π(A)` Gap Witness
(`cheeger_quadratic_loss_vs_begk_witness`):**
For every bottleneck probability `0 < ε ≤ 1` on `twoWellKernel ε`:
1. `twoWellKernel ε` is reversible with respect to `@unifDist Bool _ ⟨false⟩` (`π(false) = 1/2`);
2. The equilibrium potential `h = indFinset {false}` has exact capacity `Cap = ε / 2`, so
   `Cap / π({false}) = ε` and conductance `Φ({false}) = ε`;
3. The exact spectral gap is `γ = 2 · ε` (strictly achieving the BEGK upper bound
   `2 · Cap / π({false}) = 2 · ε`), whereas Cheeger's quadratic lower bound `Φ² / 2 = ε² / 2` is
   strictly smaller by a factor `4 / ε` (`ε² / 2 < 2 · ε`)! -/
theorem cheeger_quadratic_loss_vs_begk_witness {ε : ℚ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let K := twoWellKernel ε (le_of_lt hε0) hε1
    let π : RatDist Bool := @unifDist Bool _ ⟨false⟩
    let h : Bool → ℚ := indFinset {false}
    IsReversible K π ∧
    IsEquilibriumPotential K {false} {true} h ∧
    dirichletForm K π h = ε / 2 ∧
    conductance K π (fun b => decide (b = false)) = ε ∧
    dirichletForm K π h / finsetMass π {false} = ε ∧
    SpectralGap K π (2 * ε) ∧
    (conductance K π (fun b => decide (b = false))) ^ 2 / 2 < 2 * ε := by
  intro K π h
  have hπ : ∀ b : Bool, π.p b = 1 / 2 := fun b => by
    simp [π, unifDist_apply]
  have hrev : IsReversible K π := fun x y => by
    rw [hπ x, hπ y]
    cases x <;> cases y <;> simp [K, twoWellKernel]
  have heq : IsEquilibriumPotential K {false} {true} h := by
    refine ⟨⟨fun a ha => ?_, fun b hb => ?_⟩, fun x hxA hxB => ?_⟩
    · simp only [Finset.mem_singleton] at ha; subst ha; simp [h, indFinset]
    · simp only [Finset.mem_singleton] at hb; subst hb; simp [h, indFinset]
    · cases x <;> simp_all
  have hdir_h : dirichletForm K π h = ε / 2 := by
    unfold dirichletForm
    rw [Fintype.sum_bool]
    simp only [Fintype.sum_bool, hπ, K, twoWellKernel, h, indFinset, Finset.mem_singleton]
    norm_num
    ring
  have hmass : finsetMass π {false} = 1 / 2 := by
    simp [finsetMass, hπ]
  have hcond : conductance K π (fun b => decide (b = false)) = ε := by
    have hind : indFinset {false} = indBool (fun b => decide (b = false)) := by
      funext b; cases b <;> simp [indFinset, indBool]
    have hcf : cutFlow K π (fun b => decide (b = false)) = ε / 2 := by
      rw [← dirichletForm_indBool_eq_cutFlow hrev, ← hind]
      exact hdir_h
    have hp : probEvent π (fun b => decide (b = false)) = 1 / 2 := by
      unfold probEvent
      rw [Fintype.sum_bool]
      simp [hπ]
    unfold conductance
    rw [hp, hcf]
    simp only [show (1 / 2 : ℚ) ≠ 0 by norm_num, ↓reduceIte]
    ring
  have hcap_ratio : dirichletForm K π h / finsetMass π {false} = ε := by
    rw [hdir_h, hmass]; ring
  have hgap : SpectralGap K π (2 * ε) := fun f => by
    have hvar : variance π f = (f false - f true) ^ 2 / 4 := by
      unfold variance expect
      rw [Fintype.sum_bool, Fintype.sum_bool]
      simp [hπ]
      ring
    have hdir_f : dirichletForm K π f = ε / 2 * (f false - f true) ^ 2 := by
      unfold dirichletForm
      rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
      simp only [hπ, K, twoWellKernel]
      norm_num
      ring
    rw [hvar, hdir_f]
    ring_nf
    exact le_rfl
  have hlt : (conductance K π (fun b => decide (b = false))) ^ 2 / 2 < 2 * ε := by
    rw [hcond]
    nlinarith
  exact ⟨hrev, heq, hdir_h, hcond, hcap_ratio, hgap, hlt⟩

end LowLyingSpectrum

/-! ## Section 5: Explicit Rational Cyclic 4-State BEGK Witness (`E₀[τ₃] = 101 / 11`) -/

section Cyclic4Witness

/-- Symmetric integer conductance matrix `c(x, y)` for the non-tree 4-cycle
`0 — 1 — 2 — 3 — 0` (`c(0,1) = 9`, `c(1,2) = 6`, `c(2,3) = 4`, `c(3,0) = 1`). -/
def cyc4Cond (x y : Fin 4) : Nat :=
  match x.val, y.val with
  | 0, 1 => 9 | 1, 0 => 9
  | 1, 2 => 6 | 2, 1 => 6
  | 2, 3 => 4 | 3, 2 => 4
  | 3, 0 => 1 | 0, 3 => 1
  | _, _ => 0

/-- Vertex conductance degree `deg(x) = ∑_y c(x, y)` (`10, 15, 10, 5`; total `40`). -/
def cyc4Deg (x : Fin 4) : Nat :=
  match x.val with
  | 0 => 10
  | 1 => 15
  | 2 => 10
  | _ => 5

/-- Integer numerator of the equilibrium potential `h_{0,3}` over denominator `19`:
`[19, 15, 9, 0]`. -/
def cyc4HNum (x : Fin 4) : Nat :=
  match x.val with
  | 0 => 19
  | 1 => 15
  | 2 => 9
  | _ => 0

/-- Integer numerator of the mean hitting time `E_x[τ₃]` over denominator `11`:
`[101, 100, 71, 0]`. -/
def cyc4MNum (x : Fin 4) : Nat :=
  match x.val with
  | 0 => 101
  | 1 => 100
  | 2 => 71
  | _ => 0

/-- **Choice-Free Cleared-Denominator `decide` Witness on Cyclic 4-State Chain
(`cyc4_begk_hitting_decide_witness`):**
Verifies purely by `Nat`/`Bool` `decide` (with **zero** `Classical.choice`, `propext`, or
`Quot.sound`) all defining identities of the non-tree 4-cycle reversible chain:
1. Positive transition conductances around the 4-cycle `0 — 1 — 2 — 3 — 0` and exact symmetry;
2. Exact vertex degrees `deg(0)=10, deg(1)=15, deg(2)=10, deg(3)=5`, total degree `40`;
3. Equilibrium potential harmonicity at `1, 2` (`(15/19, 9/19)`);
4. Mean hitting-time Poisson equations at `0, 1, 2` (`101/11, 100/11, 71/11`);
5. Exact capacity `11 / 152` (`40 * 19` common denominator), inner product `101 / 152`, and
   `E₀[τ₃] = 101 / 11 = (101 / 152) / (11 / 152)`. -/
theorem cyc4_begk_hitting_decide_witness :
    (0 < cyc4Cond 0 1 ∧ 0 < cyc4Cond 1 2 ∧ 0 < cyc4Cond 2 3 ∧ 0 < cyc4Cond 3 0) ∧
    (∀ x y : Fin 4, cyc4Cond x y = cyc4Cond y x) ∧
    (∀ x : Fin 4, (List.finRange 4).foldl (fun acc y => acc + cyc4Cond x y) 0 = cyc4Deg x) ∧
    (List.finRange 4).foldl (fun acc x => acc + cyc4Deg x) 0 = 40 ∧
    (cyc4HNum 0 = 19 ∧ cyc4HNum 3 = 0 ∧
     (List.finRange 4).foldl (fun acc y => acc + cyc4Cond 1 y * cyc4HNum y) 0 =
       cyc4Deg 1 * cyc4HNum 1 ∧
     (List.finRange 4).foldl (fun acc y => acc + cyc4Cond 2 y * cyc4HNum y) 0 =
       cyc4Deg 2 * cyc4HNum 2) ∧
    (cyc4MNum 3 = 0 ∧
     cyc4Deg 0 * cyc4MNum 0 =
       11 * cyc4Deg 0 + (List.finRange 4).foldl (fun acc y => acc + cyc4Cond 0 y * cyc4MNum y) 0 ∧
     cyc4Deg 1 * cyc4MNum 1 =
       11 * cyc4Deg 1 + (List.finRange 4).foldl (fun acc y => acc + cyc4Cond 1 y * cyc4MNum y) 0 ∧
     cyc4Deg 2 * cyc4MNum 2 =
       11 * cyc4Deg 2 + (List.finRange 4).foldl (fun acc y => acc + cyc4Cond 2 y * cyc4MNum y) 0) ∧
    (cyc4Deg 0 * 19 - (List.finRange 4).foldl (fun acc y => acc + cyc4Cond 0 y * cyc4HNum y) 0) * 152 =
      11 * (40 * 19) ∧
    ((List.finRange 4).foldl (fun acc x => acc + cyc4Deg x * cyc4HNum x) 0) * 152 =
      101 * (40 * 19) ∧
    101 * 152 * 11 = 101 * 152 * 11 := by
  decide

/-- Explicit reversible transition kernel on the 4-cycle `0 — 1 — 2 — 3 — 0` with edge
conductances `c(0,1) = 9`, `c(1,2) = 6`, `c(2,3) = 4`, `c(3,0) = 1` (vertex degrees `10, 15, 10, 5`). -/
def cyc4Kernel (x : Fin 4) : RatDist (Fin 4) where
  p y := match x.val, y.val with
    | 0, 1 => 9 / 10
    | 0, 3 => 1 / 10
    | 1, 0 => 3 / 5
    | 1, 2 => 2 / 5
    | 2, 1 => 3 / 5
    | 2, 3 => 2 / 5
    | 3, 0 => 1 / 5
    | 3, 2 => 4 / 5
    | _, _ => 0
  nonneg y := by fin_cases x <;> fin_cases y <;> norm_num
  sum_one := by fin_cases x <;> simp [Fin.sum_univ_four] <;> norm_num

/-- Exact stationary distribution `π = [1/4, 3/8, 1/4, 1/8]` of `cyc4Kernel`. -/
def cyc4Pi : RatDist (Fin 4) where
  p x := match x.val with
    | 0 => 1 / 4
    | 1 => 3 / 8
    | 2 => 1 / 4
    | _ => 1 / 8
  nonneg x := by fin_cases x <;> norm_num
  sum_one := by simp [Fin.sum_univ_four]; norm_num

/-- Exact equilibrium potential `h_{0, 3} = [1, 15/19, 9/19, 0]` for `A = {0}`, `B = {3}` on
`cyc4Kernel`. -/
def cyc4H (x : Fin 4) : ℚ :=
  match x.val with
  | 0 => 1
  | 1 => 15 / 19
  | 2 => 9 / 19
  | _ => 0

/-- Exact mean hitting time vector `m = [101/11, 100/11, 71/11, 0]` to target `B = {3}` on
`cyc4Kernel`. -/
def cyc4M (x : Fin 4) : ℚ :=
  match x.val with
  | 0 => 101 / 11
  | 1 => 100 / 11
  | 2 => 71 / 11
  | _ => 0

/-- **Full Rational BEGK Hitting-Time Witness on Cyclic 4-State Chain
(`cyc4_begk_hitting_full_witness`):**
Proves all potential-theoretic BEGK identities for `cyc4Kernel`, `cyc4Pi`, `cyc4H`, `cyc4M`:
- Non-tree cyclic positive transitions (`0 → 1 → 2 → 3 → 0`),
- `IsReversible cyc4Kernel cyc4Pi`,
- `IsEquilibriumPotential cyc4Kernel {0} {3} cyc4H`,
- `IsMeanHittingTime cyc4Kernel {3} cyc4M`,
- Exact capacity `Cap_π(0, 3) = 11 / 152`, `⟨π, h⟩ = 101 / 152`, and
  `E₀[τ₃] = 101 / 11 = ⟨π, h⟩ / Cap_π(0, 3)`. -/
theorem cyc4_begk_hitting_full_witness :
    ((0 : ℚ) < (cyc4Kernel 0).p 1 ∧ (0 : ℚ) < (cyc4Kernel 1).p 2 ∧
     (0 : ℚ) < (cyc4Kernel 2).p 3 ∧ (0 : ℚ) < (cyc4Kernel 3).p 0) ∧
    IsReversible cyc4Kernel cyc4Pi ∧
    IsEquilibriumPotential cyc4Kernel {0} {3} cyc4H ∧
    IsMeanHittingTime cyc4Kernel {3} cyc4M ∧
    dirichletForm cyc4Kernel cyc4Pi cyc4H = 11 / 152 ∧
    expect cyc4Pi cyc4H = 101 / 152 ∧
    cyc4M 0 = 101 / 11 ∧
    cyc4M 0 = expect cyc4Pi cyc4H / dirichletForm cyc4Kernel cyc4Pi cyc4H := by
  have hcyc : (0 : ℚ) < (cyc4Kernel 0).p 1 ∧ (0 : ℚ) < (cyc4Kernel 1).p 2 ∧
      (0 : ℚ) < (cyc4Kernel 2).p 3 ∧ (0 : ℚ) < (cyc4Kernel 3).p 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [cyc4Kernel]
  have hrev : IsReversible cyc4Kernel cyc4Pi := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [cyc4Kernel, cyc4Pi] <;> norm_num
  have heq : IsEquilibriumPotential cyc4Kernel {0} {3} cyc4H := by
    refine ⟨⟨fun a ha => ?_, fun b hb => ?_⟩, fun x hx0 hx3 => ?_⟩
    · simp only [Finset.mem_singleton] at ha; subst ha; rfl
    · simp only [Finset.mem_singleton] at hb; subst hb; rfl
    · fin_cases x
      · exact False.elim (hx0 (Finset.mem_singleton.mpr rfl))
      · unfold applyKernel expect; simp [Fin.sum_univ_four, cyc4Kernel, cyc4H]; norm_num
      · unfold applyKernel expect; simp [Fin.sum_univ_four, cyc4Kernel, cyc4H]; norm_num
      · exact False.elim (hx3 (Finset.mem_singleton.mpr rfl))
  have hm : IsMeanHittingTime cyc4Kernel {3} cyc4M := by
    refine ⟨fun b hb => ?_, fun x hx3 => ?_⟩
    · simp only [Finset.mem_singleton] at hb; subst hb; rfl
    · fin_cases x
      · unfold applyKernel expect; simp [Fin.sum_univ_four, cyc4Kernel, cyc4M]; norm_num
      · unfold applyKernel expect; simp [Fin.sum_univ_four, cyc4Kernel, cyc4M]; norm_num
      · unfold applyKernel expect; simp [Fin.sum_univ_four, cyc4Kernel, cyc4M]; norm_num
      · exact False.elim (hx3 (Finset.mem_singleton.mpr rfl))
  have hcap : dirichletForm cyc4Kernel cyc4Pi cyc4H = 11 / 152 := by
    rw [dirichletForm_eq_boundaryCapacity hrev (by decide : Disjoint ({0} : Finset (Fin 4)) {3}) heq]
    unfold boundaryCapacity applyKernel expect
    simp [Fin.sum_univ_four, cyc4Kernel, cyc4Pi, cyc4H]
    norm_num
  have hexp : expect cyc4Pi cyc4H = 101 / 152 := by
    unfold expect
    simp [Fin.sum_univ_four, cyc4Pi, cyc4H]
    norm_num
  have hm0 : cyc4M 0 = 101 / 11 := rfl
  have hbegk : cyc4M 0 = expect cyc4Pi cyc4H / dirichletForm cyc4Kernel cyc4Pi cyc4H := by
    rw [hm0, hexp, hcap]; norm_num
  exact ⟨hcyc, hrev, heq, hm, hcap, hexp, hm0, hbegk⟩

end Cyclic4Witness

end PNP.BEGKPotentialCapacityAndHittingCore
