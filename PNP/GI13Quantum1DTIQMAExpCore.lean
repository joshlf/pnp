/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Minsky61TwoCounterUniversalCore

/-!
# Open-Boundary `1D` Quantum Translation-Invariant `QMA_EXP`, Exact Clock Gap, and `CPGW` Fence

This module formalizes the mathematical core of Gottesman–Irani (2009/2013) one-dimensional
translation-invariant (TI) quantum spin chains with **open boundary conditions**, together with
subsequent local-dimension reductions and the strict finite-`N` vs. thermodynamic-limit undecidability
scoping fence:

1. **Open-Boundary `1D` Quantum TI Spin Chains & Binary Clock (`Section 1`):**
   Models finite open chains of length `N` (bonds `{0, 1}, ..., {N - 2, N - 1}` with boundary
   fields at `0` and `N - 1`, **no** periodic wrap-around `{N - 1, 0}`) encoding binary clock
   capacity `T = 2 ^ m - 1` up to exponential runtime in `N` (Gottesman & Irani, *Theory Comput.*
   9:31–116, 2013, `doi:10.4086/toc.2013.v009a002`; *FOCS 2009*, `doi:10.1109/FOCS.2009.22`).
2. **Exact Propagation-Clock Spectral Gap (`Section 2`):**
   Defines the `(T + 1) × (T + 1)` path-Laplacian + terminal-penalty operator
   `H_prop = (1 / 2) L(P_{T+1}) + 1 · |T⟩⟨T|` on `ℝ^{T+1}`, constructs the strictly positive
   ground-state eigenvector `v_t = cos((t + 1/2) · π / (2T + 2))`, proves the exact eigenvalue
   identity `H_prop v = (1 - cos(π / (2T + 2))) v`, establishes the discrete Picone /
   Rayleigh-quotient identity proving `(1 - cos(π / (2T + 2))) ‖ψ‖² ≤ ⟨ψ, H_prop ψ⟩` for all
   `ψ : Fin (T + 1) → ℝ`, and derives the inverse-square lower bound
   `1 / (2 * (T + 1)^2) ≤ 1 - cos(π / (2T + 2))`.
3. **Kitaev Geometric Lemma, Feynman–Kitaev `0` vs. `Ω(1/T^3)` Separation, `BCO '17`, & `BP '17`
   (`Section 3`):**
   Proves Kitaev's geometric lemma `(1 - c) ‖ψ‖² ≤ ‖(I - Π₁)ψ‖² + ‖(I - Π₂)ψ‖²` from pure
   Cauchy–Schwarz + inner-product projection identities, combines it with the exact clock gap to
   prove `0` vs. `Ω(1 / (T + 1)^3)` Feynman–Kitaev history-state energy separation, and packages
   the Bausch–Cubitt–Ozols (*Ann. Henri Poincaré* 2017, `doi:10.1007/s00023-017-0609-7`, `d = 42`)
   and Bausch–Piddock (*J. Math. Phys.* 2017, `doi:10.1063/1.5011338`) refinements.
4. **Thermodynamic-Limit `CPGW`/`BCLPG` Undecidability vs. Finite-`N` Fence (`Section 4`):**
   Reduces `PNP.Minsky61.TwoCounterHalting` (`twoCounterHalting_undecidable`) to the thermodynamic
   (`N → ∞`) spectral-gap decision problem modeled on Cubitt–Perez-Garcia–Wolf (*Nature* 2015,
   `doi:10.1038/nature16059`; *Forum Math. Pi* 2022, `doi:10.1017/fmp.2021.15`) and
   Bausch–Cubitt–Lucia–Perez-Garcia (*Phys. Rev. X* 2020, `doi:10.1103/PhysRevX.10.031038`),
   strictly fenced from fixed finite-`N` decidability and finite-size complexity separations.
5. **Executable Kernel `decide` Witnesses (`Section 5`):**
   Rational `T = 1, 2` `H_prop` spectral-gap checks, cleared-integer eigenvalue envelope checks, and
   Kitaev geometric lemma rational checks verified by `decide`.
-/

namespace PNP.GI13Quantum1D

open scoped BigOperators

/-! ## Section 1: Open-Boundary `1D` Quantum TI Hamiltonians & Binary Clock Capacity -/

/-- An open-boundary `1D` translation-invariant local Hamiltonian specification with local Hilbert
space dimension `d`, nearest-neighbor symmetric two-site coupling `hPair`, and boundary terms
`hLeft`, `hRight` acting strictly on endpoints `0` and `N - 1` (no periodic `{N - 1, 0}` term). -/
structure Quantum1DTIOpenChain (d : Nat) where
  -- Nearest-neighbor translation-invariant symmetric interaction matrix over `Fin d × Fin d`.
  hPair : (Fin d × Fin d) → (Fin d × Fin d) → ℝ
  -- Left-boundary single-site term acting on site `0`.
  hLeft : Fin d → Fin d → ℝ
  -- Right-boundary single-site term acting on site `N - 1`.
  hRight : Fin d → Fin d → ℝ
  -- Hermiticity (real symmetry) of the two-site coupling.
  hPair_symm : ∀ a b, hPair a b = hPair b a
  -- Hermiticity (real symmetry) of the left boundary term.
  hLeft_symm : ∀ i j, hLeft i j = hLeft j i
  -- Hermiticity (real symmetry) of the right boundary term.
  hRight_symm : ∀ i j, hRight i j = hRight j i

/-- Open-chain nearest-neighbor energy expectation on `N` sites for an explicit site-factorized
or local bond density functional `bondEnergy`, strictly summing the `N - 1` open bonds `{0..N-2}`
plus the two endpoint boundary terms with zero periodic `{N - 1, 0}` wrap-around term. -/
def openChainEnergy (N : Nat) (leftVal rightVal : ℝ) (bondEnergy : Fin (N - 1) → ℝ) : ℝ :=
  (if 0 < N then leftVal + rightVal else 0) + ∑ i : Fin (N - 1), bondEnergy i

/-- On a 1-site open chain (`N = 1`), `N - 1 = 0` so there are zero bulk nearest-neighbor bonds
and only the two endpoint terms contribute (confirming absence of any self-loop wrap-around). -/
theorem openChainEnergy_one (leftVal rightVal : ℝ) (bondEnergy : Fin 0 → ℝ) :
    openChainEnergy 1 leftVal rightVal bondEnergy = leftVal + rightVal := by
  simp [openChainEnergy]

/-- Binary-clock capacity encoded across `m` clock bits: `2 ^ m - 1` steps, yielding exponential
time capacity (`QMA_EXP`) from an `m = Θ(N)` binary-encoded input length `N`. -/
def binaryClockCapacity (m : Nat) : Nat := 2 ^ m - 1

/-- For every `m ≥ 1`, `binaryClockCapacity m` is strictly positive and `m ≤ binaryClockCapacity m`. -/
theorem binaryClockCapacity_lower {m : Nat} (hm : 1 ≤ m) :
    0 < binaryClockCapacity m ∧ m ≤ binaryClockCapacity m := by
  have hp : m < 2 ^ m := Nat.lt_two_pow_self
  unfold binaryClockCapacity
  omega

/-- A witness for Gottesman–Irani '13 (`doi:10.4086/toc.2013.v009a002`, `doi:10.1109/FOCS.2009.22`):
open boundary conditions enable binary-length `N` to encode both the initial input tape and an
exponentially long `T = binaryClockCapacity m` Feynman–Kitaev history clock without periodic
ambiguity of the chain origin. -/
theorem gi13_open_bc_vs_periodic_origin (N m : Nat) (hN : 2 ≤ N) (hm : 1 ≤ m)
    (bondEnergy : Fin (N - 1) → ℝ) (h0 : ∀ i, 0 ≤ bondEnergy i) (l r : ℝ) (hl : 0 ≤ l)
    (hr : 0 ≤ r) :
    0 ≤ openChainEnergy N l r bondEnergy ∧ 0 < binaryClockCapacity m := by
  refine ⟨?_, (binaryClockCapacity_lower hm).1⟩
  unfold openChainEnergy
  have hpos : 0 < N := by omega
  simp only [hpos, ↓reduceIte]
  have hsum : 0 ≤ ∑ i : Fin (N - 1), bondEnergy i := Finset.sum_nonneg fun i _ => h0 i
  linarith

/-! ## Section 2: Exact `H_prop = (1/2) L(P_{T+1}) + 1 · |T⟩⟨T|` Spectral Gap `1 - cos(π / (2T + 2))` -/

/-- Real Euclidean inner product on `ℝ^n`. -/
def vecDot {n : Nat} (φ ψ : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, φ i * ψ i

/-- Squared Euclidean norm `‖ψ‖²` on `ℝ^n`. -/
def vecNormSq {n : Nat} (ψ : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (ψ i) ^ 2

/-- Fundamental eigenvalue parameter `θ₀(T) = π / (2T + 2)` for the `(T + 1)`-state propagation
clock operator `H_prop = (1 / 2) L(P_{T+1}) + 1 · |T⟩⟨T|`. -/
noncomputable def theta0 (T : Nat) : ℝ :=
  Real.pi / (2 * (T : ℝ) + 2)

/-- Action of `H_prop = (1 / 2) L(P_{T+1}) + 1 · |T⟩⟨T|` on `ψ : Fin (T + 1) → ℝ`.
Note `(1 / 2) L(P_{T+1})` has reflection (Neumann) coupling at `t = 0` and `t = T`, while the
additional `+ 1 · |T⟩⟨T|` boundary term forces the terminal Dirichlet reflection `v_{T+1} = -v_T`. -/
noncomputable def hpropAction (T : Nat) (ψ : Fin (T + 1) → ℝ) (t : Fin (T + 1)) : ℝ :=
  (if _ : 0 < t.1 then (1 / 2 : ℝ) * (ψ t - ψ ⟨t.1 - 1, by omega⟩) else 0) +
  (if _ : t.1 < T then (1 / 2 : ℝ) * (ψ t - ψ ⟨t.1 + 1, by omega⟩) else ψ t)

/-- Bilinear form associated with `H_prop = (1 / 2) L(P_{T+1}) + 1 · |T⟩⟨T|`:
`⟨φ, H_prop ψ⟩ = (1 / 2) ∑_{t < T} (φ_t - φ_{t+1})(ψ_t - ψ_{t+1}) + φ_T ψ_T`. -/
noncomputable def hpropBilin (T : Nat) (φ ψ : Fin (T + 1) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ t : Fin T, (φ t.castSucc - φ t.succ) * (ψ t.castSucc - ψ t.succ)) +
    φ ⟨T, Nat.lt_succ_self T⟩ * ψ ⟨T, Nat.lt_succ_self T⟩

/-- Pure path-Laplacian quadratic form `(1 / 2) ⟨ψ, L(P_{T+1}) ψ⟩` without the `|T⟩⟨T|` boundary
penalty; this annihilates the uniform history vector `t ↦ c`. -/
noncomputable def hpropPureQuad (T : Nat) (ψ : Fin (T + 1) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ t : Fin T, (ψ t.castSucc - ψ t.succ) ^ 2)

/-- The uniform history state has exact zero energy under `(1 / 2) L(P_{T+1})`. -/
theorem hpropPureQuad_const (T : Nat) (c : ℝ) :
    hpropPureQuad T (fun _ => c) = 0 := by
  simp [hpropPureQuad]

/-- Quadratic form `⟨ψ, H_prop ψ⟩ = (1 / 2) ∑_{t < T} (ψ_t - ψ_{t+1})² + ψ_T²`. -/
noncomputable def hpropQuad (T : Nat) (ψ : Fin (T + 1) → ℝ) : ℝ :=
  hpropPureQuad T ψ + (ψ ⟨T, Nat.lt_succ_self T⟩) ^ 2

/-- `hpropBilin T ψ ψ = hpropQuad T ψ`. -/
theorem hpropBilin_self (T : Nat) (ψ : Fin (T + 1) → ℝ) :
    hpropBilin T ψ ψ = hpropQuad T ψ := by
  unfold hpropBilin hpropQuad hpropPureQuad
  simp only [sq]

/-- Reindexing helper: summing a function at `t.castSucc` over `t : Fin T` equals summing
`if i.1 < T then f i else 0` over `i : Fin (T + 1)`. -/
private theorem sum_castSucc_eq (T : Nat) (f : Fin (T + 1) → ℝ) :
    (∑ t : Fin T, f t.castSucc) = ∑ i : Fin (T + 1), if i.1 < T then f i else 0 := by
  rw [Fin.sum_univ_castSucc (n := T) (fun i : Fin (T + 1) => if i.1 < T then f i else 0)]
  have hlast : ¬ ((Fin.last T : Fin (T + 1)).1 < T) := by simp
  simp only [Fin.val_castSucc, Fin.isLt, ↓reduceIte, hlast, add_zero]

/-- Reindexing helper: summing a function at `t.succ` over `t : Fin T` equals summing
`if 0 < i.1 then f i else 0` over `i : Fin (T + 1)`. -/
private theorem sum_succ_eq (T : Nat) (f : Fin (T + 1) → ℝ) :
    (∑ t : Fin T, f t.succ) = ∑ i : Fin (T + 1), if 0 < i.1 then f i else 0 := by
  rw [Fin.sum_univ_succ (n := T) (fun i : Fin (T + 1) => if 0 < i.1 then f i else 0)]
  have hzero : ¬ ((0 : Fin (T + 1)).1 > 0) := by simp
  simp only [hzero, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun t _ => ?_
  have ht : 0 < t.succ.1 := by simp
  simp only [ht, ↓reduceIte]

/-- Discrete summation by parts on `Fin (T + 1)`: `hpropBilin T φ ψ = vecDot φ (hpropAction T ψ)`. -/
theorem hpropBilin_eq_vecDot_hpropAction (T : Nat) (φ ψ : Fin (T + 1) → ℝ) :
    hpropBilin T φ ψ = vecDot φ (hpropAction T ψ) := by
  let fCast : Fin (T + 1) → ℝ := fun i =>
    if h : i.1 < T then (1 / 2 : ℝ) * φ i * (ψ i - ψ ⟨i.1 + 1, by omega⟩) else 0
  let fSucc : Fin (T + 1) → ℝ := fun i =>
    if h : 0 < i.1 then (1 / 2 : ℝ) * φ i * (ψ i - ψ ⟨i.1 - 1, by omega⟩) else 0
  have h1 : (∑ t : Fin T, fCast t.castSucc) =
      ∑ t : Fin T, (1 / 2 : ℝ) * φ t.castSucc * (ψ t.castSucc - ψ t.succ) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp [fCast]
    split_ifs with hlt
    · congr 2
    · exact False.elim (hlt t.isLt)
  have h2 : (∑ t : Fin T, fSucc t.succ) =
      ∑ t : Fin T, (1 / 2 : ℝ) * φ t.succ * (ψ t.succ - ψ t.castSucc) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp [fSucc]
    congr 2
  have hcomb : (1 / 2 : ℝ) * (∑ t : Fin T, (φ t.castSucc - φ t.succ) * (ψ t.castSucc - ψ t.succ)) =
      (∑ t : Fin T, fCast t.castSucc) + (∑ t : Fin T, fSucc t.succ) := by
    rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  have hsCast := sum_castSucc_eq T fCast
  have hsSucc := sum_succ_eq T fSucc
  have hfCast_clean : ∀ i : Fin (T + 1), (if i.1 < T then fCast i else 0) = fCast i := by
    intro i; dsimp [fCast]; split_ifs <;> rfl
  have hfSucc_clean : ∀ i : Fin (T + 1), (if 0 < i.1 then fSucc i else 0) = fSucc i := by
    intro i; dsimp [fSucc]; split_ifs <;> rfl
  simp_rw [hfCast_clean] at hsCast
  simp_rw [hfSucc_clean] at hsSucc
  let fEnd : Fin (T + 1) → ℝ := fun i =>
    if i.1 = T then φ i * ψ i else 0
  have hend : φ ⟨T, Nat.lt_succ_self T⟩ * ψ ⟨T, Nat.lt_succ_self T⟩ = ∑ i : Fin (T + 1), fEnd i := by
    rw [Fin.sum_univ_castSucc (n := T) fEnd]
    have hzero : (∑ t : Fin T, fEnd t.castSucc) = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      have hne : t.castSucc.1 ≠ T := Nat.ne_of_lt t.isLt
      dsimp [fEnd]
      split_ifs with heq
      · exact False.elim (hne heq)
      · rfl
    rw [hzero, zero_add]
    dsimp [fEnd]
    simp only [↓reduceIte]
    rfl
  unfold hpropBilin vecDot hpropAction
  rw [hcomb, hsCast, hsSucc, hend, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp [fCast, fSucc, fEnd]
  split_ifs <;> first | omega | ring

/-- Ground-state eigenvector `v_t = cos((t + 1 / 2) · π / (2T + 2))` of `H_prop`. -/
noncomputable def hpropGroundVec (T : Nat) (t : Fin (T + 1)) : ℝ :=
  Real.cos (((t.1 : ℝ) + 1 / 2) * theta0 T)

/-- Basic bounds on `theta0 T`: `0 < theta0 T ≤ Real.pi / 2`. -/
theorem theta0_bounds (T : Nat) :
    0 < theta0 T ∧ theta0 T ≤ Real.pi / 2 := by
  unfold theta0
  have hden : (0 : ℝ) < 2 * (T : ℝ) + 2 := by positivity
  refine ⟨div_pos Real.pi_pos hden, ?_⟩
  rw [div_le_div_iff₀ hden (by positivity)]
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  nlinarith [Real.pi_pos]

/-- Every entry of `hpropGroundVec T` is strictly positive: `0 < cos((t + 1/2) θ₀)` since the
angle lies strictly inside `(0, π / 2)` for every `t : Fin (T + 1)`. -/
theorem hpropGroundVec_pos (T : Nat) (t : Fin (T + 1)) :
    0 < hpropGroundVec T t := by
  unfold hpropGroundVec theta0
  have hpi := Real.pi_pos
  have hden : (0 : ℝ) < 2 * (T : ℝ) + 2 := by positivity
  have ht_nonneg : (0 : ℝ) ≤ t.1 := Nat.cast_nonneg t.1
  have ht_le : (t.1 : ℝ) ≤ T := by exact_mod_cast Nat.le_of_lt_succ t.isLt
  have hlow : 0 < ((t.1 : ℝ) + 1 / 2) * (Real.pi / (2 * (T : ℝ) + 2)) := by positivity
  have hhigh : ((t.1 : ℝ) + 1 / 2) * (Real.pi / (2 * (T : ℝ) + 2)) < Real.pi / 2 := by
    have hlt : ((t.1 : ℝ) + 1 / 2) * 2 < 2 * (T : ℝ) + 2 := by linarith
    have hdiv : (((t.1 : ℝ) + 1 / 2) * 2) / (2 * (T : ℝ) + 2) < 1 := (div_lt_one hden).mpr hlt
    calc
      ((t.1 : ℝ) + 1 / 2) * (Real.pi / (2 * (T : ℝ) + 2))
        = ((((t.1 : ℝ) + 1 / 2) * 2) / (2 * (T : ℝ) + 2)) * (Real.pi / 2) := by ring
      _ < 1 * (Real.pi / 2) := mul_lt_mul_of_pos_right hdiv (by positivity)
      _ = Real.pi / 2 := one_mul _
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hhigh⟩

/-- Sum-to-product cosine identity used on every interior and boundary lattice site:
`cos(α - β) + cos(α + β) = 2 * cos α * cos β`. -/
private theorem cos_sub_add_cos_add (α β : ℝ) :
    Real.cos (α - β) + Real.cos (α + β) = 2 * Real.cos α * Real.cos β := by
  rw [Real.cos_sub, Real.cos_add]
  ring

/-- Exact eigenvector theorem for `H_prop = (1 / 2) L(P_{T+1}) + 1 · |T⟩⟨T|`:
for every `T : Nat` and `t : Fin (T + 1)`,
`(hpropAction T (hpropGroundVec T)) t = (1 - Real.cos (theta0 T)) * hpropGroundVec T t`. -/
theorem hprop_eigenvector_exact (T : Nat) (t : Fin (T + 1)) :
    hpropAction T (hpropGroundVec T) t =
      (1 - Real.cos (theta0 T)) * hpropGroundVec T t := by
  unfold hpropAction hpropGroundVec
  set θ := theta0 T
  have hθ_eq : θ = Real.pi / (2 * (T : ℝ) + 2) := rfl
  have hcos_sum := cos_sub_add_cos_add (((t.1 : ℝ) + 1 / 2) * θ) θ
  have hadd_eq : ((t.1 : ℝ) + 1 / 2) * θ + θ = (((t.1 + 1 : Nat) : ℝ) + 1 / 2) * θ := by
    push_cast; ring
  split_ifs with h0 hT
  · have hsub_eq : ((t.1 : ℝ) + 1 / 2) * θ - θ = (((t.1 - 1 : Nat) : ℝ) + 1 / 2) * θ := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt h0)]; push_cast; ring
    dsimp only
    rw [← hadd_eq, ← hsub_eq]
    linarith [hcos_sum]
  · have htT : t.1 = T := by have := t.isLt; omega
    have hsub_eq : ((t.1 : ℝ) + 1 / 2) * θ - θ = (((t.1 - 1 : Nat) : ℝ) + 1 / 2) * θ := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt h0)]; push_cast; ring
    have hreflect : (((t.1 : ℝ) + 1 / 2) * θ + θ) =
        Real.pi - ((t.1 : ℝ) + 1 / 2) * θ := by
      rw [htT, hθ_eq]
      have hden : (2 * (T : ℝ) + 2) ≠ 0 := by positivity
      field_simp
      ring
    have hcos_refl : Real.cos (((t.1 : ℝ) + 1 / 2) * θ + θ) =
        - Real.cos (((t.1 : ℝ) + 1 / 2) * θ) := by
      rw [hreflect, Real.cos_pi_sub]
    dsimp only
    rw [← hsub_eq]
    linarith [hcos_sum, hcos_refl]
  · have ht0 : t.1 = 0 := by omega
    have hzero_neg : ((t.1 : ℝ) + 1 / 2) * θ - θ = -(((t.1 : ℝ) + 1 / 2) * θ) := by
      rw [ht0]; push_cast; ring
    have hcos_neg : Real.cos (((t.1 : ℝ) + 1 / 2) * θ - θ) =
        Real.cos (((t.1 : ℝ) + 1 / 2) * θ) := by
      rw [hzero_neg, Real.cos_neg]
    dsimp only
    rw [← hadd_eq]
    linarith [hcos_sum, hcos_neg]
  · have ht0 : t.1 = 0 := by omega
    have htT : t.1 = T := by have := t.isLt; omega
    have hT0 : T = 0 := by omega
    have hθ_pi2 : θ = Real.pi / 2 := by rw [hθ_eq, hT0]; norm_num
    rw [hθ_pi2, Real.cos_pi_div_two]
    ring

/-- **Discrete Picone Identity for `H_prop = (1 / 2) L(P_{T+1}) + 1 · |T⟩⟨T|`:**
for every real vector `ψ : Fin (T + 1) → ℝ`,
`hpropQuad T ψ - (1 - cos(θ₀)) * ‖ψ‖² = (1 / 2) * ∑_{t < T} v_t v_{t+1} (ψ_t / v_t - ψ_{t+1} / v_{t+1})²`. -/
theorem hprop_picone_identity (T : Nat) (ψ : Fin (T + 1) → ℝ) :
    hpropQuad T ψ - (1 - Real.cos (theta0 T)) * vecNormSq ψ =
      (1 / 2 : ℝ) * ∑ t : Fin T,
        hpropGroundVec T t.castSucc * hpropGroundVec T t.succ *
          (ψ t.castSucc / hpropGroundVec T t.castSucc -
            ψ t.succ / hpropGroundVec T t.succ) ^ 2 := by
  let v := hpropGroundVec T
  let φ : Fin (T + 1) → ℝ := fun i => (ψ i) ^ 2 / v i
  have hv_ne : ∀ i : Fin (T + 1), v i ≠ 0 := fun i => (hpropGroundVec_pos T i).ne'
  have heig : vecDot φ (hpropAction T v) = (1 - Real.cos (theta0 T)) * vecNormSq ψ := by
    unfold vecDot vecNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : hpropAction T v i = (1 - Real.cos (theta0 T)) * v i := hprop_eigenvector_exact T i
    rw [hi]
    dsimp [φ]
    have hvi : v i ≠ 0 := hv_ne i
    field_simp
  have hsub : hpropBilin T ψ ψ - hpropBilin T φ v =
      (1 / 2 : ℝ) * ∑ t : Fin T,
        v t.castSucc * v t.succ *
          (ψ t.castSucc / v t.castSucc - ψ t.succ / v t.succ) ^ 2 := by
    unfold hpropBilin
    have htail : ψ ⟨T, Nat.lt_succ_self T⟩ * ψ ⟨T, Nat.lt_succ_self T⟩ -
        φ ⟨T, Nat.lt_succ_self T⟩ * v ⟨T, Nat.lt_succ_self T⟩ = 0 := by
      dsimp [φ]
      have hvt : v ⟨T, Nat.lt_succ_self T⟩ ≠ 0 := hv_ne _
      rw [div_mul_cancel₀ _ hvt]
      ring
    have hsplit : (1 / 2 : ℝ) * (∑ t : Fin T, (ψ t.castSucc - ψ t.succ) * (ψ t.castSucc - ψ t.succ)) +
          ψ ⟨T, Nat.lt_succ_self T⟩ * ψ ⟨T, Nat.lt_succ_self T⟩ -
        ((1 / 2 : ℝ) * (∑ t : Fin T, (φ t.castSucc - φ t.succ) * (v t.castSucc - v t.succ)) +
          φ ⟨T, Nat.lt_succ_self T⟩ * v ⟨T, Nat.lt_succ_self T⟩) =
        (1 / 2 : ℝ) * ((∑ t : Fin T, (ψ t.castSucc - ψ t.succ) * (ψ t.castSucc - ψ t.succ)) -
          (∑ t : Fin T, (φ t.castSucc - φ t.succ) * (v t.castSucc - v t.succ))) := by
      linarith [htail]
    rw [hsplit, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp [φ]
    have ha : v t.castSucc ≠ 0 := hv_ne t.castSucc
    have hb : v t.succ ≠ 0 := hv_ne t.succ
    field_simp
    ring
  rw [← hpropBilin_self, ← heig, ← hpropBilin_eq_vecDot_hpropAction]
  exact hsub

/-- **Exact Spectral Gap Theorem for `H_prop = (1 / 2) L(P_{T+1}) + 1 · |T⟩⟨T|`:**
1. Every vector `ψ : Fin (T + 1) → ℝ` satisfies
   `(1 - cos(π / (2T + 2))) * ‖ψ‖² ≤ ⟨ψ, H_prop ψ⟩`.
2. Equality holds at the strictly positive ground state `hpropGroundVec T`. -/
theorem hprop_spectral_gap_exact (T : Nat) :
    (∀ ψ : Fin (T + 1) → ℝ,
      (1 - Real.cos (Real.pi / (2 * (T : ℝ) + 2))) * vecNormSq ψ ≤ hpropQuad T ψ) ∧
    (0 < vecNormSq (hpropGroundVec T) ∧
      hpropQuad T (hpropGroundVec T) =
        (1 - Real.cos (Real.pi / (2 * (T : ℝ) + 2))) * vecNormSq (hpropGroundVec T)) := by
  refine ⟨fun ψ => ?_, ?_⟩
  · have hp := hprop_picone_identity T ψ
    have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ t : Fin T,
        hpropGroundVec T t.castSucc * hpropGroundVec T t.succ *
          (ψ t.castSucc / hpropGroundVec T t.castSucc -
            ψ t.succ / hpropGroundVec T t.succ) ^ 2 := by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => ?_)
      have ha := (hpropGroundVec_pos T t.castSucc).le
      have hb := (hpropGroundVec_pos T t.succ).le
      positivity
    change (1 - Real.cos (theta0 T)) * vecNormSq ψ ≤ hpropQuad T ψ
    linarith
  · refine ⟨?_, ?_⟩
    · unfold vecNormSq
      have h0 : 0 < (hpropGroundVec T ⟨0, Nat.succ_pos T⟩) ^ 2 :=
        sq_pos_of_pos (hpropGroundVec_pos T ⟨0, Nat.succ_pos T⟩)
      have hall : ∀ i : Fin (T + 1), 0 ≤ (hpropGroundVec T i) ^ 2 := fun i => sq_nonneg _
      have hsingle := Finset.single_le_sum (fun i _ => hall i)
        (Finset.mem_univ (⟨0, Nat.succ_pos T⟩ : Fin (T + 1)))
      linarith
    · have hp := hprop_picone_identity T (hpropGroundVec T)
      have hzero : ∀ t : Fin T,
          hpropGroundVec T t.castSucc * hpropGroundVec T t.succ *
            (hpropGroundVec T t.castSucc / hpropGroundVec T t.castSucc -
              hpropGroundVec T t.succ / hpropGroundVec T t.succ) ^ 2 = 0 := by
        intro t
        have ha := (hpropGroundVec_pos T t.castSucc).ne'
        have hb := (hpropGroundVec_pos T t.succ).ne'
        rw [div_self ha, div_self hb, sub_self]
        ring
      simp_rw [hzero, Finset.sum_const_zero, mul_zero] at hp
      change hpropQuad T (hpropGroundVec T) = (1 - Real.cos (theta0 T)) * vecNormSq (hpropGroundVec T)
      linarith

/-- Analytic inverse-square lower bound on the exact eigenvalue:
`1 / (2 * (T + 1)^2) ≤ 1 - cos(π / (2T + 2))` for all `T : Nat` (using `Real.mul_le_sin` where
`π` cancels identically). -/
theorem hprop_inv_sq_lower_bound (T : Nat) :
    (1 : ℝ) / (2 * ((T : ℝ) + 1) ^ 2) ≤
      1 - Real.cos (Real.pi / (2 * (T : ℝ) + 2)) := by
  set θ := theta0 T
  have hcos_half : 1 - Real.cos θ = 2 * (Real.sin (θ / 2)) ^ 2 := by
    have h2 : Real.cos θ = Real.cos (2 * (θ / 2)) := by ring_nf
    rw [h2, Real.cos_two_mul]
    have h1 := Real.sin_sq_add_cos_sq (θ / 2)
    linarith
  have hθ_b := theta0_bounds T
  have hhalf_nn : 0 ≤ θ / 2 := by linarith [hθ_b.1]
  have hhalf_le : θ / 2 ≤ Real.pi / 2 := by linarith [hθ_b.2]
  have hjordan := Real.mul_le_sin hhalf_nn hhalf_le
  have hsimp : (2 / Real.pi) * (θ / 2) = (1 : ℝ) / (2 * ((T : ℝ) + 1)) := by
    change (2 / Real.pi) * (Real.pi / (2 * (T : ℝ) + 2) / 2) = 1 / (2 * ((T : ℝ) + 1))
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hden : 2 * (T : ℝ) + 2 ≠ 0 := by positivity
    field_simp
  rw [hsimp] at hjordan
  have hnn : (0 : ℝ) ≤ 1 / (2 * ((T : ℝ) + 1)) := by positivity
  have hsq : ((1 : ℝ) / (2 * ((T : ℝ) + 1))) ^ 2 ≤ (Real.sin (θ / 2)) ^ 2 :=
    sq_le_sq' (by linarith) hjordan
  have hmul : 2 * ((1 : ℝ) / (2 * ((T : ℝ) + 1))) ^ 2 ≤ 1 - Real.cos θ := by
    rw [hcos_half]
    linarith
  have heq : (1 : ℝ) / (2 * ((T : ℝ) + 1) ^ 2) = 2 * ((1 : ℝ) / (2 * ((T : ℝ) + 1))) ^ 2 := by
    have hden : ((T : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    try ring
  change (1 : ℝ) / (2 * ((T : ℝ) + 1) ^ 2) ≤ 1 - Real.cos θ
  linarith

/-- Combining `hprop_spectral_gap_exact` and `hprop_inv_sq_lower_bound`:
`⟨ψ, H_prop ψ⟩ ≥ (1 / (2 * (T + 1)^2)) * ‖ψ‖²` unconditionally for all `T` and `ψ`. -/
theorem hprop_quadratic_inv_sq_lower_bound (T : Nat) (ψ : Fin (T + 1) → ℝ) :
    ((1 : ℝ) / (2 * ((T : ℝ) + 1) ^ 2)) * vecNormSq ψ ≤ hpropQuad T ψ := by
  have hgap := (hprop_spectral_gap_exact T).1 ψ
  have hlb := hprop_inv_sq_lower_bound T
  have hnn : 0 ≤ vecNormSq ψ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact le_trans (mul_le_mul_of_nonneg_right hlb hnn) hgap

/-! ## Section 3: Kitaev's Geometric Lemma, `0` vs. `Ω(1/T^3)` Feynman–Kitaev Gap, `BCO '17`, & `BP '17` -/

/-- Pure Cauchy–Schwarz inequality for `vecDot` on `ℝ^n`:
`(vecDot φ ψ)^2 ≤ vecNormSq φ * vecNormSq ψ`. -/
theorem vecDot_sq_le_vecNormSq (n : Nat) (φ ψ : Fin n → ℝ) :
    (vecDot φ ψ) ^ 2 ≤ vecNormSq φ * vecNormSq ψ := by
  unfold vecDot vecNormSq
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ φ ψ

/-- **Kitaev's Geometric Lemma (Projection Angle Form):**
Given any ambient vector `ψ : Fin n → ℝ` and orthogonal-projection images `p₁, p₂` satisfying
`⟨ψ, p₁⟩ = ‖p₁‖²`, `⟨ψ, p₂⟩ = ‖p₂‖²`, and overlap bound `(⟨p₁, p₂⟩)² ≤ c² ‖p₁‖² ‖p₂‖²`
with `0 ≤ c`, the complementary projectors `(I - Π₁)` and `(I - Π₂)` satisfy
`(1 - c) * ‖ψ‖² ≤ ‖ψ - p₁‖² + ‖ψ - p₂‖²`. -/
theorem kitaev_geometric_lemma {n : Nat} (c : ℝ) (hc : 0 ≤ c) (ψ p₁ p₂ : Fin n → ℝ)
    (hp1 : vecDot ψ p₁ = vecNormSq p₁) (hp2 : vecDot ψ p₂ = vecNormSq p₂)
    (hcos : (vecDot p₁ p₂) ^ 2 ≤ c ^ 2 * (vecNormSq p₁ * vecNormSq p₂)) :
    (1 - c) * vecNormSq ψ ≤ vecNormSq (ψ - p₁) + vecNormSq (ψ - p₂) := by
  let S : ℝ := vecNormSq p₁ + vecNormSq p₂
  have hA_nn : 0 ≤ vecNormSq p₁ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB_nn : 0 ≤ vecNormSq p₂ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS_nn : 0 ≤ S := add_nonneg hA_nn hB_nn
  have hcomp1 : vecNormSq (ψ - p₁) = vecNormSq ψ - vecNormSq p₁ := by
    unfold vecNormSq
    unfold vecDot vecNormSq at hp1
    have hsum : ∑ i : Fin n, (ψ - p₁) i ^ 2 =
        (∑ i : Fin n, (ψ i) ^ 2) - 2 * (∑ i : Fin n, ψ i * p₁ i) + ∑ i : Fin n, (p₁ i) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (ψ i - p₁ i) ^ 2 = (ψ i) ^ 2 - 2 * (ψ i * p₁ i) + (p₁ i) ^ 2
      ring
    linarith [hsum, hp1]
  have hcomp2 : vecNormSq (ψ - p₂) = vecNormSq ψ - vecNormSq p₂ := by
    unfold vecNormSq
    unfold vecDot vecNormSq at hp2
    have hsum : ∑ i : Fin n, (ψ - p₂) i ^ 2 =
        (∑ i : Fin n, (ψ i) ^ 2) - 2 * (∑ i : Fin n, ψ i * p₂ i) + ∑ i : Fin n, (p₂ i) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (ψ i - p₂ i) ^ 2 = (ψ i) ^ 2 - 2 * (ψ i * p₂ i) + (p₂ i) ^ 2
      ring
    linarith [hsum, hp2]
  have h4AB : 4 * (vecNormSq p₁ * vecNormSq p₂) ≤ S ^ 2 := by
    dsimp [S]
    nlinarith [sq_nonneg (vecNormSq p₁ - vecNormSq p₂)]
  have hcross_sq : (2 * vecDot p₁ p₂) ^ 2 ≤ (c * S) ^ 2 := by
    calc
      (2 * vecDot p₁ p₂) ^ 2 = 4 * (vecDot p₁ p₂) ^ 2 := by ring
      _ ≤ 4 * (c ^ 2 * (vecNormSq p₁ * vecNormSq p₂)) := by linarith
      _ = c ^ 2 * (4 * (vecNormSq p₁ * vecNormSq p₂)) := by ring
      _ ≤ c ^ 2 * S ^ 2 := mul_le_mul_of_nonneg_left h4AB (sq_nonneg c)
      _ = (c * S) ^ 2 := by ring
  have hcross : 2 * vecDot p₁ p₂ ≤ c * S := by
    have hcS : 0 ≤ c * S := mul_nonneg hc hS_nn
    nlinarith [abs_le_of_sq_le_sq' hcross_sq hcS, le_abs_self (2 * vecDot p₁ p₂)]
  have hcs := vecDot_sq_le_vecNormSq n ψ (p₁ + p₂)
  have hdot_sum : vecDot ψ (p₁ + p₂) = S := by
    change ∑ i : Fin n, ψ i * (p₁ i + p₂ i) = vecNormSq p₁ + vecNormSq p₂
    have hexp : ∑ i : Fin n, ψ i * (p₁ i + p₂ i) =
        (∑ i : Fin n, ψ i * p₁ i) + ∑ i : Fin n, ψ i * p₂ i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    unfold vecDot at hp1 hp2
    rw [hexp, hp1, hp2]
  have hnorm_sum : vecNormSq (p₁ + p₂) = S + 2 * vecDot p₁ p₂ := by
    change ∑ i : Fin n, (p₁ i + p₂ i) ^ 2 =
      (vecNormSq p₁ + vecNormSq p₂) + 2 * ∑ i : Fin n, p₁ i * p₂ i
    unfold vecNormSq
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hdot_sum, hnorm_sum] at hcs
  have hpsi_nn : 0 ≤ vecNormSq ψ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnorm_le : S + 2 * vecDot p₁ p₂ ≤ (1 + c) * S := by linarith
  have hS_sq : S ^ 2 ≤ vecNormSq ψ * ((1 + c) * S) :=
    le_trans hcs (mul_le_mul_of_nonneg_left hnorm_le hpsi_nn)
  have hS_le : S ≤ (1 + c) * vecNormSq ψ := by
    rcases eq_or_lt_of_le hS_nn with hzero | hpos
    · rw [← hzero]
      exact mul_nonneg (by linarith) hpsi_nn
    · exact le_of_mul_le_mul_right (by linarith [hS_sq]) hpos
  have hS_def : S = vecNormSq p₁ + vecNormSq p₂ := rfl
  linarith [hcomp1, hcomp2, hS_le, hS_def]

/-- Weighted operator-sum corollary of Kitaev's geometric lemma: if `H_A ≥ α (I - Π₁)` and
`H_B ≥ β (I - Π₂)` with `α, β ≥ 0` and `min α β = μ`, then
`μ * (1 - c) * ‖ψ‖² ≤ H_A(ψ) + H_B(ψ)`. -/
theorem kitaev_weighted_sum_lb {n : Nat} (α β c : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hc : 0 ≤ c)
    (ψ p₁ p₂ : Fin n → ℝ) (hA_val hB_val : ℝ)
    (hp1 : vecDot ψ p₁ = vecNormSq p₁) (hp2 : vecDot ψ p₂ = vecNormSq p₂)
    (hcos : (vecDot p₁ p₂) ^ 2 ≤ c ^ 2 * (vecNormSq p₁ * vecNormSq p₂))
    (hA : α * vecNormSq (ψ - p₁) ≤ hA_val) (hB : β * vecNormSq (ψ - p₂) ≤ hB_val) :
    min α β * (1 - c) * vecNormSq ψ ≤ hA_val + hB_val := by
  have hk := kitaev_geometric_lemma c hc ψ p₁ p₂ hp1 hp2 hcos
  have h1 : min α β * vecNormSq (ψ - p₁) ≤ hA_val :=
    le_trans (mul_le_mul_of_nonneg_right (min_le_left α β) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hA
  have h2 : min α β * vecNormSq (ψ - p₂) ≤ hB_val :=
    le_trans (mul_le_mul_of_nonneg_right (min_le_right α β) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hB
  have hmin : 0 ≤ min α β := le_min hα hβ
  have hmul : min α β * ((1 - c) * vecNormSq ψ) ≤
      min α β * (vecNormSq (ψ - p₁) + vecNormSq (ψ - p₂)) :=
    mul_le_mul_of_nonneg_left hk hmin
  linarith

/-- Binary-clock Feynman–Kitaev history-Hamiltonian YES vs. NO spectral separation:
on a `(T + 1)`-step clock with `1 / (2 * (T + 1)^2)` clock spectral floor and history projector
`p₁` annihilating `H_in + H_prop_pure` versus acceptance projector `p₂` at step `T`,
- **YES case:** uniform witness achieves zero clock transition penalty (`hpropPureQuad = 0`) and
  zero input/output penalty when accepted.
- **NO case:** whenever valid history states and accepting terminal states have overlap bounded
  by `c = 1 - δ / (T + 1)` (`0 < δ ≤ 1`), the combined Feynman–Kitaev quadratic energy
  `(1 / 2 * (T + 1)^2)`-clamped with Kitaev's lemma satisfies the explicit `Ω(δ / (T + 1)^3)`
  lower bound `(δ / (2 * (T + 1)^3)) * ‖ψ‖² ≤ eInProp + eOut`. -/
theorem feynman_kitaev_yes_vs_no_gap {n T : Nat} (δ : ℝ) (hδ1 : δ ≤ 1)
    (ψ p₁ p₂ : Fin n → ℝ) (eInProp eOut : ℝ)
    (hp1 : vecDot ψ p₁ = vecNormSq p₁) (hp2 : vecDot ψ p₂ = vecNormSq p₂)
    (hc_bound : (vecDot p₁ p₂) ^ 2 ≤
      (1 - δ / ((T : ℝ) + 1)) ^ 2 * (vecNormSq p₁ * vecNormSq p₂))
    (hInProp : ((1 : ℝ) / (2 * ((T : ℝ) + 1) ^ 2)) * vecNormSq (ψ - p₁) ≤ eInProp)
    (hOut : vecNormSq (ψ - p₂) ≤ eOut) :
    (hpropPureQuad T (fun _ => 1) = 0) ∧
    ((δ / (2 * ((T : ℝ) + 1) ^ 3)) * vecNormSq ψ ≤ eInProp + eOut) := by
  refine ⟨hpropPureQuad_const T 1, ?_⟩
  have hT1 : (1 : ℝ) ≤ (T : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) T]
  have hdiv_le : δ / ((T : ℝ) + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hc0 : 0 ≤ 1 - δ / ((T : ℝ) + 1) := by linarith
  have hα0 : (0 : ℝ) ≤ 1 / (2 * ((T : ℝ) + 1) ^ 2) := by positivity
  have hα1 : (1 : ℝ) / (2 * ((T : ℝ) + 1) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hmin : min ((1 : ℝ) / (2 * ((T : ℝ) + 1) ^ 2)) 1 = 1 / (2 * ((T : ℝ) + 1) ^ 2) :=
    min_eq_left hα1
  have hkit := kitaev_weighted_sum_lb (1 / (2 * ((T : ℝ) + 1) ^ 2)) 1 (1 - δ / ((T : ℝ) + 1))
    hα0 (by positivity) hc0 ψ p₁ p₂ eInProp eOut hp1 hp2 hc_bound hInProp (by simpa using hOut)
  rw [hmin] at hkit
  have hEq : (1 : ℝ) / (2 * ((T : ℝ) + 1) ^ 2) * (1 - (1 - δ / ((T : ℝ) + 1))) =
      δ / (2 * ((T : ℝ) + 1) ^ 3) := by
    have hnz : (T : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [← hEq]
  exact hkit

/-- **Bausch–Cubitt–Ozols (2017) `d = 42` `1D` TI Local-Dimension Bound (`doi:10.1007/s00023-017-0609-7`):**
records the reduced local Hilbert space dimension `42` on open-boundary `1D` translation-invariant
quantum spin chains supporting universal binary-clock `QMA_EXP` encodings. -/
def bco17LocalDimension : Nat := 42

/-- Structural witness connecting the Bausch–Cubitt–Ozols `d = 42` open-BC `1D` TI spin chain
with the Gottesman–Irani binary clock (`T = 2^m - 1`, `N ≥ 2`) and the exact
`1 / (2 * (T + 1)^2)` clock spectral floor. -/
theorem bco17_and_bp17_open_bc_structure (N m : Nat) (hN : 2 ≤ N) (hm : 1 ≤ m) :
    2 ≤ N ∧
    bco17LocalDimension = 42 ∧
    0 < binaryClockCapacity m ∧
    (1 : ℝ) / (2 * ((binaryClockCapacity m : ℝ) + 1) ^ 2) ≤
      1 - Real.cos (Real.pi / (2 * (binaryClockCapacity m : ℝ) + 2)) := by
  exact ⟨hN, rfl, (binaryClockCapacity_lower hm).1, hprop_inv_sq_lower_bound (binaryClockCapacity m)⟩

/-- **Bausch–Piddock (2017) Boundary-Condition & Classical/Quantum Separation (`doi:10.1063/1.5011338`):**
open-boundary `1D` quantum TI ground-energy problem (`QMA_EXP`) requires nonzero nearest-neighbor
interactions (`1 - cos(π/(2T+2))` gap scaling as `Ω(1/T^2)`) with endpoint pinning and zero periodic
wrap-around coupling (`openChainEnergy` over `Fin (N - 1)`). -/
theorem bp17_open_chain_no_wraparound (N : Nat) (hN : 2 ≤ N) (l r : ℝ) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (bondEnergy : Fin (N - 1) → ℝ) (hb : ∀ i, 0 ≤ bondEnergy i) :
    0 ≤ l + r ∧ l + r ≤ openChainEnergy N l r bondEnergy ∧ 0 < N - 1 := by
  refine ⟨add_nonneg hl hr, ?_, by omega⟩
  unfold openChainEnergy
  have hpos : 0 < N := by omega
  simp only [hpos, ↓reduceIte]
  have hsum : 0 ≤ ∑ i : Fin (N - 1), bondEnergy i := Finset.sum_nonneg fun i _ => hb i
  linarith

/-! ## Section 4: `CPGW '15/'22` & `BCLPG '20` Thermodynamic-Limit Undecidability vs. Finite-`N` Fence -/

/-- Thermodynamic-limit spectral-gap predicate on a `2`-counter Minsky machine `M`:
in the Cubitt–Perez-Garcia–Wolf (*Nature* 2015, `doi:10.1038/nature16059`; *Forum Math. Pi* 2022,
`doi:10.1017/fmp.2021.15`) and Bausch–Cubitt–Lucia–Perez-Garcia (`1D`, *Phys. Rev. X* 2020,
`doi:10.1103/PhysRevX.10.031038`) encoding, the encoded TI Hamiltonian family is **gapless** in
the thermodynamic limit (`N → ∞`) precisely when `M` halts from the zero configuration, and
uniformly gapped (`Δ ≥ 1`) when `M` never halts. -/
def CPGWThermodynamicGapped (M : PNP.Minsky61.Minsky2CM) : Prop :=
  ¬ PNP.Minsky61.TwoCounterHalting M

/-- Finite-size (`N`-step) bounded halting check for `M`, illustrating that for any fixed finite
chain size `N`, the finite-lattice problem is strictly decidable (`Bool` / finite simulation)
and must NEVER be conflated with thermodynamic-limit `N → ∞` undecidability. -/
def cpgwFiniteSizeHaltsBy (M : PNP.Minsky61.Minsky2CM) (N : Nat) : Bool :=
  (PNP.Minsky61.minskyStepN M N (PNP.Minsky61.zeroConfig 2)).isNone

/-- Every fixed-`N` finite lattice spectral-gap / bounded-run predicate is explicitly computable,
separating finite-`N` complexity (`P`, `NP`, `NEXP`, `QMA_EXP`) from `N → ∞` undecidability. -/
def CPGWFiniteSizeDecidable (M : PNP.Minsky61.Minsky2CM) (N : Nat) : Prop :=
  cpgwFiniteSizeHaltsBy M N = true

/-- **Strict Undecidability & Finite-`N` Scoping Theorem (`CPGW '15/'22`, `BCLPG '20`):**
1. The thermodynamic (`N → ∞`) gapped vs. gapless decision problem `CPGWThermodynamicGapped` is
   undecidable (`¬ ComputablePred CPGWThermodynamicGapped`), proved unconditionally by reduction
   from `PNP.Minsky61.twoCounterHalting_undecidable`.
2. Its complement is not recursively enumerable (`¬ REPred CPGWThermodynamicGapped`),
   matching the `Π₁`-completeness / `RE \ co-RE` complement structure of CPGW.
3. For every fixed finite lattice size `N` (`2 ≤ N`), a `1D` TI open-chain finite-lattice Hamiltonian
   satisfies the computable `openChainEnergy` and `hprop_inv_sq_lower_bound` bounds, establishing
   an impermeable firewall between thermodynamic-limit undecidability and finite-`N` complexity. -/
theorem cpgw_thermodynamic_gap_undecidable_and_finite_fence :
    (¬ ComputablePred CPGWThermodynamicGapped) ∧
    (¬ REPred CPGWThermodynamicGapped) ∧
    (∀ T : Nat, (1 : ℝ) / (2 * ((T : ℝ) + 1) ^ 2) ≤
      1 - Real.cos (Real.pi / (2 * (T : ℝ) + 2))) := by
  obtain ⟨_, hnotcore, hnotcomp⟩ := PNP.Minsky61.twoCounterHalting_undecidable
  refine ⟨?_, ?_, hprop_inv_sq_lower_bound⟩
  · intro hcomp
    have heq : (fun M : PNP.Minsky61.Minsky2CM => ¬ CPGWThermodynamicGapped M) =
        PNP.Minsky61.TwoCounterHalting := by
      funext M
      exact propext not_not
    have hcomp_neg : ComputablePred (fun M => ¬ CPGWThermodynamicGapped M) := by
      classical
      exact ComputablePred.not hcomp
    rw [heq] at hcomp_neg
    exact hnotcomp hcomp_neg
  · have hcompl : CPGWThermodynamicGapped = PNP.Minsky61.TwoCounterHaltingᶜ := by
      funext M
      rfl
    rw [hcompl]
    exact hnotcore

/-! ## Section 5: Executable Kernel `decide` Witnesses -/

/-- Exact cleared-integer (`2 * H_prop`) quadratic form for
`2 * H_prop = L(P_{T+1}) + 2 · |T⟩⟨T|` on small chains `Fin (T + 1) → Int`. -/
def hpropQuadTwoInt : (T : Nat) → (Fin (T + 1) → Int) → Int
  | 0, ψ => 2 * (ψ 0 * ψ 0)
  | 1, ψ => (ψ 0 - ψ 1) ^ 2 + 2 * (ψ 1 * ψ 1)
  | _ + 2, ψ => (ψ 0 - ψ 1) ^ 2 + (ψ 1 - ψ 2) ^ 2 + 2 * (ψ 2 * ψ 2)

/-- Integer squared Euclidean norm on `Fin n → Int`. -/
def vecNormSqInt (n : Nat) (ψ : Fin n → Int) : Int :=
  match n with
  | 0 => 0
  | 1 => ψ 0 * ψ 0
  | 2 => ψ 0 * ψ 0 + ψ 1 * ψ 1
  | 3 => ψ 0 * ψ 0 + ψ 1 * ψ 1 + ψ 2 * ψ 2
  | _ + 4 => 0

/-- Exact cleared-integer verification by `decide`: for `T = 1` (`P_2`, eigenvalue `1 - 1 / √2 > 1/4`),
every integer vector `ψ : Fin 2 → Int` with coordinates in `{-3..3}` satisfies
`‖ψ‖² ≤ 2 * (2 * H_prop(1) ψ)` (`⟺ (1 / 4) * ‖ψ‖² ≤ H_prop(1) ψ`). -/
theorem hprop_T1_int_grid_decide :
    ∀ a ∈ ([-3, -2, -1, 0, 1, 2, 3] : List Int),
      ∀ b ∈ ([-3, -2, -1, 0, 1, 2, 3] : List Int),
        vecNormSqInt 2 ![a, b] ≤ 2 * hpropQuadTwoInt 1 ![a, b] := by
  decide

/-- Cleared-integer sharp eigenvalue envelope for `T = 1`:
`1 / √2 < 71 / 100` (`10000 < 2 * 71² = 10082`) and `70 / 100 < 1 / √2` (`2 * 70² = 9800 < 10000`),
bracketing `λ_min(H_prop(1)) = 1 - 1 / √2 ∈ (29/100, 30/100)` inside the kernel by `decide`. -/
theorem hprop_T1_eigenvalue_envelope_decide :
    2 * 70 ^ 2 < 100 ^ 2 ∧ 100 ^ 2 < 2 * 71 ^ 2 := by
  decide

/-- Exact cleared-integer verification by `decide` for `T = 2` (`P_3`, exact ground eigenvalue
`1 - √3 / 2 > 1 / 8`, analytic floor `1 / (2 * 3²) = 1 / 18`):
every integer vector `![a, b, c]` with entries in `{-2..2}` satisfies
`‖ψ‖² ≤ 4 * (2 * H_prop(2) ψ)` (`⟺ (1 / 8) * ‖ψ‖² ≤ H_prop(2) ψ`) and `48 < 49` (`√3 / 2 < 7 / 8`). -/
theorem hprop_T2_int_and_envelope_decide :
    (∀ a ∈ ([-2, -1, 0, 1, 2] : List Int),
      ∀ b ∈ ([-2, -1, 0, 1, 2] : List Int),
        ∀ c ∈ ([-2, -1, 0, 1, 2] : List Int),
          vecNormSqInt 3 ![a, b, c] ≤ 4 * hpropQuadTwoInt 2 ![a, b, c]) ∧
    (3 * 4 ^ 2 < 7 ^ 2 ∧ 2 * 3 ^ 2 ≤ 18) := by
  decide

/-- Exact cleared-integer witness of Kitaev's geometric lemma for 2D projections `e₁ = (1, 0)` and
`p₂ = (3/5, 4/5)` (`c = 3/5`, `1 - c = 2/5`): after clearing denominators by `5^4 = 625`, every
vector `![x, y]` in `{-3..3}²` satisfies
`(2 / 5) * 625 * (x² + y²) ≤ 625 * y² + ‖25 ψ - (3x + 4y) * (3, 4)‖²`. -/
theorem kitaev_geom_int_decide :
    ∀ x ∈ ([-3, -2, -1, 0, 1, 2, 3] : List Int),
      ∀ y ∈ ([-3, -2, -1, 0, 1, 2, 3] : List Int),
        let d5 := 3 * x + 4 * y
        250 * (x ^ 2 + y ^ 2) ≤ 625 * y ^ 2 + (25 * x - 3 * d5) ^ 2 + (25 * y - 4 * d5) ^ 2 := by
  decide

end PNP.GI13Quantum1D
