/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Harrow–Montanaro Pure-State Product Test and `QMA(2)` Swap-Test Core

This module formalizes the mathematical foundation of the Harrow–Montanaro (*J. ACM* '13,
`doi:10.1145/2432622.2432625`; *FOCS* '10, `doi:10.1109/FOCS.2010.66`) product-state test
`Π_{Prod} = ⨂_{j=1}^m (I + SWAP_j) / 2` on `(ℂ^d)^{⊗ 2m}`:

1. **Multipartite Pure States, Product States, & Closest-Product Overlap (`Section 1`):**
   - Models `m`-register `d`-dimensional pure quantum states `PureState m d := (Fin m → Fin d) → ℂ`,
     unit-norm witnesses `IsUnitState`, product states `mkProdState v`, and maximum product-state
     fidelity `prodOverlap ψ := sSup { |⟨⊗ v_j | ψ⟩|^2 } ∈ [0, 1]`.
2. **Swap Test, Subset-Swap Expansion, Exact Purity Formula, & Separability (`Section 2`):**
   - Defines register swaps `swapAt j`, subset swaps `swapSubset S`, the product test projection
     `prodTestOp m d` as `(1 / 2^m) ∑_{S ⊆ [m]} SWAP_S`, and proves its exact tensor factorization
     `prodTestOp m d = ∏ j : Fin m, ((1 / 2 : ℂ) • (1 + swapOpMatrix d j))`.
   - Proves `prodTestOp_isHermitian` and `prodTestOp_mul_self` (`Π_{Prod}^2 = Π_{Prod}`), deriving
     `0 ≤ ⟨z, Π_{Prod} z⟩ ≤ ‖z‖^2` and the exact pure-state acceptance formula
     `Tr(Π_{Prod}(|ψ⟩⟨ψ|)^{⊗ 2}) = 2^{-m} ∑_{S ⊆ [m]} Tr(ρ_S^2)` (`productTest_pure_acceptance_formula`).
   - Proves `crossProdTest_le_sqrt` (`⟨ψ₁ ⊗ ψ₂, Π_{Prod}(ψ₁ ⊗ ψ₂)⟩ ≤ √(P_test(ψ₁) · P_test(ψ₂))`)
     and constructs an explicit finite separable decomposition of `I + SWAP` using `4^d` fourth-root
     vectors plus `d` computational projectors (`IsSeparableOp`, `isSeparableOp_id_add_swap`,
     `isSeparableOp_prodTestOp`).
3. **Harrow–Montanaro Pure-State Product Test Soundness (`Section 3`):**
   - Proves by spectral decomposition of the first-register reduced density matrix `ρ₀` and
     induction on `m` that every unit pure state `ψ` (`m ≥ 1, d ≥ 1`) satisfies
     `productTestAcceptPure ψ ≤ 1 - (1 / 4) * (1 - prodOverlap ψ)` and hence the Harrow–Montanaro
     bound `productTestAcceptPure ψ ≤ 1 - (11 / 512) * (1 - prodOverlap ψ)`.
4. **Mandatory Mixed-Separable Trap & Exact-Rational `decide` Witnesses (`Section 4`):**
   - Verifies by `decide` on `m = 2, d ∈ {2, 3}` that pure product states score `1`, Bell states
     score `3/4 ≤ 0.989258` (`d = 2`) and `2/3 ≤ 0.985677` (`d = 3`), whereas the **mixed separable**
     state `ρ = ½ |00⟩⟨00| + ½ |11⟩⟨11|` scores `5/8 < 1` (`mixed_separable_product_test_trap`).

## Prior-Art Credit and Quarantine

- Related Lean 4 formalizations are explicitly credited without duplication:
  - `https://github.com/google-deepmind/formal-papers-2026`
    (`arxiv/2607.21477/Papers/arxiv_2607_21477/{HarrowMontanaro,Consequences}.lean`), which analyzes
    the unrefereed preprint `arXiv:2607.21477` single-copy `k = 2` `M_HM` operator and exact curve
    (quarantined from the peer-reviewed core below).
  - `https://github.com/quantum-atlas-ai/qatlib` (`Qatlib/Papers/QMA2Sep26/*`).
-/

set_option autoImplicit false

namespace PNP.ProductStateSwapTestQMA2Core

open scoped BigOperators ComplexConjugate ComplexOrder
open Finset Matrix

/-! ## Section 1: Multipartite Pure States, Product States, and Closest-Product Overlap -/

/-- An `m`-register pure state vector in `(ℂ^d)^{⊗ m}`, indexed by `x : Fin m → Fin d`. -/
abbrev PureState (m d : Nat) : Type := (Fin m → Fin d) → ℂ

/-- Standard Hilbert-space inner product `⟨ψ | φ⟩ = ∑ x, conj(ψ x) * φ x`. -/
noncomputable def stateInner {α : Type*} [Fintype α] (ψ φ : α → ℂ) : ℂ :=
  ∑ x : α, starRingEnd ℂ (ψ x) * φ x

/-- Squared Euclidean norm `‖ψ‖^2 = ∑ x, normSq (ψ x)`. -/
noncomputable def stateNormSq {α : Type*} [Fintype α] (ψ : α → ℂ) : ℝ :=
  ∑ x : α, Complex.normSq (ψ x)

/-- Unit-norm predicate `‖ψ‖^2 = 1` for pure quantum states. -/
def IsUnitState {α : Type*} [Fintype α] (ψ : α → ℂ) : Prop :=
  stateNormSq ψ = 1

/-- Squared fidelity overlap `|⟨ψ | φ⟩|^2` between two state vectors. -/
noncomputable def stateOverlap {α : Type*} [Fintype α] (ψ φ : α → ℂ) : ℝ :=
  Complex.normSq (stateInner ψ φ)

/-- `stateNormSq ψ` is always nonnegative. -/
theorem stateNormSq_nonneg {α : Type*} [Fintype α] (ψ : α → ℂ) : 0 ≤ stateNormSq ψ :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- `stateInner ψ ψ` equals `(stateNormSq ψ : ℂ)`. -/
theorem stateInner_self {α : Type*} [Fintype α] (ψ : α → ℂ) :
    stateInner ψ ψ = (stateNormSq ψ : ℂ) := by
  unfold stateInner stateNormSq
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_comm, Complex.mul_conj]

/-- Real part of `stateInner ψ ψ` equals `stateNormSq ψ`. -/
theorem stateInner_self_re {α : Type*} [Fintype α] (ψ : α → ℂ) :
    (stateInner ψ ψ).re = stateNormSq ψ := by
  rw [stateInner_self, Complex.ofReal_re]

/-- Conjugate symmetry of `stateInner`: `stateInner φ ψ = conj (stateInner ψ φ)`. -/
theorem stateInner_conj_symm {α : Type*} [Fintype α] (ψ φ : α → ℂ) :
    stateInner φ ψ = starRingEnd ℂ (stateInner ψ φ) := by
  unfold stateInner
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

/-- `stateOverlap` is symmetric: `stateOverlap ψ φ = stateOverlap φ ψ`. -/
theorem stateOverlap_comm {α : Type*} [Fintype α] (ψ φ : α → ℂ) :
    stateOverlap ψ φ = stateOverlap φ ψ := by
  unfold stateOverlap
  rw [stateInner_conj_symm, Complex.normSq_conj]

/-- `stateOverlap ψ φ` is always nonnegative. -/
theorem stateOverlap_nonneg {α : Type*} [Fintype α] (ψ φ : α → ℂ) : 0 ≤ stateOverlap ψ φ :=
  Complex.normSq_nonneg _

/-- Cauchy–Schwarz inequality for `stateOverlap`: `|⟨ψ | φ⟩|^2 ≤ ‖ψ‖^2 · ‖φ‖^2`. -/
theorem stateOverlap_le_mul {α : Type*} [Fintype α] (ψ φ : α → ℂ) :
    stateOverlap ψ φ ≤ stateNormSq ψ * stateNormSq φ := by
  unfold stateOverlap stateInner stateNormSq
  have hnorm : Complex.normSq (∑ x : α, starRingEnd ℂ (ψ x) * φ x) ≤
      (∑ x : α, ‖ψ x‖ * ‖φ x‖) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    have htri : ‖∑ x : α, starRingEnd ℂ (ψ x) * φ x‖ ≤ ∑ x : α, ‖ψ x‖ * ‖φ x‖ := by
      calc ‖∑ x : α, starRingEnd ℂ (ψ x) * φ x‖
          ≤ ∑ x : α, ‖starRingEnd ℂ (ψ x) * φ x‖ := norm_sum_le _ _
        _ = ∑ x : α, ‖ψ x‖ * ‖φ x‖ := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [norm_mul, Complex.norm_conj]
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun x => ‖ψ x‖) (fun x => ‖φ x‖)
  have h1 : ∑ x : α, ‖ψ x‖ ^ 2 = ∑ x : α, Complex.normSq (ψ x) :=
    Finset.sum_congr rfl fun x _ => (Complex.normSq_eq_norm_sq (ψ x)).symm
  have h2 : ∑ x : α, ‖φ x‖ ^ 2 = ∑ x : α, Complex.normSq (φ x) :=
    Finset.sum_congr rfl fun x _ => (Complex.normSq_eq_norm_sq (φ x)).symm
  rw [h1, h2] at hcs
  exact le_trans hnorm hcs

/-- For unit states `ψ, φ`, `stateOverlap ψ φ ≤ 1`. -/
theorem stateOverlap_le_one {α : Type*} [Fintype α] {ψ φ : α → ℂ}
    (hψ : IsUnitState ψ) (hφ : IsUnitState φ) : stateOverlap ψ φ ≤ 1 := by
  have h := stateOverlap_le_mul ψ φ
  rw [hψ, hφ, mul_one] at h
  exact h

/-- Tensor product state `|v₀⟩ ⊗ ⋯ ⊗ |v_{m-1}⟩` constructed from single-register vectors. -/
noncomputable def mkProdState {m d : Nat} (v : Fin m → (Fin d → ℂ)) : PureState m d :=
  fun x => ∏ j : Fin m, v j (x j)

/-- Unit-norm condition on a tuple of single-register vectors `v : Fin m → (Fin d → ℂ)`. -/
def IsUnitProdTuple {m d : Nat} (v : Fin m → (Fin d → ℂ)) : Prop :=
  ∀ j : Fin m, IsUnitState (v j)

/-- `stateNormSq` of a product state factors as the product of single-register norm squares. -/
theorem stateNormSq_mkProdState {m d : Nat} (v : Fin m → (Fin d → ℂ)) :
    stateNormSq (mkProdState v) = ∏ j : Fin m, stateNormSq (v j) := by
  unfold stateNormSq mkProdState
  have hmul : ∀ x : Fin m → Fin d,
      Complex.normSq (∏ j : Fin m, v j (x j)) = ∏ j : Fin m, Complex.normSq (v j (x j)) := by
    intro x
    exact map_prod Complex.normSq (fun j => v j (x j)) Finset.univ
  simp_rw [hmul]
  exact (Fintype.prod_sum (fun j a => Complex.normSq (v j a))).symm

/-- Every unit product tuple yields a unit multipartite state. -/
theorem mkProdState_isUnit {m d : Nat} {v : Fin m → (Fin d → ℂ)}
    (hv : IsUnitProdTuple v) : IsUnitState (mkProdState v) := by
  unfold IsUnitState
  rw [stateNormSq_mkProdState]
  exact Finset.prod_eq_one fun j _ => hv j

/-- Inner product of two product states factors as the product of single-register inner products. -/
theorem stateInner_mkProdState {m d : Nat} (u v : Fin m → (Fin d → ℂ)) :
    stateInner (mkProdState u) (mkProdState v) = ∏ j : Fin m, stateInner (u j) (v j) := by
  unfold stateInner mkProdState
  have hpt : ∀ x : Fin m → Fin d,
      starRingEnd ℂ (∏ j : Fin m, u j (x j)) * (∏ j : Fin m, v j (x j)) =
      ∏ j : Fin m, starRingEnd ℂ (u j (x j)) * v j (x j) := by
    intro x
    rw [map_prod, ← Finset.prod_mul_distrib]
  simp_rw [hpt]
  exact (Fintype.prod_sum (fun j a => starRingEnd ℂ (u j a) * v j a)).symm

/-- Canonical computational basis unit vector `|a⟩` on `Fin d`. -/
def basisVec {d : Nat} (a : Fin d) : Fin d → ℂ := fun b => if b = a then 1 else 0

/-- `basisVec a` has unit norm. -/
theorem basisVec_isUnit {d : Nat} (a : Fin d) : IsUnitState (basisVec a) := by
  unfold IsUnitState stateNormSq basisVec
  simp

/-- Maximum product-state overlap `ω(|ψ⟩) = sup_{v ∈ Prod} |⟨v | ψ⟩|^2`. -/
noncomputable def prodOverlap {m d : Nat} (ψ : PureState m d) : ℝ :=
  sSup { r : ℝ | ∃ v : Fin m → (Fin d → ℂ), IsUnitProdTuple v ∧ r = stateOverlap ψ (mkProdState v) }

/-- When `d ≥ 1`, there exists at least one unit product tuple (e.g. `|0⟩^{⊗ m}`). -/
theorem exists_unitProdTuple {m d : Nat} (hd : 0 < d) :
    ∃ v : Fin m → (Fin d → ℂ), IsUnitProdTuple v :=
  ⟨fun _ => basisVec ⟨0, hd⟩, fun _ => basisVec_isUnit _⟩

/-- Every unit product tuple's overlap with `ψ` is bounded above by `prodOverlap ψ`. -/
theorem stateOverlap_mkProdState_le_prodOverlap {m d : Nat} {ψ : PureState m d} (hψ : IsUnitState ψ)
    {v : Fin m → (Fin d → ℂ)} (hv : IsUnitProdTuple v) :
    stateOverlap ψ (mkProdState v) ≤ prodOverlap ψ := by
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro r ⟨u, hu, rfl⟩
    exact stateOverlap_le_one hψ (mkProdState_isUnit hu)
  · exact ⟨v, hv, rfl⟩

/-- `0 ≤ prodOverlap ψ` whenever `d ≥ 1` and `ψ` is a unit state. -/
theorem prodOverlap_nonneg {m d : Nat} (hd : 0 < d) {ψ : PureState m d} (hψ : IsUnitState ψ) :
    0 ≤ prodOverlap ψ := by
  obtain ⟨v, hv⟩ := exists_unitProdTuple (m := m) hd
  exact le_trans (stateOverlap_nonneg ψ (mkProdState v))
    (stateOverlap_mkProdState_le_prodOverlap hψ hv)

/-- `prodOverlap ψ ≤ 1` whenever `d ≥ 1` and `ψ` is a unit state. -/
theorem prodOverlap_le_one {m d : Nat} (hd : 0 < d) {ψ : PureState m d} (hψ : IsUnitState ψ) :
    prodOverlap ψ ≤ 1 := by
  obtain ⟨v, hv⟩ := exists_unitProdTuple (m := m) hd
  apply csSup_le
  · exact ⟨stateOverlap ψ (mkProdState v), v, hv, rfl⟩
  · rintro r ⟨u, hu, rfl⟩
    exact stateOverlap_le_one hψ (mkProdState_isUnit hu)

/-! ## Section 2: Swap Operators, Product Test `Π_{Prod}`, Exact Purity, & Separability -/

/-- Two-copy index space `(Fin m → Fin d) × (Fin m → Fin d)` for `(ℂ^d)^{⊗ 2m}`. -/
abbrev TwoCopyIdx (m d : Nat) : Type := (Fin m → Fin d) × (Fin m → Fin d)

/-- Tensor product of two pure states `ψ ⊗ φ` as a vector on `TwoCopyIdx m d`. -/
noncomputable def twoCopy {m d : Nat} (ψ φ : PureState m d) : TwoCopyIdx m d → ℂ :=
  fun p => ψ p.1 * φ p.2

/-- Swap register `j : Fin m` between the two copies `(x, y)`. -/
def swapAt {m d : Nat} (j : Fin m) (p : TwoCopyIdx m d) : TwoCopyIdx m d :=
  (fun i => if i = j then p.2 j else p.1 i, fun i => if i = j then p.1 j else p.2 i)

/-- Swap all registers in `S : Finset (Fin m)` between the two copies `(x, y)`. -/
def swapSubset {m d : Nat} (S : Finset (Fin m)) (p : TwoCopyIdx m d) : TwoCopyIdx m d :=
  (fun i => if i ∈ S then p.2 i else p.1 i, fun i => if i ∈ S then p.1 i else p.2 i)

/-- `swapAt j` equals `swapSubset {j}`. -/
theorem swapAt_eq_swapSubset_singleton {m d : Nat} (j : Fin m) (p : TwoCopyIdx m d) :
    swapAt j p = swapSubset {j} p := by
  ext i <;> by_cases hij : i = j <;> simp [swapAt, swapSubset, hij]

/-- `swapSubset ∅` is the identity. -/
@[simp] theorem swapSubset_empty {m d : Nat} (p : TwoCopyIdx m d) :
    swapSubset (∅ : Finset (Fin m)) p = p := by
  ext i <;> simp [swapSubset]

/-- `swapSubset S` is an involution. -/
theorem swapSubset_invol {m d : Nat} (S : Finset (Fin m)) (p : TwoCopyIdx m d) :
    swapSubset S (swapSubset S p) = p := by
  ext i <;> by_cases hi : i ∈ S <;> simp [swapSubset, hi]

/-- `swapAt j` is an involution. -/
theorem swapAt_invol {m d : Nat} (j : Fin m) (p : TwoCopyIdx m d) :
    swapAt j (swapAt j p) = p := by
  simp_rw [swapAt_eq_swapSubset_singleton]
  exact swapSubset_invol {j} p

/-- Composition of `swapSubset S` and `swapSubset T` is `swapSubset (symmDiff S T)`. -/
theorem swapSubset_comp {m d : Nat} (S T : Finset (Fin m)) (p : TwoCopyIdx m d) :
    swapSubset S (swapSubset T p) = swapSubset (symmDiff S T) p := by
  ext i <;> by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
    simp [swapSubset, symmDiff, hS, hT]

/-- Permutation matrix of `swapSubset S` on `TwoCopyIdx m d`. -/
noncomputable def swapSubsetMatrix {m : Nat} (d : Nat) (S : Finset (Fin m)) :
    Matrix (TwoCopyIdx m d) (TwoCopyIdx m d) ℂ :=
  fun p q => if swapSubset S q = p then 1 else 0

/-- Permutation matrix of `swapAt j` on `TwoCopyIdx m d`. -/
noncomputable def swapOpMatrix {m : Nat} (d : Nat) (j : Fin m) :
    Matrix (TwoCopyIdx m d) (TwoCopyIdx m d) ℂ :=
  swapSubsetMatrix d {j}

/-- `swapSubsetMatrix d ∅ = 1`. -/
theorem swapSubsetMatrix_empty {m d : Nat} :
    swapSubsetMatrix d (∅ : Finset (Fin m)) = 1 := by
  ext p q
  simp [swapSubsetMatrix, Matrix.one_apply, eq_comm]

/-- Action of `swapSubsetMatrix d S` on any two-copy vector `f`. -/
theorem swapSubsetMatrix_mulVec {m d : Nat} (S : Finset (Fin m)) (f : TwoCopyIdx m d → ℂ)
    (p : TwoCopyIdx m d) :
    (swapSubsetMatrix d S *ᵥ f) p = f (swapSubset S p) := by
  rw [Matrix.mulVec]
  unfold dotProduct swapSubsetMatrix
  have huniq : ∀ q : TwoCopyIdx m d,
      (if swapSubset S q = p then (1 : ℂ) else 0) * f q =
        if q = swapSubset S p then f q else 0 := by
    intro q
    by_cases hq : q = swapSubset S p
    · have hq' : swapSubset S q = p := by rw [hq, swapSubset_invol]
      rw [show (if swapSubset S q = p then (1 : ℂ) else 0) = 1 by simp [hq'],
          show (if q = swapSubset S p then f q else 0) = f q by simp [hq], one_mul]
    · have hq' : swapSubset S q ≠ p := fun h => hq (by rw [← h, swapSubset_invol])
      rw [show (if swapSubset S q = p then (1 : ℂ) else 0) = 0 by simp [hq'],
          show (if q = swapSubset S p then f q else 0) = 0 by simp [hq], zero_mul]
  rw [Finset.sum_congr rfl fun q _ => huniq q]
  simp

/-- Multiplication of subset-swap matrices satisfies `SWAP_S * SWAP_T = SWAP_{S ∆ T}`. -/
theorem swapSubsetMatrix_mul {m d : Nat} (S T : Finset (Fin m)) :
    swapSubsetMatrix d S * swapSubsetMatrix d T = swapSubsetMatrix d (symmDiff S T) := by
  ext p q
  rw [Matrix.mul_apply]
  have huniq : ∀ r : TwoCopyIdx m d,
      swapSubsetMatrix d S p r * swapSubsetMatrix d T r q =
        if r = swapSubset T q then swapSubsetMatrix d S p r else 0 := by
    intro r
    unfold swapSubsetMatrix
    by_cases hT : r = swapSubset T q
    · have hT' : swapSubset T q = r := hT.symm
      rw [show (if swapSubset T q = r then (1 : ℂ) else 0) = 1 by simp [hT'],
          show (if r = swapSubset T q then (if swapSubset S r = p then (1 : ℂ) else 0) else 0) =
            (if swapSubset S r = p then 1 else 0) by simp [hT], mul_one]
    · have hT' : swapSubset T q ≠ r := fun h => hT h.symm
      rw [show (if swapSubset T q = r then (1 : ℂ) else 0) = 0 by simp [hT'],
          show (if r = swapSubset T q then (if swapSubset S r = p then (1 : ℂ) else 0) else 0) =
            0 by simp [hT], mul_zero]
  rw [Finset.sum_congr rfl fun r _ => huniq r, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  unfold swapSubsetMatrix
  have heq : swapSubset S (swapSubset T q) = p ↔ swapSubset (symmDiff S T) q = p := by
    rw [swapSubset_comp]
  by_cases h : swapSubset (symmDiff S T) q = p
  · have h' : swapSubset S (swapSubset T q) = p := heq.mpr h
    rw [show (if swapSubset S (swapSubset T q) = p then (1 : ℂ) else 0) = 1 by simp [h'],
        show (if swapSubset (symmDiff S T) q = p then (1 : ℂ) else 0) = 1 by simp [h]]
  · have h' : swapSubset S (swapSubset T q) ≠ p := fun hc => h (heq.mp hc)
    rw [show (if swapSubset S (swapSubset T q) = p then (1 : ℂ) else 0) = 0 by simp [h'],
        show (if swapSubset (symmDiff S T) q = p then (1 : ℂ) else 0) = 0 by simp [h]]

/-- `swapSubsetMatrix d S` is Hermitian (`SWAP_Sᴴ = SWAP_S`). -/
theorem swapSubsetMatrix_isHermitian {m d : Nat} (S : Finset (Fin m)) :
    (swapSubsetMatrix d S).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, swapSubsetMatrix]
  have heq : swapSubset S p = q ↔ swapSubset S q = p := by
    constructor
    · intro h; rw [← h, swapSubset_invol]
    · intro h; rw [← h, swapSubset_invol]
  by_cases h : swapSubset S q = p
  · have h' : swapSubset S p = q := heq.mpr h
    simp [h, h']
  · have h' : swapSubset S p ≠ q := fun hc => h (heq.mp hc)
    simp [h, h']

/-- `swapSubsetMatrix d S * swapSubsetMatrix d S = 1`. -/
theorem swapSubsetMatrix_mul_self {m d : Nat} (S : Finset (Fin m)) :
    swapSubsetMatrix d S * swapSubsetMatrix d S = 1 := by
  rw [swapSubsetMatrix_mul, symmDiff_self]
  exact swapSubsetMatrix_empty

/-- The Harrow–Montanaro product-test operator `Π_{Prod} = 2^{-m} ∑_{S ⊆ [m]} SWAP_S`. -/
noncomputable def prodTestOp (m d : Nat) : Matrix (TwoCopyIdx m d) (TwoCopyIdx m d) ℂ :=
  ((1 : ℂ) / (2 ^ m : ℂ)) • ∑ S : Finset (Fin m), swapSubsetMatrix d S

/-- Sequential matrix product of `(1/2) • (I + SWAP_j)` over a list of registers `l : List (Fin m)`. -/
noncomputable def prodHalfSwapList {m : Nat} (d : Nat) :
    List (Fin m) → Matrix (TwoCopyIdx m d) (TwoCopyIdx m d) ℂ
  | [] => 1
  | j :: rest => ((1 / 2 : ℂ) • (1 + swapOpMatrix d j)) * prodHalfSwapList d rest

/-- Product of `(I + SWAP_j) / 2` over a `Nodup` list `l : List (Fin m)` equals
`(1 / 2^|l|) ∑_{S ⊆ l.toFinset} SWAP_S`. -/
theorem prodHalfSwapList_eq_sum_powerset {m d : Nat} (l : List (Fin m)) (hl : l.Nodup) :
    prodHalfSwapList d l =
      ((1 : ℂ) / (2 ^ l.length : ℂ)) • ∑ S ∈ l.toFinset.powerset, swapSubsetMatrix d S := by
  classical
  induction l with
  | nil =>
      simp [prodHalfSwapList]
      exact swapSubsetMatrix_empty.symm
  | cons a s ih =>
      rw [List.nodup_cons] at hl
      have ha : a ∉ s.toFinset := by simpa [List.mem_toFinset] using hl.1
      rw [prodHalfSwapList, ih hl.2, List.length_cons, List.toFinset_cons]
      have hpow : Finset.powerset (insert a s.toFinset) =
          s.toFinset.powerset ∪ (s.toFinset.powerset.image (insert a)) :=
        Finset.powerset_insert s.toFinset a
      have hdisj : Disjoint s.toFinset.powerset (s.toFinset.powerset.image (insert a)) := by
        rw [Finset.disjoint_left]
        intro T hT1 hT2
        rw [Finset.mem_image] at hT2
        obtain ⟨U, _, rfl⟩ := hT2
        rw [Finset.mem_powerset] at hT1
        exact ha (hT1 (Finset.mem_insert_self a U))
      have hinj : ∀ U ∈ s.toFinset.powerset, ∀ V ∈ s.toFinset.powerset,
          insert a U = insert a V → U = V := by
        intro U hU V hV huv
        rw [Finset.mem_powerset] at hU hV
        ext x
        have hx := Finset.ext_iff.mp huv x
        by_cases hxa : x = a
        · subst hxa
          exact ⟨fun hxU => absurd (hU hxU) ha, fun hxV => absurd (hV hxV) ha⟩
        · simpa [Finset.mem_insert, hxa] using hx
      rw [hpow, Finset.sum_union hdisj, Finset.sum_image hinj]
      have hsymm : ∀ U ∈ s.toFinset.powerset,
          swapOpMatrix d a * swapSubsetMatrix d U = swapSubsetMatrix d (insert a U) := by
        intro U hU
        rw [Finset.mem_powerset] at hU
        unfold swapOpMatrix
        rw [swapSubsetMatrix_mul]
        congr 1
        ext x
        have hnot : a ∉ U := fun hmem => ha (hU hmem)
        by_cases hxa : x = a
        · subst hxa; simp [symmDiff, hnot]
        · simp [symmDiff, hxa]
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        one_add_mul, Finset.mul_sum]
      congr 1
      · rw [pow_succ']; ring
      · congr 1
        exact Finset.sum_congr rfl hsymm

/-- **Exact Product-Test Factorization (`prodTestOp_eq_prod_proj`):**
`Π_{Prod} = ⨂_{j=1}^m (I + SWAP_j) / 2` (sequential product over `List.finRange m`). -/
theorem prodTestOp_eq_prod_proj (m d : Nat) :
    prodTestOp m d = prodHalfSwapList d (List.finRange m) := by
  rw [prodHalfSwapList_eq_sum_powerset (List.finRange m) (List.nodup_finRange m)]
  unfold prodTestOp
  have hlen : (List.finRange m).length = m := List.length_finRange
  have hfin : (List.finRange m).toFinset = Finset.univ := by
    ext j; simp
  rw [hlen, hfin, Finset.powerset_univ]

/-- Helper: multiplying `prodTestOp m d` on the left by `swapSubsetMatrix d T` leaves it fixed. -/
theorem swapSubsetMatrix_mul_prodTestOp {m d : Nat} (T : Finset (Fin m)) :
    swapSubsetMatrix d T * prodTestOp m d = prodTestOp m d := by
  unfold prodTestOp
  rw [Algebra.mul_smul_comm, Finset.mul_sum]
  congr 1
  have hmul : ∀ S : Finset (Fin m),
      swapSubsetMatrix d T * swapSubsetMatrix d S = swapSubsetMatrix d (symmDiff T S) :=
    fun S => swapSubsetMatrix_mul T S
  simp_rw [hmul]
  refine Finset.sum_bij (fun S _ => symmDiff T S) (fun _ _ => Finset.mem_univ _)
    (fun S₁ _ S₂ _ h => ?_) (fun S _ => ⟨symmDiff T S, Finset.mem_univ _, by simp⟩)
    (fun _ _ => rfl)
  calc S₁ = symmDiff T (symmDiff T S₁) := by simp
    _ = symmDiff T (symmDiff T S₂) := by rw [h]
    _ = S₂ := by simp

/-- `prodTestOp m d` is Hermitian (`Π_{Prod}ᴴ = Π_{Prod}`). -/
theorem prodTestOp_isHermitian (m d : Nat) : (prodTestOp m d).IsHermitian := by
  unfold prodTestOp
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have hsc : star ((1 : ℂ) / (2 ^ m : ℂ)) = (1 : ℂ) / (2 ^ m : ℂ) := by
    have hpow : star (2 ^ m : ℂ) = (2 ^ m : ℂ) := by simp
    simp [div_eq_mul_inv, hpow]
  rw [hsc]
  congr 1
  refine Finset.sum_congr rfl fun S _ => (swapSubsetMatrix_isHermitian S).eq

/-- `prodTestOp m d` is idempotent (`Π_{Prod}^2 = Π_{Prod}`): it is an orthogonal projection. -/
theorem prodTestOp_mul_self (m d : Nat) : prodTestOp m d * prodTestOp m d = prodTestOp m d := by
  calc prodTestOp m d * prodTestOp m d
      = (((1 : ℂ) / (2 ^ m : ℂ)) • ∑ T : Finset (Fin m), swapSubsetMatrix d T) *
          prodTestOp m d := rfl
    _ = ((1 : ℂ) / (2 ^ m : ℂ)) •
          ∑ T : Finset (Fin m), (swapSubsetMatrix d T * prodTestOp m d) := by
          rw [Algebra.smul_mul_assoc, Finset.sum_mul]
    _ = ((1 : ℂ) / (2 ^ m : ℂ)) •
          ∑ _T : Finset (Fin m), prodTestOp m d := by
          congr 1
          exact Finset.sum_congr rfl fun T _ => swapSubsetMatrix_mul_prodTestOp T
    _ = ((1 : ℂ) / (2 ^ m : ℂ)) • ((2 ^ m : ℂ) • prodTestOp m d) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
            ← Nat.cast_smul_eq_nsmul ℂ]
          push_cast; rfl
    _ = prodTestOp m d := by
          rw [smul_smul]
          have hne : (2 ^ m : ℂ) ≠ 0 := pow_ne_zero m (by norm_num)
          rw [one_div_mul_cancel hne, one_smul]

/-- Quadratic form `star Z ⬝ᵥ (Π_{Prod} *ᵥ Z)` equals `stateNormSq (Π_{Prod} *ᵥ Z)`, so it lies
in `[0, ‖Z‖^2]`. -/
theorem prodTestOp_quad_bounds {m d : Nat} (Z : TwoCopyIdx m d → ℂ) :
    0 ≤ (star Z ⬝ᵥ (prodTestOp m d *ᵥ Z)).re ∧
    (star Z ⬝ᵥ (prodTestOp m d *ᵥ Z)).re ≤ stateNormSq Z := by
  have hidem := prodTestOp_mul_self m d
  have hherm := prodTestOp_isHermitian m d
  have hPz : star Z ⬝ᵥ (prodTestOp m d *ᵥ Z) = stateInner (prodTestOp m d *ᵥ Z) (prodTestOp m d *ᵥ Z) := by
    calc star Z ⬝ᵥ (prodTestOp m d *ᵥ Z)
        = star Z ⬝ᵥ ((prodTestOp m d * prodTestOp m d) *ᵥ Z) := by rw [hidem]
      _ = star Z ⬝ᵥ (prodTestOp m d *ᵥ (prodTestOp m d *ᵥ Z)) := by rw [Matrix.mulVec_mulVec]
      _ = (star Z ᵥ* prodTestOp m d) ⬝ᵥ (prodTestOp m d *ᵥ Z) := Matrix.dotProduct_mulVec _ _ _
      _ = (star Z ᵥ* (prodTestOp m d)ᴴ) ⬝ᵥ (prodTestOp m d *ᵥ Z) := by rw [hherm.eq]
      _ = star (prodTestOp m d *ᵥ Z) ⬝ᵥ (prodTestOp m d *ᵥ Z) := by rw [Matrix.star_mulVec]
      _ = stateInner (prodTestOp m d *ᵥ Z) (prodTestOp m d *ᵥ Z) := rfl
  have hnonneg : 0 ≤ (star Z ⬝ᵥ (prodTestOp m d *ᵥ Z)).re := by
    rw [hPz, stateInner_self_re]
    exact stateNormSq_nonneg _
  have hQ : (1 - prodTestOp m d)ᴴ = 1 - prodTestOp m d := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hherm.eq]
  have hQ2 : (1 - prodTestOp m d) * (1 - prodTestOp m d) = 1 - prodTestOp m d := by
    calc (1 - prodTestOp m d) * (1 - prodTestOp m d)
        = 1 - prodTestOp m d - prodTestOp m d + prodTestOp m d * prodTestOp m d := by noncomm_ring
      _ = 1 - prodTestOp m d := by rw [hidem]; noncomm_ring
  have hQz : star Z ⬝ᵥ ((1 - prodTestOp m d) *ᵥ Z) =
      stateInner ((1 - prodTestOp m d) *ᵥ Z) ((1 - prodTestOp m d) *ᵥ Z) := by
    calc star Z ⬝ᵥ ((1 - prodTestOp m d) *ᵥ Z)
        = star Z ⬝ᵥ (((1 - prodTestOp m d) * (1 - prodTestOp m d)) *ᵥ Z) := by rw [hQ2]
      _ = star Z ⬝ᵥ ((1 - prodTestOp m d) *ᵥ ((1 - prodTestOp m d) *ᵥ Z)) := by
            rw [Matrix.mulVec_mulVec]
      _ = (star Z ᵥ* (1 - prodTestOp m d)) ⬝ᵥ ((1 - prodTestOp m d) *ᵥ Z) :=
            Matrix.dotProduct_mulVec _ _ _
      _ = (star Z ᵥ* (1 - prodTestOp m d)ᴴ) ⬝ᵥ ((1 - prodTestOp m d) *ᵥ Z) := by rw [hQ]
      _ = star ((1 - prodTestOp m d) *ᵥ Z) ⬝ᵥ ((1 - prodTestOp m d) *ᵥ Z) := by
            rw [Matrix.star_mulVec]
      _ = stateInner ((1 - prodTestOp m d) *ᵥ Z) ((1 - prodTestOp m d) *ᵥ Z) := rfl
  have hcomp : (star Z ⬝ᵥ ((1 - prodTestOp m d) *ᵥ Z)).re =
      stateNormSq Z - (star Z ⬝ᵥ (prodTestOp m d *ᵥ Z)).re := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re]
    have hnorm : (star Z ⬝ᵥ Z).re = stateNormSq Z := stateInner_self_re Z
    rw [hnorm]
  have hqnn : 0 ≤ (star Z ⬝ᵥ ((1 - prodTestOp m d) *ᵥ Z)).re := by
    rw [hQz, stateInner_self_re]
    exact stateNormSq_nonneg _
  exact ⟨hnonneg, by linarith⟩

/-- Reduced density matrix `ρ_S = Tr_{S^c}(|ψ⟩⟨ψ|)` indexed over subsystem assignments
`a : {j // j ∈ S} → Fin d`. -/
noncomputable def reducedDensityS {m d : Nat} (S : Finset (Fin m)) (ψ : PureState m d) :
    Matrix ({j : Fin m // j ∈ S} → Fin d) ({j : Fin m // j ∈ S} → Fin d) ℂ :=
  fun a a' =>
    ∑ b : ({j : Fin m // j ∉ S} → Fin d),
      ψ (fun i => if hi : i ∈ S then a ⟨i, hi⟩ else b ⟨i, hi⟩) *
      starRingEnd ℂ (ψ (fun i => if hi : i ∈ S then a' ⟨i, hi⟩ else b ⟨i, hi⟩))

/-- Helper: split `Fin m → Fin d` into `{j // j ∈ S} → Fin d` and `{j // j ∉ S} → Fin d`. -/
private def splitSubEquiv (m d : Nat) (S : Finset (Fin m)) :
    (Fin m → Fin d) ≃ ({j : Fin m // j ∈ S} → Fin d) × ({j : Fin m // j ∉ S} → Fin d) where
  toFun x := (fun j => x j.1, fun j => x j.1)
  invFun p i := if hi : i ∈ S then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
  left_inv x := by ext i; by_cases hi : i ∈ S <;> simp [hi]
  right_inv p := by ext j <;> simp [j.2]

/-- Matrix trace of `ρ_S(ψ) * ρ_S(φ)` equals `⟨ψ ⊗ φ, SWAP_S (ψ ⊗ φ)⟩`. -/
theorem re_trace_reducedDensityS_mul {m d : Nat} (S : Finset (Fin m)) (ψ φ : PureState m d) :
    ((reducedDensityS S ψ * reducedDensityS S φ).trace).re =
      (star (twoCopy ψ φ) ⬝ᵥ (swapSubsetMatrix d S *ᵥ twoCopy ψ φ)).re := by
  have hrhs : star (twoCopy ψ φ) ⬝ᵥ (swapSubsetMatrix d S *ᵥ twoCopy ψ φ) =
      ∑ x : Fin m → Fin d, ∑ y : Fin m → Fin d,
        starRingEnd ℂ (ψ x) * starRingEnd ℂ (φ y) *
          ψ (swapSubset S (x, y)).1 * φ (swapSubset S (x, y)).2 := by
    unfold dotProduct
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [swapSubsetMatrix_mulVec]
    simp only [twoCopy, Pi.star_apply, Complex.star_def, map_mul]
    ring
  have hlhs : (reducedDensityS S ψ * reducedDensityS S φ).trace =
      ∑ x : Fin m → Fin d, ∑ y : Fin m → Fin d,
        starRingEnd ℂ (ψ x) * starRingEnd ℂ (φ y) *
          ψ (swapSubset S (x, y)).1 * φ (swapSubset S (x, y)).2 := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, reducedDensityS]
    have hswap : ∀ a a' : {j : Fin m // j ∈ S} → Fin d,
        ∀ b b' : {j : Fin m // j ∉ S} → Fin d,
        swapSubset S
          ((splitSubEquiv m d S).symm (a', b), (splitSubEquiv m d S).symm (a, b')) =
        ((splitSubEquiv m d S).symm (a, b), (splitSubEquiv m d S).symm (a', b')) := by
      intro a a' b b'
      ext i <;> by_cases hi : i ∈ S <;> simp [swapSubset, splitSubEquiv, hi]
    calc ∑ a, ∑ a', (∑ b, ψ ((splitSubEquiv m d S).symm (a, b)) *
            starRingEnd ℂ (ψ ((splitSubEquiv m d S).symm (a', b)))) *
            (∑ b', φ ((splitSubEquiv m d S).symm (a', b')) *
            starRingEnd ℂ (φ ((splitSubEquiv m d S).symm (a, b'))))
        = ∑ a, ∑ a', ∑ b, ∑ b',
            starRingEnd ℂ (ψ ((splitSubEquiv m d S).symm (a', b))) *
            starRingEnd ℂ (φ ((splitSubEquiv m d S).symm (a, b'))) *
            ψ ((splitSubEquiv m d S).symm (a, b)) *
            φ ((splitSubEquiv m d S).symm (a', b')) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b' _ => ?_
          ring
      _ = ∑ a', ∑ b, ∑ a, ∑ b',
            starRingEnd ℂ (ψ ((splitSubEquiv m d S).symm (a', b))) *
            starRingEnd ℂ (φ ((splitSubEquiv m d S).symm (a, b'))) *
            ψ ((splitSubEquiv m d S).symm (a, b)) *
            φ ((splitSubEquiv m d S).symm (a', b')) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a' _ => Finset.sum_comm
      _ = ∑ p : ({j : Fin m // j ∈ S} → Fin d) × ({j : Fin m // j ∉ S} → Fin d),
            ∑ q : ({j : Fin m // j ∈ S} → Fin d) × ({j : Fin m // j ∉ S} → Fin d),
              starRingEnd ℂ (ψ ((splitSubEquiv m d S).symm (p.1, p.2))) *
              starRingEnd ℂ (φ ((splitSubEquiv m d S).symm (q.1, q.2))) *
              ψ ((splitSubEquiv m d S).symm (q.1, p.2)) *
              φ ((splitSubEquiv m d S).symm (p.1, q.2)) := by
          simp_rw [Fintype.sum_prod_type]
      _ = ∑ x : Fin m → Fin d, ∑ y : Fin m → Fin d,
            starRingEnd ℂ (ψ x) * starRingEnd ℂ (φ y) *
              ψ (swapSubset S (x, y)).1 * φ (swapSubset S (x, y)).2 := by
          rw [← (splitSubEquiv m d S).symm.sum_comp]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← (splitSubEquiv m d S).symm.sum_comp]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [hswap q.1 p.1 p.2 q.2]
  rw [hlhs, hrhs]

/-- Product-test acceptance probability for a pure state `ψ` (`⟨ψ ⊗ ψ, Π_{Prod}(ψ ⊗ ψ)⟩`). -/
noncomputable def productTestAcceptPure {m d : Nat} (ψ : PureState m d) : ℝ :=
  (star (twoCopy ψ ψ) ⬝ᵥ (prodTestOp m d *ᵥ twoCopy ψ ψ)).re

/-- Cross-product-test acceptance probability between two pure states `ψ` and `φ`
(`⟨ψ ⊗ φ, Π_{Prod}(ψ ⊗ φ)⟩`). -/
noncomputable def crossProdTest {m d : Nat} (ψ φ : PureState m d) : ℝ :=
  (star (twoCopy ψ φ) ⬝ᵥ (prodTestOp m d *ᵥ twoCopy ψ φ)).re

/-- **Exact Pure-State Product Test Purity Formula (`productTest_pure_acceptance_formula`):**
For every `ψ : PureState m d`,
`Tr(Π_{Prod} (|ψ⟩⟨ψ|)^{⊗ 2}) = 2^{-m} ∑_{S ⊆ [m]} Tr(ρ_S^2)`. -/
theorem productTest_pure_acceptance_formula {m d : Nat} (ψ : PureState m d) :
    productTestAcceptPure ψ =
      (1 / (2 ^ m : ℝ)) *
        ∑ S : Finset (Fin m), ((reducedDensityS S ψ * reducedDensityS S ψ).trace).re := by
  unfold productTestAcceptPure prodTestOp
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re]
  have hreal : ((1 : ℂ) / (2 ^ m : ℂ)).re = 1 / (2 ^ m : ℝ) := by
    have h : ((1 : ℂ) / (2 ^ m : ℂ)) = ((1 / (2 ^ m : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [h, Complex.ofReal_re]
  have him : ((1 : ℂ) / (2 ^ m : ℂ)).im = 0 := by
    have h : ((1 : ℂ) / (2 ^ m : ℂ)) = ((1 / (2 ^ m : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [h, Complex.ofReal_im]
  rw [hreal, him, zero_mul, sub_zero]
  congr 1
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun S _ => (re_trace_reducedDensityS_mul S ψ ψ).symm

/-- Cross-product-test formula `⟨ψ ⊗ φ, Π_{Prod}(ψ ⊗ φ)⟩ = 2^{-m} ∑_S Re Tr(ρ_{1,S} ρ_{2,S})`. -/
theorem crossProdTest_eq_sum_trace {m d : Nat} (ψ φ : PureState m d) :
    crossProdTest ψ φ =
      (1 / (2 ^ m : ℝ)) *
        ∑ S : Finset (Fin m), ((reducedDensityS S ψ * reducedDensityS S φ).trace).re := by
  unfold crossProdTest prodTestOp
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re]
  have hreal : ((1 : ℂ) / (2 ^ m : ℂ)).re = 1 / (2 ^ m : ℝ) := by
    have h : ((1 : ℂ) / (2 ^ m : ℂ)) = ((1 / (2 ^ m : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [h, Complex.ofReal_re]
  have him : ((1 : ℂ) / (2 ^ m : ℂ)).im = 0 := by
    have h : ((1 : ℂ) / (2 ^ m : ℂ)) = ((1 / (2 ^ m : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [h, Complex.ofReal_im]
  rw [hreal, him, zero_mul, sub_zero]
  congr 1
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun S _ => (re_trace_reducedDensityS_mul S ψ φ).symm

/-- `reducedDensityS S ψ` is Hermitian. -/
theorem reducedDensityS_isHermitian {m d : Nat} (S : Finset (Fin m)) (ψ : PureState m d) :
    (reducedDensityS S ψ).IsHermitian := by
  ext a a'
  simp only [Matrix.conjTranspose_apply, reducedDensityS, Complex.star_def, map_sum, map_mul,
    Complex.conj_conj]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Helper algebraic AM-GM inequality `√(a * b) ≤ (a + b) / 2` for nonnegative reals. -/
private theorem sqrt_mul_le_half_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a * b) ≤ (a + b) / 2 := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [sq_nonneg (a - b)]

/-- Cauchy–Schwarz upper bound for `crossProdTest`:
`crossProdTest ψ φ ≤ (productTestAcceptPure ψ + productTestAcceptPure φ) / 2` and
`crossProdTest ψ φ ≤ √(productTestAcceptPure ψ * productTestAcceptPure φ)`. -/
theorem crossProdTest_le_sqrt {m d : Nat} (ψ φ : PureState m d) :
    crossProdTest ψ φ ≤ Real.sqrt (productTestAcceptPure ψ * productTestAcceptPure φ) ∧
    crossProdTest ψ φ ≤ (productTestAcceptPure ψ + productTestAcceptPure φ) / 2 := by
  rw [crossProdTest_eq_sum_trace, productTest_pure_acceptance_formula,
    productTest_pure_acceptance_formula]
  have hterm : ∀ S : Finset (Fin m),
      ((reducedDensityS S ψ * reducedDensityS S φ).trace).re ≤
        Real.sqrt ((reducedDensityS S ψ * reducedDensityS S ψ).trace).re *
        Real.sqrt ((reducedDensityS S φ * reducedDensityS S φ).trace).re := by
    intro S
    have hA := reducedDensityS_isHermitian S ψ
    have hB := reducedDensityS_isHermitian S φ
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (({j : Fin m // j ∈ S} → Fin d) × ({j : Fin m // j ∈ S} → Fin d)))
      (fun p => ‖reducedDensityS S ψ p.1 p.2‖)
      (fun p => ‖reducedDensityS S φ p.1 p.2‖)
    have htr : ∀ A B : Matrix ({j : Fin m // j ∈ S} → Fin d) ({j : Fin m // j ∈ S} → Fin d) ℂ,
        A.IsHermitian → ((A * B).trace).re ≤
          ∑ p : ({j : Fin m // j ∈ S} → Fin d) × ({j : Fin m // j ∈ S} → Fin d),
            ‖A p.1 p.2‖ * ‖B p.1 p.2‖ := by
      intro A B hAh
      have heq : A * B = Aᴴ * B := by rw [hAh.eq]
      rw [heq, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      calc (star (A i j) * B i j).re
          ≤ ‖star (A i j) * B i j‖ := Complex.re_le_norm _
        _ = ‖A i j‖ * ‖B i j‖ := by rw [norm_mul, norm_star]
    have hsqA : ((reducedDensityS S ψ * reducedDensityS S ψ).trace).re =
        ∑ p : ({j : Fin m // j ∈ S} → Fin d) × ({j : Fin m // j ∈ S} → Fin d),
          ‖reducedDensityS S ψ p.1 p.2‖ ^ 2 := by
      have heq : reducedDensityS S ψ * reducedDensityS S ψ = (reducedDensityS S ψ)ᴴ * reducedDensityS S ψ := by
        rw [hA.eq]
      rw [heq, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hs : (star (reducedDensityS S ψ i j) * reducedDensityS S ψ i j).re =
          ‖reducedDensityS S ψ i j‖ ^ 2 := by
        have hmul : star (reducedDensityS S ψ i j) * reducedDensityS S ψ i j =
            ((Complex.normSq (reducedDensityS S ψ i j) : ℝ) : ℂ) := by
          rw [mul_comm]; exact Complex.mul_conj _
        rw [hmul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      exact hs
    have hsqB : ((reducedDensityS S φ * reducedDensityS S φ).trace).re =
        ∑ p : ({j : Fin m // j ∈ S} → Fin d) × ({j : Fin m // j ∈ S} → Fin d),
          ‖reducedDensityS S φ p.1 p.2‖ ^ 2 := by
      have heq : reducedDensityS S φ * reducedDensityS S φ = (reducedDensityS S φ)ᴴ * reducedDensityS S φ := by
        rw [hB.eq]
      rw [heq, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hs : (star (reducedDensityS S φ i j) * reducedDensityS S φ i j).re =
          ‖reducedDensityS S φ i j‖ ^ 2 := by
        have hmul : star (reducedDensityS S φ i j) * reducedDensityS S φ i j =
            ((Complex.normSq (reducedDensityS S φ i j) : ℝ) : ℂ) := by
          rw [mul_comm]; exact Complex.mul_conj _
        rw [hmul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      exact hs
    rw [hsqA, hsqB]
    have hnonneg : 0 ≤ ∑ p : ({j : Fin m // j ∈ S} → Fin d) × ({j : Fin m // j ∈ S} → Fin d),
        ‖reducedDensityS S ψ p.1 p.2‖ * ‖reducedDensityS S φ p.1 p.2‖ :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hrt := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq hnonneg, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hrt
    exact le_trans (htr _ _ hA) hrt
  have hsum_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Finset (Fin m)))
    (fun S => Real.sqrt ((reducedDensityS S ψ * reducedDensityS S ψ).trace).re)
    (fun S => Real.sqrt ((reducedDensityS S φ * reducedDensityS S φ).trace).re)
  have hnn_tr : ∀ (η : PureState m d) (S : Finset (Fin m)),
      0 ≤ ((reducedDensityS S η * reducedDensityS S η).trace).re := by
    intro η S
    have hA := reducedDensityS_isHermitian S η
    have heq : reducedDensityS S η * reducedDensityS S η = (reducedDensityS S η)ᴴ * reducedDensityS S η := by
      rw [hA.eq]
    rw [heq, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => ?_
    have hmul : star (reducedDensityS S η i j) * reducedDensityS S η i j =
        ((Complex.normSq (reducedDensityS S η i j) : ℝ) : ℂ) := by
      rw [mul_comm]; exact Complex.mul_conj _
    rw [hmul, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  have hsq1 : ∑ S : Finset (Fin m),
      Real.sqrt ((reducedDensityS S ψ * reducedDensityS S ψ).trace).re ^ 2 =
      ∑ S : Finset (Fin m), ((reducedDensityS S ψ * reducedDensityS S ψ).trace).re :=
    Finset.sum_congr rfl fun S _ => Real.sq_sqrt (hnn_tr ψ S)
  have hsq2 : ∑ S : Finset (Fin m),
      Real.sqrt ((reducedDensityS S φ * reducedDensityS S φ).trace).re ^ 2 =
      ∑ S : Finset (Fin m), ((reducedDensityS S φ * reducedDensityS S φ).trace).re :=
    Finset.sum_congr rfl fun S _ => Real.sq_sqrt (hnn_tr φ S)
  rw [hsq1, hsq2] at hsum_cs
  have hsum_nn : 0 ≤ ∑ S : Finset (Fin m),
      Real.sqrt ((reducedDensityS S ψ * reducedDensityS S ψ).trace).re *
      Real.sqrt ((reducedDensityS S φ * reducedDensityS S φ).trace).re :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsqrt_sum := Real.sqrt_le_sqrt hsum_cs
  rw [Real.sqrt_sq hsum_nn, Real.sqrt_mul (Finset.sum_nonneg fun S _ => hnn_tr ψ S)] at hsqrt_sum
  have hc_nn : (0 : ℝ) ≤ 1 / (2 ^ m : ℝ) := by positivity
  have hsqrt_fin : (1 / (2 ^ m : ℝ)) *
      ∑ S : Finset (Fin m), ((reducedDensityS S ψ * reducedDensityS S φ).trace).re ≤
      Real.sqrt (((1 / (2 ^ m : ℝ)) *
        ∑ S : Finset (Fin m), ((reducedDensityS S ψ * reducedDensityS S ψ).trace).re) *
        ((1 / (2 ^ m : ℝ)) *
        ∑ S : Finset (Fin m), ((reducedDensityS S φ * reducedDensityS S φ).trace).re)) := by
    have hle1 : ∑ S : Finset (Fin m), ((reducedDensityS S ψ * reducedDensityS S φ).trace).re ≤
        Real.sqrt (∑ S, ((reducedDensityS S ψ * reducedDensityS S ψ).trace).re) *
        Real.sqrt (∑ S, ((reducedDensityS S φ * reducedDensityS S φ).trace).re) :=
      le_trans (Finset.sum_le_sum fun S _ => hterm S) hsqrt_sum
    have hmul1 : (1 / (2 ^ m : ℝ)) *
        ∑ S : Finset (Fin m), ((reducedDensityS S ψ * reducedDensityS S φ).trace).re ≤
        (1 / (2 ^ m : ℝ)) *
          (Real.sqrt (∑ S, ((reducedDensityS S ψ * reducedDensityS S ψ).trace).re) *
          Real.sqrt (∑ S, ((reducedDensityS S φ * reducedDensityS S φ).trace).re)) :=
      mul_le_mul_of_nonneg_left hle1 hc_nn
    have heq_rt : (1 / (2 ^ m : ℝ)) *
        (Real.sqrt (∑ S, ((reducedDensityS S ψ * reducedDensityS S ψ).trace).re) *
        Real.sqrt (∑ S, ((reducedDensityS S φ * reducedDensityS S φ).trace).re)) =
        Real.sqrt (((1 / (2 ^ m : ℝ)) *
          ∑ S : Finset (Fin m), ((reducedDensityS S ψ * reducedDensityS S ψ).trace).re) *
          ((1 / (2 ^ m : ℝ)) *
          ∑ S : Finset (Fin m), ((reducedDensityS S φ * reducedDensityS S φ).trace).re)) := by
      have hsq_c : (1 / (2 ^ m : ℝ)) = Real.sqrt ((1 / (2 ^ m : ℝ)) * (1 / (2 ^ m : ℝ))) := by
        rw [Real.sqrt_mul_self hc_nn]
      have ha_nn : 0 ≤ ∑ S : Finset (Fin m), ((reducedDensityS S ψ * reducedDensityS S ψ).trace).re :=
        Finset.sum_nonneg fun S _ => hnn_tr ψ S
      have hb_nn : 0 ≤ ∑ S : Finset (Fin m), ((reducedDensityS S φ * reducedDensityS S φ).trace).re :=
        Finset.sum_nonneg fun S _ => hnn_tr φ S
      rw [Real.sqrt_mul (mul_nonneg hc_nn ha_nn), Real.sqrt_mul hc_nn, Real.sqrt_mul hc_nn]
      calc (1 / (2 ^ m : ℝ)) *
            (Real.sqrt (∑ S, ((reducedDensityS S ψ * reducedDensityS S ψ).trace).re) *
             Real.sqrt (∑ S, ((reducedDensityS S φ * reducedDensityS S φ).trace).re))
          = (Real.sqrt (1 / (2 ^ m : ℝ)) * Real.sqrt (1 / (2 ^ m : ℝ))) *
            (Real.sqrt (∑ S, ((reducedDensityS S ψ * reducedDensityS S ψ).trace).re) *
             Real.sqrt (∑ S, ((reducedDensityS S φ * reducedDensityS S φ).trace).re)) := by
              congr 1
              exact (Real.mul_self_sqrt hc_nn).symm
        _ = (Real.sqrt (1 / (2 ^ m : ℝ)) *
              Real.sqrt (∑ S, ((reducedDensityS S ψ * reducedDensityS S ψ).trace).re)) *
            (Real.sqrt (1 / (2 ^ m : ℝ)) *
              Real.sqrt (∑ S, ((reducedDensityS S φ * reducedDensityS S φ).trace).re)) := by ring
    exact le_trans hmul1 (le_of_eq heq_rt)
  refine ⟨hsqrt_fin, ?_⟩
  have ha_nn : 0 ≤ (1 / (2 ^ m : ℝ)) *
      ∑ S : Finset (Fin m), ((reducedDensityS S ψ * reducedDensityS S ψ).trace).re :=
    mul_nonneg hc_nn (Finset.sum_nonneg fun S _ => hnn_tr ψ S)
  have hb_nn : 0 ≤ (1 / (2 ^ m : ℝ)) *
      ∑ S : Finset (Fin m), ((reducedDensityS S φ * reducedDensityS S φ).trace).re :=
    mul_nonneg hc_nn (Finset.sum_nonneg fun S _ => hnn_tr φ S)
  exact le_trans hsqrt_fin (sqrt_mul_le_half_add ha_nn hb_nn)

/-- Any unit product state `mkProdState v` passes the product test with probability `1`. -/
theorem productTestAcceptPure_eq_one_of_prod {m d : Nat} {v : Fin m → (Fin d → ℂ)}
    (hv : IsUnitProdTuple v) : productTestAcceptPure (mkProdState v) = 1 := by
  unfold productTestAcceptPure prodTestOp
  have hfix : ∀ S : Finset (Fin m),
      twoCopy (mkProdState v) (mkProdState v) ∘ swapSubset S =
        twoCopy (mkProdState v) (mkProdState v) := by
    intro S
    ext ⟨x, y⟩
    simp only [Function.comp_apply, twoCopy, swapSubset, mkProdState]
    have hprod : (∏ j : Fin m, v j (if j ∈ S then y j else x j)) *
        (∏ j : Fin m, v j (if j ∈ S then x j else y j)) =
        (∏ j : Fin m, v j (x j)) * (∏ j : Fin m, v j (y j)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j ∈ S <;> simp [hj, mul_comm]
    exact hprod
  have hswap : ∀ S : Finset (Fin m),
      swapSubsetMatrix d S *ᵥ twoCopy (mkProdState v) (mkProdState v) =
        twoCopy (mkProdState v) (mkProdState v) := fun S => by
    ext p
    rw [swapSubsetMatrix_mulVec]
    exact congrFun (hfix S) p
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
  simp_rw [hswap]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hne : (2 ^ m : ℂ) ≠ 0 := pow_ne_zero m (by norm_num)
  have hcast : ((2 ^ m : Nat) : ℂ) = (2 ^ m : ℂ) := by push_cast; rfl
  rw [hcast, one_div_mul_cancel hne, one_smul]
  have hunit : IsUnitState (twoCopy (mkProdState v) (mkProdState v)) := by
    unfold IsUnitState stateNormSq twoCopy
    simp_rw [Complex.normSq_mul]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h1 : stateNormSq (mkProdState v) = 1 := mkProdState_isUnit hv
    change stateNormSq (mkProdState v) * stateNormSq (mkProdState v) = 1
    rw [h1, mul_one]
  change (stateInner (twoCopy (mkProdState v) (mkProdState v))
    (twoCopy (mkProdState v) (mkProdState v))).re = 1
  rw [stateInner_self_re]
  exact hunit

/-- A complex bipartite matrix `T` on `A × B` is separable (`IsSeparableOp`) if it is a finite
sum of tensor products `A_k ⊗ₖ B_k` of positive semidefinite matrices. -/
def IsSeparableOp {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (T : Matrix (A × B) (A × B) ℂ) : Prop :=
  ∃ (K : Nat) (Ak : Fin K → Matrix A A ℂ) (Bk : Fin K → Matrix B B ℂ),
    (∀ k, (Ak k).PosSemidef) ∧ (∀ k, (Bk k).PosSemidef) ∧
    T = ∑ k : Fin K, Matrix.kroneckerMap (· * ·) (Ak k) (Bk k)

/-- Sum of two separable operators is separable. -/
theorem isSeparableOp_add {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {T₁ T₂ : Matrix (A × B) (A × B) ℂ} (h₁ : IsSeparableOp T₁) (h₂ : IsSeparableOp T₂) :
    IsSeparableOp (T₁ + T₂) := by
  obtain ⟨K₁, A₁, B₁, hA₁, hB₁, rfl⟩ := h₁
  obtain ⟨K₂, A₂, B₂, hA₂, hB₂, rfl⟩ := h₂
  refine ⟨K₁ + K₂, Fin.append A₁ A₂, Fin.append B₁ B₂, ?_, ?_, ?_⟩
  · intro k; refine Fin.addCases (fun i => by simpa using hA₁ i) (fun j => by simpa using hA₂ j) k
  · intro k; refine Fin.addCases (fun i => by simpa using hB₁ i) (fun j => by simpa using hB₂ j) k
  · rw [Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => by simp

/-- Nonnegative real scalar multiple of a positive semidefinite matrix is positive semidefinite. -/
private theorem posSemidef_smul_real {A : Type*} [Fintype A] [DecidableEq A]
    {c : ℝ} (hc : 0 ≤ c) {M : Matrix A A ℂ} (hM : M.PosSemidef) :
    ((c : ℂ) • M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · have hsc : star (c : ℂ) = (c : ℂ) := by simp
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hsc, hM.isHermitian.eq]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (by exact_mod_cast hc) (hM.dotProduct_mulVec_nonneg x)

/-- Nonnegative real scalar multiple of a separable operator is separable. -/
theorem isSeparableOp_smul_real {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {c : ℝ} (hc : 0 ≤ c) {T : Matrix (A × B) (A × B) ℂ} (hT : IsSeparableOp T) :
    IsSeparableOp ((c : ℂ) • T) := by
  obtain ⟨K, Ak, Bk, hA, hB, rfl⟩ := hT
  refine ⟨K, fun k => (c : ℂ) • Ak k, Bk, fun k => posSemidef_smul_real hc (hA k), hB, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [Matrix.kroneckerMap, mul_assoc]

/-- Rank-1 outer product `|v⟩⟨v|` is positive semidefinite. -/
theorem outerProd_posSemidef {A : Type*} [Fintype A] [DecidableEq A] (v : A → ℂ) :
    (Matrix.of fun i j => v i * star (v j)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simp [Matrix.conjTranspose_apply, mul_comm]
  · intro x
    have h : star x ⬝ᵥ ((Matrix.of fun i j => v i * star (v j)) *ᵥ x) =
        star (∑ i, star (v i) * x i) * (∑ i, star (v i) * x i) := by
      have hl : star x ⬝ᵥ ((Matrix.of fun i j => v i * star (v j)) *ᵥ x) =
          ∑ i : A, ∑ j : A, (star (x i) * v i) * (star (v j) * x j) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hr : star (∑ i, star (v i) * x i) * (∑ i, star (v i) * x i) =
          ∑ i : A, ∑ j : A, (star (x i) * v i) * (star (v j) * x j) := by
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [star_mul, star_star]
      exact hl.trans hr.symm
    rw [h, mul_comm]
    have hmul : (∑ i, star (v i) * x i) * star (∑ i, star (v i) * x i) =
        ((Complex.normSq (∑ i, star (v i) * x i) : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
    rw [hmul]
    exact_mod_cast Complex.normSq_nonneg _

private def fourthRoot : Fin 4 → ℂ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => Complex.I
  | ⟨2, _⟩ => -1
  | ⟨3, _⟩ => -Complex.I

private theorem fourthRoot_ne_zero (r : Fin 4) : fourthRoot r ≠ 0 := by
  fin_cases r <;> simp [fourthRoot]

private theorem fourthRoot_zpow_four (ω : ℂ) (hnz : ω ≠ 0) (ba bb bc bd : Bool) :
    ω ^ ((if ba then (1 : Int) else 0) - (if bb then 1 else 0) +
      (if bc then 1 else 0) - (if bd then 1 else 0)) =
    (if ba then ω else 1) * (if bb then ω⁻¹ else 1) *
      (if bc then ω else 1) * (if bd then ω⁻¹ else 1) := by
  cases ba <;> cases bb <;> cases bc <;> cases bd <;>
    simp [_root_.zpow_neg] <;> field_simp [hnz]

private theorem id_add_swap_entrywise (d : Nat) (a c b dd : Fin d) :
    (((1 / 2 : ℝ) : ℂ) *
      (((1 / (4 ^ d : ℝ) : ℝ) : ℂ) *
        ∑ z : Fin d → Fin 4,
          ((fourthRoot (z a) * star (fourthRoot (z b))) *
           (fourthRoot (z c) * star (fourthRoot (z dd))))) +
      ((1 / 2 : ℝ) : ℂ) *
        ∑ x : Fin d, ((basisVec x a * star (basisVec x b)) *
          (basisVec x c * star (basisVec x dd)))) =
    (1 / 2 : ℂ) * ((if (a, c) = (b, dd) then (1 : ℂ) else 0) +
      (if (dd, b) = (a, c) then (1 : ℂ) else 0)) := by
  have hω_unit : ∀ r : Fin 4, star (fourthRoot r) = (fourthRoot r)⁻¹ := by
    intro r; fin_cases r <;> simp [fourthRoot, Complex.conj_I]
  have hω_sum : ∀ k : Int, (-2 ≤ k ∧ k ≤ 2) →
      (∑ r : Fin 4, (fourthRoot r) ^ k) = if k = 0 then (4 : ℂ) else 0 := by
    intro k hk
    have h4 : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases h4 with rfl | rfl | rfl | rfl | rfl <;>
      simp [fourthRoot, Fin.sum_univ_four, _root_.zpow_neg]
  have hE : (∑ x : Fin d, (basisVec x a * star (basisVec x b)) *
      (basisVec x c * star (basisVec x dd))) =
      if (a = b ∧ c = dd ∧ a = c) then (1 : ℂ) else 0 := by
    have hpt : ∀ x : Fin d, (basisVec x a * star (basisVec x b)) *
        (basisVec x c * star (basisVec x dd)) =
        if x = a then (if (a = b ∧ c = dd ∧ a = c) then 1 else 0) else 0 := by
      intro x
      unfold basisVec
      rcases eq_or_ne x a with rfl | hxa
      · rcases eq_or_ne x b with rfl | hxb
        · rcases eq_or_ne x c with rfl | hxc
          · rcases eq_or_ne x dd with rfl | hxd
            · simp
            · simp [hxd, Ne.symm hxd]
          · simp [hxc, Ne.symm hxc]
        · simp [hxb, Ne.symm hxb]
      · simp [hxa, Ne.symm hxa]
    rw [Finset.sum_congr rfl fun x _ => hpt x]
    simp
  have hZ : (∑ z : Fin d → Fin 4,
      (fourthRoot (z a) * star (fourthRoot (z b))) *
      (fourthRoot (z c) * star (fourthRoot (z dd)))) =
      if (a = b ∧ c = dd) ∨ (a = dd ∧ c = b) then (4 ^ d : ℂ) else 0 := by
    have hprod : ∀ z : Fin d → Fin 4,
        (fourthRoot (z a) * star (fourthRoot (z b))) *
        (fourthRoot (z c) * star (fourthRoot (z dd))) =
          ∏ x : Fin d, (fourthRoot (z x)) ^ ((if x = a then (1 : Int) else 0) -
            (if x = b then 1 else 0) + (if x = c then 1 else 0) -
            (if x = dd then 1 else 0)) := by
      intro z
      have h1 : ∀ x : Fin d, (fourthRoot (z x)) ^ ((if x = a then (1 : Int) else 0) -
            (if x = b then 1 else 0) + (if x = c then 1 else 0) -
            (if x = dd then 1 else 0)) =
          (if x = a then fourthRoot (z x) else 1) * (if x = b then star (fourthRoot (z x)) else 1) *
          (if x = c then fourthRoot (z x) else 1) * (if x = dd then star (fourthRoot (z x)) else 1) := by
        intro x
        have hnz : fourthRoot (z x) ≠ 0 := fourthRoot_ne_zero (z x)
        have hz4 := fourthRoot_zpow_four (fourthRoot (z x)) hnz
          (decide (x = a)) (decide (x = b)) (decide (x = c)) (decide (x = dd))
        simpa [hω_unit (z x)] using hz4
      simp only [h1, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    simp_rw [hprod]
    have hfactor : (∑ z : Fin d → Fin 4, ∏ x : Fin d,
        (fourthRoot (z x)) ^ ((if x = a then (1 : Int) else 0) - (if x = b then 1 else 0) +
          (if x = c then 1 else 0) - (if x = dd then 1 else 0))) =
        ∏ x : Fin d, ∑ r : Fin 4,
          (fourthRoot r) ^ ((if x = a then (1 : Int) else 0) - (if x = b then 1 else 0) +
            (if x = c then 1 else 0) - (if x = dd then 1 else 0)) :=
      (Fintype.prod_sum (fun x (r : Fin 4) =>
        (fourthRoot r) ^ ((if x = a then (1 : Int) else 0) - (if x = b then 1 else 0) +
          (if x = c then 1 else 0) - (if x = dd then 1 else 0)))).symm
    rw [hfactor]
    have hterm : ∀ x : Fin d,
        (∑ r : Fin 4, (fourthRoot r) ^ ((if x = a then (1 : Int) else 0) -
          (if x = b then 1 else 0) + (if x = c then 1 else 0) -
          (if x = dd then 1 else 0))) =
        if ((if x = a then (1 : Int) else 0) - (if x = b then 1 else 0) +
          (if x = c then 1 else 0) - (if x = dd then 1 else 0)) = 0 then (4 : ℂ) else 0 := by
      intro x; apply hω_sum; split_ifs <;> omega
    simp_rw [hterm]
    by_cases hcond : (a = b ∧ c = dd) ∨ (a = dd ∧ c = b)
    · simp only [hcond, ↓reduceIte]
      have hall0 : ∀ x : Fin d,
          (if x = a then (1 : Int) else 0) - (if x = b then 1 else 0) +
            (if x = c then 1 else 0) - (if x = dd then 1 else 0) = 0 := by
        intro x; rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      simp [hall0]
    · simp only [hcond, ↓reduceIte]
      have hex : ∃ x : Fin d,
          (if x = a then (1 : Int) else 0) - (if x = b then 1 else 0) +
            (if x = c then 1 else 0) - (if x = dd then 1 else 0) ≠ 0 := by
        by_contra hall
        push Not at hall
        have ha_eq := hall a
        have hc_eq := hall c
        apply hcond
        by_cases hab : a = b
        · left; refine ⟨hab, ?_⟩; subst hab; by_cases hcd : c = dd
          · exact hcd
          · exfalso; simp [hcd] at hc_eq
        · right; refine ⟨?_, ?_⟩
          · by_cases had : a = dd
            · exact had
            · exfalso
              by_cases hac : a = c
              · subst hac; simp [hab, had] at ha_eq
              · simp [hab, had, hac] at ha_eq
          · by_cases had : a = dd
            · subst had; by_cases hcb : c = b
              · exact hcb
              · exfalso
                by_cases hca : c = a
                · subst hca; simp [hab] at hc_eq
                · simp [hcb, hca] at hc_eq
            · exfalso
              by_cases hac : a = c
              · subst hac; simp [hab, had] at ha_eq
              · simp [hab, had, hac] at ha_eq
      obtain ⟨x₀, hx₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ x₀) (by simp [hx₀])
  rw [hZ, hE]
  have h4ne : (4 ^ d : ℂ) ≠ 0 := pow_ne_zero d (by norm_num)
  have hcast : ((1 / (4 ^ d : ℝ) : ℝ) : ℂ) = 1 / (4 ^ d : ℂ) := by push_cast; rfl
  have hhalf : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
  rw [hcast, hhalf]
  by_cases h1 : a = b ∧ c = dd <;> by_cases h2 : a = dd ∧ c = b
  · rcases h1 with ⟨rfl, rfl⟩
    rcases h2 with ⟨had, _⟩
    rw [had]
    simp
    field_simp [h4ne]
  · have h3 : ¬ (a = b ∧ c = dd ∧ a = c) := fun hc => h2 ⟨hc.2.2.trans hc.2.1, hc.2.2.symm.trans hc.1⟩
    have hif1 : ((if (a = b ∧ c = dd) ∨ (a = dd ∧ c = b) then (4 ^ d : ℂ) else 0)) = 4 ^ d := by
      simp [h1]
    have hif2 : (if a = b ∧ c = dd ∧ a = c then (1 : ℂ) else 0) = 0 := by simp [h3]
    have hif3 : (if (a, c) = (b, dd) then (1 : ℂ) else 0) = 1 := by simp [h1]
    have hif4 : (if (dd, b) = (a, c) then (1 : ℂ) else 0) = 0 := by
      simp [Prod.ext_iff]; intro hda hbc; exact h2 ⟨hda.symm, hbc.symm⟩
    rw [hif1, hif2, hif3, hif4]; field_simp [h4ne]
  · have h3 : ¬ (a = b ∧ c = dd ∧ a = c) := fun hc => h1 ⟨hc.1, hc.2.1⟩
    have hif1 : ((if (a = b ∧ c = dd) ∨ (a = dd ∧ c = b) then (4 ^ d : ℂ) else 0)) = 4 ^ d := by
      simp [h2]
    have hif2 : (if a = b ∧ c = dd ∧ a = c then (1 : ℂ) else 0) = 0 := by simp [h3]
    have hif3 : (if (a, c) = (b, dd) then (1 : ℂ) else 0) = 0 := by
      simp [Prod.ext_iff]; intro hab hcd; exact h1 ⟨hab, hcd⟩
    have hif4 : (if (dd, b) = (a, c) then (1 : ℂ) else 0) = 1 := by
      simp [h2.1.symm, h2.2.symm]
    rw [hif1, hif2, hif3, hif4]; field_simp [h4ne]; norm_num
  · have h3 : ¬ (a = b ∧ c = dd ∧ a = c) := fun hc => h1 ⟨hc.1, hc.2.1⟩
    have hif1 : ((if (a = b ∧ c = dd) ∨ (a = dd ∧ c = b) then (4 ^ d : ℂ) else 0)) = 0 := by
      simp [h1, h2]
    have hif2 : (if a = b ∧ c = dd ∧ a = c then (1 : ℂ) else 0) = 0 := by simp [h3]
    have hif3 : (if (a, c) = (b, dd) then (1 : ℂ) else 0) = 0 := by
      simp [Prod.ext_iff]; intro hab hcd; exact h1 ⟨hab, hcd⟩
    have hif4 : (if (dd, b) = (a, c) then (1 : ℂ) else 0) = 0 := by
      simp [Prod.ext_iff]; intro hda hbc; exact h2 ⟨hda.symm, hbc.symm⟩
    rw [hif1, hif2, hif3, hif4]; ring

/-- **Explicit Finite Separable Decomposition of `(I + SWAP) / 2` (`isSeparableOp_id_add_swap`):**
On `ℂ^d ⊗ ℂ^d`, `(I + SWAP)/2` equals `(1 / (2 * 4^d)) ∑_{z : Fin d → Fin 4} |v(z)⟩⟨v(z)|^{⊗ 2} +
(1 / 2) ∑_{a : Fin d} |e_a⟩⟨e_a|^{⊗ 2}`, establishing exact separability without Haar integration. -/
theorem isSeparableOp_id_add_swap (d : Nat) :
    IsSeparableOp ((1 / 2 : ℂ) • ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) +
      Matrix.of fun (p q : Fin d × Fin d) => if (q.2, q.1) = p then (1 : ℂ) else 0)) := by
  let vecZ (z : Fin d → Fin 4) : Fin d → ℂ := fun a => fourthRoot (z a)
  let matZ (z : Fin d → Fin 4) : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.of fun i j => vecZ z i * star (vecZ z j)
  let matE (a : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.of fun i j => basisVec a i * star (basisVec a j)
  have heqv : ((1 / 2 : ℂ) • ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) +
      Matrix.of fun (p q : Fin d × Fin d) => if (q.2, q.1) = p then (1 : ℂ) else 0)) =
      (((1 / 2 : ℝ) : ℂ) •
        ((((1 / (4 ^ d : ℝ) : ℝ) : ℂ) • ∑ z : Fin d → Fin 4,
          Matrix.kroneckerMap (· * ·) (matZ z) (matZ z)) +
        ∑ a : Fin d, Matrix.kroneckerMap (· * ·) (matE a) (matE a))) := by
    ext ⟨a, c⟩ ⟨b, dd⟩
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.sum_apply,
      Matrix.kroneckerMap, matZ, matE, vecZ, Matrix.of_apply, smul_eq_mul]
    rw [← id_add_swap_entrywise d a c b dd, mul_add]
  rw [heqv]
  refine isSeparableOp_smul_real (by norm_num) (isSeparableOp_add ?_ ?_)
  · refine isSeparableOp_smul_real (by positivity) ?_
    let e := Fintype.equivFin (Fin d → Fin 4)
    refine ⟨Fintype.card (Fin d → Fin 4), fun k => matZ (e.symm k), fun k => matZ (e.symm k),
      fun _ => outerProd_posSemidef _, fun _ => outerProd_posSemidef _, ?_⟩
    exact (e.symm.sum_comp (fun z => Matrix.kroneckerMap (· * ·) (matZ z) (matZ z))).symm
  · refine ⟨d, matE, matE, fun _ => outerProd_posSemidef _, fun _ => outerProd_posSemidef _, rfl⟩

/-- **Multi-Register Product Test Operator Separability (`isSeparableOp_prodTestOp`):**
Across the two `m`-register copies `(Fin m → Fin d) × (Fin m → Fin d)`, `prodTestOp m d` is
an exact finite conic combination of tensor products of rank-1 outer products. -/
theorem isSeparableOp_prodTestOp (m d : Nat) : IsSeparableOp (prodTestOp m d) := by
  let Idx1 := (Fin d → Fin 4) ⊕ Fin d
  let wt : Idx1 → ℝ
    | Sum.inl _ => 1 / (2 * (4 ^ d : ℝ))
    | Sum.inr _ => 1 / 2
  let vec1 : Idx1 → (Fin d → ℂ)
    | Sum.inl z => fun a => fourthRoot (z a)
    | Sum.inr x => basisVec x
  have hwt_nn : ∀ α : Idx1, 0 ≤ wt α := by
    intro α; cases α with | inl _ => positivity | inr _ => norm_num
  have hfac : ∀ a c b dd : Fin d,
      (1 / 2 : ℂ) * ((if (a, c) = (b, dd) then (1 : ℂ) else 0) +
        (if (dd, b) = (a, c) then (1 : ℂ) else 0)) =
      ∑ α : Idx1, ((wt α : ℝ) : ℂ) * ((vec1 α a * star (vec1 α b)) *
        (vec1 α c * star (vec1 α dd))) := by
    intro a c b dd
    rw [Fintype.sum_sum_type, ← id_add_swap_entrywise d a c b dd]
    simp only [wt, vec1, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_pow, Complex.ofReal_one, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun z _ => ?_
      have hc : (1 : ℂ) / (2 * 4 ^ d) = (1 / 2 : ℂ) * ((1 : ℂ) / (4 ^ d : ℂ)) := by ring
      rw [hc]; ring

  let outerF (f : Fin m → Idx1) : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ :=
    Matrix.of fun x y => mkProdState (fun j => vec1 (f j)) x * star (mkProdState (fun j => vec1 (f j)) y)
  let matA (f : Fin m → Idx1) : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ :=
    (((∏ j : Fin m, wt (f j) : ℝ) : ℂ)) • outerF f
  have heq_sum : prodTestOp m d =
      ∑ f : Fin m → Idx1, Matrix.kroneckerMap (· * ·) (matA f) (outerF f) := by
    ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    have hpow2 : ((1 : ℂ) / (2 ^ m : ℂ)) = ∏ _j : Fin m, (1 / 2 : ℂ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      simp [one_div, inv_pow]
    let eBool : (Fin m → Bool) ≃ Finset (Fin m) :=
      { toFun := fun mask => Finset.univ.filter (fun j => mask j = true)
        invFun := fun S j => decide (j ∈ S)
        left_inv := fun mask => by ext j; simp
        right_inv := fun S => by ext j; simp }
    have hswap_entry : ∀ mask : Fin m → Bool,
        (if swapSubset (eBool mask) (y₁, y₂) = (x₁, x₂) then (1 : ℂ) else 0) =
        ∏ j : Fin m, (if (if mask j then (y₂ j, y₁ j) = (x₁ j, x₂ j)
          else (x₁ j, x₂ j) = (y₁ j, y₂ j)) then (1 : ℂ) else 0) := by
      intro mask
      by_cases heq : swapSubset (eBool mask) (y₁, y₂) = (x₁, x₂)
      · simp only [heq, ↓reduceIte]
        symm
        refine Finset.prod_eq_one fun j _ => ?_
        have h1 := congrFun (congrArg Prod.fst heq) j
        have h2 := congrFun (congrArg Prod.snd heq) j
        cases hm : mask j
        · simp [swapSubset, eBool, hm] at h1 h2
          simp [h1, h2]
        · simp [swapSubset, eBool, hm] at h1 h2
          simp [h1, h2]
      · simp only [heq, ↓reduceIte]
        have hex : ∃ j : Fin m, ¬ (if mask j then (y₂ j, y₁ j) = (x₁ j, x₂ j)
            else (x₁ j, x₂ j) = (y₁ j, y₂ j)) := by
          by_contra hall
          push Not at hall
          apply heq
          ext j
          · have hj := hall j
            cases hm : mask j <;> simp [swapSubset, eBool, hm] at hj ⊢ <;> tauto
          · have hj := hall j
            cases hm : mask j <;> simp [swapSubset, eBool, hm] at hj ⊢ <;> tauto
        obtain ⟨j₀, hj₀⟩ := hex
        have hj0' : ¬ (if mask j₀ = true then (y₂ j₀ = x₁ j₀ ∧ y₁ j₀ = x₂ j₀)
            else (x₁ j₀ = y₁ j₀ ∧ x₂ j₀ = y₂ j₀)) := by
          simpa [Prod.ext_iff] using hj₀
        exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp; exact hj0')).symm
    have hlhs : prodTestOp m d (x₁, x₂) (y₁, y₂) =
        ∏ j : Fin m, (1 / 2 : ℂ) * ((if (x₁ j, x₂ j) = (y₁ j, y₂ j) then (1 : ℂ) else 0) +
          (if (y₂ j, y₁ j) = (x₁ j, x₂ j) then (1 : ℂ) else 0)) := by
      unfold prodTestOp
      simp only [Matrix.smul_apply, Matrix.sum_apply, swapSubsetMatrix, smul_eq_mul]
      rw [← eBool.sum_comp]
      simp_rw [hswap_entry]
      rw [(Fintype.prod_sum (fun j (b : Bool) =>
        if (if b then (y₂ j, y₁ j) = (x₁ j, x₂ j) else (x₁ j, x₂ j) = (y₁ j, y₂ j)) then (1 : ℂ) else 0)).symm]
      rw [hpow2, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Fintype.sum_bool]
      simp [add_comm]
    have hprod_sum := (Fintype.prod_sum (fun j (α : Idx1) =>
      ((wt α : ℝ) : ℂ) * ((vec1 α (x₁ j) * star (vec1 α (y₁ j))) *
        (vec1 α (x₂ j) * star (vec1 α (y₂ j)))))).symm
    rw [hlhs]
    simp_rw [hfac]
    rw [← hprod_sum]
    simp only [Matrix.sum_apply, Matrix.kroneckerMap, matA, outerF, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp_rw [Finset.prod_mul_distrib, Complex.ofReal_prod, mkProdState, Complex.star_def, map_prod]
    ring
  let e := Fintype.equivFin (Fin m → Idx1)
  refine ⟨Fintype.card (Fin m → Idx1), fun k => matA (e.symm k), fun k => outerF (e.symm k),
    fun k => posSemidef_smul_real (Finset.prod_nonneg fun j _ => hwt_nn _) (outerProd_posSemidef _),
    fun _ => outerProd_posSemidef _, ?_⟩
  rw [heq_sum]
  exact (e.symm.sum_comp (fun f => Matrix.kroneckerMap (· * ·) (matA f) (outerF f))).symm

/-- Reindexing equivalence separating copy 1 and copy 2 across a single register vs the full
product test: a general mixed bipartite density matrix `ρ` on `A × B`. -/
structure DensityMat (α : Type*) [Fintype α] [DecidableEq α] where
  -- Matrix representation of the density operator.
  mat : Matrix α α ℂ
  -- Positive semidefiniteness (implies Hermiticity).
  psd : mat.PosSemidef
  -- Unit trace normalization `Tr(ρ) = 1`.
  trace_one : mat.trace = 1

/-- Pure state density matrix `|ψ⟩⟨ψ|` associated with a unit vector `ψ`. -/
noncomputable def pureDensity {α : Type*} [Fintype α] [DecidableEq α]
    (ψ : α → ℂ) (hψ : IsUnitState ψ) : DensityMat α where
  mat := Matrix.of fun i j => ψ i * starRingEnd ℂ (ψ j)
  psd := outerProd_posSemidef ψ
  trace_one := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.of_apply]
    have h : (∑ i : α, ψ i * starRingEnd ℂ (ψ i)) = (stateNormSq ψ : ℂ) := by
      rw [← stateInner_self]
      unfold stateInner
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h, hψ, Complex.ofReal_one]

/-- Product-test acceptance probability `Tr(Π_{Prod} (ρ ⊗ ρ))` for a mixed state `ρ` on `(ℂ^d)^{⊗ m}`. -/
noncomputable def productTestAcceptMixed {m d : Nat} (ρ : DensityMat (Fin m → Fin d)) : ℝ :=
  ((prodTestOp m d * Matrix.kroneckerMap (· * ·) ρ.mat ρ.mat).trace).re

/-- For a pure state `|ψ⟩⟨ψ|`, `productTestAcceptMixed (pureDensity ψ hψ) = productTestAcceptPure ψ`. -/
theorem productTestAcceptMixed_pureDensity_eq {m d : Nat} {ψ : PureState m d} (hψ : IsUnitState ψ) :
    productTestAcceptMixed (pureDensity ψ hψ) = productTestAcceptPure ψ := by
  unfold productTestAcceptMixed productTestAcceptPure pureDensity
  have htr : (prodTestOp m d * Matrix.kroneckerMap (· * ·)
      (Matrix.of fun i j => ψ i * starRingEnd ℂ (ψ j))
      (Matrix.of fun i j => ψ i * starRingEnd ℂ (ψ j))).trace =
      star (twoCopy ψ ψ) ⬝ᵥ (prodTestOp m d *ᵥ twoCopy ψ ψ) := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap, Matrix.of_apply]
    unfold dotProduct
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mulVec]
    unfold dotProduct
    have h1 : ∀ q : TwoCopyIdx m d,
        prodTestOp m d p q * (ψ q.1 * starRingEnd ℂ (ψ p.1) * (ψ q.2 * starRingEnd ℂ (ψ p.2))) =
        star (twoCopy ψ ψ p) * (prodTestOp m d p q * twoCopy ψ ψ q) := by
      intro q
      simp only [twoCopy, Complex.star_def, map_mul]
      ring
    rw [Finset.sum_congr rfl fun q _ => h1 q, ← Finset.mul_sum]
    rfl
  rw [htr]

/-! ## Section 3: Harrow–Montanaro ('13) Pure-State Product Test Soundness -/

/-- Equivalence splitting `Fin (n + 1) → Fin d` into head `Fin d` and tail `Fin n → Fin d`. -/
private def headTailEquiv (n d : Nat) : (Fin (n + 1) → Fin d) ≃ Fin d × (Fin n → Fin d) where
  toFun x := (x 0, fun j => x j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv x := by ext i; refine Fin.cases rfl (fun _ => rfl) i
  right_inv p := by ext <;> rfl

/-- First-register reduced density matrix `ρ₀(ψ)` of a state `ψ : PureState (n + 1) d`. -/
noncomputable def headReducedDensity {n d : Nat} (ψ : PureState (n + 1) d) :
    Matrix (Fin d) (Fin d) ℂ :=
  fun a b => ∑ y : Fin n → Fin d, ψ (Fin.cons a y) * starRingEnd ℂ (ψ (Fin.cons b y))

/-- `headReducedDensity ψ` equals `M * Mᴴ` where `M a y = ψ (Fin.cons a y)`. -/
private theorem headReducedDensity_eq_mul_conjTranspose {n d : Nat} (ψ : PureState (n + 1) d) :
    headReducedDensity ψ =
      (Matrix.of fun a (y : Fin n → Fin d) => ψ (Fin.cons a y)) *
      (Matrix.of fun a (y : Fin n → Fin d) => ψ (Fin.cons a y))ᴴ := by
  ext a b
  simp [headReducedDensity, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- `headReducedDensity ψ` is positive semidefinite and Hermitian. -/
theorem headReducedDensity_posSemidef {n d : Nat} (ψ : PureState (n + 1) d) :
    (headReducedDensity ψ).PosSemidef := by
  rw [headReducedDensity_eq_mul_conjTranspose]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- Trace of `headReducedDensity ψ` equals `stateNormSq ψ`. -/
theorem headReducedDensity_trace {n d : Nat} (ψ : PureState (n + 1) d) :
    (headReducedDensity ψ).trace = (stateNormSq ψ : ℂ) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, headReducedDensity, stateNormSq, Complex.ofReal_sum]
  rw [← (headTailEquiv n d).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Complex.mul_conj]
  rfl

/-- Orthonormal decomposition of the tail conditional vectors `w i` from a unitary diagonalization
of `headReducedDensity ψ`. -/
private theorem head_w_orth {n d : Nat} (ψ : PureState (n + 1) d)
    (U : Matrix (Fin d) (Fin d) ℂ) (lam : Fin d → ℝ)
    (hdiag : Uᴴ * headReducedDensity ψ * U = Matrix.diagonal (fun i => (lam i : ℂ))) :
    let w : Fin d → PureState n d := fun i y => ∑ a : Fin d, starRingEnd ℂ (U a i) * ψ (Fin.cons a y)
    (∀ i j, i ≠ j → stateInner (w i) (w j) = 0) ∧ (∀ i, stateNormSq (w i) = lam i) := by
  intro w
  have hw_orth : ∀ i j : Fin d, stateInner (w i) (w j) = if i = j then (lam i : ℂ) else 0 := by
    intro i j
    unfold stateInner
    have hcalc : (∑ y : Fin n → Fin d, starRingEnd ℂ (w i y) * w j y) =
        (Uᴴ * headReducedDensity ψ * U) j i := by
      simp only [w, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply, headReducedDensity, Complex.star_def]
      simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hcomm : ∀ a : Fin d,
          (∑ y : Fin n → Fin d, ∑ b : Fin d,
            (U a i * starRingEnd ℂ (ψ (Fin.cons a y))) *
              (starRingEnd ℂ (U b j) * ψ (Fin.cons b y))) =
          (∑ b : Fin d, ∑ y : Fin n → Fin d,
            (U a i * starRingEnd ℂ (ψ (Fin.cons a y))) *
              (starRingEnd ℂ (U b j) * ψ (Fin.cons b y))) :=
        fun _ => Finset.sum_comm
      simp_rw [hcomm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun y _ => by ring
    rw [hcalc, hdiag, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · simp [hw_orth i j, hij]
  · have h := congrArg Complex.re (hw_orth i i)
    simp only [↓reduceIte, stateInner_self_re, Complex.ofReal_re] at h
    exact h

/-- Head completeness relation `∑ a, conj(ψ(a,y₁)) ψ(a,y₂) = ∑ i, conj(w i y₁) w i y₂`. -/
private theorem head_exp_inner {n d : Nat} (ψ : PureState (n + 1) d)
    (U : Matrix (Fin d) (Fin d) ℂ) (hUU : U * Uᴴ = 1) (y₁ y₂ : Fin n → Fin d) :
    (∑ a : Fin d, starRingEnd ℂ (ψ (Fin.cons a y₁)) * ψ (Fin.cons a y₂)) =
      ∑ i : Fin d,
        starRingEnd ℂ (∑ a : Fin d, starRingEnd ℂ (U a i) * ψ (Fin.cons a y₁)) *
          (∑ b : Fin d, starRingEnd ℂ (U b i) * ψ (Fin.cons b y₂)) := by
  have hrhs : (∑ i : Fin d,
        starRingEnd ℂ (∑ a : Fin d, starRingEnd ℂ (U a i) * ψ (Fin.cons a y₁)) *
          (∑ b : Fin d, starRingEnd ℂ (U b i) * ψ (Fin.cons b y₂))) =
      ∑ a : Fin d, ∑ b : Fin d,
        (U * Uᴴ) a b * starRingEnd ℂ (ψ (Fin.cons a y₁)) * ψ (Fin.cons b y₂) := by
    simp only [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hrhs, hUU]
  simp [Matrix.one_apply]

/-- Swap expectation for subsets `S' ⊆ Fin n` shifted past register `0` (`0 ∉ S`). -/
private theorem head_dot_not_mem {n d : Nat} (ψ : PureState (n + 1) d)
    (U : Matrix (Fin d) (Fin d) ℂ) (hUU : U * Uᴴ = 1) (S' : Finset (Fin n)) :
    let w : Fin d → PureState n d := fun i y => ∑ a : Fin d, starRingEnd ℂ (U a i) * ψ (Fin.cons a y)
    star (twoCopy ψ ψ) ⬝ᵥ (swapSubsetMatrix d (S'.image Fin.succ) *ᵥ twoCopy ψ ψ) =
      ∑ i : Fin d, ∑ j : Fin d,
        star (twoCopy (w i) (w j)) ⬝ᵥ (swapSubsetMatrix d S' *ᵥ twoCopy (w i) (w j)) := by
  intro w
  have h0not : ∀ y₁ y₂ : Fin n → Fin d, ∀ a b : Fin d,
      swapSubset (S'.image Fin.succ) (Fin.cons a y₁, Fin.cons b y₂) =
      (Fin.cons a (swapSubset S' (y₁, y₂)).1, Fin.cons b (swapSubset S' (y₁, y₂)).2) := by
    intro y₁ y₂ a b
    ext k <;> refine Fin.cases (by simp [swapSubset]) (fun r => ?_) k <;>
      simp [swapSubset, Fin.succ_inj]
  have hL : star (twoCopy ψ ψ) ⬝ᵥ (swapSubsetMatrix d (S'.image Fin.succ) *ᵥ twoCopy ψ ψ) =
      ∑ y₁ : Fin n → Fin d, ∑ y₂ : Fin n → Fin d,
        (∑ a : Fin d, starRingEnd ℂ (ψ (Fin.cons a y₁)) * ψ (Fin.cons a (swapSubset S' (y₁, y₂)).1)) *
        (∑ b : Fin d, starRingEnd ℂ (ψ (Fin.cons b y₂)) * ψ (Fin.cons b (swapSubset S' (y₁, y₂)).2)) := by
    unfold dotProduct
    simp_rw [swapSubsetMatrix_mulVec, Fintype.sum_prod_type]
    rw [← (headTailEquiv n d).symm.sum_comp, Fintype.sum_prod_type]
    have hinner : ∀ a : Fin d, ∀ y₁ : Fin n → Fin d,
        (∑ x₂ : Fin (n + 1) → Fin d,
          star (twoCopy ψ ψ (Fin.cons a y₁, x₂)) *
            twoCopy ψ ψ (swapSubset (S'.image Fin.succ) (Fin.cons a y₁, x₂))) =
        ∑ b : Fin d, ∑ y₂ : Fin n → Fin d,
          (starRingEnd ℂ (ψ (Fin.cons a y₁)) * ψ (Fin.cons a (swapSubset S' (y₁, y₂)).1)) *
          (starRingEnd ℂ (ψ (Fin.cons b y₂)) * ψ (Fin.cons b (swapSubset S' (y₁, y₂)).2)) := by
      intro a y₁
      rw [← (headTailEquiv n d).symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y₂ _ => ?_
      change star (twoCopy ψ ψ (Fin.cons a y₁, Fin.cons b y₂)) *
          twoCopy ψ ψ (swapSubset (S'.image Fin.succ) (Fin.cons a y₁, Fin.cons b y₂)) = _
      rw [h0not y₁ y₂ a b]
      simp [twoCopy]; ring
    have hinner' : ∑ a : Fin d, ∑ y₁ : Fin n → Fin d, ∑ x₂ : Fin (n + 1) → Fin d,
        star (twoCopy ψ ψ (Fin.cons a y₁, x₂)) *
          twoCopy ψ ψ (swapSubset (S'.image Fin.succ) (Fin.cons a y₁, x₂)) =
        ∑ a : Fin d, ∑ y₁ : Fin n → Fin d, ∑ b : Fin d, ∑ y₂ : Fin n → Fin d,
          (starRingEnd ℂ (ψ (Fin.cons a y₁)) * ψ (Fin.cons a (swapSubset S' (y₁, y₂)).1)) *
          (starRingEnd ℂ (ψ (Fin.cons b y₂)) * ψ (Fin.cons b (swapSubset S' (y₁, y₂)).2)) :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y₁ _ => hinner a y₁
    change (∑ a : Fin d, ∑ y₁ : Fin n → Fin d, ∑ x₂ : Fin (n + 1) → Fin d,
        star (twoCopy ψ ψ (Fin.cons a y₁, x₂)) *
          twoCopy ψ ψ (swapSubset (S'.image Fin.succ) (Fin.cons a y₁, x₂))) = _
    rw [hinner', Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    have hsw : (∑ a : Fin d, ∑ b : Fin d, ∑ y₂ : Fin n → Fin d,
          (starRingEnd ℂ (ψ (Fin.cons a y₁)) * ψ (Fin.cons a (swapSubset S' (y₁, y₂)).1)) *
          (starRingEnd ℂ (ψ (Fin.cons b y₂)) * ψ (Fin.cons b (swapSubset S' (y₁, y₂)).2))) =
        ∑ y₂ : Fin n → Fin d, ∑ a : Fin d, ∑ b : Fin d,
          (starRingEnd ℂ (ψ (Fin.cons a y₁)) * ψ (Fin.cons a (swapSubset S' (y₁, y₂)).1)) *
          (starRingEnd ℂ (ψ (Fin.cons b y₂)) * ψ (Fin.cons b (swapSubset S' (y₁, y₂)).2)) :=
      (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
    rw [hsw]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hR : (∑ i : Fin d, ∑ j : Fin d,
        star (twoCopy (w i) (w j)) ⬝ᵥ (swapSubsetMatrix d S' *ᵥ twoCopy (w i) (w j))) =
      ∑ y₁ : Fin n → Fin d, ∑ y₂ : Fin n → Fin d,
        (∑ i : Fin d, starRingEnd ℂ (w i y₁) * w i (swapSubset S' (y₁, y₂)).1) *
        (∑ j : Fin d, starRingEnd ℂ (w j y₂) * w j (swapSubset S' (y₁, y₂)).2) := by
    unfold dotProduct
    simp_rw [swapSubsetMatrix_mulVec, Fintype.sum_prod_type, Pi.star_apply]
    have hterm : ∀ i j : Fin d, ∀ y₁ y₂ : Fin n → Fin d,
        star (twoCopy (w i) (w j) (y₁, y₂)) * twoCopy (w i) (w j) (swapSubset S' (y₁, y₂)) =
        (starRingEnd ℂ (w i y₁) * w i (swapSubset S' (y₁, y₂)).1) *
        (starRingEnd ℂ (w j y₂) * w j (swapSubset S' (y₁, y₂)).2) := by
      intro i j y₁ y₂; simp [twoCopy]; ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hsw1 : ∀ j : Fin d,
        (∑ i : Fin d, ∑ y₁ : Fin n → Fin d, ∑ y₂ : Fin n → Fin d,
          (starRingEnd ℂ (w i y₁) * w i (swapSubset S' (y₁, y₂)).1) *
          (starRingEnd ℂ (w j y₂) * w j (swapSubset S' (y₁, y₂)).2)) =
        ∑ y₁ : Fin n → Fin d, ∑ i : Fin d, ∑ y₂ : Fin n → Fin d,
          (starRingEnd ℂ (w i y₁) * w i (swapSubset S' (y₁, y₂)).1) *
          (starRingEnd ℂ (w j y₂) * w j (swapSubset S' (y₁, y₂)).2) :=
      fun _ => Finset.sum_comm
    simp_rw [hsw1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    have hsw2 : ∀ j : Fin d,
        (∑ i : Fin d, ∑ y₂ : Fin n → Fin d,
          (starRingEnd ℂ (w i y₁) * w i (swapSubset S' (y₁, y₂)).1) *
          (starRingEnd ℂ (w j y₂) * w j (swapSubset S' (y₁, y₂)).2)) =
        ∑ y₂ : Fin n → Fin d, ∑ i : Fin d,
          (starRingEnd ℂ (w i y₁) * w i (swapSubset S' (y₁, y₂)).1) *
          (starRingEnd ℂ (w j y₂) * w j (swapSubset S' (y₁, y₂)).2) :=
      fun _ => Finset.sum_comm
    simp_rw [hsw2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
  rw [head_exp_inner ψ U hUU, head_exp_inner ψ U hUU]

/-- Swap expectation for subsets `insert 0 (S'.image Fin.succ)` (`0 ∈ S`). -/
private theorem head_dot_mem {n d : Nat} (ψ : PureState (n + 1) d)
    (U : Matrix (Fin d) (Fin d) ℂ) (hUU : U * Uᴴ = 1) (S' : Finset (Fin n)) :
    let w : Fin d → PureState n d := fun i y => ∑ a : Fin d, starRingEnd ℂ (U a i) * ψ (Fin.cons a y)
    star (twoCopy ψ ψ) ⬝ᵥ (swapSubsetMatrix d (insert 0 (S'.image Fin.succ)) *ᵥ twoCopy ψ ψ) =
      ∑ i : Fin d, ∑ j : Fin d,
        star (twoCopy (w i) (w j)) ⬝ᵥ (swapSubsetMatrix d S' *ᵥ twoCopy (w j) (w i)) := by
  intro w
  have h0in : ∀ y₁ y₂ : Fin n → Fin d, ∀ a b : Fin d,
      swapSubset (insert 0 (S'.image Fin.succ)) (Fin.cons a y₁, Fin.cons b y₂) =
      (Fin.cons b (swapSubset S' (y₁, y₂)).1, Fin.cons a (swapSubset S' (y₁, y₂)).2) := by
    intro y₁ y₂ a b
    ext k <;> refine Fin.cases (by simp [swapSubset]) (fun r => ?_) k <;>
      simp [swapSubset, Fin.succ_inj]
  have hL : star (twoCopy ψ ψ) ⬝ᵥ
        (swapSubsetMatrix d (insert 0 (S'.image Fin.succ)) *ᵥ twoCopy ψ ψ) =
      ∑ y₁ : Fin n → Fin d, ∑ y₂ : Fin n → Fin d,
        (∑ a : Fin d, starRingEnd ℂ (ψ (Fin.cons a y₁)) * ψ (Fin.cons a (swapSubset S' (y₁, y₂)).2)) *
        (∑ b : Fin d, starRingEnd ℂ (ψ (Fin.cons b y₂)) * ψ (Fin.cons b (swapSubset S' (y₁, y₂)).1)) := by
    unfold dotProduct
    simp_rw [swapSubsetMatrix_mulVec, Fintype.sum_prod_type]
    rw [← (headTailEquiv n d).symm.sum_comp, Fintype.sum_prod_type]
    have hinner : ∀ a : Fin d, ∀ y₁ : Fin n → Fin d,
        (∑ x₂ : Fin (n + 1) → Fin d,
          star (twoCopy ψ ψ (Fin.cons a y₁, x₂)) *
            twoCopy ψ ψ (swapSubset (insert 0 (S'.image Fin.succ)) (Fin.cons a y₁, x₂))) =
        ∑ b : Fin d, ∑ y₂ : Fin n → Fin d,
          (starRingEnd ℂ (ψ (Fin.cons a y₁)) * ψ (Fin.cons a (swapSubset S' (y₁, y₂)).2)) *
          (starRingEnd ℂ (ψ (Fin.cons b y₂)) * ψ (Fin.cons b (swapSubset S' (y₁, y₂)).1)) := by
      intro a y₁
      rw [← (headTailEquiv n d).symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y₂ _ => ?_
      change star (twoCopy ψ ψ (Fin.cons a y₁, Fin.cons b y₂)) *
          twoCopy ψ ψ (swapSubset (insert 0 (S'.image Fin.succ)) (Fin.cons a y₁, Fin.cons b y₂)) = _
      rw [h0in y₁ y₂ a b]
      simp [twoCopy]; ring
    have hinner' : ∑ a : Fin d, ∑ y₁ : Fin n → Fin d, ∑ x₂ : Fin (n + 1) → Fin d,
        star (twoCopy ψ ψ (Fin.cons a y₁, x₂)) *
          twoCopy ψ ψ (swapSubset (insert 0 (S'.image Fin.succ)) (Fin.cons a y₁, x₂)) =
        ∑ a : Fin d, ∑ y₁ : Fin n → Fin d, ∑ b : Fin d, ∑ y₂ : Fin n → Fin d,
          (starRingEnd ℂ (ψ (Fin.cons a y₁)) * ψ (Fin.cons a (swapSubset S' (y₁, y₂)).2)) *
          (starRingEnd ℂ (ψ (Fin.cons b y₂)) * ψ (Fin.cons b (swapSubset S' (y₁, y₂)).1)) :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y₁ _ => hinner a y₁
    change (∑ a : Fin d, ∑ y₁ : Fin n → Fin d, ∑ x₂ : Fin (n + 1) → Fin d,
        star (twoCopy ψ ψ (Fin.cons a y₁, x₂)) *
          twoCopy ψ ψ (swapSubset (insert 0 (S'.image Fin.succ)) (Fin.cons a y₁, x₂))) = _
    rw [hinner', Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    have hsw : (∑ a : Fin d, ∑ b : Fin d, ∑ y₂ : Fin n → Fin d,
          (starRingEnd ℂ (ψ (Fin.cons a y₁)) * ψ (Fin.cons a (swapSubset S' (y₁, y₂)).2)) *
          (starRingEnd ℂ (ψ (Fin.cons b y₂)) * ψ (Fin.cons b (swapSubset S' (y₁, y₂)).1))) =
        ∑ y₂ : Fin n → Fin d, ∑ a : Fin d, ∑ b : Fin d,
          (starRingEnd ℂ (ψ (Fin.cons a y₁)) * ψ (Fin.cons a (swapSubset S' (y₁, y₂)).2)) *
          (starRingEnd ℂ (ψ (Fin.cons b y₂)) * ψ (Fin.cons b (swapSubset S' (y₁, y₂)).1)) :=
      (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
    rw [hsw]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hR : (∑ i : Fin d, ∑ j : Fin d,
        star (twoCopy (w i) (w j)) ⬝ᵥ (swapSubsetMatrix d S' *ᵥ twoCopy (w j) (w i))) =
      ∑ y₁ : Fin n → Fin d, ∑ y₂ : Fin n → Fin d,
        (∑ i : Fin d, starRingEnd ℂ (w i y₁) * w i (swapSubset S' (y₁, y₂)).2) *
        (∑ j : Fin d, starRingEnd ℂ (w j y₂) * w j (swapSubset S' (y₁, y₂)).1) := by
    unfold dotProduct
    simp_rw [swapSubsetMatrix_mulVec, Fintype.sum_prod_type, Pi.star_apply]
    have hterm : ∀ i j : Fin d, ∀ y₁ y₂ : Fin n → Fin d,
        star (twoCopy (w i) (w j) (y₁, y₂)) * twoCopy (w j) (w i) (swapSubset S' (y₁, y₂)) =
        (starRingEnd ℂ (w i y₁) * w i (swapSubset S' (y₁, y₂)).2) *
        (starRingEnd ℂ (w j y₂) * w j (swapSubset S' (y₁, y₂)).1) := by
      intro i j y₁ y₂; simp [twoCopy]; ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hsw1 : ∀ j : Fin d,
        (∑ i : Fin d, ∑ y₁ : Fin n → Fin d, ∑ y₂ : Fin n → Fin d,
          (starRingEnd ℂ (w i y₁) * w i (swapSubset S' (y₁, y₂)).2) *
          (starRingEnd ℂ (w j y₂) * w j (swapSubset S' (y₁, y₂)).1)) =
        ∑ y₁ : Fin n → Fin d, ∑ i : Fin d, ∑ y₂ : Fin n → Fin d,
          (starRingEnd ℂ (w i y₁) * w i (swapSubset S' (y₁, y₂)).2) *
          (starRingEnd ℂ (w j y₂) * w j (swapSubset S' (y₁, y₂)).1) :=
      fun _ => Finset.sum_comm
    simp_rw [hsw1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    have hsw2 : ∀ j : Fin d,
        (∑ i : Fin d, ∑ y₂ : Fin n → Fin d,
          (starRingEnd ℂ (w i y₁) * w i (swapSubset S' (y₁, y₂)).2) *
          (starRingEnd ℂ (w j y₂) * w j (swapSubset S' (y₁, y₂)).1)) =
        ∑ y₂ : Fin n → Fin d, ∑ i : Fin d,
          (starRingEnd ℂ (w i y₁) * w i (swapSubset S' (y₁, y₂)).2) *
          (starRingEnd ℂ (w j y₂) * w j (swapSubset S' (y₁, y₂)).1) :=
      fun _ => Finset.sum_comm
    simp_rw [hsw2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
  rw [head_exp_inner ψ U hUU, head_exp_inner ψ U hUU]

/-- Exact head-split identity for `productTestAcceptPure ψ`. -/
private theorem prodTest_head_eq {n d : Nat} (ψ : PureState (n + 1) d)
    (U : Matrix (Fin d) (Fin d) ℂ) (hUU : U * Uᴴ = 1) :
    let w : Fin d → PureState n d := fun i y => ∑ a : Fin d, starRingEnd ℂ (U a i) * ψ (Fin.cons a y)
    productTestAcceptPure ψ =
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        ((star (twoCopy (w i) (w j)) ⬝ᵥ (prodTestOp n d *ᵥ twoCopy (w i) (w j))).re +
         (star (twoCopy (w i) (w j)) ⬝ᵥ (prodTestOp n d *ᵥ twoCopy (w j) (w i))).re) := by
  intro w
  let e : Bool × Finset (Fin n) ≃ Finset (Fin (n + 1)) :=
    { toFun := fun p => if p.1 then insert 0 (p.2.image Fin.succ) else p.2.image Fin.succ
      invFun := fun S => (0 ∈ S, S.preimage Fin.succ (fun _ _ _ _ h => Fin.succ_inj.mp h))
      left_inv := fun p => by
        rcases p with ⟨b, S⟩
        cases b <;> ext <;> simp
      right_inv := fun S => by
        by_cases h0 : (0 : Fin (n + 1)) ∈ S
        · ext j; refine Fin.cases (by simp [h0]) (fun k => by simp [h0, Fin.succ_ne_zero]; exact Finset.mem_preimage) j
        · ext j; refine Fin.cases (by simp [h0]) (fun k => by simp [h0]; exact Finset.mem_preimage) j }
  have hmain : star (twoCopy ψ ψ) ⬝ᵥ (prodTestOp (n + 1) d *ᵥ twoCopy ψ ψ) =
      (1 / 2 : ℂ) * ∑ i : Fin d, ∑ j : Fin d,
        ((star (twoCopy (w i) (w j)) ⬝ᵥ (prodTestOp n d *ᵥ twoCopy (w i) (w j))) +
         (star (twoCopy (w i) (w j)) ⬝ᵥ (prodTestOp n d *ᵥ twoCopy (w j) (w i)))) := by
    have hpow : (1 : ℂ) / (2 ^ (n + 1) : ℂ) = (1 / 2 : ℂ) * ((1 : ℂ) / (2 ^ n : ℂ)) := by
      rw [pow_succ']; ring
    have hlhs : star (twoCopy ψ ψ) ⬝ᵥ (prodTestOp (n + 1) d *ᵥ twoCopy ψ ψ) =
        (1 / 2 : ℂ) * ((1 : ℂ) / (2 ^ n : ℂ)) *
          ((∑ S' : Finset (Fin n), ∑ i : Fin d, ∑ j : Fin d,
              star (twoCopy (w i) (w j)) ⬝ᵥ (swapSubsetMatrix d S' *ᵥ twoCopy (w j) (w i))) +
           (∑ S' : Finset (Fin n), ∑ i : Fin d, ∑ j : Fin d,
              star (twoCopy (w i) (w j)) ⬝ᵥ (swapSubsetMatrix d S' *ᵥ twoCopy (w i) (w j)))) := by
      unfold prodTestOp
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
      rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [e, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte]
      simp_rw [head_dot_not_mem ψ U hUU, head_dot_mem ψ U hUU, hpow]
      rfl
    rw [hlhs]
    have hsw : ∀ F : Finset (Fin n) → Fin d → Fin d → ℂ,
        (∑ S' : Finset (Fin n), ∑ i : Fin d, ∑ j : Fin d, F S' i j) =
        ∑ i : Fin d, ∑ j : Fin d, ∑ S' : Finset (Fin n), F S' i j := fun F => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [hsw (fun S' i j => star (twoCopy (w i) (w j)) ⬝ᵥ (swapSubsetMatrix d S' *ᵥ twoCopy (w j) (w i))),
      hsw (fun S' i j => star (twoCopy (w i) (w j)) ⬝ᵥ (swapSubsetMatrix d S' *ᵥ twoCopy (w i) (w j))),
      add_comm, ← Finset.sum_add_distrib, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold prodTestOp
    simp_rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
  unfold productTestAcceptPure
  rw [hmain, Complex.mul_re]
  have hr : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  have hi : (1 / 2 : ℂ).im = 0 := by norm_num
  rw [hr, hi, zero_mul, sub_zero, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => Complex.add_re _ _

/-- Off-diagonal symmetric bound on `(w i ⊗ w j + w j ⊗ w i)`. -/
private theorem prodTest_head_offdiag_bound {n d : Nat} (w : Fin d → PureState n d)
    (lam : Fin d → ℝ) (totalNormSq : ℝ)
    (h1 : ∀ i j, i ≠ j → stateInner (w i) (w j) = 0)
    (h2 : ∀ i, stateNormSq (w i) = lam i)
    (hsum_lam : ∑ i : Fin d, lam i = totalNormSq) :
    (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
      (if i = j then 0 else
        (star (twoCopy (w i) (w j)) ⬝ᵥ (prodTestOp n d *ᵥ twoCopy (w i) (w j))).re +
        (star (twoCopy (w i) (w j)) ⬝ᵥ (prodTestOp n d *ᵥ twoCopy (w j) (w i))).re) ≤
    (1 / 2 : ℝ) * (totalNormSq ^ 2 - ∑ i : Fin d, (lam i) ^ 2) := by
  have hquad_exp : ∀ i j : Fin d,
      (star (twoCopy (w i) (w j) + twoCopy (w j) (w i)) ⬝ᵥ
        (prodTestOp n d *ᵥ (twoCopy (w i) (w j) + twoCopy (w j) (w i)))).re =
      (star (twoCopy (w i) (w j)) ⬝ᵥ (prodTestOp n d *ᵥ twoCopy (w i) (w j))).re +
      (star (twoCopy (w i) (w j)) ⬝ᵥ (prodTestOp n d *ᵥ twoCopy (w j) (w i))).re +
      (star (twoCopy (w j) (w i)) ⬝ᵥ (prodTestOp n d *ᵥ twoCopy (w i) (w j))).re +
      (star (twoCopy (w j) (w i)) ⬝ᵥ (prodTestOp n d *ᵥ twoCopy (w j) (w i))).re := by
    intro i j
    simp only [Matrix.mulVec_add, star_add, dotProduct_add, add_dotProduct, Complex.add_re]
    ring
  have hswap : ∀ f : Fin d → Fin d → ℝ,
      (∑ i : Fin d, ∑ j : Fin d, if i = j then (0 : ℝ) else f j i) =
      ∑ i : Fin d, ∑ j : Fin d, if i = j then (0 : ℝ) else f i j := by
    intro f
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases hij : j = i <;> simp [hij, eq_comm]
  have hsymm_off :
      ∑ i : Fin d, ∑ j : Fin d,
        (if i = j then (0 : ℝ) else
          (star (twoCopy (w i) (w j)) ⬝ᵥ (prodTestOp n d *ᵥ twoCopy (w i) (w j))).re +
          (star (twoCopy (w i) (w j)) ⬝ᵥ (prodTestOp n d *ᵥ twoCopy (w j) (w i))).re) =
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        (if i = j then (0 : ℝ) else
          (star (twoCopy (w i) (w j) + twoCopy (w j) (w i)) ⬝ᵥ
            (prodTestOp n d *ᵥ (twoCopy (w i) (w j) + twoCopy (w j) (w i)))).re) := by
    simp_rw [hquad_exp]
    let g : Fin d → Fin d → ℝ := fun i j =>
      (star (twoCopy (w i) (w j)) ⬝ᵥ (prodTestOp n d *ᵥ twoCopy (w i) (w j))).re +
      (star (twoCopy (w i) (w j)) ⬝ᵥ (prodTestOp n d *ᵥ twoCopy (w j) (w i))).re
    have hsplit : (∑ i : Fin d, ∑ j : Fin d, if i = j then (0 : ℝ) else
        ((star (twoCopy (w i) (w j)) ⬝ᵥ (prodTestOp n d *ᵥ twoCopy (w i) (w j))).re +
        (star (twoCopy (w i) (w j)) ⬝ᵥ (prodTestOp n d *ᵥ twoCopy (w j) (w i))).re +
        (star (twoCopy (w j) (w i)) ⬝ᵥ (prodTestOp n d *ᵥ twoCopy (w i) (w j))).re +
        (star (twoCopy (w j) (w i)) ⬝ᵥ (prodTestOp n d *ᵥ twoCopy (w j) (w i))).re)) =
        (∑ i : Fin d, ∑ j : Fin d, if i = j then (0 : ℝ) else g i j) +
        (∑ i : Fin d, ∑ j : Fin d, if i = j then (0 : ℝ) else g j i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [g]; split_ifs <;> ring
    rw [hsplit, hswap g]
    dsimp [g]
    ring
  have hnorm_orth : ∀ i j : Fin d, i ≠ j →
      stateNormSq (twoCopy (w i) (w j) + twoCopy (w j) (w i)) = 2 * (lam i * lam j) := by
    intro i j hij
    have hinner_two : ∀ a b c e : PureState n d,
        stateInner (twoCopy a b) (twoCopy c e) = stateInner a c * stateInner b e := by
      intro a b c e
      unfold stateInner twoCopy
      rw [Fintype.sum_prod_type]
      simp_rw [map_mul]
      have h1 : ∀ x : Fin n → Fin d,
          (∑ y : Fin n → Fin d, (starRingEnd ℂ (a x) * c x) * (starRingEnd ℂ (b y) * e y)) =
          (starRingEnd ℂ (a x) * c x) * ∑ y : Fin n → Fin d, starRingEnd ℂ (b y) * e y :=
        fun x => (Finset.mul_sum _ _ _).symm
      have hpt : ∀ x y : Fin n → Fin d,
          (starRingEnd ℂ (a x) * starRingEnd ℂ (b y)) * (c x * e y) =
          (starRingEnd ℂ (a x) * c x) * (starRingEnd ℂ (b y) * e y) := fun x y => by ring
      simp_rw [hpt, h1, ← Finset.sum_mul]
    rw [← stateInner_self_re]
    have hexp_n : stateInner (twoCopy (w i) (w j) + twoCopy (w j) (w i))
        (twoCopy (w i) (w j) + twoCopy (w j) (w i)) =
        stateInner (twoCopy (w i) (w j)) (twoCopy (w i) (w j)) +
        stateInner (twoCopy (w i) (w j)) (twoCopy (w j) (w i)) +
        stateInner (twoCopy (w j) (w i)) (twoCopy (w i) (w j)) +
        stateInner (twoCopy (w j) (w i)) (twoCopy (w j) (w i)) := by
      unfold stateInner
      simp only [Pi.add_apply, map_add]
      simp_rw [add_mul, mul_add, Finset.sum_add_distrib]
      ring
    have hcross0 : stateInner (twoCopy (w i) (w j)) (twoCopy (w j) (w i)) = 0 := by
      rw [hinner_two, h1 i j hij, zero_mul]
    have hcross0' : stateInner (twoCopy (w j) (w i)) (twoCopy (w i) (w j)) = 0 := by
      rw [hinner_two, h1 j i hij.symm, zero_mul]
    have h1norm : (stateInner (twoCopy (w i) (w j)) (twoCopy (w i) (w j))).re = lam i * lam j := by
      rw [hinner_two, stateInner_self, stateInner_self, h2 i, h2 j,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have h2norm : (stateInner (twoCopy (w j) (w i)) (twoCopy (w j) (w i))).re = lam j * lam i := by
      rw [hinner_two, stateInner_self, stateInner_self, h2 j, h2 i,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hexp_n, hcross0, hcross0', add_zero, add_zero, Complex.add_re, h1norm, h2norm]
    ring
  have hle_off : ∑ i : Fin d, ∑ j : Fin d,
      (if i = j then (0 : ℝ) else
        (star (twoCopy (w i) (w j) + twoCopy (w j) (w i)) ⬝ᵥ
          (prodTestOp n d *ᵥ (twoCopy (w i) (w j) + twoCopy (w j) (w i)))).re) ≤
      ∑ i : Fin d, ∑ j : Fin d, if i = j then (0 : ℝ) else 2 * (lam i * lam j) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      exact le_trans (prodTestOp_quad_bounds _).2 (le_of_eq (hnorm_orth i j hij))
  have hsum_lam_sq : (∑ i : Fin d, ∑ j : Fin d, if i = j then (0 : ℝ) else 2 * (lam i * lam j)) =
      2 * (totalNormSq ^ 2 - ∑ i : Fin d, (lam i) ^ 2) := by
    have hall : (∑ i : Fin d, ∑ j : Fin d, lam i * lam j) = totalNormSq ^ 2 := by
      simp_rw [← Finset.mul_sum, hsum_lam, ← Finset.sum_mul, hsum_lam, sq]
    have hdiag_only : (∑ i : Fin d, ∑ j : Fin d, if i = j then lam i * lam j else 0) =
        ∑ i : Fin d, (lam i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_; simp [sq]
    have hsplit2 : (∑ i : Fin d, ∑ j : Fin d, if i = j then (0 : ℝ) else lam i * lam j) +
        (∑ i : Fin d, ∑ j : Fin d, if i = j then lam i * lam j else 0) =
        ∑ i : Fin d, ∑ j : Fin d, lam i * lam j := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    have heq_two : (∑ i : Fin d, ∑ j : Fin d, if i = j then (0 : ℝ) else 2 * (lam i * lam j)) =
        2 * ∑ i : Fin d, ∑ j : Fin d, if i = j then (0 : ℝ) else lam i * lam j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [heq_two]
    linarith
  rw [hsymm_off]
  linarith

/-- Helper: decompose `productTestAcceptPure` on `n + 1` registers using `headReducedDensity`'s
orthonormal eigenbasis. -/
private theorem prodTest_head_split {n d : Nat} (ψ : PureState (n + 1) d)
    (U : Matrix (Fin d) (Fin d) ℂ) (lam : Fin d → ℝ)
    (_hU : Uᴴ * U = 1) (hUU : U * Uᴴ = 1)
    (hdiag : Uᴴ * headReducedDensity ψ * U = Matrix.diagonal (fun i => (lam i : ℂ))) :
    let w : Fin d → PureState n d := fun i y => ∑ a : Fin d, starRingEnd ℂ (U a i) * ψ (Fin.cons a y)
    (∀ i j, i ≠ j → stateInner (w i) (w j) = 0) ∧
    (∀ i, stateNormSq (w i) = lam i) ∧
    productTestAcceptPure ψ ≤
      ∑ i : Fin d, (lam i) ^ 2 *
        (if 0 < stateNormSq (w i) then
          productTestAcceptPure (fun y => ((1 / Real.sqrt (stateNormSq (w i)) : ℝ) : ℂ) • w i y)
        else 0) +
      (1 / 2 : ℝ) * (stateNormSq ψ ^ 2 - ∑ i : Fin d, (lam i) ^ 2) := by
  intro w
  obtain ⟨h1, h2⟩ := head_w_orth ψ U lam hdiag
  have hsum_lam : ∑ i : Fin d, lam i = stateNormSq ψ := by
    have htr : (Uᴴ * headReducedDensity ψ * U).trace = (headReducedDensity ψ).trace := by
      rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
    rw [hdiag, Matrix.trace_diagonal, headReducedDensity_trace] at htr
    have hre := congrArg Complex.re htr
    simpa [Complex.re_sum] using hre
  have hprod_split := prodTest_head_eq ψ U hUU
  change productTestAcceptPure ψ = _ at hprod_split
  have hdiag_term : ∀ i : Fin d,
      (star (twoCopy (w i) (w i)) ⬝ᵥ (prodTestOp n d *ᵥ twoCopy (w i) (w i))).re =
        (lam i) ^ 2 *
          (if 0 < stateNormSq (w i) then
            productTestAcceptPure (fun y => ((1 / Real.sqrt (stateNormSq (w i)) : ℝ) : ℂ) • w i y)
          else 0) := by
    intro i
    by_cases hpos : 0 < stateNormSq (w i)
    · simp only [hpos, ↓reduceIte]
      rw [← h2 i]
      let c := (1 / Real.sqrt (stateNormSq (w i)) : ℝ)
      let η : PureState n d := fun y => (c : ℂ) • w i y
      have htwo : twoCopy (w i) (w i) = (((stateNormSq (w i) : ℝ) : ℂ)) • twoCopy η η := by
        ext ⟨y₁, y₂⟩
        simp only [twoCopy, η, Pi.smul_apply, smul_eq_mul]
        have hc : (c : ℂ) * (c : ℂ) * (stateNormSq (w i) : ℂ) = 1 := by
          have hcr : c * c * stateNormSq (w i) = 1 := by
            dsimp [c]
            rw [one_div_mul_one_div, ← Real.sqrt_mul hpos.le, Real.sqrt_mul_self hpos.le,
              one_div_mul_cancel hpos.ne']
          exact_mod_cast hcr
        calc w i y₁ * w i y₂
            = ((c : ℂ) * (c : ℂ) * (stateNormSq (w i) : ℂ)) * (w i y₁ * w i y₂) := by
              rw [hc, one_mul]
          _ = (stateNormSq (w i) : ℂ) * (((c : ℂ) * w i y₁) * ((c : ℂ) * w i y₂)) := by ring
      rw [htwo, star_smul, Matrix.mulVec_smul, smul_dotProduct]
      simp only [dotProduct_smul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
      unfold productTestAcceptPure
      have h1' : (stateNormSq (w i) : ℂ) * ((stateNormSq (w i) : ℂ) *
          (star (twoCopy η η) ⬝ᵥ prodTestOp n d *ᵥ twoCopy η η)) =
          (((stateNormSq (w i) ^ 2 : ℝ) : ℂ)) *
            (star (twoCopy η η) ⬝ᵥ prodTestOp n d *ᵥ twoCopy η η) := by
        push_cast; ring
      rw [h1', Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      dsimp only [η, c]
      simp only [smul_eq_mul]
      rfl
    · simp only [hpos, ↓reduceIte]
      have h0 : stateNormSq (w i) = 0 := le_antisymm (not_lt.mp hpos) (stateNormSq_nonneg _)
      have hw0 : w i = 0 := by
        ext y
        have hle : Complex.normSq (w i y) ≤ stateNormSq (w i) :=
          Finset.single_le_sum (fun z _ => Complex.normSq_nonneg _) (Finset.mem_univ y)
        rw [h0] at hle
        exact Complex.normSq_eq_zero.mp (le_antisymm hle (Complex.normSq_nonneg _))
      have htwo0 : twoCopy (w i) (w i) = 0 := by ext p; simp [twoCopy, hw0]
      simp [htwo0]
  have hoff_sum := prodTest_head_offdiag_bound w lam (stateNormSq ψ) h1 h2 hsum_lam
  have hdiag_split :
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        ((star (twoCopy (w i) (w j)) ⬝ᵥ (prodTestOp n d *ᵥ twoCopy (w i) (w j))).re +
         (star (twoCopy (w i) (w j)) ⬝ᵥ (prodTestOp n d *ᵥ twoCopy (w j) (w i))).re) =
      (∑ i : Fin d, (star (twoCopy (w i) (w i)) ⬝ᵥ (prodTestOp n d *ᵥ twoCopy (w i) (w i))).re) +
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        (if i = j then 0 else
          (star (twoCopy (w i) (w j)) ⬝ᵥ (prodTestOp n d *ᵥ twoCopy (w i) (w j))).re +
          (star (twoCopy (w i) (w j)) ⬝ᵥ (prodTestOp n d *ᵥ twoCopy (w j) (w i))).re) := by
    have hdiag_i : (∑ i : Fin d, ∑ j : Fin d,
        if i = j then
          (star (twoCopy (w i) (w j)) ⬝ᵥ (prodTestOp n d *ᵥ twoCopy (w i) (w j))).re +
          (star (twoCopy (w i) (w j)) ⬝ᵥ (prodTestOp n d *ᵥ twoCopy (w j) (w i))).re
        else 0) =
        2 * ∑ i : Fin d, (star (twoCopy (w i) (w i)) ⬝ᵥ (prodTestOp n d *ᵥ twoCopy (w i) (w i))).re := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [two_mul]
    have hsum_split : (∑ i : Fin d, ∑ j : Fin d,
        ((star (twoCopy (w i) (w j)) ⬝ᵥ (prodTestOp n d *ᵥ twoCopy (w i) (w j))).re +
         (star (twoCopy (w i) (w j)) ⬝ᵥ (prodTestOp n d *ᵥ twoCopy (w j) (w i))).re)) =
        (∑ i : Fin d, ∑ j : Fin d,
          if i = j then
            (star (twoCopy (w i) (w j)) ⬝ᵥ (prodTestOp n d *ᵥ twoCopy (w i) (w j))).re +
            (star (twoCopy (w i) (w j)) ⬝ᵥ (prodTestOp n d *ᵥ twoCopy (w j) (w i))).re
          else 0) +
        (∑ i : Fin d, ∑ j : Fin d,
          if i = j then 0 else
            (star (twoCopy (w i) (w j)) ⬝ᵥ (prodTestOp n d *ᵥ twoCopy (w i) (w j))).re +
            (star (twoCopy (w i) (w j)) ⬝ᵥ (prodTestOp n d *ᵥ twoCopy (w j) (w i))).re) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hsum_split, hdiag_i]
    ring
  refine ⟨h1, h2, ?_⟩
  rw [hprod_split, hdiag_split]
  simp_rw [hdiag_term]
  linarith

/-- Dominant conditional tail state overlap bound `p0 * prodOverlap η₀ ≤ prodOverlap ψ`. -/
private theorem prodOverlap_head_dom_le {n d : Nat} (hd : 1 ≤ d) (ψ : PureState (n + 2) d)
    (hψ : IsUnitState ψ) (U : Matrix (Fin d) (Fin d) ℂ) (hU : Uᴴ * U = 1) (i₀ : Fin d)
    (p0 : ℝ) (hp0_pos : 0 < p0) (w : Fin d → PureState (n + 1) d)
    (hw_def : w i₀ = fun y => ∑ a : Fin d, starRingEnd ℂ (U a i₀) * ψ (Fin.cons a y))
    (hw_norm : stateNormSq (w i₀) = p0) :
    let η₀ : PureState (n + 1) d := fun y => ((1 / Real.sqrt (stateNormSq (w i₀)) : ℝ) : ℂ) • w i₀ y
    IsUnitState η₀ → p0 * prodOverlap η₀ ≤ prodOverlap ψ := by
  intro η₀ hη₀
  have hp0_nn : 0 ≤ p0 := hp0_pos.le
  by_cases h0 : prodOverlap η₀ = 0
  · rw [h0, mul_zero]; exact prodOverlap_nonneg hd hψ
  · obtain ⟨u, hu⟩ := exists_unitProdTuple (m := n + 1) hd
    have hle_sup : ∀ r ∈ { r : ℝ | ∃ v : Fin (n + 1) → (Fin d → ℂ),
        IsUnitProdTuple v ∧ r = stateOverlap η₀ (mkProdState v) },
        p0 * r ≤ prodOverlap ψ := by
      rintro r ⟨v, hv, rfl⟩
      let u0 : Fin d → ℂ := fun a => U a i₀
      have hu0 : IsUnitState u0 := by
        unfold IsUnitState stateNormSq u0
        have hcol : (Uᴴ * U) i₀ i₀ = 1 := by rw [hU]; simp
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def] at hcol
        have hre := congrArg Complex.re hcol
        have hsum_re : (∑ x : Fin d, starRingEnd ℂ (U x i₀) * U x i₀).re =
            ∑ x : Fin d, Complex.normSq (U x i₀) := by
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
        rw [hsum_re] at hre
        simpa using hre
      let v' : Fin (n + 2) → (Fin d → ℂ) := Fin.cons u0 v
      have hv' : IsUnitProdTuple v' := fun j => Fin.cases hu0 hv j
      have hinner_eq : stateInner (mkProdState v') ψ =
          (Real.sqrt p0 : ℂ) * stateInner (mkProdState v) η₀ := by
        unfold stateInner mkProdState η₀
        rw [← (headTailEquiv (n + 1) d).symm.sum_comp, Fintype.sum_prod_type]
        have hsymm : ∀ a y, (headTailEquiv (n + 1) d).symm (a, y) = Fin.cons a y := fun _ _ => rfl
        simp_rw [hsymm]
        have hstep1 : ∑ a : Fin d, ∑ y : Fin (n + 1) → Fin d,
              starRingEnd ℂ (∏ j : Fin (n + 2), v' j ((Fin.cons a y : Fin (n + 2) → Fin d) j)) *
                ψ (Fin.cons a y) =
            ∑ y : Fin (n + 1) → Fin d,
              (∏ j : Fin (n + 1), starRingEnd ℂ (v j (y j))) * w i₀ y := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hw_def]
          dsimp only
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Fin.prod_univ_succ, map_mul, map_prod]
          simp only [v', Fin.cons_zero, Fin.cons_succ, u0]
          ring
        rw [hstep1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [map_prod, smul_eq_mul, hw_norm]
        have hs : (Real.sqrt p0 : ℂ) * ((1 / Real.sqrt p0 : ℝ) : ℂ) = 1 := by
          have hsr : Real.sqrt p0 * (1 / Real.sqrt p0) = 1 :=
            mul_one_div_cancel (Real.sqrt_pos.mpr hp0_pos).ne'
          exact_mod_cast hsr
        calc (∏ j : Fin (n + 1), starRingEnd ℂ (v j (y j))) * w i₀ y
            = ((Real.sqrt p0 : ℂ) * ((1 / Real.sqrt p0 : ℝ) : ℂ)) *
                ((∏ j : Fin (n + 1), starRingEnd ℂ (v j (y j))) * w i₀ y) := by
              rw [hs, one_mul]
          _ = (Real.sqrt p0 : ℂ) *
                ((∏ j : Fin (n + 1), starRingEnd ℂ (v j (y j))) *
                (((1 / Real.sqrt p0 : ℝ) : ℂ) * w i₀ y)) := by ring
      have hov_eq : p0 * stateOverlap η₀ (mkProdState v) = stateOverlap ψ (mkProdState v') := by
        rw [stateOverlap_comm ψ _, stateOverlap_comm η₀ _]
        unfold stateOverlap
        rw [hinner_eq, Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt hp0_nn]
      rw [hov_eq]
      exact stateOverlap_mkProdState_le_prodOverlap hψ hv'
    have hne : { r : ℝ | ∃ v : Fin (n + 1) → (Fin d → ℂ),
        IsUnitProdTuple v ∧ r = stateOverlap η₀ (mkProdState v) }.Nonempty :=
      ⟨stateOverlap η₀ (mkProdState u), u, hu, rfl⟩
    have hsSup : prodOverlap η₀ ≤ prodOverlap ψ / p0 := by
      apply csSup_le hne
      intro r hr
      exact (le_div_iff₀ hp0_pos).mpr (by rw [mul_comm]; exact hle_sup r hr)
    have hmul := (le_div_iff₀ hp0_pos).mp hsSup
    rwa [mul_comm] at hmul

private theorem tail_sq_sum_le {d : Nat} (lam : Fin d → ℝ) (i₀ : Fin d)
    (hnn : ∀ i, 0 ≤ lam i) (hsum : ∑ i : Fin d, lam i = 1) :
    (∑ i : Fin d, if i = i₀ then (0 : ℝ) else (lam i) ^ 2) ≤ (1 - lam i₀) ^ 2 := by
  have htail_sum : (∑ i : Fin d, if i = i₀ then (0 : ℝ) else lam i) = 1 - lam i₀ := by
    have h1 : (∑ i : Fin d, if i = i₀ then (0 : ℝ) else lam i) + lam i₀ = ∑ i : Fin d, lam i := by
      have hsplit : (∑ i : Fin d, lam i) =
          (∑ i : Fin d, if i = i₀ then lam i else 0) +
          (∑ i : Fin d, if i = i₀ then (0 : ℝ) else lam i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      rw [hsplit]
      simp [add_comm]
    linarith
  have hsq_le : ∀ i : Fin d,
      (if i = i₀ then (0 : ℝ) else (lam i) ^ 2) ≤
        (1 - lam i₀) * (if i = i₀ then (0 : ℝ) else lam i) := by
    intro i
    by_cases hi : i = i₀
    · simp [hi]
    · simp only [hi, ↓reduceIte]
      have hle : lam i ≤ 1 - lam i₀ := by
        have hmem : lam i ≤ ∑ j : Fin d, if j = i₀ then (0 : ℝ) else lam j := by
          have := Finset.single_le_sum (f := fun j => if j = i₀ then (0 : ℝ) else lam j)
            (fun j _ => by split_ifs; exact le_refl _; exact hnn j) (Finset.mem_univ i)
          simpa [hi] using this
        linarith
      rw [sq]
      exact mul_le_mul_of_nonneg_right hle (hnn i)
  calc (∑ i : Fin d, if i = i₀ then (0 : ℝ) else (lam i) ^ 2)
      ≤ ∑ i : Fin d, (1 - lam i₀) * (if i = i₀ then (0 : ℝ) else lam i) :=
        Finset.sum_le_sum fun i _ => hsq_le i
    _ = (1 - lam i₀) * ∑ i : Fin d, if i = i₀ then (0 : ℝ) else lam i :=
        (Finset.mul_sum _ _ _).symm
    _ = (1 - lam i₀) ^ 2 := by rw [htail_sum, sq]

/-- **Harrow–Montanaro Pure-State Product Test Soundness (Sharp `1/4` Constant):**
For every `m ≥ 1`, `d ≥ 1`, and unit pure state `ψ : PureState m d`,
`productTestAcceptPure ψ ≤ 1 - (1 / 4) * (1 - prodOverlap ψ)`. -/
theorem harrow_montanaro_pure_soundness_quarter :
    ∀ (m d : Nat), 1 ≤ m → 1 ≤ d → ∀ (ψ : PureState m d), IsUnitState ψ →
      productTestAcceptPure ψ ≤ 1 - (1 / 4 : ℝ) * (1 - prodOverlap ψ)
  | 0, _, hm, _, _, _ => by omega
  | 1, d, _, hd, ψ, hψ => by
      have hle1 : productTestAcceptPure ψ ≤ 1 := by
        unfold productTestAcceptPure
        have hb := (prodTestOp_quad_bounds (twoCopy ψ ψ)).2
        have hnorm : stateNormSq (twoCopy ψ ψ) = 1 := by
          unfold stateNormSq twoCopy
          simp_rw [Complex.normSq_mul]
          rw [Fintype.sum_prod_type]
          have hfac : (∑ x : Fin 1 → Fin d, ∑ y : Fin 1 → Fin d,
              Complex.normSq (ψ x) * Complex.normSq (ψ y)) =
              stateNormSq ψ * stateNormSq ψ := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
            rfl
          rw [hfac, hψ, mul_one]
        linarith
      let v0 : Fin 1 → (Fin d → ℂ) := fun _ a => ψ (fun _ => a)
      have hv0 : IsUnitProdTuple v0 := by
        intro j
        fin_cases j
        unfold IsUnitState stateNormSq v0
        let e : Fin d ≃ (Fin 1 → Fin d) :=
          { toFun := fun a _ => a
            invFun := fun x => x 0
            left_inv := fun _ => rfl
            right_inv := fun x => by ext i; fin_cases i; rfl }
        have heq : (∑ a : Fin d, Complex.normSq (ψ fun _ => a)) = stateNormSq ψ :=
          e.sum_comp (fun x => Complex.normSq (ψ x))
        rw [heq, hψ]
      have hmk : mkProdState v0 = ψ := by
        ext x
        simp only [mkProdState, v0, Fin.prod_univ_one]
        congr 1; ext i; fin_cases i; rfl
      have hov1 : prodOverlap ψ = 1 := by
        apply le_antisymm (prodOverlap_le_one hd hψ)
        have hle := stateOverlap_mkProdState_le_prodOverlap hψ hv0
        rw [hmk] at hle
        have hself : stateOverlap ψ ψ = 1 := by
          unfold stateOverlap
          rw [stateInner_self, Complex.normSq_ofReal, hψ, mul_one]
        linarith
      rw [hov1]
      linarith
  | n + 2, d, _, hd, ψ, hψ => by
      let ρ₀ := headReducedDensity ψ
      have hH : ρ₀.IsHermitian := (headReducedDensity_posSemidef ψ).isHermitian
      let U : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
      let lam : Fin d → ℝ := hH.eigenvalues
      have hU : Uᴴ * U = 1 := by
        simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
      have hUU : U * Uᴴ = 1 := by
        simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
      have hdiag : Uᴴ * ρ₀ * U = Matrix.diagonal (fun i => (lam i : ℂ)) := by
        have h := hH.conjStarAlgAut_star_eigenvectorUnitary
        rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at h
        ext i j
        have hij := congrFun (congrFun h i) j
        simpa [U, lam, Matrix.diagonal_apply] using hij
      have hlam_nn : ∀ i : Fin d, 0 ≤ lam i := fun i =>
        (headReducedDensity_posSemidef ψ).eigenvalues_nonneg i
      obtain ⟨h_orth, h_norm, h_bound⟩ := prodTest_head_split ψ U lam hU hUU hdiag
      let w : Fin d → PureState (n + 1) d :=
        fun i y => ∑ a : Fin d, starRingEnd ℂ (U a i) * ψ (Fin.cons a y)
      have hsum_lam : ∑ i : Fin d, lam i = 1 := by
        have htr : (Uᴴ * ρ₀ * U).trace = ρ₀.trace := by
          rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
        rw [hdiag, Matrix.trace_diagonal] at htr
        have htr0 : ρ₀.trace = 1 := by
          dsimp [ρ₀]; rw [headReducedDensity_trace, hψ, Complex.ofReal_one]
        rw [htr0] at htr
        have hre := congrArg Complex.re htr
        simpa [Complex.re_sum] using hre
      have hlam_le_one : ∀ i : Fin d, lam i ≤ 1 := fun i => by
        have h := Finset.single_le_sum (fun j _ => hlam_nn j) (Finset.mem_univ i)
        linarith
      obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ lam ⟨⟨0, hd⟩, Finset.mem_univ _⟩
      let p0 := lam i₀
      have hp0_nn : 0 ≤ p0 := hlam_nn i₀
      have hp0_le1 : p0 ≤ 1 := hlam_le_one i₀
      have hnorm_bound : ∀ i : Fin d,
          (if 0 < stateNormSq (w i) then
            productTestAcceptPure (fun y => ((1 / Real.sqrt (stateNormSq (w i)) : ℝ) : ℂ) • w i y)
          else 0) ≤ 1 := by
        intro i
        by_cases hpos : 0 < stateNormSq (w i)
        · simp only [hpos, ↓reduceIte]
          let η : PureState (n + 1) d :=
            fun y => ((1 / Real.sqrt (stateNormSq (w i)) : ℝ) : ℂ) • w i y
          have hη : IsUnitState η := by
            unfold IsUnitState stateNormSq η
            have hpt : ∀ y : Fin (n + 1) → Fin d,
                Complex.normSq (((1 / Real.sqrt (stateNormSq (w i)) : ℝ) : ℂ) • w i y) =
                  (1 / stateNormSq (w i)) * Complex.normSq (w i y) := by
              intro y
              rw [smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal]
              have hs : Real.sqrt (stateNormSq (w i)) ^ 2 = stateNormSq (w i) :=
                Real.sq_sqrt hpos.le
              have hdiv : (1 / Real.sqrt (stateNormSq (w i))) * (1 / Real.sqrt (stateNormSq (w i))) =
                  1 / stateNormSq (w i) := by
                rw [one_div_mul_one_div, ← sq, hs]
              rw [hdiv]
            simp_rw [hpt, ← Finset.mul_sum]
            change (1 / stateNormSq (w i)) * stateNormSq (w i) = 1
            exact one_div_mul_cancel hpos.ne'
          have h2 : stateNormSq (twoCopy η η) = 1 := by
            unfold stateNormSq twoCopy
            simp_rw [Complex.normSq_mul]
            rw [Fintype.sum_prod_type]
            have hfac : (∑ x : Fin (n + 1) → Fin d, ∑ y : Fin (n + 1) → Fin d,
                Complex.normSq (η x) * Complex.normSq (η y)) =
                stateNormSq η * stateNormSq η := by
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
              rfl
            rw [hfac, hη, mul_one]
          exact le_trans (prodTestOp_quad_bounds (twoCopy η η)).2 (le_of_eq h2)
        · simp only [hpos, ↓reduceIte]; norm_num
      rw [hψ, one_pow] at h_bound
      by_cases hp0_half : p0 ≤ 1 / 2
      · have hsq_sum_le : ∑ i : Fin d, (lam i) ^ 2 ≤ p0 := by
          calc ∑ i : Fin d, (lam i) ^ 2
              = ∑ i : Fin d, lam i * lam i := by refine Finset.sum_congr rfl fun i _ => sq (lam i)
            _ ≤ ∑ i : Fin d, p0 * lam i := by
                refine Finset.sum_le_sum fun i _ =>
                  mul_le_mul_of_nonneg_right (hi₀_max i (Finset.mem_univ i)) (hlam_nn i)
            _ = p0 * ∑ i : Fin d, lam i := (Finset.mul_sum _ _ _).symm
            _ = p0 := by rw [hsum_lam, mul_one]
        have hstep1 : ∑ i : Fin d, (lam i) ^ 2 *
            (if 0 < stateNormSq (w i) then
              productTestAcceptPure (fun y => ((1 / Real.sqrt (stateNormSq (w i)) : ℝ) : ℂ) • w i y)
            else 0) ≤ ∑ i : Fin d, (lam i) ^ 2 :=
          Finset.sum_le_sum fun i _ =>
            mul_le_of_le_one_right (sq_nonneg _) (hnorm_bound i)
        have h34 : productTestAcceptPure ψ ≤ 3 / 4 := by linarith
        have hov_nn : 0 ≤ prodOverlap ψ := prodOverlap_nonneg hd hψ
        have hov_le : prodOverlap ψ ≤ 1 := prodOverlap_le_one hd hψ
        linarith
      · have hp0_gt_half : 1 / 2 < p0 := lt_of_not_ge hp0_half
        have hp0_pos : 0 < p0 := by linarith
        have hwi_pos : 0 < stateNormSq (w i₀) := by rw [h_norm i₀]; exact hp0_pos
        let η₀ : PureState (n + 1) d :=
          fun y => ((1 / Real.sqrt (stateNormSq (w i₀)) : ℝ) : ℂ) • w i₀ y
        have hη₀ : IsUnitState η₀ := by
          unfold IsUnitState stateNormSq η₀
          have hpt : ∀ y : Fin (n + 1) → Fin d,
              Complex.normSq (((1 / Real.sqrt (stateNormSq (w i₀)) : ℝ) : ℂ) • w i₀ y) =
                (1 / stateNormSq (w i₀)) * Complex.normSq (w i₀ y) := by
            intro y
            rw [smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal]
            have hs : Real.sqrt (stateNormSq (w i₀)) ^ 2 = stateNormSq (w i₀) :=
              Real.sq_sqrt hwi_pos.le
            have hdiv : (1 / Real.sqrt (stateNormSq (w i₀))) * (1 / Real.sqrt (stateNormSq (w i₀))) =
                1 / stateNormSq (w i₀) := by
              rw [one_div_mul_one_div, ← sq, hs]
            rw [hdiv]
          simp_rw [hpt, ← Finset.mul_sum]
          change (1 / stateNormSq (w i₀)) * stateNormSq (w i₀) = 1
          exact one_div_mul_cancel hwi_pos.ne'
        have ih_η₀ := harrow_montanaro_pure_soundness_quarter (n + 1) d (by omega) hd η₀ hη₀
        have hov_link : p0 * prodOverlap η₀ ≤ prodOverlap ψ :=
          prodOverlap_head_dom_le hd ψ hψ U hU i₀ p0 hp0_pos w rfl (h_norm i₀) hη₀
        have htail_sq : (∑ i : Fin d, if i = i₀ then (0 : ℝ) else (lam i) ^ 2) ≤ (1 - p0) ^ 2 :=
          tail_sq_sum_le lam i₀ hlam_nn hsum_lam
        have hsum_split_sq : (∑ i : Fin d, (lam i) ^ 2) =
            p0 ^ 2 + ∑ i : Fin d, if i = i₀ then (0 : ℝ) else (lam i) ^ 2 := by
          have h1 : (∑ i : Fin d, if i = i₀ then (lam i) ^ 2 else 0) = p0 ^ 2 := by simp [p0]
          rw [← h1, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> ring
        have hmain_le :
            ∑ i : Fin d, (lam i) ^ 2 *
              (if 0 < stateNormSq (w i) then
                productTestAcceptPure (fun y => ((1 / Real.sqrt (stateNormSq (w i)) : ℝ) : ℂ) • w i y)
              else 0) +
            (1 / 2 : ℝ) * (1 - ∑ i : Fin d, (lam i) ^ 2) ≤
            p0 ^ 2 * productTestAcceptPure η₀ + (1 / 2 : ℝ) * (1 - p0 ^ 2) +
              (1 / 2 : ℝ) * (1 - p0) ^ 2 := by
          have hterm_le :
              ∑ i : Fin d, (lam i) ^ 2 *
                (if 0 < stateNormSq (w i) then
                  productTestAcceptPure (fun y => ((1 / Real.sqrt (stateNormSq (w i)) : ℝ) : ℂ) • w i y)
                else 0) ≤
              p0 ^ 2 * productTestAcceptPure η₀ +
                ∑ i : Fin d, if i = i₀ then (0 : ℝ) else (lam i) ^ 2 := by
            have h0_eq : (lam i₀) ^ 2 *
                (if 0 < stateNormSq (w i₀) then
                  productTestAcceptPure (fun y => ((1 / Real.sqrt (stateNormSq (w i₀)) : ℝ) : ℂ) • w i₀ y)
                else 0) = p0 ^ 2 * productTestAcceptPure η₀ := by
              simp only [hwi_pos, ↓reduceIte]
              rfl
            have hsum_i0 :
                (∑ i : Fin d, (lam i) ^ 2 *
                  (if 0 < stateNormSq (w i) then
                    productTestAcceptPure (fun y => ((1 / Real.sqrt (stateNormSq (w i)) : ℝ) : ℂ) • w i y)
                  else 0)) =
                p0 ^ 2 * productTestAcceptPure η₀ +
                ∑ i : Fin d, if i = i₀ then (0 : ℝ) else (lam i) ^ 2 *
                  (if 0 < stateNormSq (w i) then
                    productTestAcceptPure (fun y => ((1 / Real.sqrt (stateNormSq (w i)) : ℝ) : ℂ) • w i y)
                  else 0) := by
              have h1 : (∑ i : Fin d, if i = i₀ then (lam i) ^ 2 *
                  (if 0 < stateNormSq (w i) then
                    productTestAcceptPure (fun y => ((1 / Real.sqrt (stateNormSq (w i)) : ℝ) : ℂ) • w i y)
                  else 0) else 0) = p0 ^ 2 * productTestAcceptPure η₀ := by
                rw [Finset.sum_ite_eq']
                simp only [Finset.mem_univ, ↓reduceIte]
                exact h0_eq
              rw [← h1, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              split_ifs <;> ring
            rw [hsum_i0]
            refine add_le_add (le_refl _) (Finset.sum_le_sum fun i _ => ?_)
            by_cases hi : i = i₀
            · simp [hi]
            · simp only [hi, ↓reduceIte]
              exact mul_le_of_le_one_right (sq_nonneg _) (hnorm_bound i)
          rw [hsum_split_sq]
          linarith
        have h_alg : p0 ^ 2 * (1 - (1 / 4 : ℝ) * (1 - prodOverlap η₀)) + (1 / 2 : ℝ) * (1 - p0 ^ 2) +
            (1 / 2 : ℝ) * (1 - p0) ^ 2 ≤ 1 - (1 / 4 : ℝ) * (1 - p0 * prodOverlap η₀) := by
          have hov_eta_nn : 0 ≤ prodOverlap η₀ := prodOverlap_nonneg hd hη₀
          have hdiff : (1 - (1 / 4 : ℝ) * (1 - p0 * prodOverlap η₀)) -
              (p0 ^ 2 * (1 - (1 / 4 : ℝ) * (1 - prodOverlap η₀)) + (1 / 2 : ℝ) * (1 - p0 ^ 2) +
                (1 / 2 : ℝ) * (1 - p0) ^ 2) =
              (1 - p0) * ((3 * p0 - 1) / 4 + (1 / 4 : ℝ) * p0 * prodOverlap η₀) := by ring
          have hfac1 : 0 ≤ 1 - p0 := by linarith
          have hfac2 : 0 ≤ (3 * p0 - 1) / 4 + (1 / 4 : ℝ) * p0 * prodOverlap η₀ := by
            have h1 : 0 ≤ (3 * p0 - 1) / 4 := by linarith
            have h2 : 0 ≤ (1 / 4 : ℝ) * p0 * prodOverlap η₀ := by positivity
            linarith
          have hprod_nn := mul_nonneg hfac1 hfac2
          linarith
        have hp0_sq_nn : 0 ≤ p0 ^ 2 := sq_nonneg p0
        have hstep1 : p0 ^ 2 * productTestAcceptPure η₀ ≤
            p0 ^ 2 * (1 - (1 / 4 : ℝ) * (1 - prodOverlap η₀)) :=
          mul_le_mul_of_nonneg_left ih_η₀ hp0_sq_nn
        have hstep2 : 1 - (1 / 4 : ℝ) * (1 - p0 * prodOverlap η₀) ≤
            1 - (1 / 4 : ℝ) * (1 - prodOverlap ψ) := by linarith
        linarith

/-- **Harrow–Montanaro ('13) Pure-State Product Test Soundness (`11/512` Theorem):**
For every `m ≥ 1`, `d ≥ 1`, and unit pure state `ψ : PureState m d`,
`Tr(Π_{Prod} (|ψ⟩⟨ψ|)^{⊗ 2}) ≤ 1 - (11 / 512) * (1 - ω(|ψ⟩))`. -/
theorem harrow_montanaro_pure_product_test_soundness {m d : Nat} (hm : 1 ≤ m) (hd : 1 ≤ d)
    {ψ : PureState m d} (hψ : IsUnitState ψ) :
    productTestAcceptPure ψ ≤ 1 - (11 / 512 : ℝ) * (1 - prodOverlap ψ) := by
  have h14 := harrow_montanaro_pure_soundness_quarter m d hm hd ψ hψ
  have hle1 : prodOverlap ψ ≤ 1 := prodOverlap_le_one hd hψ
  linarith

/-- **Contrapositive Product-State Fidelity Extraction (`harrow_montanaro_overlap_from_accept`):**
If a unit pure state `ψ` passes `Π_{Prod}` with probability `≥ 1 - ε`, then its closest product
overlap satisfies `ω(|ψ⟩) ≥ 1 - (512 / 11) * ε` (and in fact `ω(|ψ⟩) ≥ 1 - 4 * ε`). -/
theorem harrow_montanaro_overlap_from_accept {m d : Nat} (hm : 1 ≤ m) (hd : 1 ≤ d)
    {ψ : PureState m d} (hψ : IsUnitState ψ) {ε : ℝ} (hacc : 1 - ε ≤ productTestAcceptPure ψ) :
    1 - (512 / 11 : ℝ) * ε ≤ prodOverlap ψ ∧ 1 - 4 * ε ≤ prodOverlap ψ := by
  have h14 := harrow_montanaro_pure_soundness_quarter m d hm hd ψ hψ
  have h11 := harrow_montanaro_pure_product_test_soundness hm hd hψ
  constructor <;> linarith

/-! ## Section 4: Mandatory Mixed-Separable Trap & Exact-Rational `decide` Witnesses -/

/-- All `4` basis states of `(Fin 2 × Fin 2)`. -/
def basisPairs2 : List (Fin 2 × Fin 2) :=
  [(0, 0), (0, 1), (1, 0), (1, 1)]

/-- All `9` basis states of `(Fin 3 × Fin 3)`. -/
def basisPairs3 : List (Fin 3 × Fin 3) :=
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]

/-- Purely computable `Fin d × Fin d` basis-pair product-test evaluator `Tr(Π_{Prod}(ρ ⊗ ρ))`
for `m = 2`, summing explicitly over the `4` subset masks `(b0, b1) : Bool × Bool`. -/
def ratProdTestEval2 {d : Nat} (basis : List (Fin d × Fin d))
    (ρ : (Fin d × Fin d) → (Fin d × Fin d) → ℚ) : ℚ :=
  let masks : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]
  (1 / 4 : ℚ) *
    (masks.map fun mask =>
      (basis.map fun x =>
        (basis.map fun y =>
          let x' : Fin d × Fin d := (if mask.1 then y.1 else x.1, if mask.2 then y.2 else x.2)
          let y' : Fin d × Fin d := (if mask.1 then x.1 else y.1, if mask.2 then x.2 else y.2)
          ρ x' x * ρ y' y).sum).sum).sum

/-- Cleared-denominator integer (`* (4 * scale^2)`) product-test evaluator for kernel `decide`. -/
def intProdTestEval2 {d : Nat} (basis : List (Fin d × Fin d))
    (ρ : (Fin d × Fin d) → (Fin d × Fin d) → Int) : Int :=
  let masks : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]
  (masks.map fun mask =>
    (basis.map fun x =>
      (basis.map fun y =>
        let x' : Fin d × Fin d := (if mask.1 then y.1 else x.1, if mask.2 then y.2 else x.2)
        let y' : Fin d × Fin d := (if mask.1 then x.1 else y.1, if mask.2 then x.2 else y.2)
        ρ x' x * ρ y' y).sum).sum).sum

/-- Trace of a rational `m = 2` density matrix `ρ` over a basis list. -/
def ratTrace2 {d : Nat} (basis : List (Fin d × Fin d))
    (ρ : (Fin d × Fin d) → (Fin d × Fin d) → ℚ) : ℚ :=
  (basis.map fun x => ρ x x).sum

/-- Cleared-denominator integer trace of `ρ` over a basis list for kernel `decide`. -/
def intTrace2 {d : Nat} (basis : List (Fin d × Fin d))
    (ρ : (Fin d × Fin d) → (Fin d × Fin d) → Int) : Int :=
  (basis.map fun x => ρ x x).sum

/-- Pure product density matrix `|00⟩⟨00|` on `Fin 2 × Fin 2`. -/
def pureProd00DM (x y : Fin 2 × Fin 2) : ℚ :=
  if x = (0, 0) ∧ y = (0, 0) then 1 else 0

/-- Pure product density matrix `|11⟩⟨11|` on `Fin 2 × Fin 2`. -/
def pureProd11DM (x y : Fin 2 × Fin 2) : ℚ :=
  if x = (1, 1) ∧ y = (1, 1) then 1 else 0

/-- Maximally entangled `d = 2` Bell state `|Φ⁺⟩⟨Φ⁺|` with `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2`. -/
def bellDM_d2 (x y : Fin 2 × Fin 2) : ℚ :=
  if (x = (0, 0) ∨ x = (1, 1)) ∧ (y = (0, 0) ∨ y = (1, 1)) then 1 / 2 else 0

/-- Maximally entangled `d = 3` state `|Φ₃⟩⟨Φ₃|` with `|Φ₃⟩ = (|00⟩ + |11⟩ + |22⟩)/√3`. -/
def maxEntangledDM_d3 (x y : Fin 3 × Fin 3) : ℚ :=
  if (x = (0, 0) ∨ x = (1, 1) ∨ x = (2, 2)) ∧
     (y = (0, 0) ∨ y = (1, 1) ∨ y = (2, 2)) then 1 / 3 else 0

/-- **Mixed Separable Counterexample State (`mixedSeparableHalf00Half11DM`):**
`ρ_mix = (1/2) |00⟩⟨00| + (1/2) |11⟩⟨11|`. This state is 100% separable (a convex mixture of
two orthogonal pure product states), yet it **fails** the pure-state product test with score `5/8 < 1`! -/
def mixedSeparableHalf00Half11DM (x y : Fin 2 × Fin 2) : ℚ :=
  (1 / 2 : ℚ) * pureProd00DM x y + (1 / 2 : ℚ) * pureProd11DM x y

/-- Integer (`* 2`) version of `|00⟩⟨00|` for kernel `decide`. -/
def intProd00_2 (x y : Fin 2 × Fin 2) : Int :=
  if x = (0, 0) ∧ y = (0, 0) then 2 else 0

/-- Integer (`* 2`) version of `|11⟩⟨11|` for kernel `decide`. -/
def intProd11_2 (x y : Fin 2 × Fin 2) : Int :=
  if x = (1, 1) ∧ y = (1, 1) then 2 else 0

/-- Integer (`* 2`) version of `bellDM_d2` for kernel `decide`. -/
def intBellDM_d2 (x y : Fin 2 × Fin 2) : Int :=
  if (x = (0, 0) ∨ x = (1, 1)) ∧ (y = (0, 0) ∨ y = (1, 1)) then 1 else 0

/-- Integer (`* 3`) version of `maxEntangledDM_d3` for kernel `decide`. -/
def intMaxEntDM_d3 (x y : Fin 3 × Fin 3) : Int :=
  if (x = (0, 0) ∨ x = (1, 1) ∨ x = (2, 2)) ∧
     (y = (0, 0) ∨ y = (1, 1) ∨ y = (2, 2)) then 1 else 0

/-- Integer (`* 2`) version of `ρ_mix = (1/2)|00⟩⟨00| + (1/2)|11⟩⟨11|` for kernel `decide`. -/
def intMixedSep_2 (x y : Fin 2 × Fin 2) : Int :=
  if (x = (0, 0) ∧ y = (0, 0)) ∨ (x = (1, 1) ∧ y = (1, 1)) then 1 else 0

/-- **Mandatory Wave 26 Guard — Kernel-Checked `decide` Witnesses (Cleared-Denominator `Int`):**
Proves by pure kernel `decide` (`0` axioms beyond `propext`) on `m = 2, d ∈ {2, 3}`:
1. Pure product `|00⟩` (`scale = 2`): `intProdTestEval2 = 16` (`16 / 16 = 1`);
2. `d = 2` Bell state (`scale = 2`): `intProdTestEval2 = 12` (`12 / 16 = 3/4`), and cleared
   Harrow–Montanaro bound `3/4 ≤ 1 - (11/512)(1 - 1/2) ≤ 0.989258` (`1013 * 1000000 ≤ 989258 * 1024`);
3. `d = 3` maximally entangled (`scale = 3`): `intProdTestEval2 = 24` (`24 / 36 = 2/3`), and
   cleared bound `2/3 ≤ 1 - (11/512)(1 - 1/3) = 757/768 ≤ 0.985678`;
4. Mixed separable `ρ_mix = ½|00⟩⟨00| + ½|11⟩⟨11|` (`scale = 2`): `intTrace2 = 2` (`Tr = 1`),
   yet `intProdTestEval2 = 10 < 16` (`10 / 16 = 5 / 8 < 1`). -/
theorem product_test_concrete_decide_witnesses :
    intProdTestEval2 basisPairs2 intProd00_2 = 16 ∧
    intProdTestEval2 basisPairs2 intBellDM_d2 = 12 ∧
    (3 : Int) * 1024 ≤ 4 * 1013 ∧
    (1013 : Int) * 1000000 ≤ 989258 * 1024 ∧
    intProdTestEval2 basisPairs3 intMaxEntDM_d3 = 24 ∧
    (2 : Int) * 768 ≤ 3 * 757 ∧
    (2 : Int) * 1000000 ≤ 3 * 985677 ∧
    (757 : Int) * 1000000 ≤ 985678 * 768 ∧
    intTrace2 basisPairs2 intMixedSep_2 = 2 ∧
    intProdTestEval2 basisPairs2 intMixedSep_2 = 10 ∧
    intProdTestEval2 basisPairs2 intMixedSep_2 < 16 := by
  decide

/-- **Exact Rational Product-Test Witnesses (`product_test_concrete_rational_witnesses`):**
Exact `ℚ` verification on `m = 2, d ∈ {2, 3}`:
pure product `|00⟩` scores `1`, `d = 2` Bell scores `3 / 4 ≤ 1 - (11/512)(1 - 1/2) ≤ 0.989258`,
`d = 3` maximally entangled scores `2 / 3 ≤ 1 - (11/512)(1 - 1/3) ≤ 0.985678`, and mixed
separable `ρ_mix = ½|00⟩⟨00| + ½|11⟩⟨11|` scores `5 / 8 < 1`. -/
theorem product_test_concrete_rational_witnesses :
    ratProdTestEval2 basisPairs2 pureProd00DM = 1 ∧
    ratProdTestEval2 basisPairs2 bellDM_d2 = 3 / 4 ∧
    (3 / 4 : ℚ) ≤ 1 - (11 / 512 : ℚ) * (1 - 1 / 2) ∧
    (1 - (11 / 512 : ℚ) * (1 - 1 / 2) ≤ 989258 / 1000000) ∧
    ratProdTestEval2 basisPairs3 maxEntangledDM_d3 = 2 / 3 ∧
    (2 / 3 : ℚ) ≤ 1 - (11 / 512 : ℚ) * (1 - 1 / 3) ∧
    (2 / 3 : ℚ) ≤ 985677 / 1000000 ∧
    (1 - (11 / 512 : ℚ) * (1 - 1 / 3) ≤ 985678 / 1000000) ∧
    ratProdTestEval2 basisPairs2 mixedSeparableHalf00Half11DM = 5 / 8 ∧
    ratProdTestEval2 basisPairs2 mixedSeparableHalf00Half11DM < 1 := by
  simp only [ratProdTestEval2, basisPairs2, basisPairs3, pureProd00DM, bellDM_d2,
    maxEntangledDM_d3, mixedSeparableHalf00Half11DM, pureProd11DM, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  norm_num

/-- **Mixed-Separable Product Test Trap (`mixed_separable_product_test_trap`):**
Packages the proof that `mixedSeparableHalf00Half11DM` is an exact `1/2`-convex combination of two
unit pure product density matrices (`|00⟩⟨00|` and `|11⟩⟨11|`) while failing the pure-state product
test (`Tr(Π_{Prod} (ρ_mix ⊗ ρ_mix)) = 5 / 8 < 1`), demonstrating why `QMA(k) = QMA(2)` via
`Π_{Prod}` must quantify over **pure** witnesses (mixed separable strategies can fail `Π_{Prod}`). -/
theorem mixed_separable_product_test_trap :
    (∀ x y : Fin 2 × Fin 2,
      mixedSeparableHalf00Half11DM x y = (1 / 2 : ℚ) * pureProd00DM x y + (1 / 2 : ℚ) * pureProd11DM x y) ∧
    ratTrace2 basisPairs2 pureProd00DM = 1 ∧
    ratTrace2 basisPairs2 pureProd11DM = 1 ∧
    ratTrace2 basisPairs2 mixedSeparableHalf00Half11DM = 1 ∧
    ratProdTestEval2 basisPairs2 mixedSeparableHalf00Half11DM = 5 / 8 ∧
    ratProdTestEval2 basisPairs2 mixedSeparableHalf00Half11DM < 1 := by
  refine ⟨fun _ _ => rfl, ?_⟩
  simp only [ratTrace2, ratProdTestEval2, basisPairs2, pureProd00DM, pureProd11DM,
    mixedSeparableHalf00Half11DM, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero]
  norm_num

end PNP.ProductStateSwapTestQMA2Core

