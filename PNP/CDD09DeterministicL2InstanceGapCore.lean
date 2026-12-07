/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CRPWAtomicDescentConeWidthCore
import PNP.ALMTStatisticalDimensionPhaseTheorem
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic `ℓ₂/ℓ₂` Instance-Optimality Barrier (`CDD '09`) and Non-Uniform Recovery (`Wojtaszczyk '10`)

This module formalizes the sharp separation between deterministic/uniform and randomized/non-uniform
`ℓ₂/ℓ₂` instance-optimal sparse recovery:

1. **Best `k`-Term Approximation Errors `σ_k(x)₂` and `σ_k(x)₁` (`Section 1`):**
   - Defines `bestKTermErrL2Sq`, `bestKTermErrL2`, and `bestKTermErrL1` as exact minima over all
     supports `S : Finset (Fin N)` of cardinality `≤ k`.
   - Proves sparsity vanishing, monotonicity in `k`, the exact `k = 0` equality `σ_0(x)₂ = ‖x‖₂`,
     and the single-coordinate drop bound `σ_k(x)₂² ≤ ‖x‖₂² - x_i²` valid for `1 ≤ k`.
2. **Cohen–Dahmen–DeVore `'09` Theorem 5.1 (`Section 2`, `doi:10.1090/S0894-0347-08-00610-3`):**
   - Proves `cdd09_theorem_5_1_l2_l2_barrier`: under the mandatory guards `1 ≤ k`, `1 ≤ m`, and
     `m < N`, any pair `(Φ, Δ)` with uniform `ℓ₂/ℓ₂` instance optimality `‖x - Δ(Φ x)‖₂ ≤ C₀ σ_k(x)₂`
     must satisfy `0 < C₀`, `N ≤ m · C₀²`, `m ≥ N / C₀²`, and `C₀ ≥ √(N / m)`.
   - Exhibits explicit boundary witnesses (`cdd09_boundary_necessity_witnesses`) demonstrating why
     every guard (`1 ≤ k`, `1 ≤ m`, `m < N`) is strictly necessary.
   - Establishes uniform `ℓ₂/ℓ₁` instance optimality `‖x - x̂‖₂ ≤ (C / √k) σ_k(x)₁` from `RIP-2`
     (`δ_{2k} < 1/3`) in sharp contrast to `ℓ₂/ℓ₂`.
3. **Exact `2 × 10` Rational RREF Witness (`Section 3`):**
   - Constructs the explicit `2 × 10` rational/real sensing matrix `cdd09WitnessPhi` and certifies by
     exact `norm_num` + integer `decide` that `P_{00} = 83/90 ≥ 9222/10000 ≥ 4/5` (`0.9222 ≥ 0.80`),
     `Q_{00} = 7/90`, `∑ Q_{ii} = 2`, and `C₀ ≥ √(90/7) ≥ 35856/10000 > √5` (`3.5857` upper bracket).
4. **Wojtaszczyk `'10` Non-Uniform `ℓ₂/ℓ₂` Recovery and `Ω(N)` vs. `O(k log(N/k))` Gap (`Section 4`):**
   - Formalizes Wojtaszczyk's (`FoCM` '10 `doi:10.1007/s10208-009-9046-4`) simultaneous `(ℓ₂, ℓ₁)`
     quotient property plus fixed-tail norm preservation, proves fixed-signal `ℓ₂/ℓ₂` instance
     optimality at `m = O(k log(N/k))` measurements (`wojtaszczyk_nonuniform_l2_l2_recovery`),
     and isolates the deterministic/uniform vs. randomized/non-uniform gap
     (`cdd09_vs_wojtaszczyk_uniform_nonuniform_gap`).

## Prior-Art Attribution

Complements (without duplicating) the Lean 4 formalizations in
`https://github.com/google-deepmind/formal-papers` (`AtomicGauge.lean`, `GelfandBernstein/*`),
`https://github.com/TauCetiProject/TauCeti` (`Entropy/Comparison.lean`), and
`https://github.com/cslib-community/cslib-frontier`
(`NullSpaceAndCoherence.lean`, and `SparkAndGelfandWidth.lean` covering Kruskal `matrixSpark`,
Vandermonde `m ≥ 2s`, nonlinear `ℓ₁/ℓ₂` instance optimality, and Garnaev–Gluskin Gelfand width,
distinct from `CDD '09` Theorem 5.1 uniform `ℓ₂/ℓ₂` vs. Wojtaszczyk non-uniform recovery here).
-/

set_option autoImplicit false

namespace PNP.CDD09DeterministicL2InstanceGapCore

open scoped BigOperators InnerProductSpace RealInnerProductSpace
open PNP.ALMTStatisticalDimensionPhaseTheorem

/-! ## Section 1: Best `k`-Term `ℓ₂` and `ℓ₁` Approximation Errors -/

section BestKTermErrors

/-- Finset of all coordinate subsets `S : Finset (Fin N)` of cardinality `≤ k`. -/
def kSparseSupports (N k : ℕ) : Finset (Finset (Fin N)) :=
  Finset.univ.filter fun S => S.card ≤ k

/-- The empty subset `∅` always belongs to `kSparseSupports N k`. -/
theorem empty_mem_kSparseSupports (N k : ℕ) : (∅ : Finset (Fin N)) ∈ kSparseSupports N k := by
  simp [kSparseSupports]

/-- Best `k`-term squared `ℓ₂` approximation error `σ_k(x)₂² = min_{|S| ≤ k} ‖x_{Sᶜ}‖₂²`. -/
noncomputable def bestKTermErrL2Sq {N : ℕ} (k : ℕ) (x : Fin N → ℝ) : ℝ :=
  (kSparseSupports N k).inf' ⟨∅, empty_mem_kSparseSupports N k⟩
    (fun S => vecL2Sq (restrictVec Sᶜ x))

/-- Best `k`-term `ℓ₂` approximation error `σ_k(x)₂ = √(σ_k(x)₂²)`. -/
noncomputable def bestKTermErrL2 {N : ℕ} (k : ℕ) (x : Fin N → ℝ) : ℝ :=
  Real.sqrt (bestKTermErrL2Sq k x)

/-- Best `k`-term `ℓ₁` approximation error `σ_k(x)₁ = min_{|S| ≤ k} ∑_{i ∈ Sᶜ} |x_i|`. -/
noncomputable def bestKTermErrL1 {N : ℕ} (k : ℕ) (x : Fin N → ℝ) : ℝ :=
  (kSparseSupports N k).inf' ⟨∅, empty_mem_kSparseSupports N k⟩
    (fun S => ∑ i ∈ Sᶜ, |x i|)

/-- Nonnegativity of `bestKTermErrL2Sq k x`. -/
theorem bestKTermErrL2Sq_nonneg {N : ℕ} (k : ℕ) (x : Fin N → ℝ) :
    0 ≤ bestKTermErrL2Sq k x := by
  unfold bestKTermErrL2Sq
  refine Finset.le_inf' _ _ fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Nonnegativity of `bestKTermErrL2 k x`. -/
theorem bestKTermErrL2_nonneg {N : ℕ} (k : ℕ) (x : Fin N → ℝ) :
    0 ≤ bestKTermErrL2 k x :=
  Real.sqrt_nonneg _

/-- Squared best `k`-term `ℓ₂` error recovers `bestKTermErrL2Sq k x`. -/
@[simp]
theorem bestKTermErrL2_sq {N : ℕ} (k : ℕ) (x : Fin N → ℝ) :
    bestKTermErrL2 k x ^ 2 = bestKTermErrL2Sq k x :=
  Real.sq_sqrt (bestKTermErrL2Sq_nonneg k x)

/-- Tail upper bound on `bestKTermErrL2Sq` for any support `S` with `S.card ≤ k`. -/
theorem bestKTermErrL2Sq_le_of_card_le {N : ℕ} {k : ℕ} (x : Fin N → ℝ)
    {S : Finset (Fin N)} (hS : S.card ≤ k) :
    bestKTermErrL2Sq k x ≤ vecL2Sq (restrictVec Sᶜ x) := by
  unfold bestKTermErrL2Sq
  exact Finset.inf'_le _ (Finset.mem_filter.2 ⟨Finset.mem_univ S, hS⟩)

/-- Tail upper bound on `bestKTermErrL2` for any support `S` with `S.card ≤ k`. -/
theorem bestKTermErrL2_le_of_card_le {N : ℕ} {k : ℕ} (x : Fin N → ℝ)
    {S : Finset (Fin N)} (hS : S.card ≤ k) :
    bestKTermErrL2 k x ≤ vecL2 (restrictVec Sᶜ x) :=
  Real.sqrt_le_sqrt (bestKTermErrL2Sq_le_of_card_le x hS)

/-- Tail upper bound on `bestKTermErrL1` for any support `S` with `S.card ≤ k`. -/
theorem bestKTermErrL1_le_of_card_le {N : ℕ} {k : ℕ} (x : Fin N → ℝ)
    {S : Finset (Fin N)} (hS : S.card ≤ k) :
    bestKTermErrL1 k x ≤ ∑ i ∈ Sᶜ, |x i| := by
  unfold bestKTermErrL1
  exact Finset.inf'_le _ (Finset.mem_filter.2 ⟨Finset.mem_univ S, hS⟩)

/-- Existence of an optimal `k`-sparse support `S` attaining `bestKTermErrL1 k x`. -/
theorem exists_optimal_kSparse_l1 {N : ℕ} (k : ℕ) (x : Fin N → ℝ) :
    ∃ S : Finset (Fin N), S.card ≤ k ∧ ∑ i ∈ Sᶜ, |x i| = bestKTermErrL1 k x := by
  unfold bestKTermErrL1
  obtain ⟨S, hSMem, hSEq⟩ := Finset.exists_mem_eq_inf'
    ⟨∅, empty_mem_kSparseSupports N k⟩ (fun S => ∑ i ∈ Sᶜ, |x i|)
  exact ⟨S, (Finset.mem_filter.1 hSMem).2, hSEq.symm⟩

/-- Vanishing of `bestKTermErrL2 k x` whenever `x` is `k`-sparse. -/
theorem bestKTermErrL2_eq_zero_of_sparse {N : ℕ} {k : ℕ} {x : Fin N → ℝ}
    (hx : IsSparse k x) : bestKTermErrL2 k x = 0 := by
  have hLe := bestKTermErrL2Sq_le_of_card_le x hx
  have hRest0 : restrictVec (vecSupport x)ᶜ x = 0 := by
    ext i
    dsimp [restrictVec]
    split_ifs with hMem
    · rw [Finset.mem_compl] at hMem
      classical
      by_contra hNe
      exact hMem (Finset.mem_filter.2 ⟨Finset.mem_univ i, hNe⟩)
    · rfl
  have hSq0 : bestKTermErrL2Sq k x ≤ 0 := by
    calc
      bestKTermErrL2Sq k x ≤ vecL2Sq (restrictVec (vecSupport x)ᶜ x) := hLe
      _ = vecL2Sq 0 := by rw [hRest0]
      _ = 0 := by simp [vecL2Sq]
  have hEq0 : bestKTermErrL2Sq k x = 0 := le_antisymm hSq0 (bestKTermErrL2Sq_nonneg k x)
  unfold bestKTermErrL2
  rw [hEq0, Real.sqrt_zero]

/-- Exact value of `σ_0(x)₂` when `k = 0`: `bestKTermErrL2 0 x = vecL2 x`. -/
theorem bestKTermErrL2_zero_k {N : ℕ} (x : Fin N → ℝ) :
    bestKTermErrL2 0 x = vecL2 x := by
  have hSq : bestKTermErrL2Sq 0 x = vecL2Sq x := by
    apply le_antisymm
    · have hLe := bestKTermErrL2Sq_le_of_card_le x (S := ∅) (k := 0) (by simp)
      have hRest : restrictVec (∅ : Finset (Fin N))ᶜ x = x := by
        ext i
        simp [restrictVec]
      rw [hRest] at hLe
      exact hLe
    · unfold bestKTermErrL2Sq
      refine Finset.le_inf' _ _ fun S hS => ?_
      have hSEmpty : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 (Finset.mem_filter.1 hS).2)
      subst hSEmpty
      have hRest : restrictVec (∅ : Finset (Fin N))ᶜ x = x := by
        ext i
        simp [restrictVec]
      rw [hRest]
  unfold bestKTermErrL2 vecL2
  rw [hSq]

/-- Monotonicity of `bestKTermErrL2` in the sparsity parameter `k`. -/
theorem bestKTermErrL2_antitone {N : ℕ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (x : Fin N → ℝ) :
    bestKTermErrL2 k₂ x ≤ bestKTermErrL2 k₁ x := by
  refine Real.sqrt_le_sqrt ?_
  unfold bestKTermErrL2Sq
  refine Finset.inf'_mono (fun S => vecL2Sq (restrictVec Sᶜ x)) (fun S hS => ?_)
    ⟨∅, empty_mem_kSparseSupports N k₁⟩
  exact Finset.mem_filter.2 ⟨Finset.mem_univ S, (Finset.mem_filter.1 hS).2.trans hk⟩

/-- Single-coordinate drop inequality (`1 ≤ k`): dropping coordinate `i` yields
`bestKTermErrL2 k x ^ 2 ≤ vecL2Sq x - (x i) ^ 2`. -/
theorem bestKTermErrL2_sq_le_sub_coord_sq {N : ℕ} {k : ℕ} (hk : 1 ≤ k)
    (x : Fin N → ℝ) (i : Fin N) :
    bestKTermErrL2 k x ^ 2 ≤ vecL2Sq x - (x i) ^ 2 := by
  rw [bestKTermErrL2_sq]
  have hCard : ({i} : Finset (Fin N)).card ≤ k := by simpa using hk
  have hLe := bestKTermErrL2Sq_le_of_card_le x hCard
  have hEval : vecL2Sq (restrictVec ({i} : Finset (Fin N))ᶜ x) = vecL2Sq x - (x i) ^ 2 := by
    unfold vecL2Sq restrictVec
    rw [← Finset.sum_add_sum_compl ({i} : Finset (Fin N))]
    have hAt : (∑ j ∈ ({i} : Finset (Fin N)),
        (if j ∈ ({i} : Finset (Fin N))ᶜ then x j else 0) ^ 2) = 0 := by
      simp
    have hComp : (∑ j ∈ ({i} : Finset (Fin N))ᶜ,
        (if j ∈ ({i} : Finset (Fin N))ᶜ then x j else 0) ^ 2) =
        ∑ j ∈ ({i} : Finset (Fin N))ᶜ, (x j) ^ 2 := by
      refine Finset.sum_congr rfl fun j hj => by simp only [hj, ↓reduceIte]
    have hSplitX : (∑ j : Fin N, (x j) ^ 2) =
        (∑ j ∈ ({i} : Finset (Fin N)), (x j) ^ 2) + ∑ j ∈ ({i} : Finset (Fin N))ᶜ, (x j) ^ 2 := by
      rw [Finset.sum_add_sum_compl]
    simp only [Finset.sum_singleton] at hSplitX
    linarith
  linarith

end BestKTermErrors

/-! ## Section 2: `CDD '09` Theorem 5.1 Deterministic `ℓ₂/ℓ₂` Instance-Optimality Barrier -/

section CDD09Barrier

/-- Uniform `ℓ₂/ℓ₂` instance optimality of order `k` with constant `C₀ ≥ 0`
(`CDD '09` Def. 3.1 / Eq. (3.1)): `∀ x, ‖x - Δ(Φ x)‖₂ ≤ C₀ · σ_k(x)₂`. -/
def HasUniformL2L2InstOpt {N m : ℕ} (Φ : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (Δ : (Fin m → ℝ) → (Fin N → ℝ)) (k : ℕ) (C₀ : ℝ) : Prop :=
  0 ≤ C₀ ∧ ∀ x : Fin N → ℝ, vecL2 (x - Δ (Φ x)) ≤ C₀ * bestKTermErrL2 k x

/-- Uniform `ℓ₂/ℓ₁` instance optimality of order `k` with constant `C₁ ≥ 0`:
`∀ x, ‖x - Δ(Φ x)‖₂ ≤ (C₁ / √k) · σ_k(x)₁`. -/
def HasUniformL2L1InstOpt {N m : ℕ} (Φ : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (Δ : (Fin m → ℝ) → (Fin N → ℝ)) (k : ℕ) (C₁ : ℝ) : Prop :=
  0 ≤ C₁ ∧ ∀ x : Fin N → ℝ, vecL2 (x - Δ (Φ x)) ≤ (C₁ / Real.sqrt (k : ℝ)) * bestKTermErrL1 k x

private lemma vecL2Sq_ofLp_eq_norm_sq {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) :
    vecL2Sq u.ofLp = ‖u‖ ^ 2 := by
  unfold vecL2Sq
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma vecL2_ofLp_eq_norm {N : ℕ} (u : EuclideanSpace ℝ (Fin N)) :
    vecL2 u.ofLp = ‖u‖ := by
  unfold vecL2
  rw [vecL2Sq_ofLp_eq_norm_sq]
  exact Real.sqrt_sq (norm_nonneg u)

/-- **Cohen–Dahmen–DeVore `'09` Theorem 5.1 (`Uniform ℓ₂/ℓ₂ Instance-Optimality Barrier`):**
Under the mandatory non-degeneracy guards `1 ≤ k`, `1 ≤ m`, and `m < N`, any deterministic/uniform
`ℓ₂/ℓ₂` instance-optimal encoder–decoder pair `(Φ, Δ)` with `HasUniformL2L2InstOpt Φ Δ k C₀`
forces:
1. `0 < C₀`,
2. `N ≤ m · C₀²` (`m ≥ N / C₀²`), and
3. `C₀ ≥ √(N / m)`. -/
theorem cdd09_theorem_5_1_l2_l2_barrier {N m k : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hmN : m < N)
    (Φ : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (Δ : (Fin m → ℝ) → (Fin N → ℝ))
    {C₀ : ℝ} (hInst : HasUniformL2L2InstOpt Φ Δ k C₀) :
    0 < C₀ ∧
    (N : ℝ) ≤ (m : ℝ) * C₀ ^ 2 ∧
    (N : ℝ) / C₀ ^ 2 ≤ (m : ℝ) ∧
    Real.sqrt ((N : ℝ) / (m : ℝ)) ≤ C₀ := by
  let E := EuclideanSpace ℝ (Fin N)
  let ΦE : E →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun u => Φ u.ofLp
      map_add' := fun u v => Φ.map_add u.ofLp v.ofLp
      map_smul' := fun c u => Φ.map_smul c u.ofLp }
  let K : Submodule ℝ E := LinearMap.ker ΦE
  let e : Fin N → E := fun i => EuclideanSpace.single i 1
  let p : Fin N → E := fun i => K.starProjection (e i)
  let q : Fin N → E := fun i => e i - p i
  have hpMem : ∀ i : Fin N, p i ∈ K := fun i => K.starProjection_apply_mem (e i)
  have hqOrth : ∀ i : Fin N, q i ∈ Kᗮ := fun i => K.sub_starProjection_mem_orthogonal (e i)
  have hpqInner : ∀ i : Fin N, ⟪p i, q i⟫ = 0 := fun i => by
    rw [real_inner_comm]
    exact K.starProjection_inner_eq_zero (e i) (p i) (hpMem i)
  have heNormSq : ∀ i : Fin N, ‖e i‖ ^ 2 = 1 := fun i => by
    rw [PiLp.norm_sq_eq_of_L2]
    have hSum : (∑ j : Fin N, ‖(e i) j‖ ^ 2) = 1 := by
      rw [Finset.sum_eq_single i (fun j _ hj => by
        dsimp [e]
        simp [hj]) (fun h => absurd (Finset.mem_univ i) h)]
      dsimp [e]
      simp
    exact hSum
  have hpqPyth : ∀ i : Fin N, ‖p i‖ ^ 2 + ‖q i‖ ^ 2 = 1 := fun i => by
    have hAdd : p i + q i = e i := by dsimp [q]; abel
    calc
      ‖p i‖ ^ 2 + ‖q i‖ ^ 2 = ‖p i + q i‖ ^ 2 := by
        rw [norm_add_sq_real, hpqInner i]
        ring
      _ = ‖e i‖ ^ 2 := by rw [hAdd]
      _ = 1 := heNormSq i
  have hFinrankKOrth : Module.finrank ℝ (Kᗮ : Submodule ℝ E) ≤ m := by
    have h1 := LinearMap.finrank_range_add_finrank_ker ΦE
    have h2 := Submodule.finrank_add_finrank_orthogonal K
    have h3 : Module.finrank ℝ (LinearMap.range ΦE) ≤ m := by
      calc
        Module.finrank ℝ (LinearMap.range ΦE) ≤ Module.finrank ℝ (Fin m → ℝ) :=
          Submodule.finrank_le _
        _ = m := Module.finrank_fin_fun ℝ
    change Module.finrank ℝ (LinearMap.range ΦE) + Module.finrank ℝ K = Module.finrank ℝ E at h1
    omega
  have hTraceQ : ∑ i : Fin N, ‖q i‖ ^ 2 = (Module.finrank ℝ (Kᗮ : Submodule ℝ E) : ℝ) := by
    let b := stdOrthonormalBasis ℝ (Kᗮ : Submodule ℝ E)
    have hQTerm : ∀ i : Fin N,
        ‖q i‖ ^ 2 = ∑ r : Fin (Module.finrank ℝ (Kᗮ : Submodule ℝ E)), ((b r : E) i) ^ 2 := by
      intro i
      let qk : Kᗮ := ⟨q i, hqOrth i⟩
      have hNorm : ‖q i‖ ^ 2 = ‖qk‖ ^ 2 := rfl
      rw [hNorm, ← b.sum_sq_inner_right qk]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hInner1 : ⟪b r, qk⟫ = ⟪(b r : E), q i⟫ := rfl
      have hInner2 : ⟪(b r : E), q i⟫ = ⟪(b r : E), e i⟫ := by
        have hOrth : ⟪(b r : E), p i⟫ = 0 := by
          rw [real_inner_comm]
          exact (b r).2 (p i) (hpMem i)
        have hEq : q i = e i - p i := rfl
        rw [hEq, inner_sub_right, hOrth, sub_zero]
      have hDotE : ⟪(b r : E), e i⟫ = (b r : E) i := by
        rw [PiLp.inner_apply]
        rw [Finset.sum_eq_single i (fun j _ hj => by
          dsimp [e]
          simp [hj]) (fun h => absurd (Finset.mem_univ i) h)]
        dsimp [e]
        simp
      rw [hInner1, hInner2, hDotE]
    simp_rw [hQTerm]
    rw [Finset.sum_comm]
    have hUnit : ∀ r : Fin (Module.finrank ℝ (Kᗮ : Submodule ℝ E)),
        ∑ i : Fin N, ((b r : E) i) ^ 2 = 1 := by
      intro r
      have hSq : ∑ i : Fin N, ((b r : E) i) ^ 2 = ‖(b r : E)‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.norm_eq_abs, sq_abs]
      have hNorm1 : ‖(b r : E)‖ = 1 := b.orthonormal.norm_eq_one r
      rw [hSq, hNorm1, one_pow]
    simp_rw [hUnit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hSumQLeM : ∑ i : Fin N, ‖q i‖ ^ 2 ≤ (m : ℝ) := by
    rw [hTraceQ]
    exact Nat.cast_le.2 hFinrankKOrth
  have hNPos : 0 < N := by omega
  have hUnivNe : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, hNPos⟩, Finset.mem_univ _⟩
  obtain ⟨i0, _, hi0Min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin N)) (fun i => ‖q i‖ ^ 2) hUnivNe
  have hQ0Le : (N : ℝ) * ‖q i0‖ ^ 2 ≤ (m : ℝ) := by
    calc
      (N : ℝ) * ‖q i0‖ ^ 2 = ∑ _i : Fin N, ‖q i0‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin N, ‖q i‖ ^ 2 := Finset.sum_le_sum fun i _ => hi0Min i (Finset.mem_univ i)
      _ ≤ (m : ℝ) := hSumQLeM
  have hP0Pos : 0 < ‖p i0‖ ^ 2 := by
    have hP0Ge : 1 - (m : ℝ) / (N : ℝ) ≤ ‖p i0‖ ^ 2 := by
      have h1 := hpqPyth i0
      have hNRealPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hNPos
      have hDiv : ‖q i0‖ ^ 2 ≤ (m : ℝ) / (N : ℝ) := (le_div_iff₀ hNRealPos).2 (by linarith)
      linarith
    have hLt : (m : ℝ) < (N : ℝ) := Nat.cast_lt.2 hmN
    have hFracLt : (m : ℝ) / (N : ℝ) < 1 := (div_lt_one (Nat.cast_pos.2 hNPos)).2 hLt
    linarith
  let x0 : Fin N → ℝ := (q i0).ofLp
  let y0 : Fin N → ℝ := (e i0).ofLp
  have hPhiEq : Φ x0 = Φ y0 := by
    have hKer : Φ (p i0).ofLp = 0 := hpMem i0
    have hSub : y0 - x0 = (p i0).ofLp := by
      have hE : e i0 - q i0 = p i0 := by dsimp [q]; abel
      calc
        y0 - x0 = (e i0 - q i0).ofLp := (WithLp.ofLp_sub (p := 2) (e i0) (q i0)).symm
        _ = (p i0).ofLp := congrArg WithLp.ofLp hE
    have hDiff : Φ y0 - Φ x0 = 0 := by
      rw [← Φ.map_sub, hSub, hKer]
    exact (sub_eq_zero.1 hDiff).symm
  have hY0Sparse : IsSparse k y0 := by
    have hSub : vecSupport y0 ⊆ {i0} := by
      intro i hi
      classical
      simp only [vecSupport, Finset.mem_filter, Finset.mem_univ, true_and, y0, e] at hi
      by_contra hNe
      rw [Finset.mem_singleton] at hNe
      have : (EuclideanSpace.single i0 (1 : ℝ)).ofLp i = 0 := by
        simp [hNe]
      exact hi this
    exact (Finset.card_le_card hSub).trans (by simpa using hk)
  have hSigmaY0 : bestKTermErrL2 k y0 = 0 := bestKTermErrL2_eq_zero_of_sparse hY0Sparse
  have hDecEq : Δ (Φ x0) = y0 := by
    rw [hPhiEq]
    have hRec := hInst.2 y0
    rw [hSigmaY0, mul_zero] at hRec
    have hNonneg : 0 ≤ vecL2 (y0 - Δ (Φ y0)) := Real.sqrt_nonneg _
    have hZero : vecL2 (y0 - Δ (Φ y0)) = 0 := le_antisymm hRec hNonneg
    have hSqZero : vecL2Sq (y0 - Δ (Φ y0)) = 0 := by
      have hNN : 0 ≤ vecL2Sq (y0 - Δ (Φ y0)) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      unfold vecL2 at hZero
      rwa [Real.sqrt_eq_zero hNN] at hZero
    have hDiff0 : y0 - Δ (Φ y0) = 0 := by
      ext i
      have hi : ((y0 - Δ (Φ y0)) i) ^ 2 ≤ vecL2Sq (y0 - Δ (Φ y0)) :=
        Finset.single_le_sum (f := fun j => ((y0 - Δ (Φ y0)) j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have hEq0 : (y0 - Δ (Φ y0)) i = 0 :=
        sq_eq_zero_iff.1 (le_antisymm (hi.trans hSqZero.le) (sq_nonneg _))
      exact hEq0
    exact (sub_eq_zero.1 hDiff0).symm
  have hErrSq : vecL2 (x0 - Δ (Φ x0)) ^ 2 = ‖p i0‖ ^ 2 := by
    rw [hDecEq]
    have hDiff : x0 - y0 = (-p i0).ofLp := by
      have hE : q i0 - e i0 = -p i0 := by dsimp [q]; abel
      calc
        x0 - y0 = (q i0 - e i0).ofLp := (WithLp.ofLp_sub (p := 2) (q i0) (e i0)).symm
        _ = (-p i0).ofLp := congrArg WithLp.ofLp hE
    rw [hDiff]
    have hSq : vecL2 ((-p i0).ofLp) ^ 2 = vecL2Sq ((-p i0).ofLp) :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hSq, vecL2Sq_ofLp_eq_norm_sq, norm_neg]
  have hQ0Coord : x0 i0 = ‖q i0‖ ^ 2 := by
    have hInner1 : x0 i0 = ⟪q i0, e i0⟫ := by
      rw [PiLp.inner_apply]
      rw [Finset.sum_eq_single i0 (fun j _ hj => by
        dsimp [e]
        simp [hj]) (fun h => absurd (Finset.mem_univ i0) h)]
      dsimp [e, x0]
      simp
    have hAdd : e i0 = p i0 + q i0 := by dsimp [q]; abel
    rw [hInner1, hAdd, inner_add_right]
    have hOrthSymm : ⟪q i0, p i0⟫ = 0 := by rw [real_inner_comm]; exact hpqInner i0
    rw [hOrthSymm, zero_add, real_inner_self_eq_norm_sq]
  have hSigmaX0 : bestKTermErrL2 k x0 ^ 2 ≤ ‖q i0‖ ^ 2 * ‖p i0‖ ^ 2 := by
    have hDrop := bestKTermErrL2_sq_le_sub_coord_sq hk x0 i0
    rw [vecL2Sq_ofLp_eq_norm_sq, hQ0Coord] at hDrop
    have hP0Eq : ‖p i0‖ ^ 2 = 1 - ‖q i0‖ ^ 2 := by linarith [hpqPyth i0]
    have hFactor : ‖q i0‖ ^ 2 - (‖q i0‖ ^ 2) ^ 2 = ‖q i0‖ ^ 2 * ‖p i0‖ ^ 2 := by
      rw [hP0Eq]
      ring
    linarith
  have hInstSq : ‖p i0‖ ^ 2 ≤ C₀ ^ 2 * (‖q i0‖ ^ 2 * ‖p i0‖ ^ 2) := by
    have h1 := hInst.2 x0
    have h2 : vecL2 (x0 - Δ (Φ x0)) ^ 2 ≤ (C₀ * bestKTermErrL2 k x0) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [hErrSq, mul_pow] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left hSigmaX0 (sq_nonneg C₀))
  have hOneLe : 1 ≤ C₀ ^ 2 * ‖q i0‖ ^ 2 := by
    nlinarith
  have hC0Pos : 0 < C₀ := by
    by_contra hNot
    have hC0Zero : C₀ = 0 := le_antisymm (not_lt.1 hNot) hInst.1
    subst hC0Zero
    linarith
  have hNLe : (N : ℝ) ≤ (m : ℝ) * C₀ ^ 2 := by
    have hNRealPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hNPos
    have hDivQ : ‖q i0‖ ^ 2 ≤ (m : ℝ) / (N : ℝ) := (le_div_iff₀ hNRealPos).2 (by linarith)
    have hMul : 1 ≤ C₀ ^ 2 * ((m : ℝ) / (N : ℝ)) :=
      hOneLe.trans (mul_le_mul_of_nonneg_left hDivQ (sq_nonneg C₀))
    have hClear : (N : ℝ) ≤ (N : ℝ) * (C₀ ^ 2 * ((m : ℝ) / (N : ℝ))) :=
      by nlinarith
    have hSimp : (N : ℝ) * (C₀ ^ 2 * ((m : ℝ) / (N : ℝ))) = (m : ℝ) * C₀ ^ 2 := by
      field_simp [hNRealPos.ne']
    linarith
  have hMRealPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hC0SqPos : 0 < C₀ ^ 2 := sq_pos_of_pos hC0Pos
  have hDivC0 : (N : ℝ) / C₀ ^ 2 ≤ (m : ℝ) := (div_le_iff₀ hC0SqPos).2 (by linarith)
  have hDivM : (N : ℝ) / (m : ℝ) ≤ C₀ ^ 2 := (div_le_iff₀ hMRealPos).2 (by linarith)
  have hSqrt : Real.sqrt ((N : ℝ) / (m : ℝ)) ≤ C₀ := by
    have h1 := Real.sqrt_le_sqrt hDivM
    rwa [Real.sqrt_sq hC0Pos.le] at h1
  exact ⟨hC0Pos, hNLe, hDivC0, hSqrt⟩

/-- **Boundary-Guard Necessity Witnesses (`k = 0`, `m = N`, and `m = 0`):**
Demonstrates why every guard (`1 ≤ k`, `1 ≤ m`, `m < N`) in `cdd09_theorem_5_1_l2_l2_barrier`
is strictly necessary:
1. At `k = 0` (`m = 1 < N = 10`, `Φ = 0`, `Δ = 0`, `C₀ = 1`), `HasUniformL2L2InstOpt Φ Δ 0 1`
   holds trivially while `m < N / C₀²` (`1 < 10`);
2. At `m = N = 10` (`Φ = id`, `Δ = id`, `C₀ = 0`), `HasUniformL2L2InstOpt Φ Δ k 0` holds for
   every `k` while `m · C₀² = 0 < N`;
3. At `m = 0` (`1 ≤ k`, `1 ≤ N`), no `(Φ, Δ, C₀)` can satisfy `HasUniformL2L2InstOpt Φ Δ k C₀`. -/
theorem cdd09_boundary_necessity_witnesses :
    (HasUniformL2L2InstOpt (0 : (Fin 10 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) (fun _ => 0) 0 1 ∧
      (1 : ℝ) < (10 : ℝ) / (1 : ℝ) ^ 2) ∧
    (∀ k : ℕ, HasUniformL2L2InstOpt (LinearMap.id : (Fin 10 → ℝ) →ₗ[ℝ] (Fin 10 → ℝ)) id k 0 ∧
      (10 : ℝ) * (0 : ℝ) ^ 2 < 10) ∧
    (∀ {N k : ℕ}, 1 ≤ N → 1 ≤ k →
      ∀ (Φ : (Fin N → ℝ) →ₗ[ℝ] (Fin 0 → ℝ)) (Δ : (Fin 0 → ℝ) → (Fin N → ℝ)) (C₀ : ℝ),
        ¬ HasUniformL2L2InstOpt Φ Δ k C₀) := by
  refine ⟨⟨⟨by norm_num, fun x => ?_⟩, by norm_num⟩, fun k => ⟨⟨le_rfl, fun x => ?_⟩, by norm_num⟩, ?_⟩
  · simp only [sub_zero, one_mul, bestKTermErrL2_zero_k, le_rfl]
  · simp [vecL2, vecL2Sq]
  · intro N k hN hk Φ Δ C₀ hInst
    let i0 : Fin N := ⟨0, by omega⟩
    let x1 : Fin N → ℝ := fun i => if i = i0 then 1 else 0
    let x2 : Fin N → ℝ := fun i => if i = i0 then -1 else 0
    have hPhi12 : Φ x1 = Φ x2 := by
      ext j
      exact Fin.elim0 j
    have hSp1 : IsSparse k x1 := by
      have hSub : vecSupport x1 ⊆ {i0} := by
        intro i hi
        classical
        simp only [vecSupport, Finset.mem_filter, Finset.mem_univ, true_and, x1] at hi
        by_contra hNe
        rw [Finset.mem_singleton] at hNe
        simp only [hNe, ↓reduceIte] at hi
        exact hi rfl
      exact (Finset.card_le_card hSub).trans (by simpa using hk)
    have hSp2 : IsSparse k x2 := by
      have hSub : vecSupport x2 ⊆ {i0} := by
        intro i hi
        classical
        simp only [vecSupport, Finset.mem_filter, Finset.mem_univ, true_and, x2] at hi
        by_contra hNe
        rw [Finset.mem_singleton] at hNe
        simp only [hNe, ↓reduceIte] at hi
        exact hi rfl
      exact (Finset.card_le_card hSub).trans (by simpa using hk)
    have hEq1 : Δ (Φ x1) = x1 := by
      have h1 := hInst.2 x1
      rw [bestKTermErrL2_eq_zero_of_sparse hSp1, mul_zero] at h1
      have hSq0 : vecL2Sq (x1 - Δ (Φ x1)) = 0 := by
        have hNN : 0 ≤ vecL2Sq (x1 - Δ (Φ x1)) := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hZero : vecL2 (x1 - Δ (Φ x1)) = 0 := le_antisymm h1 (Real.sqrt_nonneg _)
        unfold vecL2 at hZero
        rwa [Real.sqrt_eq_zero hNN] at hZero
      ext i
      have hi : ((x1 - Δ (Φ x1)) i) ^ 2 ≤ vecL2Sq (x1 - Δ (Φ x1)) :=
        Finset.single_le_sum (f := fun j => ((x1 - Δ (Φ x1)) j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have hDiff0 : (x1 - Δ (Φ x1)) i = 0 :=
        sq_eq_zero_iff.1 (le_antisymm (hi.trans hSq0.le) (sq_nonneg _))
      exact (sub_eq_zero.1 hDiff0).symm
    have hEq2 : Δ (Φ x2) = x2 := by
      have h2 := hInst.2 x2
      rw [bestKTermErrL2_eq_zero_of_sparse hSp2, mul_zero] at h2
      have hSq0 : vecL2Sq (x2 - Δ (Φ x2)) = 0 := by
        have hNN : 0 ≤ vecL2Sq (x2 - Δ (Φ x2)) := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hZero : vecL2 (x2 - Δ (Φ x2)) = 0 := le_antisymm h2 (Real.sqrt_nonneg _)
        unfold vecL2 at hZero
        rwa [Real.sqrt_eq_zero hNN] at hZero
      ext i
      have hi : ((x2 - Δ (Φ x2)) i) ^ 2 ≤ vecL2Sq (x2 - Δ (Φ x2)) :=
        Finset.single_le_sum (f := fun j => ((x2 - Δ (Φ x2)) j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have hDiff0 : (x2 - Δ (Φ x2)) i = 0 :=
        sq_eq_zero_iff.1 (le_antisymm (hi.trans hSq0.le) (sq_nonneg _))
      exact (sub_eq_zero.1 hDiff0).symm
    have hContra : x1 i0 = x2 i0 := by
      rw [← hEq1, hPhi12, hEq2]
    simp [x1, x2] at hContra
    norm_num at hContra

/-- Triangle inequality for `vecL2`. -/
theorem vecL2_add_le {N : ℕ} (x y : Fin N → ℝ) :
    vecL2 (x + y) ≤ vecL2 x + vecL2 y := by
  let ux : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 x
  let uy : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 y
  have hL : vecL2 (x + y) = ‖ux + uy‖ := vecL2_ofLp_eq_norm (ux + uy)
  have hX : vecL2 x = ‖ux‖ := vecL2_ofLp_eq_norm ux
  have hY : vecL2 y = ‖uy‖ := vecL2_ofLp_eq_norm uy
  rw [hL, hX, hY]
  exact norm_add_le ux uy

/-- Norm symmetry `vecL2 (-x) = vecL2 x`. -/
theorem vecL2_neg {N : ℕ} (x : Fin N → ℝ) : vecL2 (-x) = vecL2 x := by
  unfold vecL2 vecL2Sq
  simp

/-- Subtractive triangle inequality `vecL2 (x - z) ≤ vecL2 (x - y) + vecL2 (y - z)`. -/
theorem vecL2_sub_le {N : ℕ} (x y z : Fin N → ℝ) :
    vecL2 (x - z) ≤ vecL2 (x - y) + vecL2 (y - z) := by
  have hEq : x - z = (x - y) + (y - z) := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  rw [hEq]
  exact vecL2_add_le _ _

/-- **Contrast (`ℓ₂/ℓ₁` Instance Optimality from `RIP-2`):**
Unlike `ℓ₂/ℓ₂` (which hits the `m ≥ N / C₀²` barrier), `RIP-2` of order `2k` with `δ < 1/3`
yields uniform **`ℓ₂/ℓ₁`** instance optimality for any `ℓ₁` minimizer `xHat`:
`‖xHat - z‖₂ ≤ (4 / ((1 - ρ) √k)) · σ_k(z)₁`, where `ρ = δ / (1 - 2δ) < 1`. -/
theorem rip2_implies_l2_l1_inst_opt {N m k : ℕ} (hk : 1 ≤ k)
    (Φ : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ)) {δ : ℝ}
    (hRIP : HasRIP2 Φ (2 * k) δ) (hδ : δ < 1 / 3) :
    ∀ (z xHat : Fin N → ℝ), Φ xHat = Φ z → vecL1 xHat ≤ vecL1 z →
      vecL2 (xHat - z) ≤ (4 / ((1 - δ / (1 - 2 * δ)) * Real.sqrt (k : ℝ))) * bestKTermErrL1 k z := by
  intro z xHat hPhi hMin
  let ρ : ℝ := δ / (1 - 2 * δ)
  have hL2NSP : HasL2NullSpaceProp Φ k ρ := rip2_implies_l2_nsp Φ hRIP hδ
  have hL1NSP : HasNullSpaceProp Φ k ρ := rip2_implies_nsp Φ hRIP hδ
  have hRho0 : 0 ≤ ρ := hL1NSP.1
  have hρ1 : ρ < 1 := hL1NSP.2.1
  have hOneSubRho : 0 < 1 - ρ := by linarith
  have hkPos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hSqrtKPos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.2 hkPos
  obtain ⟨S, hSCard, hSErr⟩ := exists_optimal_kSparse_l1 k z
  let v : Fin N → ℝ := xHat - z
  have hvKer : Φ v = 0 := by
    dsimp [v]
    rw [map_sub, hPhi, sub_self]
  let π : Equiv.Perm (Fin N) := Tuple.sort (fun i => |v i|)
  let τ : Equiv.Perm (Fin N) := Fin.revPerm.trans π
  have hTauAnti : ∀ j₁ j₂ : Fin N, j₁ ≤ j₂ → |v (τ j₂)| ≤ |v (τ j₁)| := by
    intro j₁ j₂ hj
    exact Tuple.monotone_sort (fun i => |v i|) (Fin.rev_le_rev.2 hj)
  let B0 : Finset (Fin N) :=
    (Finset.univ.filter fun j : Fin N => j.1 < k).map τ.toEmbedding
  have hB0Card : B0.card ≤ k := by
    rw [Finset.card_map]
    have hInj : Set.InjOn Fin.val (Finset.univ.filter fun j : Fin N => j.1 < k : Set (Fin N)) :=
      fun a _ b _ h => Fin.ext h
    have hLe : (Finset.univ.filter fun j : Fin N => j.1 < k).card ≤ (Finset.range k).card := by
      refine Finset.card_le_card_of_injOn Fin.val (fun j hj => ?_) hInj
      rw [Finset.mem_coe, Finset.mem_filter] at hj
      exact Finset.mem_range.2 hj.2
    simpa using hLe
  have hOrder : ∀ {i j : Fin N}, j ∈ B0 → i ∉ B0 → |v i| ≤ |v j| := by
    intro i j hj hiOut
    rcases Finset.mem_map.1 hj with ⟨jj, hjj, rfl⟩
    rw [Finset.mem_filter] at hjj
    let ji := τ.symm i
    have hjiGe : k ≤ ji.1 := by
      by_contra hLt
      have : ji ∈ Finset.univ.filter fun u : Fin N => u.1 < k :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
      have hiIn : i ∈ B0 := Finset.mem_map.2 ⟨ji, this, by simp [ji]⟩
      exact hiOut hiIn
    have hjLe : jj ≤ ji := Nat.le_trans (Nat.le_of_lt hjj.2) hjiGe
    have hiEq : τ ji = i := by simp [ji]
    rw [← hiEq]
    exact hTauAnti jj ji hjLe
  have hVSplit : v = restrictVec B0 v + restrictVec B0ᶜ v := by
    ext i
    dsimp [restrictVec]
    by_cases hi : i ∈ B0
    · simp [hi]
    · simp [hi]
  have hPartB0 : Real.sqrt (k : ℝ) * vecL2 (restrictVec B0 v) ≤ ρ * ∑ i ∈ B0ᶜ, |v i| :=
    hL2NSP.2.2 v hvKer B0 hB0Card
  have hPartComp : Real.sqrt (k : ℝ) * vecL2 (restrictVec B0ᶜ v) ≤ ∑ i ∈ B0ᶜ, |v i| := by
    by_cases hCompEmpty : B0ᶜ = ∅
    · have hZero : restrictVec B0ᶜ v = 0 := by
        ext i
        have hi : i ∉ B0ᶜ := by simp [hCompEmpty]
        simp [restrictVec, hi]
      rw [hZero]
      have hL2Zero : vecL2 (0 : Fin N → ℝ) = 0 := by simp [vecL2, vecL2Sq]
      rw [hL2Zero, mul_zero]
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    · have hB0Full : B0.card = k := by
        obtain ⟨iOut, hiOut⟩ := Finset.nonempty_iff_ne_empty.2 hCompEmpty
        rw [Finset.mem_compl] at hiOut
        let ji := τ.symm iOut
        have hjiGe : k ≤ ji.1 := by
          by_contra hLt
          exact hiOut (Finset.mem_map.2 ⟨ji, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩,
            by simp [ji]⟩)
        have hkN : k ≤ N := hjiGe.trans (Nat.le_of_lt ji.2)
        rw [Finset.card_map]
        trans (Finset.range k).card
        · refine Finset.card_bij (fun (j : Fin N) _ => (j.1 : ℕ)) ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_filter] at hj
            exact Finset.mem_range.2 hj.2
          · intro a _ b _ h
            exact Fin.ext h
          · intro m hm
            rw [Finset.mem_range] at hm
            exact ⟨⟨m, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩, rfl⟩
        · exact Finset.card_range k
      have hTailCoord : ∀ i ∈ B0ᶜ, (k : ℝ) * |v i| ≤ ∑ j ∈ B0, |v j| := by
        intro i hi
        have hiOut : i ∉ B0 := Finset.mem_compl.1 hi
        have hLe : ∀ j ∈ B0, |v i| ≤ |v j| := fun j hj => hOrder hj hiOut
        have hSum := Finset.sum_le_sum (s := B0) fun j hj => hLe j hj
        rw [Finset.sum_const, hB0Full, nsmul_eq_mul] at hSum
        exact hSum
      have hL2SqComp : (k : ℝ) * vecL2Sq (restrictVec B0ᶜ v) ≤ (∑ i ∈ B0ᶜ, |v i|) ^ 2 := by
        have hSub : vecL2Sq (restrictVec B0ᶜ v) = ∑ i ∈ B0ᶜ, |v i| * |v i| := by
          unfold vecL2Sq restrictVec
          rw [← Finset.sum_add_sum_compl B0ᶜ]
          have hIn : (∑ i ∈ B0ᶜ, (if i ∈ B0ᶜ then v i else 0) ^ 2) = ∑ i ∈ B0ᶜ, |v i| * |v i| := by
            refine Finset.sum_congr rfl fun i hi => ?_
            simp only [hi, ↓reduceIte]
            rw [← sq_abs, sq]
          have hOut : (∑ i ∈ (B0ᶜ)ᶜ, (if i ∈ B0ᶜ then v i else 0) ^ 2) = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hNot : i ∉ B0ᶜ := Finset.mem_compl.1 hi
            simp only [hNot, ↓reduceIte]
            ring
          linarith
        rw [hSub, Finset.mul_sum]
        calc
          ∑ i ∈ B0ᶜ, (k : ℝ) * (|v i| * |v i|)
              = ∑ i ∈ B0ᶜ, ((k : ℝ) * |v i|) * |v i| := by
                refine Finset.sum_congr rfl fun i _ => by ring
          _ ≤ ∑ i ∈ B0ᶜ, (∑ j ∈ B0, |v j|) * |v i| :=
              Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hTailCoord i hi) (abs_nonneg _)
          _ = (∑ j ∈ B0, |v j|) * ∑ i ∈ B0ᶜ, |v i| := (Finset.mul_sum B0ᶜ _ _).symm
          _ ≤ (ρ * ∑ i ∈ B0ᶜ, |v i|) * ∑ i ∈ B0ᶜ, |v i| := by
              refine mul_le_mul_of_nonneg_right (hL1NSP.2.2 v hvKer B0 hB0Card)
                (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          _ ≤ (1 * ∑ i ∈ B0ᶜ, |v i|) * ∑ i ∈ B0ᶜ, |v i| := by
              refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
              exact mul_le_mul_of_nonneg_right hρ1.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          _ = (∑ i ∈ B0ᶜ, |v i|) ^ 2 := by ring
      have hSqrt := Real.sqrt_le_sqrt hL2SqComp
      have hL : Real.sqrt ((k : ℝ) * vecL2Sq (restrictVec B0ᶜ v)) =
          Real.sqrt (k : ℝ) * vecL2 (restrictVec B0ᶜ v) := by
        unfold vecL2
        exact Real.sqrt_mul hkPos.le _
      have hR : Real.sqrt ((∑ i ∈ B0ᶜ, |v i|) ^ 2) = ∑ i ∈ B0ᶜ, |v i| :=
        Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      linarith
  have hBoth : Real.sqrt (k : ℝ) * vecL2 v ≤ 2 * ∑ i ∈ B0ᶜ, |v i| := by
    have hSumNorm : vecL2 v ≤ vecL2 (restrictVec B0 v) + vecL2 (restrictVec B0ᶜ v) := by
      conv_lhs => rw [hVSplit]
      exact vecL2_add_le _ _
    have hMul : Real.sqrt (k : ℝ) * vecL2 v ≤
        Real.sqrt (k : ℝ) * vecL2 (restrictVec B0 v) +
          Real.sqrt (k : ℝ) * vecL2 (restrictVec B0ᶜ v) := by
      calc
        Real.sqrt (k : ℝ) * vecL2 v
            ≤ Real.sqrt (k : ℝ) * (vecL2 (restrictVec B0 v) + vecL2 (restrictVec B0ᶜ v)) :=
              mul_le_mul_of_nonneg_left hSumNorm hSqrtKPos.le
        _ = Real.sqrt (k : ℝ) * vecL2 (restrictVec B0 v) +
              Real.sqrt (k : ℝ) * vecL2 (restrictVec B0ᶜ v) := by ring
    have hRhoLe1 : ρ * ∑ i ∈ B0ᶜ, |v i| ≤ ∑ i ∈ B0ᶜ, |v i| := by
      have hNN : 0 ≤ ∑ i ∈ B0ᶜ, |v i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      nlinarith
    linarith
  have hSumCompS : ∑ i ∈ Sᶜ, |v i| ≤ (2 / (1 - ρ)) * bestKTermErrL1 k z := by
    have hTriS : (∑ i ∈ S, |z i|) - ∑ i ∈ S, |v i| ≤ ∑ i ∈ S, |xHat i| := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 := abs_add_le (xHat i) (-v i)
      have h2 : xHat i + -v i = z i := by dsimp [v]; ring
      rw [h2, abs_neg] at h1
      linarith
    have hTriC : (∑ i ∈ Sᶜ, |v i|) - ∑ i ∈ Sᶜ, |z i| ≤ ∑ i ∈ Sᶜ, |xHat i| := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 := abs_add_le (xHat i) (-z i)
      have h2 : xHat i + -z i = v i := by dsimp [v]; ring
      rw [h2, abs_neg] at h1
      linarith
    have hSplitZ : vecL1 z = (∑ i ∈ S, |z i|) + ∑ i ∈ Sᶜ, |z i| := by
      unfold vecL1; rw [Finset.sum_add_sum_compl]
    have hSplitHat : vecL1 xHat = (∑ i ∈ S, |xHat i|) + ∑ i ∈ Sᶜ, |xHat i| := by
      unfold vecL1; rw [Finset.sum_add_sum_compl]
    have hSBd := hL1NSP.2.2 v hvKer S hSCard
    have hClear : (1 - ρ) * ∑ i ∈ Sᶜ, |v i| ≤ 2 * ∑ i ∈ Sᶜ, |z i| := by linarith
    rw [hSErr] at hClear
    rw [div_mul_eq_mul_div, le_div_iff₀ hOneSubRho]
    linarith
  have hB0CompLeSComp : ∑ i ∈ B0ᶜ, |v i| ≤ ∑ i ∈ Sᶜ, |v i| := by
    have hTopS : ∑ i ∈ S, |v i| ≤ ∑ i ∈ B0, |v i| := by
      by_cases hSub : (S \ B0) = ∅
      · exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.sdiff_eq_empty_iff_subset.1 hSub) (fun _ _ _ => abs_nonneg _)
      · have hNe : (S \ B0).Nonempty := Finset.nonempty_iff_ne_empty.2 hSub
        have hB0Eq : B0.card = k := by
          obtain ⟨iOut, hiOut⟩ := hNe
          have hiNot : iOut ∉ B0 := (Finset.mem_sdiff.1 hiOut).2
          let ji := τ.symm iOut
          have hjiGe : k ≤ ji.1 := by
            by_contra hLt
            exact hiNot (Finset.mem_map.2 ⟨ji, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩,
              by simp [ji]⟩)
          have hkN : k ≤ N := hjiGe.trans (Nat.le_of_lt ji.2)
          rw [Finset.card_map]
          trans (Finset.range k).card
          · refine Finset.card_bij (fun (j : Fin N) _ => (j.1 : ℕ)) ?_ ?_ ?_
            · intro j hj; rw [Finset.mem_filter] at hj; exact Finset.mem_range.2 hj.2
            · intro a _ b _ h; exact Fin.ext h
            · intro m hm; rw [Finset.mem_range] at hm
              exact ⟨⟨m, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩, rfl⟩
          · exact Finset.card_range k
        obtain ⟨i0, hi0Mem, hi0Max⟩ := Finset.exists_max_image (S \ B0) (fun i => |v i|) hNe
        have hCardLe : (S \ B0).card ≤ (B0 \ S).card := by
          have h1 := Finset.card_sdiff_add_card_inter S B0
          have h2 := Finset.card_sdiff_add_card_inter B0 S
          rw [Finset.inter_comm] at h2
          omega
        have hDiffSum : ∑ i ∈ S \ B0, |v i| ≤ ∑ j ∈ B0 \ S, |v j| := by
          have hi0Out : i0 ∉ B0 := (Finset.mem_sdiff.1 hi0Mem).2
          calc
            ∑ i ∈ S \ B0, |v i| ≤ ∑ _i ∈ S \ B0, |v i0| :=
              Finset.sum_le_sum fun i hi => hi0Max i hi
            _ = ((S \ B0).card : ℝ) * |v i0| := by simp [nsmul_eq_mul]
            _ ≤ ((B0 \ S).card : ℝ) * |v i0| :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.2 hCardLe) (abs_nonneg _)
            _ = ∑ _j ∈ B0 \ S, |v i0| := by simp [nsmul_eq_mul]
            _ ≤ ∑ j ∈ B0 \ S, |v j| :=
              Finset.sum_le_sum fun j hj => hOrder (Finset.mem_sdiff.1 hj).1 hi0Out
        have hDisjInterSdiff : ∀ A B : Finset (Fin N), Disjoint (A ∩ B) (A \ B) := fun A B =>
          Finset.disjoint_left.2 fun _ hx1 hx2 =>
            (Finset.mem_sdiff.1 hx2).2 (Finset.mem_inter.1 hx1).2
        have hSsplit : ∑ i ∈ S, |v i| = (∑ i ∈ S ∩ B0, |v i|) + ∑ i ∈ S \ B0, |v i| := by
          have h1 := Finset.sum_union (hDisjInterSdiff S B0) (f := fun i => |v i|)
          have hU : (S ∩ B0) ∪ (S \ B0) = S := by
            ext j; by_cases hj : j ∈ B0 <;> simp [hj]
          rw [hU] at h1
          exact h1
        have hBsplit : ∑ i ∈ B0, |v i| = (∑ i ∈ S ∩ B0, |v i|) + ∑ j ∈ B0 \ S, |v j| := by
          have h1 := Finset.sum_union (hDisjInterSdiff B0 S) (f := fun i => |v i|)
          have hU : (B0 ∩ S) ∪ (B0 \ S) = B0 := by
            ext j; by_cases hj : j ∈ S <;> simp [hj]
          rw [hU, Finset.inter_comm B0 S] at h1
          exact h1
        linarith
    have hTot1 : ∑ i : Fin N, |v i| = (∑ i ∈ B0, |v i|) + ∑ i ∈ B0ᶜ, |v i| := by
      rw [Finset.sum_add_sum_compl]
    have hTot2 : ∑ i : Fin N, |v i| = (∑ i ∈ S, |v i|) + ∑ i ∈ Sᶜ, |v i| := by
      rw [Finset.sum_add_sum_compl]
    linarith
  have hSharp : Real.sqrt (k : ℝ) * vecL2 v ≤ (4 / (1 - ρ)) * bestKTermErrL1 k z := by
    calc
      Real.sqrt (k : ℝ) * vecL2 v ≤ 2 * ∑ i ∈ B0ᶜ, |v i| := hBoth
      _ ≤ 2 * ∑ i ∈ Sᶜ, |v i| := by linarith
      _ ≤ 2 * ((2 / (1 - ρ)) * bestKTermErrL1 k z) := by linarith
      _ = (4 / (1 - ρ)) * bestKTermErrL1 k z := by ring
  have hFinal : vecL2 v ≤ ((4 / (1 - ρ)) * bestKTermErrL1 k z) / Real.sqrt (k : ℝ) :=
    (le_div_iff₀ hSqrtKPos).2 (by linarith)
  have hEqR : ((4 / (1 - ρ)) * bestKTermErrL1 k z) / Real.sqrt (k : ℝ) =
      (4 / ((1 - ρ) * Real.sqrt (k : ℝ))) * bestKTermErrL1 k z := by
    field_simp [hOneSubRho.ne', hSqrtKPos.ne']
  linarith

end CDD09Barrier

/-! ## Section 3: Exact `2 × 10` Rational RREF Witness (`0.9222 ≥ 0.80` / `3.5857 ≥ √5`) -/

section Concrete2x10Witness

/-- First row of the `2 × 10` RREF witness matrix (`‖u‖² = 14`). -/
def cdd09Row0 : Fin 10 → ℚ :=
  ![1, 0, 2, 2, 1, 1, 1, 1, 1, 0]

/-- Second row of the `2 × 10` RREF witness matrix (`‖v‖² = 14`, `u · v = 4`, `det G = 180`). -/
def cdd09Row1 : Fin 10 → ℚ :=
  ![0, 1, 2, 0, 2, -1, -1, 1, -1, 1]

/-- Exact `2 × 10` rational sensing map `cdd09WitnessPhiRat : ℚ¹⁰ → ℚ²`. -/
def cdd09WitnessPhiRat (x : Fin 10 → ℚ) : Fin 2 → ℚ :=
  ![∑ j : Fin 10, cdd09Row0 j * x j, ∑ j : Fin 10, cdd09Row1 j * x j]

/-- Real lift `cdd09WitnessPhi : (Fin 10 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)` of the `2 × 10` RREF witness. -/
noncomputable def cdd09WitnessPhi : (Fin 10 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x := ![∑ j : Fin 10, (cdd09Row0 j : ℝ) * x j,
    ∑ j : Fin 10, (cdd09Row1 j : ℝ) * x j]
  map_add' x y := by
    ext i
    fin_cases i <;> (dsimp; simp_rw [mul_add, Finset.sum_add_distrib])
  map_smul' c x := by
    ext i
    fin_cases i
    · dsimp
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    · dsimp
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring

/-- Exact orthogonal projection `(I - P) e₀ = (7/90) u - (1/45) v` of `e₀` onto `(ker Φ)ᗮ`. -/
def cdd09WitnessQ0Rat : Fin 10 → ℚ :=
  fun j => (7 / 90 : ℚ) * cdd09Row0 j - (1 / 45 : ℚ) * cdd09Row1 j

/-- Real lift of `cdd09WitnessQ0Rat`. -/
noncomputable def cdd09WitnessQ0 : Fin 10 → ℝ :=
  fun j => (cdd09WitnessQ0Rat j : ℝ)

/-- Exact squared norms `q_i = ‖(I - P) e_i‖²` across all `10` standard basis vectors,
with denominator `90`: `[7, 7, 40, 28, 27, 18, 18, 10, 18, 7] / 90`. -/
def cdd09WitnessQDiag90 : Fin 10 → Int :=
  ![7, 7, 40, 28, 27, 18, 18, 10, 18, 7]

/-- Exact squared kernel-projection norms `p_i = ‖P e_i‖² = 1 - q_i` with denominator `90`:
`[83, 83, 50, 62, 63, 72, 72, 80, 72, 83] / 90`. -/
def cdd09WitnessPDiag90 : Fin 10 → Int :=
  ![83, 83, 50, 62, 63, 72, 72, 80, 72, 83]

/-- Choice-free `decide` verification of the `2 × 10` RREF Gram identity, exact `×90` diagonal
orthogonal-projection vector `[7, 7, 40, 28, 27, 18, 18, 10, 18, 7]`, trace `180 = 2 * 90`,
maximum kernel norm `83 / 90 ≥ 0.9222 > 0.80`, and exact `√(90/7)` decimal bracket around `3.5857 ≥ √5`. -/
theorem cdd09_2x10_rref_witness_decide :
    let u : Fin 10 → Int := ![1, 0, 2, 2, 1, 1, 1, 1, 1, 0]
    let v : Fin 10 → Int := ![0, 1, 2, 0, 2, -1, -1, 1, -1, 1]
    (u 0 = 1 ∧ u 1 = 0 ∧ v 0 = 0 ∧ v 1 = 1) ∧
    (∑ j : Fin 10, u j * u j = 14) ∧
    (∑ j : Fin 10, v j * v j = 14) ∧
    (∑ j : Fin 10, u j * v j = 4) ∧
    (∀ j : Fin 10,
      7 * (u j) ^ 2 - 4 * (u j * v j) + 7 * (v j) ^ 2 = cdd09WitnessQDiag90 j) ∧
    (∀ j : Fin 10, cdd09WitnessQDiag90 j + cdd09WitnessPDiag90 j = 90) ∧
    (∑ j : Fin 10, cdd09WitnessQDiag90 j = 180) ∧
    (10000 * cdd09WitnessPDiag90 0 ≥ 90 * 9222 ∧ (9222 : Int) ≥ 8000) ∧
    ((35856 : Int) ^ 2 * 7 < 90 * 10000 ^ 2 ∧ 90 * 10000 ^ 2 < (35857 : Int) ^ 2 * 7 ∧
      (90 : Int) > 5 * 7) := by
  decide

private lemma sum_fin10 {α : Type*} [AddCommMonoid α] (f : Fin 10 → α) :
    ∑ j : Fin 10, f j = f 0 + (f 1 + (f 2 + (f 3 + (f 4 +
      (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

/-- Exact `2 × 10` rational and real barrier witness:
1. `cdd09WitnessQ0` has the exact same `cdd09WitnessPhi` measurements as `e₀ = (1, 0, …, 0)`
   with `‖e₀ - q₀‖₂² = 83/90` and `‖q₀‖₂² = 7/90`;
2. Every decoder `(Δ, C₀)` achieving uniform `ℓ₂/ℓ₂` instance optimality of order `k ≥ 1` on
   `cdd09WitnessPhi` satisfies `‖e₀ - q₀‖₂² = 83/90 ≥ 9222/10000 ≥ 4/5` (`0.9222 ≥ 0.80`) AND
   `C₀² ≥ 90/7 > (35856/10000)² > 5`, i.e., `C₀ ≥ √(90/7) ≥ 3.5856 > √5` (`3.5857` bracket). -/
theorem cdd09_2x10_rref_witness_exact {k : ℕ} (hk : 1 ≤ k)
    (Δ : (Fin 2 → ℝ) → (Fin 10 → ℝ)) {C₀ : ℝ}
    (hInst : HasUniformL2L2InstOpt cdd09WitnessPhi Δ k C₀) :
    (∑ j : Fin 10, (cdd09WitnessQ0Rat j) ^ 2 = 7 / 90) ∧
    ((83 / 90 : ℝ) ≥ 9222 / 10000 ∧ (9222 / 10000 : ℝ) ≥ 4 / 5) ∧
    ((90 / 7 : ℝ) ≤ C₀ ^ 2 ∧
      (35856 / 10000 : ℝ) < Real.sqrt (90 / 7) ∧
      Real.sqrt (90 / 7) < (35857 / 10000 : ℝ) ∧
      Real.sqrt 5 < Real.sqrt (90 / 7) ∧
      Real.sqrt (90 / 7) ≤ C₀) := by
  have hQ0RatSq : ∑ j : Fin 10, (cdd09WitnessQ0Rat j) ^ 2 = 7 / 90 := by
    rw [sum_fin10]
    norm_num [cdd09WitnessQ0Rat, cdd09Row0, cdd09Row1]
  have hQ0Coord0 : cdd09WitnessQ0Rat 0 = 7 / 90 := by
    norm_num [cdd09WitnessQ0Rat, cdd09Row0, cdd09Row1]
  let e0 : Fin 10 → ℝ := fun j => if j = 0 then 1 else 0
  have hPhiEq : cdd09WitnessPhi cdd09WitnessQ0 = cdd09WitnessPhi e0 := by
    ext i
    fin_cases i
    · dsimp [cdd09WitnessPhi]
      have h1 : ∑ j : Fin 10, (cdd09Row0 j : ℝ) * cdd09WitnessQ0 j = 1 := by
        have hRat : ∑ j : Fin 10, cdd09Row0 j * cdd09WitnessQ0Rat j = 1 := by
          rw [sum_fin10]
          norm_num [cdd09WitnessQ0Rat, cdd09Row0, cdd09Row1]
        have hCast : (∑ j : Fin 10, (cdd09Row0 j : ℝ) * cdd09WitnessQ0 j) =
            ((∑ j : Fin 10, cdd09Row0 j * cdd09WitnessQ0Rat j : ℚ) : ℝ) := by
          push_cast [cdd09WitnessQ0]
          rfl
        rw [hCast, hRat]
        norm_num
      have h2 : ∑ j : Fin 10, (cdd09Row0 j : ℝ) * e0 j = 1 := by
        rw [Finset.sum_eq_single (0 : Fin 10) (fun j _ hj => by simp [e0, hj])
          (fun h => absurd (Finset.mem_univ 0) h)]
        norm_num [cdd09Row0, e0]
      linarith
    · dsimp [cdd09WitnessPhi]
      have h1 : ∑ j : Fin 10, (cdd09Row1 j : ℝ) * cdd09WitnessQ0 j = 0 := by
        have hRat : ∑ j : Fin 10, cdd09Row1 j * cdd09WitnessQ0Rat j = 0 := by
          rw [sum_fin10]
          norm_num [cdd09WitnessQ0Rat, cdd09Row0, cdd09Row1]
        have hCast : (∑ j : Fin 10, (cdd09Row1 j : ℝ) * cdd09WitnessQ0 j) =
            ((∑ j : Fin 10, cdd09Row1 j * cdd09WitnessQ0Rat j : ℚ) : ℝ) := by
          push_cast [cdd09WitnessQ0]
          rfl
        rw [hCast, hRat]
        norm_num
      have h2 : ∑ j : Fin 10, (cdd09Row1 j : ℝ) * e0 j = 0 := by
        rw [Finset.sum_eq_single (0 : Fin 10) (fun j _ hj => by simp [e0, hj])
          (fun h => absurd (Finset.mem_univ 0) h)]
        norm_num [cdd09Row1, e0]
      linarith
  have he0Sparse : IsSparse k e0 := by
    have hSub : vecSupport e0 ⊆ {0} := by
      intro j hj
      classical
      simp only [vecSupport, Finset.mem_filter, Finset.mem_univ, true_and, e0] at hj
      by_contra hNe
      simp only [Finset.mem_singleton] at hNe
      simp only [hNe, ↓reduceIte] at hj
      exact hj rfl
    exact (Finset.card_le_card hSub).trans (by simpa using hk)
  have hDecE0 : Δ (cdd09WitnessPhi cdd09WitnessQ0) = e0 := by
    rw [hPhiEq]
    have hRec := hInst.2 e0
    rw [bestKTermErrL2_eq_zero_of_sparse he0Sparse, mul_zero] at hRec
    have hSq0 : vecL2Sq (e0 - Δ (cdd09WitnessPhi e0)) = 0 := by
      have hNN : 0 ≤ vecL2Sq (e0 - Δ (cdd09WitnessPhi e0)) :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hZ : vecL2 (e0 - Δ (cdd09WitnessPhi e0)) = 0 := le_antisymm hRec (Real.sqrt_nonneg _)
      unfold vecL2 at hZ
      rwa [Real.sqrt_eq_zero hNN] at hZ
    ext j
    have hj : ((e0 - Δ (cdd09WitnessPhi e0)) j) ^ 2 ≤ vecL2Sq (e0 - Δ (cdd09WitnessPhi e0)) :=
      Finset.single_le_sum (f := fun i => ((e0 - Δ (cdd09WitnessPhi e0)) i) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have hD0 : (e0 - Δ (cdd09WitnessPhi e0)) j = 0 :=
      sq_eq_zero_iff.1 (le_antisymm (hj.trans hSq0.le) (sq_nonneg _))
    exact (sub_eq_zero.1 hD0).symm
  have hErrSq : vecL2 (cdd09WitnessQ0 - Δ (cdd09WitnessPhi cdd09WitnessQ0)) ^ 2 = 83 / 90 := by
    rw [hDecE0]
    have hSq : vecL2 (cdd09WitnessQ0 - e0) ^ 2 = vecL2Sq (cdd09WitnessQ0 - e0) :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hSq]
    unfold vecL2Sq
    have hRatDiff : ∑ j : Fin 10, (cdd09WitnessQ0Rat j - (if j = 0 then (1 : ℚ) else 0)) ^ 2 =
        83 / 90 := by
      rw [sum_fin10]
      norm_num [cdd09WitnessQ0Rat, cdd09Row0, cdd09Row1]
    have hCast : (∑ j : Fin 10, (cdd09WitnessQ0 j - e0 j) ^ 2) =
        ((∑ j : Fin 10, (cdd09WitnessQ0Rat j - (if j = 0 then (1 : ℚ) else 0)) ^ 2 : ℚ) : ℝ) := by
      push_cast [cdd09WitnessQ0, e0]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> norm_num
    rw [show (∑ j : Fin 10, ((cdd09WitnessQ0 - e0) j) ^ 2) =
        ∑ j : Fin 10, (cdd09WitnessQ0 j - e0 j) ^ 2 from rfl, hCast, hRatDiff]
    norm_num
  have hSigmaSq : bestKTermErrL2 k cdd09WitnessQ0 ^ 2 ≤ (7 / 90 : ℝ) * (83 / 90) := by
    have hDrop := bestKTermErrL2_sq_le_sub_coord_sq hk cdd09WitnessQ0 0
    have hVecSq : vecL2Sq cdd09WitnessQ0 = 7 / 90 := by
      unfold vecL2Sq
      have hCast : (∑ j : Fin 10, (cdd09WitnessQ0 j) ^ 2) =
          ((∑ j : Fin 10, (cdd09WitnessQ0Rat j) ^ 2 : ℚ) : ℝ) := by
        push_cast [cdd09WitnessQ0]
        rfl
      rw [hCast, hQ0RatSq]
      norm_num
    have hCoord : cdd09WitnessQ0 0 = 7 / 90 := by
      dsimp [cdd09WitnessQ0]
      rw [hQ0Coord0]
      norm_num
    rw [hVecSq, hCoord] at hDrop
    linarith
  have hBoundC0Sq : (90 / 7 : ℝ) ≤ C₀ ^ 2 := by
    have h1 := hInst.2 cdd09WitnessQ0
    have h2 : vecL2 (cdd09WitnessQ0 - Δ (cdd09WitnessPhi cdd09WitnessQ0)) ^ 2 ≤
        (C₀ * bestKTermErrL2 k cdd09WitnessQ0) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [hErrSq, mul_pow] at h2
    have h3 : (83 / 90 : ℝ) ≤ C₀ ^ 2 * ((7 / 90 : ℝ) * (83 / 90)) :=
      h2.trans (mul_le_mul_of_nonneg_left hSigmaSq (sq_nonneg C₀))
    linarith
  have hLowBr : (35856 / 10000 : ℝ) < Real.sqrt (90 / 7) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 35856 / 10000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hUpBr : Real.sqrt (90 / 7) < (35857 / 10000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 35857 / 10000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hGtSqrt5 : Real.sqrt 5 < Real.sqrt (90 / 7) :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hSqrtLeC0 : Real.sqrt (90 / 7) ≤ C₀ := by
    have h1 := Real.sqrt_le_sqrt hBoundC0Sq
    rwa [Real.sqrt_sq hInst.1] at h1
  exact ⟨hQ0RatSq, ⟨by norm_num, by norm_num⟩, hBoundC0Sq, hLowBr, hUpBr, hGtSqrt5, hSqrtLeC0⟩

end Concrete2x10Witness

/-! ## Section 4: `Wojtaszczyk '10` Non-Uniform `ℓ₂/ℓ₂` Recovery & Uniform vs. Non-Uniform Gap -/

section WojtaszczykNonUniform

/-- Simultaneous `(ℓ₂, ℓ₁)` quotient property of `Φ` relative to sparsity `k`
(`Wojtaszczyk '10` Thm. 2.1 / Foucart–Rauhut Def. 11.10) on measurement residuals `Φ r`:
for every tail vector `r`, there exists `u` satisfying `Φ u = Φ r`, `‖u‖₂ ≤ d₂ ‖Φ r‖₂`, and
`‖u‖₁ ≤ d₁ √k ‖Φ r‖₂`. Random sub-Gaussian maps attain this at `m = O(k log(eN/k))`. -/
def HasSimultaneousQuotientProp {N m : ℕ} (Φ : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (k : ℕ) (d₂ d₁ : ℝ) : Prop :=
  0 ≤ d₂ ∧ 0 ≤ d₁ ∧
  ∀ r : Fin N → ℝ, ∃ u : Fin N → ℝ, Φ u = Φ r ∧
    vecL2 u ≤ d₂ * vecL2 (Φ r) ∧ vecL1 u ≤ d₁ * Real.sqrt (k : ℝ) * vecL2 (Φ r)

/-- Fixed-signal `ℓ₂`-energy preservation on a vector `r`: `‖Φ r‖₂ ≤ C_r ‖r‖₂`. -/
def PreservesVectorEnergy {N m : ℕ} (Φ : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (r : Fin N → ℝ) (C_r : ℝ) : Prop :=
  0 ≤ C_r ∧ vecL2 (Φ r) ≤ C_r * vecL2 r

/-- Best `k`-term `ℓ₂` support existence via `Finset.inf'`. -/
theorem exists_optimal_kSparse_l2 {N : ℕ} (k : ℕ) (x : Fin N → ℝ) :
    ∃ S : Finset (Fin N), S.card ≤ k ∧ vecL2 (restrictVec Sᶜ x) = bestKTermErrL2 k x := by
  unfold bestKTermErrL2 bestKTermErrL2Sq
  obtain ⟨S, hSMem, hSEq⟩ := Finset.exists_mem_eq_inf'
    ⟨∅, empty_mem_kSparseSupports N k⟩ (fun S => vecL2Sq (restrictVec Sᶜ x))
  refine ⟨S, (Finset.mem_filter.1 hSMem).2, ?_⟩
  unfold vecL2
  rw [hSEq]

/-- Basis-pursuit (`ℓ₁`-minimization) optimality predicate `IsL1MinimizerFor Φ y xHat`:
`Φ xHat = y` and `‖xHat‖₁ ≤ ‖w‖₁` for all feasible `Φ w = y`. -/
def IsL1MinimizerFor {N m : ℕ} (Φ : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (y : Fin m → ℝ) (xHat : Fin N → ℝ) : Prop :=
  Φ xHat = y ∧ ∀ w : Fin N → ℝ, Φ w = y → vecL1 xHat ≤ vecL1 w

/-- **`Wojtaszczyk '10` Non-Uniform `ℓ₂/ℓ₂` Instance Optimality (`doi:10.1007/s10208-009-9046-4`):**
For a **fixed** signal `x` with best `k`-term support `S` and tail `r = x_{Sᶜ}`, if `Φ` satisfies:
1. `HasRIP2 Φ (2 * k) δ` with `δ < 1/3` (held with high probability at `m = O(k log(N/k))`),
2. `HasSimultaneousQuotientProp Φ k d₂ d₁` (likewise at `m = O(k log(N/k))`), and
3. fixed-tail `ℓ₂`-energy preservation `PreservesVectorEnergy Φ r C_r`,
then any `ℓ₁`-minimizer `xHat` (`IsL1MinimizerFor Φ (Φ x) xHat`) achieves **full `ℓ₂/ℓ₂` instance
optimality** at `x`:
`‖xHat - x‖₂ ≤ ((4 / (1 - δ/(1-2δ))) · d₁ · C_r + d₂ · C_r + 1) · σ_k(x)₂`. -/
theorem wojtaszczyk_nonuniform_l2_l2_recovery {N m k : ℕ} (hk : 1 ≤ k)
    (Φ : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ)) {δ d₂ d₁ C_r : ℝ}
    (hRIP : HasRIP2 Φ (2 * k) δ) (hδ : δ < 1 / 3)
    (hQuot : HasSimultaneousQuotientProp Φ k d₂ d₁)
    (x : Fin N → ℝ) :
    ∃ S : Finset (Fin N), S.card ≤ k ∧
      vecL2 (restrictVec Sᶜ x) = bestKTermErrL2 k x ∧
      (PreservesVectorEnergy Φ (restrictVec Sᶜ x) C_r →
        ∀ xHat : Fin N → ℝ, IsL1MinimizerFor Φ (Φ x) xHat →
          vecL2 (xHat - x) ≤
            ((4 / (1 - δ / (1 - 2 * δ))) * d₁ * C_r + d₂ * C_r + 1) * bestKTermErrL2 k x) := by
  obtain ⟨S, hSCard, hSErr⟩ := exists_optimal_kSparse_l2 k x
  refine ⟨S, hSCard, hSErr, fun hTail xHat hMin => ?_⟩
  let xS : Fin N → ℝ := restrictVec S x
  let r : Fin N → ℝ := restrictVec Sᶜ x
  have hxSplit : x = xS + r := by
    ext i
    dsimp [xS, r, restrictVec]
    by_cases hi : i ∈ S <;> simp [hi]
  obtain ⟨u, hPhiU, hUL2, hUL1⟩ := hQuot.2.2 r
  let z : Fin N → ℝ := xS + u
  have hPhiZ : Φ z = Φ x := by
    dsimp [z]
    rw [map_add, hPhiU, ← map_add, ← hxSplit]
  have hPhiXHatZ : Φ xHat = Φ z := hMin.1.trans hPhiZ.symm
  have hMinZ : vecL1 xHat ≤ vecL1 z := hMin.2 z hPhiZ
  have hL21 := rip2_implies_l2_l1_inst_opt hk Φ hRIP hδ z xHat hPhiXHatZ hMinZ
  let ρ : ℝ := δ / (1 - 2 * δ)
  have hL1NSP := rip2_implies_nsp Φ hRIP hδ
  have hOneSubRhoPos : 0 < 1 - ρ := by linarith [hL1NSP.2.1]
  have hkPos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hSqrtKPos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.2 hkPos
  have hTailL1Z : bestKTermErrL1 k z ≤ vecL1 u := by
    have hLeS := bestKTermErrL1_le_of_card_le z hSCard
    have hZComp : ∑ i ∈ Sᶜ, |z i| = ∑ i ∈ Sᶜ, |u i| := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiNot : i ∉ S := Finset.mem_compl.1 hi
      dsimp [z, xS, restrictVec]
      simp [hiNot]
    have hUComp : ∑ i ∈ Sᶜ, |u i| ≤ vecL1 u := by
      unfold vecL1
      rw [← Finset.sum_add_sum_compl S]
      linarith [Finset.sum_nonneg (s := S) fun j _ => abs_nonneg (u j)]
    linarith
  have hXHatZ : vecL2 (xHat - z) ≤
      (4 / (1 - ρ)) * d₁ * C_r * vecL2 r := by
    have hCoeffNN : 0 ≤ 4 / ((1 - ρ) * Real.sqrt (k : ℝ)) := by positivity
    have h1 : vecL2 (xHat - z) ≤ (4 / ((1 - ρ) * Real.sqrt (k : ℝ))) * vecL1 u :=
      hL21.trans (mul_le_mul_of_nonneg_left hTailL1Z hCoeffNN)
    have hPhiRL2 : vecL2 (Φ r) ≤ C_r * vecL2 r := hTail.2
    have hUL1C : vecL1 u ≤ d₁ * Real.sqrt (k : ℝ) * (C_r * vecL2 r) :=
      hUL1.trans (mul_le_mul_of_nonneg_left hPhiRL2 (mul_nonneg hQuot.2.1 hSqrtKPos.le))
    have h2 : (4 / ((1 - ρ) * Real.sqrt (k : ℝ))) * vecL1 u ≤
        (4 / ((1 - ρ) * Real.sqrt (k : ℝ))) * (d₁ * Real.sqrt (k : ℝ) * (C_r * vecL2 r)) :=
      mul_le_mul_of_nonneg_left hUL1C hCoeffNN
    have hCancel : (4 / ((1 - ρ) * Real.sqrt (k : ℝ))) *
        (d₁ * Real.sqrt (k : ℝ) * (C_r * vecL2 r)) =
        (4 / (1 - ρ)) * d₁ * C_r * vecL2 r := by
      field_simp [hOneSubRhoPos.ne', hSqrtKPos.ne']
    linarith
  have hZX : vecL2 (z - x) ≤ (d₂ * C_r + 1) * vecL2 r := by
    have hDiff : z - x = u - r := by
      conv_lhs => rw [hxSplit]
      ext i
      simp only [z, Pi.sub_apply, Pi.add_apply]
      ring
    rw [hDiff, sub_eq_add_neg]
    have hTri := (vecL2_add_le u (-r)).trans (by rw [vecL2_neg r])
    have hPhiRL2 : vecL2 (Φ r) ≤ C_r * vecL2 r := hTail.2
    have hU2 : vecL2 u ≤ d₂ * (C_r * vecL2 r) :=
      hUL2.trans (mul_le_mul_of_nonneg_left hPhiRL2 hQuot.1)
    linarith
  have hTotal := (vecL2_sub_le xHat z x).trans (add_le_add hXHatZ hZX)
  rw [hSErr] at hTotal
  linarith

/-- Exponential gap helper: `∀ r ≥ 10, 4 * r * 16 < 2 ^ r`. -/
theorem four_r_sixteen_lt_two_pow (r : ℕ) (hr : 10 ≤ r) : 4 * r * 16 < 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hPow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    have hStep : 4 * (n + 1) * 16 ≤ 4 * n * 16 + 64 := by omega
    have hBig : 64 ≤ 4 * n * 16 := by nlinarith
    omega

/-- **Deterministic/Uniform (`Ω(N)`) vs. Randomized/Non-Uniform (`O(k log(N/k))`) Gap Theorem:**
Explicitly quantifies the separation between `CDD '09` Theorem 5.1 and `Wojtaszczyk '10`:
1. **Deterministic/Uniform Impossibility at `m = 4 k log₂(N)` (`N = 2^r, r ≥ 10, k = 1`):**
   At `m = 4 * r` measurements with constant `C₀ ≤ 4`, **no** pair `(Φ, Δ)` can achieve
   `HasUniformL2L2InstOpt Φ Δ 1 C₀` (since `4r · C₀² ≤ 4r · 16 < 2^r = N`);
2. **Concrete `N = 4096, m = 48, k = 1, C₀ = 4` Witness (`48 < 256 = 4096/16`):** verified by
   `decide`;
3. **Non-Uniform Achievability (`Wojtaszczyk '10`):** for any `(Φ, x)` with `RIP-2(2k, δ < 1/3)`,
   `HasSimultaneousQuotientProp Φ k d₂ d₁`, and fixed-tail preservation `PreservesVectorEnergy Φ r C_r`
   (realizable at `m = O(k log(N/k))` regardless of `N`), `ℓ₁` minimization achieves full `ℓ₂/ℓ₂`
   instance optimality `‖xHat - x‖₂ ≤ C_W σ_k(x)₂`. -/
theorem cdd09_vs_wojtaszczyk_uniform_nonuniform_gap :
    (∀ r : ℕ, 10 ≤ r →
      ∀ (Φ : (Fin (2 ^ r) → ℝ) →ₗ[ℝ] (Fin (4 * r) → ℝ))
        (Δ : (Fin (4 * r) → ℝ) → (Fin (2 ^ r) → ℝ)) {C₀ : ℝ},
        C₀ ≤ 4 → ¬ HasUniformL2L2InstOpt Φ Δ 1 C₀) ∧
    ((4 * 12 * 16 < 2 ^ 12) ∧ (48 : Nat) < 256 ∧ 4096 = 2 ^ 12) ∧
    (∀ {N m k : ℕ}, 1 ≤ k →
      ∀ (Φ : (Fin N → ℝ) →ₗ[ℝ] (Fin m → ℝ)) {δ d₂ d₁ C_r : ℝ},
        HasRIP2 Φ (2 * k) δ → δ < 1 / 3 →
        HasSimultaneousQuotientProp Φ k d₂ d₁ →
        ∀ x : Fin N → ℝ, ∃ S : Finset (Fin N), S.card ≤ k ∧
          (PreservesVectorEnergy Φ (restrictVec Sᶜ x) C_r →
            ∀ xHat : Fin N → ℝ, IsL1MinimizerFor Φ (Φ x) xHat →
              vecL2 (xHat - x) ≤
                ((4 / (1 - δ / (1 - 2 * δ))) * d₁ * C_r + d₂ * C_r + 1) *
                  bestKTermErrL2 k x)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr Φ Δ C₀ hC0 hInst
    have hm : 1 ≤ 4 * r := by omega
    have hmN : 4 * r < 2 ^ r := by
      have h16 := four_r_sixteen_lt_two_pow r hr
      omega
    have hBar := cdd09_theorem_5_1_l2_l2_barrier (hk := le_rfl) hm hmN Φ Δ hInst
    have hSq : C₀ ^ 2 ≤ (4 : ℝ) ^ 2 := by
      nlinarith [hBar.1]
    have hNat : (4 * r * 16 : ℕ) < 2 ^ r := four_r_sixteen_lt_two_pow r hr
    have hReal : ((4 * r : ℕ) : ℝ) * (4 : ℝ) ^ 2 < ((2 ^ r : ℕ) : ℝ) := by
      exact_mod_cast hNat
    have hMul : ((4 * r : ℕ) : ℝ) * C₀ ^ 2 ≤ ((4 * r : ℕ) : ℝ) * (4 : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hSq (Nat.cast_nonneg _)
    have hGe := hBar.2.1
    push_cast at hGe hReal hMul
    linarith
  · decide
  · intro N m k hk Φ δ d₂ d₁ C_r hRIP hδ hQuot x
    obtain ⟨S, hSCard, _, hRec⟩ := wojtaszczyk_nonuniform_l2_l2_recovery hk Φ hRIP hδ hQuot x
    exact ⟨S, hSCard, hRec⟩

end WojtaszczykNonUniform

end PNP.CDD09DeterministicL2InstanceGapCore