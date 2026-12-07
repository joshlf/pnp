/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ollivier and Lin-Lu-Yau Coarse Ricci Curvature: Spectral Gap and Diameter Bounds

This module formalizes Ollivier's `W₁` coarse Ricci curvature of a Markov chain on a finite metric
space, the limit-free (dual) form of the Lin-Lu-Yau curvature, and the two classical consequences
of a positive lower curvature bound: the Lichnerowicz spectral gap estimate and the Bonnet-Myers
diameter bound. Everything is proved from first principles over `ℝ` on a `Fintype`; the only
transport-theoretic input is the elementary (weak) half of Kantorovich duality, proved here.

1. **Couplings, `W₁`, and Kantorovich weak duality** (`IsCoupling`, `transportCost`, `W1`):
   - `W1 c μ ν` is the infimum of the transport cost over all couplings of `μ` and `ν`.
     Every coupling is an upper-bound certificate (`W1_le_transportCost`), every `1`-Lipschitz
     potential is a lower-bound certificate (`kantorovich_weak_duality`), and a matching pair of
     certificates pins down the value (`W1_eq_of_coupling_of_potential`).
   - `uniformPush` and `matchCoupling` package the "match index `i` with index `i`" transport
     plans between two uniform distributions over the same index set (`W1_uniformPush_le`).

2. **Ollivier coarse Ricci curvature** (`MetricWalk`, `MetricWalk.ollivierCurv`):
   `κ(x, y) = 1 - W₁(m_x, m_y) / d(x, y)`. Under `κ ≥ κ₀` on all pairs of distinct points:
   - the averaging operator contracts Lipschitz constants by `1 - κ₀`
     (`MetricWalk.lipschitz_contraction`);
   - **Lichnerowicz, eigenfunction form**: a non-constant eigenfunction `P f = (1 - lam) · f` has
     `κ₀ ≤ lam ≤ 2 - κ₀` (`MetricWalk.lichnerowicz_eigen`), with no reversibility assumption;
   - **Bonnet-Myers**: `κ(x, y) · d(x, y) ≤ J(x) + J(y)` and `d(x, y) ≤ 2 · Jmax / κ₀`
     (`MetricWalk.ollivierCurv_mul_dist_le_jump`, `MetricWalk.bonnet_myers`).

3. **Lichnerowicz Poincaré inequality for reversible walks** (`MetricWalk.IsReversible`):
   `κ₀ · Var_π(f) ≤ ℰ_π(f)` (`MetricWalk.IsReversible.poincare`). The proof avoids the spectral
   theorem: by self-adjointness and Cauchy-Schwarz the sequence `‖P^t g‖²_π` is log-convex, the
   Lipschitz contraction makes it decay like `(1 - κ₀)^{2t}`, and an elementary lemma on
   log-convex sequences (`le_mul_of_logConvex_of_geometric`) converts the decay rate into the
   one-step bound `‖P g‖_π ≤ (1 - κ₀) · ‖g‖_π` on mean-zero functions.

4. **Lazy walks and the Lin-Lu-Yau limit-free curvature** (`MetricWalk.lazy`,
   `MetricWalk.LLYCurvGE`): `LLYCurvGE κ₀ x y` states that every `1`-Lipschitz potential `f` that
   is tight on the pair (`f y - f x = d(x, y)`) satisfies `κ₀ · d(x, y) ≤ Δf(x) - Δf(y)`.
   - **Idleness comparison** (`MetricWalk.lazy_ollivierCurv_mul_dist_le`,
     `MetricWalk.LLYCurvGE_of_lazy`): a lower bound `(1 - p) · κ₀` on the Ollivier curvature of
     the `p`-lazy walk, at any idleness `p < 1`, implies `LLYCurvGE κ₀`. The limit-free
     hypothesis is therefore the weakest one, and results stated under it are the strongest.
   - **Lichnerowicz** (`MetricWalk.lly_lichnerowicz`): `Δf = -lam · f` non-constant gives
     `κ₀ ≤ lam`. **Bonnet-Myers** (`MetricWalk.LLYCurvGE.mul_dist_le_jump`,
     `MetricWalk.LLYCurvGE.dist_le_two_div`): `κ₀ · d(x, y) ≤ J(x) + J(y)`, and `diam ≤ 2 / κ₀`
     for unit jumps.
   - **Poincaré through laziness** (`MetricWalk.IsReversible.poincare_of_lazy`).

5. **The hypercube `Q_n` and the bipartite cancellation guard** (`cubeWalk`), for every `n ≥ 1`:
   - the non-lazy Ollivier curvature of every edge is exactly `0`
     (`cubeWalk_ollivierCurv_edge`; synchronous coupling against the parity potential), so no
     positive non-lazy Ollivier bound holds on `Q_n` (`cubeWalk_ollivier_lower_bound_nonpos`);
   - the Lin-Lu-Yau curvature of every pair of distinct points is exactly `2/n`
     (`cubeWalk_LLYCurvGE`, `cubeWalk_LLYCurvGE_iff`);
   - the spectral gap is exactly `2/n` (`cubeWalk_spectral_gap_isLeast`), all Walsh characters
     are eigenfunctions (`cubeWalk_lap_cubeChar`), and the parity character sits at the top
     `lam = 2` of the non-lazy window (`cubeWalk_avg_parity`);
   - Bonnet-Myers is sharp: the diameter is `n = 2 / (2/n)` (`cubeWalk_bonnet_myers_sharp`);
   - the `1/2`-lazy walk has Ollivier curvature exactly `1/n` on every pair
     (`cubeWalk_lazy_half_ollivierCurv`); on it Ollivier's Lichnerowicz and Bonnet-Myers bounds
     are both attained (`cubeWalk_lazy_half_spectral_gap_isLeast`,
     `cubeWalk_lazy_half_dist_le`), and it yields the sharp Poincaré inequality
     `(2/n) · Var(f) ≤ ℰ(f)` on the cube (`cubeWalk_poincare`,
     `cubeWalk_poincare_coordChar_eq`).

6. **`Q_3` and kernel `decide` witnesses**: the instances `n = 3` of the results above
   (`q3_ollivierCurv_edge`, `q3_LLYCurvGE_iff`, `q3_spectral_gap_isLeast`,
   `q3_bonnet_myers_sharp`, `q3_poincare`), and integer-valued checks on the `Fin 8` XOR model
   of `Q_3` (`q3_graph_witnesses_decide`, `q3_metric_witnesses_decide`,
   `q3_coupling_witness_decide`, `q3_lly_tight_witness_decide`, `q3_spectral_witnesses_decide`).

## Scope

- Only the weak half of Kantorovich duality is proved and used. Consequently the comparison
  between lazy Ollivier bounds and `LLYCurvGE` is proved in one direction only (lazy Ollivier
  implies limit-free); the converse, and the identification of `LLYCurvGE` with the limit
  `lim_{p → 1} κ_p / (1 - p)` of Lin-Lu-Yau, are not formalized here.
- The Poincaré inequality is proved under an Ollivier bound (for the walk or for a lazy version of
  it). Under the limit-free hypothesis `LLYCurvGE` alone, only the eigenfunction form of the
  Lichnerowicz estimate is proved.

## References

- Yann Ollivier (2009), *Ricci curvature of Markov chains on metric spaces*, *Journal of
  Functional Analysis* 256(3):810-864 (`doi:10.1016/j.jfa.2008.11.001`): coarse Ricci curvature,
  `W₁` contraction, the spectral gap estimate, the `L¹` Bonnet-Myers theorem, and the discrete
  hypercube.
- Yong Lin, Linyuan Lu, and Shing-Tung Yau (2011), *Ricci curvature of graphs*, *Tohoku
  Mathematical Journal* 63(4):605-627 (`doi:10.2748/tmj/1325886283`): the idleness limit
  `lim_{p → 1} κ_p / (1 - p)` and its Lichnerowicz and Bonnet-Myers theorems.
- Florentin Münch and Radosław K. Wojciechowski (2019), *Ollivier Ricci curvature for general
  graph Laplacians: heat equation, Laplacian comparison, non-explosion and diameter bounds*,
  *Advances in Mathematics* 356:106759 (`doi:10.1016/j.aim.2019.106759`): the limit-free dual
  formulation of Lin-Lu-Yau curvature used here.
- Prior Lean 4 work credited: https://github.com/google-deepmind/formal-papers
  (`GraphCurvature/OllivierRicci.lean`, `GraphCurvature/WeightedRicci.lean`,
  `SimpleGraph/ClosedOllivierRicci.lean`) and https://github.com/TauCetiProject/TauCeti
  (`Lichnerowicz/Basic.lean`, `Lichnerowicz/Equality.lean`, `MarkovChain/Cheeger.lean`).
-/

set_option autoImplicit false

namespace PNP.OllivierLinLuYauSpectralDiameterCore

open Finset

/-! ## Section 1: Couplings, Transport Cost, `W₁`, and Kantorovich Weak Duality -/

section Transport

variable {V : Type*} [Fintype V]

/-- `IsCoupling μ ν π` states that the nonnegative matrix `π` is a transport plan (coupling) between
the mass functions `μ` and `ν` on the finite type `V`: its row sums are `μ` and its column sums are
`ν`. -/
structure IsCoupling (μ ν : V → ℝ) (π : V → V → ℝ) : Prop where
  -- Every entry of the transport plan is nonnegative.
  nonneg : ∀ a b, 0 ≤ π a b
  -- The first marginal (row sums) of the plan is `μ`.
  marg_fst : ∀ a, ∑ b, π a b = μ a
  -- The second marginal (column sums) of the plan is `ν`.
  marg_snd : ∀ b, ∑ a, π a b = ν b

/-- Total cost `∑_{a, b} c(a, b) · π(a, b)` of the transport plan `π` under the ground cost `c`. -/
def transportCost (c : V → V → ℝ) (π : V → V → ℝ) : ℝ :=
  ∑ a, ∑ b, c a b * π a b

/-- The set of costs of all couplings of `μ` and `ν` under the ground cost `c`. -/
def couplingCosts (c : V → V → ℝ) (μ ν : V → ℝ) : Set ℝ :=
  {t | ∃ π, IsCoupling μ ν π ∧ transportCost c π = t}

/-- The `L¹` transportation (Wasserstein / Kantorovich-Rubinstein) distance
`W₁(μ, ν) = inf_π ∑_{a, b} c(a, b) · π(a, b)`, the infimum ranging over all couplings `π` of `μ`
and `ν`. -/
noncomputable def W1 (c : V → V → ℝ) (μ ν : V → ℝ) : ℝ :=
  sInf (couplingCosts c μ ν)

/-- The product measure `μ ⊗ ν` is a coupling of two probability mass functions, so the set of
couplings of two probability mass functions is never empty. -/
theorem isCoupling_prod {μ ν : V → ℝ} (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ b, 0 ≤ ν b)
    (hμ1 : ∑ a, μ a = 1) (hν1 : ∑ b, ν b = 1) : IsCoupling μ ν (fun a b => μ a * ν b) where
  nonneg a b := mul_nonneg (hμ a) (hν b)
  marg_fst a := by rw [← Finset.mul_sum, hν1, mul_one]
  marg_snd b := by rw [← Finset.sum_mul, hμ1, one_mul]

/-- Transposing a coupling of `μ` and `ν` gives a coupling of `ν` and `μ`. -/
theorem IsCoupling.swap {μ ν : V → ℝ} {π : V → V → ℝ} (hπ : IsCoupling μ ν π) :
    IsCoupling ν μ (fun a b => π b a) :=
  ⟨fun a b => hπ.nonneg b a, hπ.marg_snd, hπ.marg_fst⟩

/-- The transport cost of a nonnegative plan under a nonnegative ground cost is nonnegative. -/
theorem transportCost_nonneg {c π : V → V → ℝ} (hc : ∀ a b, 0 ≤ c a b) (hπ : ∀ a b, 0 ≤ π a b) :
    0 ≤ transportCost c π :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg (hc a b) (hπ a b)

/-- Under a symmetric ground cost, transposing a plan does not change its cost. -/
theorem transportCost_swap {c : V → V → ℝ} (hc : ∀ a b, c a b = c b a) (π : V → V → ℝ) :
    transportCost c (fun a b => π b a) = transportCost c π := by
  unfold transportCost
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hc]

/-- Under a nonnegative ground cost the set of coupling costs is bounded below (by `0`). -/
theorem couplingCosts_bddBelow {c : V → V → ℝ} (hc : ∀ a b, 0 ≤ c a b) (μ ν : V → ℝ) :
    BddBelow (couplingCosts c μ ν) :=
  ⟨0, by rintro t ⟨π, hπ, rfl⟩; exact transportCost_nonneg hc hπ.nonneg⟩

/-- **`W₁` is at most the cost of any coupling**: every explicit transport plan is an upper-bound
certificate for the transportation distance. -/
theorem W1_le_transportCost {c : V → V → ℝ} (hc : ∀ a b, 0 ≤ c a b) {μ ν : V → ℝ}
    {π : V → V → ℝ} (hπ : IsCoupling μ ν π) : W1 c μ ν ≤ transportCost c π :=
  csInf_le (couplingCosts_bddBelow hc μ ν) ⟨π, hπ, rfl⟩

/-- `W₁` is nonnegative under a nonnegative ground cost. -/
theorem W1_nonneg {c : V → V → ℝ} (hc : ∀ a b, 0 ≤ c a b) (μ ν : V → ℝ) : 0 ≤ W1 c μ ν :=
  Real.sInf_nonneg (by rintro t ⟨π, hπ, rfl⟩; exact transportCost_nonneg hc hπ.nonneg)

/-- `W₁` is symmetric under a symmetric ground cost. -/
theorem W1_comm {c : V → V → ℝ} (hc : ∀ a b, c a b = c b a) (μ ν : V → ℝ) :
    W1 c μ ν = W1 c ν μ := by
  unfold W1
  congr 1
  ext t
  constructor <;> rintro ⟨π, hπ, rfl⟩ <;> exact ⟨_, hπ.swap, transportCost_swap hc π⟩

/-- Integrating a "separable" integrand against a coupling: the difference of the `μ`-integral of
`f` and the `ν`-integral of `g` equals the `π`-integral of `(a, b) ↦ f a - g b`. -/
theorem IsCoupling.sum_mul_sub {μ ν : V → ℝ} {π : V → V → ℝ} (hπ : IsCoupling μ ν π)
    (f g : V → ℝ) :
    ∑ a, μ a * f a - ∑ b, ν b * g b = ∑ a, ∑ b, (f a - g b) * π a b := by
  have h1 : ∑ a, μ a * f a = ∑ a, ∑ b, f a * π a b := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum, hπ.marg_fst, mul_comm]
  have h2 : ∑ b, ν b * g b = ∑ a, ∑ b, g b * π a b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum, hπ.marg_snd, mul_comm]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- **Kantorovich weak duality against a single coupling**: if `f a - f b ≤ L · c(a, b)` for all
`a, b`, then the potential gap `∫ f dμ - ∫ f dν` is at most `L` times the cost of any coupling. -/
theorem sum_sub_le_mul_transportCost {c : V → V → ℝ} {μ ν : V → ℝ} {π : V → V → ℝ}
    (hπ : IsCoupling μ ν π) {f : V → ℝ} {L : ℝ} (hf : ∀ a b, f a - f b ≤ L * c a b) :
    ∑ a, μ a * f a - ∑ b, ν b * f b ≤ L * transportCost c π := by
  rw [hπ.sum_mul_sub f f, transportCost, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  calc (f a - f b) * π a b ≤ (L * c a b) * π a b :=
        mul_le_mul_of_nonneg_right (hf a b) (hπ.nonneg a b)
    _ = L * (c a b * π a b) := by ring

/-- **Kantorovich weak duality for `L`-Lipschitz potentials**: if `f a - f b ≤ L · c(a, b)` with
`0 ≤ L`, then `∫ f dμ - ∫ f dν ≤ L · W₁(μ, ν)` (whenever at least one coupling exists). -/
theorem kantorovich_weak_duality_lip {c : V → V → ℝ} {μ ν : V → ℝ}
    (hne : ∃ π, IsCoupling μ ν π) {f : V → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ a b, f a - f b ≤ L * c a b) :
    ∑ a, μ a * f a - ∑ b, ν b * f b ≤ L * W1 c μ ν := by
  obtain ⟨π₀, hπ₀⟩ := hne
  rcases hL.eq_or_lt with hL0 | hLpos
  · subst hL0
    have h := sum_sub_le_mul_transportCost hπ₀ hf
    rw [zero_mul] at h ⊢
    exact h
  · have hle : (∑ a, μ a * f a - ∑ b, ν b * f b) / L ≤ W1 c μ ν := by
      refine le_csInf ⟨_, π₀, hπ₀, rfl⟩ ?_
      rintro t ⟨π, hπ, rfl⟩
      rw [div_le_iff₀ hLpos, mul_comm]
      exact sum_sub_le_mul_transportCost hπ hf
    rw [div_le_iff₀ hLpos, mul_comm] at hle
    exact hle

/-- **Kantorovich weak duality** (the easy half of Kantorovich-Rubinstein duality): for every
`1`-Lipschitz potential `f`, `∫ f dμ - ∫ f dν ≤ W₁(μ, ν)`. Every `1`-Lipschitz potential is a
lower-bound certificate for the transportation distance. -/
theorem kantorovich_weak_duality {c : V → V → ℝ} {μ ν : V → ℝ} (hne : ∃ π, IsCoupling μ ν π)
    {f : V → ℝ} (hf : ∀ a b, f a - f b ≤ c a b) :
    ∑ a, μ a * f a - ∑ b, ν b * f b ≤ W1 c μ ν := by
  have h := kantorovich_weak_duality_lip (c := c) hne (f := f) (L := 1) zero_le_one
    (fun a b => by rw [one_mul]; exact hf a b)
  rwa [one_mul] at h

/-- **Primal-dual optimality certificate**: if a coupling `π` and a `1`-Lipschitz potential `f`
satisfy `∫ f dμ - ∫ f dν = cost(π)`, then both are optimal and `W₁(μ, ν) = cost(π)`. -/
theorem W1_eq_of_coupling_of_potential {c : V → V → ℝ} (hc : ∀ a b, 0 ≤ c a b) {μ ν : V → ℝ}
    {π : V → V → ℝ} (hπ : IsCoupling μ ν π) {f : V → ℝ} (hf : ∀ a b, f a - f b ≤ c a b)
    (hgap : ∑ a, μ a * f a - ∑ b, ν b * f b = transportCost c π) :
    W1 c μ ν = transportCost c π :=
  le_antisymm (W1_le_transportCost hc hπ) (hgap ▸ kantorovich_weak_duality ⟨π, hπ⟩ hf)

/-- The uniform probability mass function on the family of points `u i` (counted with
multiplicity): the mass of `a` is the fraction of indices `i` with `u i = a`. -/
noncomputable def uniformPush {ι : Type*} [Fintype ι] [DecidableEq V] (u : ι → V) (a : V) : ℝ :=
  (∑ i, if a = u i then (1 : ℝ) else 0) / Fintype.card ι

/-- The index-matching transport plan between `uniformPush u` and `uniformPush w`: it moves the
mass sitting at `u i` to `w i`, for every index `i`. -/
noncomputable def matchCoupling {ι : Type*} [Fintype ι] [DecidableEq V] (u w : ι → V)
    (a b : V) : ℝ :=
  (∑ i, if a = u i ∧ b = w i then (1 : ℝ) else 0) / Fintype.card ι

/-- Integration against `uniformPush u` is the average over the index type. -/
theorem sum_uniformPush_mul {ι : Type*} [Fintype ι] [DecidableEq V] (u : ι → V) (g : V → ℝ) :
    ∑ a, uniformPush u a * g a = (∑ i, g (u i)) / Fintype.card ι := by
  unfold uniformPush
  simp_rw [div_mul_eq_mul_div, Finset.sum_mul]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [ite_mul]

/-- The index-matching plan is a coupling of the two uniform push-forward mass functions. -/
theorem isCoupling_matchCoupling {ι : Type*} [Fintype ι] [DecidableEq V] (u w : ι → V) :
    IsCoupling (uniformPush u) (uniformPush w) (matchCoupling u w) where
  nonneg a b := by
    unfold matchCoupling
    exact div_nonneg (Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)
  marg_fst a := by
    unfold matchCoupling uniformPush
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : a = u i <;> simp [h]
  marg_snd b := by
    unfold matchCoupling uniformPush
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : b = w i <;> simp [h]

/-- The cost of the index-matching plan is the average matched ground cost. -/
theorem transportCost_matchCoupling {ι : Type*} [Fintype ι] [DecidableEq V] (c : V → V → ℝ)
    (u w : ι → V) :
    transportCost c (matchCoupling u w) = (∑ i, c (u i) (w i)) / Fintype.card ι := by
  have key : ∀ i, ∑ a, ∑ b, c a b * (if a = u i ∧ b = w i then (1 : ℝ) else 0) = c (u i) (w i) := by
    intro i
    rw [Finset.sum_eq_single (u i) (fun a _ ha => by simp [ha])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single (w i) (fun b _ hb => by simp [hb])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  unfold transportCost matchCoupling
  simp_rw [mul_div_assoc', Finset.mul_sum, ← Finset.sum_div]
  congr 1
  refine ((Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans Finset.sum_comm).trans ?_
  exact Finset.sum_congr rfl fun i _ => key i

/-- **Matching upper bound for `W₁`**: the transportation distance between two uniform
push-forwards over the same index type is at most the average matched ground cost. -/
theorem W1_uniformPush_le {ι : Type*} [Fintype ι] [DecidableEq V] {c : V → V → ℝ}
    (hc : ∀ a b, 0 ≤ c a b) (u w : ι → V) :
    W1 c (uniformPush u) (uniformPush w) ≤ (∑ i, c (u i) (w i)) / Fintype.card ι := by
  rw [← transportCost_matchCoupling]
  exact W1_le_transportCost hc (isCoupling_matchCoupling u w)

end Transport

/-! ## Section 2: Finite Metric Random-Walk Spaces and Ollivier Coarse Ricci Curvature -/

/-- A finite metric random-walk space in the sense of Ollivier: a finite set `V` equipped with a
metric `d` and a Markov kernel `m` (each row `m x` is a probability mass function on `V`, the law
of one step of the random walk started at `x`). -/
structure MetricWalk (V : Type*) [Fintype V] where
  -- The distance function.
  d : V → V → ℝ
  -- The distance from a point to itself is zero.
  d_self : ∀ x, d x x = 0
  -- Distinct points are at positive distance.
  d_pos : ∀ x y, x ≠ y → 0 < d x y
  -- The distance is symmetric.
  d_symm : ∀ x y, d x y = d y x
  -- The triangle inequality.
  d_triangle : ∀ x y z, d x z ≤ d x y + d y z
  -- The Markov kernel: `m x y` is the probability of jumping from `x` to `y`.
  m : V → V → ℝ
  -- Transition probabilities are nonnegative.
  m_nonneg : ∀ x y, 0 ≤ m x y
  -- Every row of the kernel sums to one.
  m_sum : ∀ x, ∑ y, m x y = 1

namespace MetricWalk

variable {V : Type*} [Fintype V]

/-- Distances are nonnegative. -/
theorem d_nonneg (M : MetricWalk V) (x y : V) : 0 ≤ M.d x y := by
  by_cases h : x = y
  · rw [h, M.d_self]
  · exact (M.d_pos x y h).le

/-- Any two rows of the kernel have a coupling (the product coupling). -/
theorem exists_coupling (M : MetricWalk V) (x y : V) : ∃ π, IsCoupling (M.m x) (M.m y) π :=
  ⟨_, isCoupling_prod (M.m_nonneg x) (M.m_nonneg y) (M.m_sum x) (M.m_sum y)⟩

/-- `M.IsLip L f` states that `f` is `L`-Lipschitz for the metric of `M`:
`|f a - f b| ≤ L · d(a, b)` for all `a, b`. -/
def IsLip (M : MetricWalk V) (L : ℝ) (f : V → ℝ) : Prop :=
  ∀ a b, |f a - f b| ≤ L * M.d a b

/-- The one-sided form of the Lipschitz bound. -/
theorem IsLip.sub_le {M : MetricWalk V} {L : ℝ} {f : V → ℝ} (h : M.IsLip L f) (a b : V) :
    f a - f b ≤ L * M.d a b :=
  (le_abs_self _).trans (h a b)

/-- By symmetry of the metric, the one-sided bound `f a - f b ≤ L · d(a, b)` for all `a, b`
already implies that `f` is `L`-Lipschitz. -/
theorem isLip_of_sub_le (M : MetricWalk V) {L : ℝ} {f : V → ℝ}
    (h : ∀ a b, f a - f b ≤ L * M.d a b) : M.IsLip L f := by
  intro a b
  rw [abs_le]
  refine ⟨?_, h a b⟩
  have h' := h b a
  rw [M.d_symm b a] at h'
  linarith

/-- On a finite metric space every function is Lipschitz for some nonnegative constant. -/
theorem exists_isLip (M : MetricWalk V) (f : V → ℝ) : ∃ L, 0 ≤ L ∧ M.IsLip L f := by
  have hnn : ∀ a b, 0 ≤ |f a - f b| / M.d a b := fun a b =>
    div_nonneg (abs_nonneg _) (M.d_nonneg a b)
  refine ⟨∑ a, ∑ b, |f a - f b| / M.d a b,
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hnn a b, ?_⟩
  intro a b
  by_cases hab : a = b
  · rw [hab, sub_self, abs_zero, M.d_self, mul_zero]
  · have hd := M.d_pos a b hab
    have h1 : |f a - f b| / M.d a b ≤ ∑ a', ∑ b', |f a' - f b'| / M.d a' b' :=
      calc |f a - f b| / M.d a b ≤ ∑ b', |f a - f b'| / M.d a b' :=
            Finset.single_le_sum (f := fun b' => |f a - f b'| / M.d a b')
              (fun b' _ => hnn a b') (Finset.mem_univ b)
        _ ≤ ∑ a', ∑ b', |f a' - f b'| / M.d a' b' :=
            Finset.single_le_sum (f := fun a' => ∑ b', |f a' - f b'| / M.d a' b')
              (fun a' _ => Finset.sum_nonneg fun b' _ => hnn a' b') (Finset.mem_univ a)
    rwa [div_le_iff₀ hd] at h1

/-- **Extremal Lipschitz pair**: a non-constant function `f` on a finite metric space has an
optimal Lipschitz constant `L > 0` which is attained, with sign, on some pair of distinct points:
`f y - f x = L · d(x, y)`. -/
theorem exists_extremal_pair (M : MetricWalk V) (f : V → ℝ) (hnc : ∃ x y, f x ≠ f y) :
    ∃ L x y, 0 < L ∧ x ≠ y ∧ M.IsLip L f ∧ f y - f x = L * M.d x y := by
  classical
  obtain ⟨x₁, y₁, h₁⟩ := hnc
  have hne₁ : x₁ ≠ y₁ := fun h => h₁ (by rw [h])
  let S : Finset (V × V) := Finset.univ.filter fun p => p.1 ≠ p.2
  have hS : S.Nonempty := ⟨(x₁, y₁), by simp [S, hne₁]⟩
  obtain ⟨p, hp, hmax⟩ := S.exists_max_image (fun p => |f p.1 - f p.2| / M.d p.1 p.2) hS
  have hpne : p.1 ≠ p.2 := by simpa [S] using hp
  have hdp := M.d_pos _ _ hpne
  have hLpos : 0 < |f p.1 - f p.2| / M.d p.1 p.2 :=
    lt_of_lt_of_le (div_pos (abs_pos.mpr (sub_ne_zero.mpr h₁)) (M.d_pos _ _ hne₁))
      (hmax (x₁, y₁) (by simp [S, hne₁]))
  have hlip : M.IsLip (|f p.1 - f p.2| / M.d p.1 p.2) f := by
    intro a b
    by_cases hab : a = b
    · rw [hab, sub_self, abs_zero, M.d_self, mul_zero]
    · have h := hmax (a, b) (by simp [S, hab])
      rwa [div_le_iff₀ (M.d_pos a b hab)] at h
  have hext : |f p.1 - f p.2| = |f p.1 - f p.2| / M.d p.1 p.2 * M.d p.1 p.2 := by
    field_simp
  rcases abs_cases (f p.1 - f p.2) with ⟨habs, _⟩ | ⟨habs, _⟩
  · refine ⟨_, p.2, p.1, hLpos, hpne.symm, hlip, ?_⟩
    rw [M.d_symm p.2 p.1, ← hext, habs]
  · refine ⟨_, p.1, p.2, hLpos, hpne, hlip, ?_⟩
    rw [← hext, habs]
    ring

/-- The averaging (Markov) operator `(P f)(x) = ∑_y m(x, y) · f(y)`. -/
def avg (M : MetricWalk V) (f : V → ℝ) (x : V) : ℝ :=
  ∑ y, M.m x y * f y

/-- The random-walk Laplacian `(Δ f)(x) = ∑_z m(x, z) · (f(z) - f(x))`. -/
def lap (M : MetricWalk V) (f : V → ℝ) (x : V) : ℝ :=
  ∑ z, M.m x z * (f z - f x)

/-- The Laplacian is the averaging operator minus the identity: `Δ = P - I`. -/
theorem lap_eq (M : MetricWalk V) (f : V → ℝ) (x : V) : M.lap f x = M.avg f x - f x := by
  unfold lap avg
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, M.m_sum, one_mul]

/-- The averaging operator fixes constants. -/
theorem avg_const (M : MetricWalk V) (c : ℝ) (x : V) : M.avg (fun _ => c) x = c := by
  unfold avg
  rw [← Finset.sum_mul, M.m_sum, one_mul]

/-- **Ollivier's coarse Ricci curvature** of the pair `(x, y)`:
`κ(x, y) = 1 - W₁(m_x, m_y) / d(x, y)`. -/
noncomputable def ollivierCurv (M : MetricWalk V) (x y : V) : ℝ :=
  1 - W1 M.d (M.m x) (M.m y) / M.d x y

/-- The jump `J(x) = ∑_z m(x, z) · d(x, z)`: the expected distance travelled in one step of the
walk started at `x`. -/
def jump (M : MetricWalk V) (x : V) : ℝ :=
  ∑ z, M.m x z * M.d x z

/-- For distinct points, `κ(x, y) · d(x, y) = d(x, y) - W₁(m_x, m_y)`. -/
theorem ollivierCurv_mul_dist (M : MetricWalk V) {x y : V} (hxy : x ≠ y) :
    M.ollivierCurv x y * M.d x y = M.d x y - W1 M.d (M.m x) (M.m y) := by
  have hd : M.d x y ≠ 0 := (M.d_pos x y hxy).ne'
  unfold ollivierCurv
  field_simp

/-- Ollivier curvature never exceeds `1`. -/
theorem ollivierCurv_le_one (M : MetricWalk V) (x y : V) : M.ollivierCurv x y ≤ 1 := by
  unfold ollivierCurv
  have h := div_nonneg (W1_nonneg M.d_nonneg (M.m x) (M.m y)) (M.d_nonneg x y)
  linarith

/-- A lower curvature bound `κ₀ ≤ κ(x, y)` is a `W₁`-contraction estimate:
`W₁(m_x, m_y) ≤ (1 - κ₀) · d(x, y)`. -/
theorem W1_le_of_le_ollivierCurv (M : MetricWalk V) {κ₀ : ℝ} {x y : V} (hxy : x ≠ y)
    (h : κ₀ ≤ M.ollivierCurv x y) : W1 M.d (M.m x) (M.m y) ≤ (1 - κ₀) * M.d x y := by
  have h1 := M.ollivierCurv_mul_dist hxy
  have h2 := mul_le_mul_of_nonneg_right h (M.d_pos x y hxy).le
  linarith

/-- An upper bound on `W₁(m_x, m_y)` by `(1 - κ₀) · d(x, y)` is a lower curvature bound. -/
theorem le_ollivierCurv_of_W1_le (M : MetricWalk V) {κ₀ : ℝ} {x y : V} (hxy : x ≠ y)
    (h : W1 M.d (M.m x) (M.m y) ≤ (1 - κ₀) * M.d x y) : κ₀ ≤ M.ollivierCurv x y := by
  have h1 := M.ollivierCurv_mul_dist hxy
  have hd := M.d_pos x y hxy
  have h2 : κ₀ * M.d x y ≤ M.ollivierCurv x y * M.d x y := by linarith
  exact le_of_mul_le_mul_right h2 hd

/-- One-sided `W₁` contraction of the averaging operator at a single pair with curvature at
least `κ₀`. -/
theorem avg_sub_avg_le (M : MetricWalk V) {κ₀ L : ℝ} {f : V → ℝ} (hf : M.IsLip L f) {x y : V}
    (hxy : x ≠ y) (hκ : κ₀ ≤ M.ollivierCurv x y) :
    M.avg f x - M.avg f y ≤ (1 - κ₀) * L * M.d x y := by
  have hd := M.d_pos x y hxy
  have hL : 0 ≤ L := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hf x y)) hd
  have h1 : M.avg f x - M.avg f y ≤ L * W1 M.d (M.m x) (M.m y) :=
    kantorovich_weak_duality_lip (M.exists_coupling x y) hL (fun a b => hf.sub_le a b)
  have h2 := M.W1_le_of_le_ollivierCurv hxy hκ
  calc M.avg f x - M.avg f y ≤ L * W1 M.d (M.m x) (M.m y) := h1
    _ ≤ L * ((1 - κ₀) * M.d x y) := mul_le_mul_of_nonneg_left h2 hL
    _ = (1 - κ₀) * L * M.d x y := by ring

/-- **`W₁`/Lipschitz contraction (Ollivier '09)**: if `κ(x, y) ≥ κ₀` for all pairs of distinct
points, the averaging operator maps `L`-Lipschitz functions to `(1 - κ₀) · L`-Lipschitz
functions. -/
theorem isLip_avg (M : MetricWalk V) {κ₀ L : ℝ} {f : V → ℝ}
    (hκ : ∀ x y, x ≠ y → κ₀ ≤ M.ollivierCurv x y) (hf : M.IsLip L f) :
    M.IsLip ((1 - κ₀) * L) (M.avg f) := by
  apply M.isLip_of_sub_le
  intro a b
  by_cases hab : a = b
  · rw [hab, sub_self, M.d_self, mul_zero]
  · exact M.avg_sub_avg_le hf hab (hκ a b hab)

/-- **`W₁`/Lipschitz contraction, pointwise form**: under `κ ≥ κ₀` on all pairs,
`|Pf x - Pf y| ≤ (1 - κ₀) · L · d(x, y)` for every `L`-Lipschitz `f`. -/
theorem lipschitz_contraction (M : MetricWalk V) {κ₀ L : ℝ} {f : V → ℝ}
    (hκ : ∀ x y, x ≠ y → κ₀ ≤ M.ollivierCurv x y) (hf : M.IsLip L f) (x y : V) :
    |M.avg f x - M.avg f y| ≤ (1 - κ₀) * L * M.d x y :=
  M.isLip_avg hκ hf x y

/-- **Lichnerowicz spectral gap, eigenfunction form (Ollivier '09)**: if `κ ≥ κ₀` on
all pairs of distinct points and `f` is a non-constant eigenfunction of the averaging operator,
`P f = (1 - lam) · f`, then `κ₀ ≤ lam ≤ 2 - κ₀`. No reversibility is needed. -/
theorem lichnerowicz_eigen (M : MetricWalk V) {κ₀ lam : ℝ} {f : V → ℝ}
    (hκ : ∀ x y, x ≠ y → κ₀ ≤ M.ollivierCurv x y)
    (hf : ∀ x, M.avg f x = (1 - lam) * f x) (hnc : ∃ x y, f x ≠ f y) :
    κ₀ ≤ lam ∧ lam ≤ 2 - κ₀ := by
  obtain ⟨L, x, y, hL, hxy, hlip, hext⟩ := M.exists_extremal_pair f hnc
  have hLd : 0 < L * M.d x y := mul_pos hL (M.d_pos x y hxy)
  have hc := M.isLip_avg hκ hlip y x
  rw [hf, hf, ← mul_sub, hext, M.d_symm y x, abs_mul, abs_of_pos hLd, mul_assoc] at hc
  have habs : |1 - lam| ≤ 1 - κ₀ := le_of_mul_le_mul_right hc hLd
  rw [abs_le] at habs
  exact ⟨by linarith [habs.2], by linarith [habs.1]⟩

/-- **Bonnet-Myers, local form (Ollivier '09)**: for distinct points,
`κ(x, y) · d(x, y) ≤ J(x) + J(y)`. The certificate is the `1`-Lipschitz potential `-d(x, ·)`. -/
theorem ollivierCurv_mul_dist_le_jump (M : MetricWalk V) {x y : V} (hxy : x ≠ y) :
    M.ollivierCurv x y * M.d x y ≤ M.jump x + M.jump y := by
  rw [M.ollivierCurv_mul_dist hxy]
  have hdual : ∑ a, M.m x a * (-M.d x a) - ∑ b, M.m y b * (-M.d x b)
      ≤ W1 M.d (M.m x) (M.m y) :=
    kantorovich_weak_duality (M.exists_coupling x y) (f := fun z => -M.d x z)
      (fun a b => by linarith [M.d_triangle x a b])
  have h1 : ∑ a, M.m x a * (-M.d x a) = -M.jump x := by
    unfold jump
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h2 : M.d x y - M.jump y ≤ ∑ b, M.m y b * M.d x b := by
    have e : ∑ b, M.m y b * (M.d x y - M.d y b) = M.d x y - M.jump y := by
      unfold jump
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, M.m_sum, one_mul]
    rw [← e]
    refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (M.m_nonneg y b)
    linarith [M.d_triangle x b y, M.d_symm b y]
  have h3 : ∑ b, M.m y b * (-M.d x b) = -∑ b, M.m y b * M.d x b := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [h1, h3] at hdual
  linarith

/-- **Bonnet-Myers diameter bound (Ollivier '09)**: if `κ(x, y) ≥ κ₀ > 0` and all jumps are at
most `Jmax`, then `d(x, y) ≤ 2 · Jmax / κ₀`. -/
theorem bonnet_myers (M : MetricWalk V) {κ₀ Jmax : ℝ} (hκ₀ : 0 < κ₀) {x y : V} (hxy : x ≠ y)
    (hκ : κ₀ ≤ M.ollivierCurv x y) (hJ : ∀ z, M.jump z ≤ Jmax) :
    M.d x y ≤ 2 * Jmax / κ₀ := by
  rw [le_div_iff₀ hκ₀]
  have h1 := M.ollivierCurv_mul_dist_le_jump hxy
  have h2 := mul_le_mul_of_nonneg_right hκ (M.d_nonneg x y)
  linarith [hJ x, hJ y]

end MetricWalk

/-! ## Section 3: Reversible Walks and the Lichnerowicz Poincaré Inequality -/

section Reversible

variable {V : Type*} [Fintype V]

/-- The `π`-weighted inner product `⟨f, g⟩_π = ∑_x π(x) · f(x) · g(x)`. -/
def ip (π : V → ℝ) (f g : V → ℝ) : ℝ :=
  ∑ x, π x * (f x * g x)

/-- The `π`-variance `Var_π(f) = ∑_x π(x) · (f(x) - E_π f)²`. -/
def variance (π : V → ℝ) (f : V → ℝ) : ℝ :=
  ∑ x, π x * (f x - ∑ y, π y * f y) ^ 2

/-- `⟨f, f⟩_π ≥ 0` for nonnegative weights. -/
theorem ip_self_nonneg {π : V → ℝ} (hπ : ∀ x, 0 ≤ π x) (f : V → ℝ) : 0 ≤ ip π f f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hπ x) (mul_self_nonneg (f x))

/-- **Weighted Cauchy-Schwarz**: `⟨f, g⟩_π² ≤ ⟨f, f⟩_π · ⟨g, g⟩_π` for nonnegative weights. -/
theorem ip_cauchy_schwarz {π : V → ℝ} (hπ : ∀ x, 0 ≤ π x) (f g : V → ℝ) :
    ip π f g ^ 2 ≤ ip π f f * ip π g g := by
  unfold ip
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun x _ => mul_nonneg (hπ x) (mul_self_nonneg (f x)))
    (fun x _ => mul_nonneg (hπ x) (mul_self_nonneg (g x))) (fun x _ => le_of_eq ?_)
  ring

/-- **Log-convexity versus geometric decay.** If a nonnegative sequence is log-convex
(`a_{t+1}² ≤ a_t · a_{t+2}`) and bounded by a geometric sequence `C · q^t`, then its first ratio is
already at most `q`: `a_1 ≤ q · a_0`. This is the spectral-theorem-free step in the proof of the
Poincaré inequality below. -/
theorem le_mul_of_logConvex_of_geometric {a : ℕ → ℝ} {C q : ℝ} (ha : ∀ t, 0 ≤ a t)
    (hlc : ∀ t, a (t + 1) ^ 2 ≤ a t * a (t + 2)) (hq : 0 ≤ q) (hb : ∀ t, a t ≤ C * q ^ t) :
    a 1 ≤ q * a 0 := by
  by_contra hcon'
  have hcon : q * a 0 < a 1 := not_le.mp hcon'
  have ha1 : 0 < a 1 := lt_of_le_of_lt (mul_nonneg hq (ha 0)) hcon
  have ha0 : 0 < a 0 := by
    rcases (ha 0).eq_or_lt with h | h
    · have h2 := hlc 0
      rw [← h, zero_mul] at h2
      linarith [pow_pos ha1 2]
    · exact h
  have key : ∀ t, 0 < a t ∧ a t * a 1 ≤ a (t + 1) * a 0 := by
    intro t
    induction t with
    | zero => exact ⟨ha0, le_of_eq (mul_comm _ _)⟩
    | succ t ih =>
      obtain ⟨hpos, hrat⟩ := ih
      have hpos1 : 0 < a (t + 1) :=
        (pos_iff_pos_of_mul_pos (lt_of_lt_of_le (mul_pos hpos ha1) hrat)).mpr ha0
      refine ⟨hpos1, ?_⟩
      have h1 : a t * (a (t + 1) * a 1) ≤ a t * (a (t + 1 + 1) * a 0) := by
        have e1 := mul_le_mul_of_nonneg_left hrat hpos1.le
        have e2 := mul_le_mul_of_nonneg_right (hlc t) ha0.le
        nlinarith [e1, e2]
      exact le_of_mul_le_mul_left h1 hpos
  have hpow : ∀ t, a 0 * a 1 ^ t ≤ a t * a 0 ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      calc a 0 * a 1 ^ (t + 1) = (a 0 * a 1 ^ t) * a 1 := by ring
        _ ≤ (a t * a 0 ^ t) * a 1 := mul_le_mul_of_nonneg_right ih ha1.le
        _ = (a t * a 1) * a 0 ^ t := by ring
        _ ≤ (a (t + 1) * a 0) * a 0 ^ t :=
            mul_le_mul_of_nonneg_right (key t).2 (pow_nonneg ha0.le t)
        _ = a (t + 1) * a 0 ^ (t + 1) := by ring
  rcases (mul_nonneg hq ha0.le).eq_or_lt with hs0 | hspos
  · have hq0 : q = 0 := (mul_eq_zero.mp hs0.symm).resolve_right ha0.ne'
    have h1 := hb 1
    rw [hq0, pow_one, mul_zero] at h1
    linarith
  · obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (C / a 0) ((one_lt_div hspos).mpr hcon)
    rw [div_pow, div_lt_div_iff₀ ha0 (pow_pos hspos t), mul_pow] at ht
    have h1 := hpow t
    have h2 := mul_le_mul_of_nonneg_right (hb t) (pow_nonneg ha0.le t)
    nlinarith [h1, h2, ht]

namespace MetricWalk

/-- `M.IsReversible π`: the walk `M` is reversible with respect to the positive probability mass
function `π` (detailed balance `π(x) · m(x, y) = π(y) · m(y, x)`). -/
structure IsReversible (M : MetricWalk V) (π : V → ℝ) : Prop where
  -- The reversible measure charges every point.
  pos : ∀ x, 0 < π x
  -- The reversible measure has total mass one.
  sum_one : ∑ x, π x = 1
  -- Detailed balance.
  detailed : ∀ x y, π x * M.m x y = π y * M.m y x

/-- The Dirichlet form `ℰ_π(f) = ½ ∑_{x, y} π(x) · m(x, y) · (f(y) - f(x))²`. -/
noncomputable def dirichlet (M : MetricWalk V) (π : V → ℝ) (f : V → ℝ) : ℝ :=
  (1 / 2) * ∑ x, ∑ y, π x * M.m x y * (f y - f x) ^ 2

/-- The Dirichlet form of a walk with nonnegative weights is nonnegative. -/
theorem dirichlet_nonneg (M : MetricWalk V) {π : V → ℝ} (hπ : ∀ x, 0 ≤ π x) (f : V → ℝ) :
    0 ≤ M.dirichlet π f :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (mul_nonneg (hπ x) (M.m_nonneg x y)) (sq_nonneg _))

variable {M : MetricWalk V} {π : V → ℝ}

/-- **Self-adjointness**: for a reversible walk the averaging operator is symmetric for the
`π`-weighted inner product, `⟨P f, g⟩_π = ⟨f, P g⟩_π`. -/
theorem IsReversible.ip_avg_left (h : M.IsReversible π) (f g : V → ℝ) :
    ip π (M.avg f) g = ip π f (M.avg g) := by
  have h1 : ip π (M.avg f) g = ∑ x, ∑ y, π x * M.m x y * (f y * g x) := by
    unfold ip avg
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h2 : ip π f (M.avg g) = ∑ y, ∑ x, π y * M.m y x * (f y * g x) := by
    unfold ip avg
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h1, h2, Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [h.detailed x y]

/-- **Stationarity**: a reversible measure is stationary, so averaging preserves the mean. -/
theorem IsReversible.sum_mul_avg (h : M.IsReversible π) (f : V → ℝ) :
    ∑ x, π x * M.avg f x = ∑ x, π x * f x := by
  have h1 := h.ip_avg_left f (fun _ => 1)
  unfold ip at h1
  simp only [mul_one, M.avg_const] at h1
  exact h1

/-- **Dirichlet form identity** for reversible walks: `ℰ_π(f) = ⟨f, f⟩_π - ⟨f, P f⟩_π`. -/
theorem IsReversible.dirichlet_eq (h : M.IsReversible π) (f : V → ℝ) :
    M.dirichlet π f = ip π f f - ip π f (M.avg f) := by
  have hA : ∑ x, ∑ y, π x * M.m x y * (f x * f x) = ip π f f := by
    unfold ip
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, M.m_sum, mul_one]
  have hB : ∑ x, ∑ y, π x * M.m x y * (f y * f y) = ip π f f := by
    rw [Finset.sum_comm]
    unfold ip
    refine Finset.sum_congr rfl fun y _ => ?_
    have e : ∀ x, π x * M.m x y * (f y * f y) = π y * M.m y x * (f y * f y) :=
      fun x => by rw [h.detailed x y]
    rw [Finset.sum_congr rfl fun x _ => e x, ← Finset.sum_mul, ← Finset.mul_sum, M.m_sum, mul_one]
  have hC : ∑ x, ∑ y, π x * M.m x y * (f x * f y) = ip π f (M.avg f) := by
    unfold ip avg
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hexp : ∑ x, ∑ y, π x * M.m x y * (f y - f x) ^ 2
      = ∑ x, ∑ y, π x * M.m x y * (f y * f y) - 2 * ∑ x, ∑ y, π x * M.m x y * (f x * f y)
        + ∑ x, ∑ y, π x * M.m x y * (f x * f x) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  unfold dirichlet
  rw [hexp, hA, hB, hC]
  ring

/-- **Sup bound for mean-zero Lipschitz functions**: a `π`-mean-zero `L`-Lipschitz function is
bounded in absolute value by `|L|` times the total distance sum `∑_{a, b} d(a, b)` (a crude
upper bound for the diameter). -/
theorem IsReversible.abs_le_of_mean_zero (h : M.IsReversible π) {L : ℝ} {g : V → ℝ}
    (hg : M.IsLip L g) (h0 : ∑ x, π x * g x = 0) (x : V) :
    |g x| ≤ |L| * ∑ a, ∑ b, M.d a b := by
  have hx : ∑ y, π y * (g x - g y) = g x := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h.sum_one, h0, one_mul, sub_zero]
  have hD : ∀ a b, M.d a b ≤ ∑ a', ∑ b', M.d a' b' := fun a b =>
    calc M.d a b ≤ ∑ b', M.d a b' :=
          Finset.single_le_sum (f := fun b' => M.d a b') (fun b' _ => M.d_nonneg a b')
            (Finset.mem_univ b)
      _ ≤ ∑ a', ∑ b', M.d a' b' :=
          Finset.single_le_sum (f := fun a' => ∑ b', M.d a' b')
            (fun a' _ => Finset.sum_nonneg fun b' _ => M.d_nonneg a' b') (Finset.mem_univ a)
  calc |g x| = |∑ y, π y * (g x - g y)| := by rw [hx]
    _ ≤ ∑ y, |π y * (g x - g y)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, π y * (|L| * ∑ a, ∑ b, M.d a b) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [abs_mul, abs_of_pos (h.pos y)]
        refine mul_le_mul_of_nonneg_left ?_ (h.pos y).le
        calc |g x - g y| ≤ L * M.d x y := hg x y
          _ ≤ |L| * M.d x y := mul_le_mul_of_nonneg_right (le_abs_self L) (M.d_nonneg x y)
          _ ≤ |L| * ∑ a, ∑ b, M.d a b := mul_le_mul_of_nonneg_left (hD x y) (abs_nonneg L)
    _ = |L| * ∑ a, ∑ b, M.d a b := by rw [← Finset.sum_mul, h.sum_one, one_mul]

/-- The squared `π`-norm of a mean-zero `L`-Lipschitz function is at most
`(|L| · ∑_{a, b} d(a, b))²`. -/
theorem IsReversible.ip_self_le (h : M.IsReversible π) {L : ℝ} {g : V → ℝ}
    (hg : M.IsLip L g) (h0 : ∑ x, π x * g x = 0) :
    ip π g g ≤ (|L| * ∑ a, ∑ b, M.d a b) ^ 2 := by
  unfold ip
  calc ∑ x, π x * (g x * g x) ≤ ∑ x, π x * (|L| * ∑ a, ∑ b, M.d a b) ^ 2 := by
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (h.pos x).le
        rw [← sq, ← sq_abs (g x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (h.abs_le_of_mean_zero hg h0 x) 2
    _ = (|L| * ∑ a, ∑ b, M.d a b) ^ 2 := by rw [← Finset.sum_mul, h.sum_one, one_mul]

/-- **`L²` contraction on mean-zero functions**: for a reversible walk with Ollivier curvature at
least `κ₀` on all pairs, `‖P g‖²_π ≤ (1 - κ₀)² · ‖g‖²_π` for every `π`-mean-zero `g`.

The proof uses no spectral theorem: by self-adjointness and Cauchy-Schwarz the sequence
`a_t = ‖P^t g‖²_π` is log-convex, while the `W₁`/Lipschitz contraction forces the geometric decay
`a_t ≤ C · (1 - κ₀)^{2t}`; `le_mul_of_logConvex_of_geometric` then bounds the first ratio. -/
theorem IsReversible.ip_avg_avg_le (h : M.IsReversible π) {κ₀ : ℝ}
    (hκ : ∀ x y, x ≠ y → κ₀ ≤ M.ollivierCurv x y) {g : V → ℝ} (h0 : ∑ x, π x * g x = 0) :
    ip π (M.avg g) (M.avg g) ≤ (1 - κ₀) ^ 2 * ip π g g := by
  obtain ⟨L, -, hL⟩ := M.exists_isLip g
  let u : ℕ → V → ℝ := fun t => M.avg^[t] g
  have hu : ∀ t, u (t + 1) = M.avg (u t) := fun t => Function.iterate_succ_apply' _ _ _
  have hlip : ∀ t, M.IsLip ((1 - κ₀) ^ t * L) (u t) := by
    intro t
    induction t with
    | zero => simpa [u] using hL
    | succ t ih =>
      rw [hu, pow_succ', mul_assoc]
      exact M.isLip_avg hκ ih
  have hmean : ∀ t, ∑ x, π x * u t x = 0 := by
    intro t
    induction t with
    | zero => simpa [u] using h0
    | succ t ih => rw [hu, h.sum_mul_avg, ih]
  have hlc : ∀ t, ip π (u (t + 1)) (u (t + 1)) ^ 2
      ≤ ip π (u t) (u t) * ip π (u (t + 2)) (u (t + 2)) := by
    intro t
    have heq : ip π (u (t + 1)) (u (t + 1)) = ip π (u t) (u (t + 2)) := by
      rw [hu (t + 1), ← h.ip_avg_left, ← hu t]
    rw [heq]
    exact ip_cauchy_schwarz (fun x => (h.pos x).le) _ _
  have hb : ∀ t, ip π (u t) (u t)
      ≤ (|L| * ∑ a, ∑ b, M.d a b) ^ 2 * ((1 - κ₀) ^ 2) ^ t := by
    intro t
    refine (h.ip_self_le (hlip t) (hmean t)).trans (le_of_eq ?_)
    rw [mul_pow, sq_abs, mul_pow |L|, sq_abs, ← pow_mul]
    ring
  have hfin := le_mul_of_logConvex_of_geometric (a := fun t => ip π (u t) (u t))
    (fun t => ip_self_nonneg (fun x => (h.pos x).le) _) hlc (sq_nonneg _) hb
  have hu1 : u 1 = M.avg g := hu 0
  have hu0 : u 0 = g := rfl
  simpa only [hu1, hu0] using hfin

/-- **Lichnerowicz Poincaré inequality (Ollivier '09, reversible form)**: for a walk
reversible with respect to `π` whose Ollivier curvature is at least `κ₀` on all pairs of distinct
points, `κ₀ · Var_π(f) ≤ ℰ_π(f)` for every `f`; equivalently the spectral gap of the walk is at
least `κ₀`. The statement is trivial for `κ₀ ≤ 0` and no sign hypothesis on `κ₀` is needed. -/
theorem IsReversible.poincare (h : M.IsReversible π) {κ₀ : ℝ}
    (hκ : ∀ x y, x ≠ y → κ₀ ≤ M.ollivierCurv x y) (f : V → ℝ) :
    κ₀ * variance π f ≤ M.dirichlet π f := by
  have hπ : ∀ x, 0 ≤ π x := fun x => (h.pos x).le
  let g : V → ℝ := fun x => f x - ∑ y, π y * f y
  have hvar : variance π f = ip π g g := by
    unfold variance ip
    exact Finset.sum_congr rfl fun x _ => by simp only [g]; ring
  have hdir : M.dirichlet π f = M.dirichlet π g := by
    unfold dirichlet
    congr 1
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by simp only [g]; ring
  have hg0 : ∑ x, π x * g x = 0 := by
    simp only [g, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h.sum_one, one_mul, sub_self]
  have hnn := ip_self_nonneg hπ g
  rw [hvar, hdir, h.dirichlet_eq]
  by_cases hV : ∃ x y : V, x ≠ y
  · obtain ⟨x, y, hxy⟩ := hV
    have hκ1 : κ₀ ≤ 1 := (hκ x y hxy).trans (M.ollivierCurv_le_one x y)
    have h1 := h.ip_avg_avg_le hκ hg0
    have h2 : ip π g (M.avg g) ^ 2 ≤ ((1 - κ₀) * ip π g g) ^ 2 :=
      calc ip π g (M.avg g) ^ 2 ≤ ip π g g * ip π (M.avg g) (M.avg g) :=
            ip_cauchy_schwarz hπ g (M.avg g)
        _ ≤ ip π g g * ((1 - κ₀) ^ 2 * ip π g g) := mul_le_mul_of_nonneg_left h1 hnn
        _ = ((1 - κ₀) * ip π g g) ^ 2 := by ring
    have h3 : ip π g (M.avg g) ≤ (1 - κ₀) * ip π g g :=
      (le_abs_self _).trans (abs_le_of_sq_le_sq h2 (mul_nonneg (by linarith) hnn))
    linarith
  · have hV' : ∀ x y : V, x = y := fun x y => by_contra fun hne => hV ⟨x, y, hne⟩
    have hg : ∀ x, g x = 0 := by
      intro x
      have e : ∑ y, π y * g y = ∑ y, π y * g x :=
        Finset.sum_congr rfl fun y _ => by rw [hV' y x]
      rw [← Finset.sum_mul, h.sum_one, one_mul] at e
      rw [← e, hg0]
    have hz : ip π g g = 0 := by
      unfold ip
      exact Finset.sum_eq_zero fun x _ => by rw [hg x]; ring
    have hz2 : ip π g (M.avg g) = 0 := by
      unfold ip
      exact Finset.sum_eq_zero fun x _ => by rw [hg x]; ring
    rw [hz, hz2]
    simp

end MetricWalk

end Reversible

/-! ## Section 4: Lazy Walks and Lin-Lu-Yau Limit-Free Curvature -/

namespace MetricWalk

variable {V : Type*} [Fintype V]

/-- The `p`-lazy walk `p · δ_x + (1 - p) · m_x` on the same metric space: stay put with
probability `p` (the idleness), otherwise take one step of `M`. -/
def lazy [DecidableEq V] (M : MetricWalk V) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    MetricWalk V where
  d := M.d
  d_self := M.d_self
  d_pos := M.d_pos
  d_symm := M.d_symm
  d_triangle := M.d_triangle
  m x y := p * (if x = y then 1 else 0) + (1 - p) * M.m x y
  m_nonneg x y := add_nonneg (mul_nonneg hp0 (by split_ifs <;> norm_num))
    (mul_nonneg (by linarith) (M.m_nonneg x y))
  m_sum x := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, M.m_sum, Finset.sum_ite_eq]
    simp

/-- The averaging operator of the lazy walk: `P_p f = p · f + (1 - p) · P f`. -/
theorem lazy_avg [DecidableEq V] (M : MetricWalk V) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : V → ℝ) (x : V) : (M.lazy p hp0 hp1).avg f x = p * f x + (1 - p) * M.avg f x := by
  have h1 : (M.lazy p hp0 hp1).avg f x
      = ∑ y, (p * ((if x = y then 1 else 0) * f y) + (1 - p) * (M.m x y * f y)) :=
    Finset.sum_congr rfl fun y _ => by
      show (p * (if x = y then 1 else 0) + (1 - p) * M.m x y) * f y = _
      ring
  rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp [avg]

/-- The Laplacian of the lazy walk is the Laplacian of `M` slowed down by the factor `1 - p`. -/
theorem lazy_lap [DecidableEq V] (M : MetricWalk V) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : V → ℝ) (x : V) : (M.lazy p hp0 hp1).lap f x = (1 - p) * M.lap f x := by
  rw [lap_eq, lap_eq, lazy_avg]
  ring

/-- The jump of the `p`-lazy walk is the jump of `M` scaled by `1 - p`. -/
theorem lazy_jump [DecidableEq V] (M : MetricWalk V) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : V) : (M.lazy p hp0 hp1).jump x = (1 - p) * M.jump x := by
  have e : ∀ z, (M.lazy p hp0 hp1).m x z * M.d x z = (1 - p) * (M.m x z * M.d x z) := by
    intro z
    show (p * (if x = z then 1 else 0) + (1 - p) * M.m x z) * M.d x z = _
    by_cases hxz : x = z
    · rw [← hxz, M.d_self]
      ring
    · simp only [hxz, ↓reduceIte]
      ring
  unfold jump
  show ∑ z, (M.lazy p hp0 hp1).m x z * M.d x z = _
  rw [Finset.sum_congr rfl fun z _ => e z, ← Finset.mul_sum]

/-- **Lin-Lu-Yau limit-free curvature lower bound.** `M.LLYCurvGE κ₀ x y` states that every
admissible potential `f` (`1`-Lipschitz and tight on the pair, `f y - f x = d(x, y)`) satisfies
`κ₀ · d(x, y) ≤ Δf(x) - Δf(y)`. This is the dual (limit-free) formulation of the Lin-Lu-Yau
curvature `lim_{p → 1} κ_p(x, y) / (1 - p) ≥ κ₀`, with no idleness parameter and no limit. -/
def LLYCurvGE (M : MetricWalk V) (κ₀ : ℝ) (x y : V) : Prop :=
  ∀ f : V → ℝ, M.IsLip 1 f → f y - f x = M.d x y → κ₀ * M.d x y ≤ M.lap f x - M.lap f y

/-- The Lin-Lu-Yau lower bound predicate is monotone: a smaller constant is a weaker claim. -/
theorem LLYCurvGE.mono {M : MetricWalk V} {κ₀ κ₁ : ℝ} {x y : V} (h : M.LLYCurvGE κ₁ x y)
    (hle : κ₀ ≤ κ₁) : M.LLYCurvGE κ₀ x y := fun f hf hxy =>
  (mul_le_mul_of_nonneg_right hle (M.d_nonneg x y)).trans (h f hf hxy)

/-- **Ollivier-to-Laplacian comparison (weak duality on the kernel rows)**: for every admissible
potential `f` of the pair `(x, y)`, `κ(x, y) · d(x, y) ≤ Δf(x) - Δf(y)`. -/
theorem ollivierCurv_mul_dist_le_lap (M : MetricWalk V) {x y : V} (hxy : x ≠ y) {f : V → ℝ}
    (hf : M.IsLip 1 f) (hfxy : f y - f x = M.d x y) :
    M.ollivierCurv x y * M.d x y ≤ M.lap f x - M.lap f y := by
  rw [M.ollivierCurv_mul_dist hxy, M.lap_eq, M.lap_eq]
  have hdual : ∑ a, M.m x a * (-f a) - ∑ b, M.m y b * (-f b) ≤ W1 M.d (M.m x) (M.m y) :=
    kantorovich_weak_duality (M.exists_coupling x y) (f := fun z => -f z) (fun a b => by
      have h := hf.sub_le b a
      rw [M.d_symm b a, one_mul] at h
      linarith)
  have h1 : ∀ z, ∑ a, M.m z a * (-f a) = -M.avg f z := fun z => by
    unfold avg
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [h1, h1] at hdual
  linarith

/-- A non-lazy Ollivier lower bound implies the Lin-Lu-Yau lower bound with the same constant. -/
theorem LLYCurvGE_of_le_ollivierCurv (M : MetricWalk V) {κ₀ : ℝ} {x y : V} (hxy : x ≠ y)
    (h : κ₀ ≤ M.ollivierCurv x y) : M.LLYCurvGE κ₀ x y := fun _ hf hfxy =>
  (mul_le_mul_of_nonneg_right h (M.d_nonneg x y)).trans (M.ollivierCurv_mul_dist_le_lap hxy hf hfxy)

/-- **Idleness comparison**: for every admissible potential `f` of `(x, y)`, the Ollivier
curvature `κ_p` of the `p`-lazy walk satisfies `κ_p(x, y) · d(x, y) ≤ (1 - p) · (Δf(x) - Δf(y))`,
where `Δ` is the Laplacian of the original (non-lazy) walk. -/
theorem lazy_ollivierCurv_mul_dist_le [DecidableEq V] (M : MetricWalk V) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) {x y : V} (hxy : x ≠ y) {f : V → ℝ} (hf : M.IsLip 1 f)
    (hfxy : f y - f x = M.d x y) :
    (M.lazy p hp0 hp1).ollivierCurv x y * M.d x y ≤ (1 - p) * (M.lap f x - M.lap f y) := by
  have h := (M.lazy p hp0 hp1).ollivierCurv_mul_dist_le_lap hxy (f := f) hf hfxy
  rw [lazy_lap, lazy_lap] at h
  calc (M.lazy p hp0 hp1).ollivierCurv x y * M.d x y
      ≤ (1 - p) * M.lap f x - (1 - p) * M.lap f y := h
    _ = (1 - p) * (M.lap f x - M.lap f y) := by ring

/-- **The limit-free hypothesis is the weakest one**: if for some idleness `p < 1` the lazy
Ollivier curvature satisfies `(1 - p) · κ₀ ≤ κ_p(x, y)`, then the Lin-Lu-Yau bound
`LLYCurvGE κ₀ x y` holds. In particular every theorem stated under `LLYCurvGE` applies to any
lazy Ollivier lower bound, at every idleness, after rescaling by `1 - p`. -/
theorem LLYCurvGE_of_lazy [DecidableEq V] (M : MetricWalk V) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {κ₀ : ℝ} {x y : V} (hxy : x ≠ y)
    (h : (1 - p) * κ₀ ≤ (M.lazy p hp0 hp1.le).ollivierCurv x y) : M.LLYCurvGE κ₀ x y := by
  intro f hf hfxy
  have h1 := M.lazy_ollivierCurv_mul_dist_le hp0 hp1.le hxy hf hfxy
  have h2 := mul_le_mul_of_nonneg_right h (M.d_nonneg x y)
  have h3 : (1 - p) * (κ₀ * M.d x y) ≤ (1 - p) * (M.lap f x - M.lap f y) := by linarith
  exact le_of_mul_le_mul_left h3 (by linarith)

/-- **Lin-Lu-Yau Lichnerowicz spectral gap, eigenfunction form**: if `LLYCurvGE κ₀` holds on all
pairs of distinct points and `f` is a non-constant eigenfunction of the Laplacian,
`Δf = -lam · f`, then `κ₀ ≤ lam`. -/
theorem lly_lichnerowicz (M : MetricWalk V) {κ₀ lam : ℝ} {f : V → ℝ}
    (hκ : ∀ x y, x ≠ y → M.LLYCurvGE κ₀ x y) (hf : ∀ x, M.lap f x = -lam * f x)
    (hnc : ∃ x y, f x ≠ f y) : κ₀ ≤ lam := by
  obtain ⟨L, x, y, hL, hxy, hlip, hext⟩ := M.exists_extremal_pair f hnc
  have hd := M.d_pos x y hxy
  let g : V → ℝ := fun z => f z / L
  have hg : M.IsLip 1 g := by
    intro a b
    have h := hlip a b
    simp only [g]
    rw [← sub_div, abs_div, abs_of_pos hL, div_le_iff₀ hL, one_mul, mul_comm]
    exact h
  have hgxy : g y - g x = M.d x y := by
    simp only [g]
    rw [← sub_div, hext]
    field_simp
  have hlap : ∀ z, M.lap g z = -lam * g z := by
    intro z
    have e : M.lap g z = M.lap f z / L := by
      unfold lap
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun w _ => by simp only [g]; ring
    rw [e, hf]
    simp only [g]
    ring
  have h := hκ x y hxy g hg hgxy
  rw [hlap, hlap] at h
  have h2 : κ₀ * M.d x y ≤ lam * M.d x y := by
    have e : -lam * g x - -lam * g y = lam * (g y - g x) := by ring
    rw [e, hgxy] at h
    exact h
  exact le_of_mul_le_mul_right h2 hd

/-- **Lin-Lu-Yau Bonnet-Myers, local form**: `LLYCurvGE κ₀ x y` implies
`κ₀ · d(x, y) ≤ J(x) + J(y)`. The certificate is the admissible potential `d(x, ·)`. -/
theorem LLYCurvGE.mul_dist_le_jump {M : MetricWalk V} {κ₀ : ℝ} {x y : V}
    (h : M.LLYCurvGE κ₀ x y) : κ₀ * M.d x y ≤ M.jump x + M.jump y := by
  have hlip : M.IsLip 1 (fun z => M.d x z) := M.isLip_of_sub_le fun a b => by
    rw [one_mul]
    linarith [M.d_triangle x b a, M.d_symm b a]
  have h1 := h (fun z => M.d x z) hlip (by simp only [M.d_self, sub_zero])
  have hx : M.lap (fun z => M.d x z) x = M.jump x := by
    unfold lap jump
    exact Finset.sum_congr rfl fun z _ => by simp only [M.d_self, sub_zero]
  have hy : -M.jump y ≤ M.lap (fun z => M.d x z) y := by
    unfold lap jump
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ (M.m_nonneg y z)
    linarith [M.d_triangle x z y, M.d_symm z y]
  linarith

/-- **Lin-Lu-Yau Bonnet-Myers diameter bound**: if `LLYCurvGE κ₀ x y` with `κ₀ > 0` and all
jumps are at most `Jmax`, then `d(x, y) ≤ 2 · Jmax / κ₀`. For the simple random walk on a graph
with its graph metric every jump equals `1`, giving the familiar `diam ≤ 2 / κ₀`. -/
theorem LLYCurvGE.dist_le {M : MetricWalk V} {κ₀ Jmax : ℝ} (hκ₀ : 0 < κ₀) {x y : V}
    (h : M.LLYCurvGE κ₀ x y) (hJ : ∀ z, M.jump z ≤ Jmax) : M.d x y ≤ 2 * Jmax / κ₀ := by
  rw [le_div_iff₀ hκ₀]
  have h1 := h.mul_dist_le_jump
  linarith [hJ x, hJ y]

/-- **Lin-Lu-Yau Bonnet-Myers for unit jumps** (e.g. simple random walk on a graph metric): if
every jump is `1` and `LLYCurvGE κ₀ x y` with `κ₀ > 0`, then `d(x, y) ≤ 2 / κ₀`. -/
theorem LLYCurvGE.dist_le_two_div {M : MetricWalk V} {κ₀ : ℝ} (hκ₀ : 0 < κ₀) {x y : V}
    (h : M.LLYCurvGE κ₀ x y) (hJ : ∀ z, M.jump z = 1) : M.d x y ≤ 2 / κ₀ := by
  have h1 := h.dist_le hκ₀ (Jmax := 1) (fun z => (hJ z).le)
  rwa [mul_one] at h1

/-- A measure reversible for `M` is reversible for every lazy version of `M`. -/
theorem IsReversible.lazy [DecidableEq V] {M : MetricWalk V} {π : V → ℝ}
    (h : M.IsReversible π) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (M.lazy p hp0 hp1).IsReversible π where
  pos := h.pos
  sum_one := h.sum_one
  detailed x y := by
    show π x * (p * (if x = y then 1 else 0) + (1 - p) * M.m x y)
      = π y * (p * (if y = x then 1 else 0) + (1 - p) * M.m y x)
    by_cases hxy : x = y
    · rw [hxy]
    · have hyx : ¬y = x := fun e => hxy e.symm
      simp only [hxy, hyx, ↓reduceIte, mul_zero, zero_add]
      calc π x * ((1 - p) * M.m x y) = (1 - p) * (π x * M.m x y) := by ring
        _ = (1 - p) * (π y * M.m y x) := by rw [h.detailed x y]
        _ = π y * ((1 - p) * M.m y x) := by ring

/-- The Dirichlet form of the `p`-lazy walk is `(1 - p)` times the Dirichlet form of `M`: holding
steps do not contribute. -/
theorem lazy_dirichlet [DecidableEq V] (M : MetricWalk V) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (π f : V → ℝ) : (M.lazy p hp0 hp1).dirichlet π f = (1 - p) * M.dirichlet π f := by
  have e : ∀ x y, π x * (M.lazy p hp0 hp1).m x y * (f y - f x) ^ 2
      = (1 - p) * (π x * M.m x y * (f y - f x) ^ 2) := by
    intro x y
    show π x * (p * (if x = y then 1 else 0) + (1 - p) * M.m x y) * (f y - f x) ^ 2 = _
    by_cases hxy : x = y
    · rw [hxy, sub_self]
      ring
    · simp only [hxy, ↓reduceIte]
      ring
  unfold dirichlet
  simp_rw [e, ← Finset.mul_sum]
  ring

/-- **Lichnerowicz Poincaré inequality through laziness**: if `M` is reversible with respect to
`π` and, for some idleness `p < 1`, the `p`-lazy walk has Ollivier curvature at least
`(1 - p) · κ₀` on all pairs of distinct points, then `κ₀ · Var_π(f) ≤ ℰ_π(f)` for the original
walk `M`. This is the form of the spectral gap estimate that survives bipartiteness. -/
theorem IsReversible.poincare_of_lazy [DecidableEq V] {M : MetricWalk V} {π : V → ℝ}
    (h : M.IsReversible π) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) {κ₀ : ℝ}
    (hκ : ∀ x y, x ≠ y → (1 - p) * κ₀ ≤ (M.lazy p hp0 hp1.le).ollivierCurv x y) (f : V → ℝ) :
    κ₀ * variance π f ≤ M.dirichlet π f := by
  have h1 := (h.lazy hp0 hp1.le).poincare hκ f
  rw [lazy_dirichlet, mul_assoc] at h1
  exact le_of_mul_le_mul_left h1 (by linarith)

end MetricWalk

/-! ## Section 5: The Hypercube `Q_n` and the Bipartite Cancellation Guard -/

section Hypercube

variable {n : ℕ}

/-- Flip the `i`-th coordinate of a point of the Boolean cube `Fin n → Bool`. -/
def flip (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (!x i)

/-- The flipped coordinate is negated. -/
theorem flip_same (x : Fin n → Bool) (i : Fin n) : flip x i i = !x i := by
  simp [flip]

/-- Coordinates other than the flipped one are unchanged. -/
theorem flip_of_ne (x : Fin n → Bool) {i k : Fin n} (h : k ≠ i) : flip x i k = x k := by
  simp [flip, h]

/-- Flipping the same coordinate twice is the identity. -/
theorem flip_flip (x : Fin n → Bool) (i : Fin n) : flip (flip x i) i = x := by
  funext k
  by_cases h : k = i
  · subst h
    rw [flip_same, flip_same, Bool.not_not]
  · rw [flip_of_ne _ h, flip_of_ne _ h]

/-- Flipping the same coordinate in both points preserves the Hamming distance. -/
theorem hammingDist_flip_flip (x y : Fin n → Bool) (i : Fin n) :
    hammingDist (flip x i) (flip y i) = hammingDist x y := by
  unfold hammingDist
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : k = i
  · subst h
    rw [flip_same, flip_same]
    cases x k <;> cases y k <;> simp
  · rw [flip_of_ne x h, flip_of_ne y h]

/-- A point and its flip are at Hamming distance `1` (they are neighbours in `Q_n`). -/
theorem hammingDist_flip_self (x : Fin n → Bool) (i : Fin n) : hammingDist (flip x i) x = 1 := by
  unfold hammingDist
  rw [Finset.card_eq_one]
  refine ⟨i, ?_⟩
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h
    by_contra hk
    exact h (flip_of_ne x hk)
  · rintro rfl
    rw [flip_same]
    cases x k <;> simp

/-- Flipping a coordinate on which `x` and `y` differ moves `x` one step closer to `y`. -/
theorem hammingDist_flip_add_one {x y : Fin n → Bool} {i : Fin n} (h : x i ≠ y i) :
    hammingDist (flip x i) y + 1 = hammingDist x y := by
  unfold hammingDist
  have hins : (Finset.univ.filter fun k => x k ≠ y k)
      = insert i (Finset.univ.filter fun k => flip x i k ≠ y k) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hk : k = i
    · subst hk
      simp [h]
    · rw [flip_of_ne x hk]
      simp [hk]
  have hnot : i ∉ Finset.univ.filter fun k => flip x i k ≠ y k := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, flip_same]
    revert h
    cases x i <;> cases y i <;> simp
  rw [hins, Finset.card_insert_of_notMem hnot]

/-- Flipping a coordinate on which `x` and `y` agree moves `x` one step away from `y`. -/
theorem hammingDist_flip_of_eq {x y : Fin n → Bool} {i : Fin n} (h : x i = y i) :
    hammingDist (flip x i) y = hammingDist x y + 1 := by
  have h' : flip x i i ≠ y i := by
    rw [flip_same, ← h]
    cases x i <;> simp
  have h2 := hammingDist_flip_add_one h'
  rw [flip_flip] at h2
  exact h2.symm

/-- Points at Hamming distance `1` differ by a single coordinate flip. -/
theorem exists_flip_of_hammingDist_eq_one {x y : Fin n → Bool} (h : hammingDist x y = 1) :
    ∃ j, y = flip x j := by
  unfold hammingDist at h
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h
  have hk : ∀ k, x k ≠ y k ↔ k = j := fun k => by
    have h1 := Finset.ext_iff.mp hj k
    simpa using h1
  refine ⟨j, funext fun k => ?_⟩
  by_cases hkj : k = j
  · subst hkj
    rw [flip_same]
    have h1 := (hk k).mpr rfl
    revert h1
    cases x k <;> cases y k <;> simp
  · rw [flip_of_ne x hkj]
    exact (not_not.mp fun hne => hkj ((hk k).mp hne)).symm

/-- Twice the number of differing coordinates, as a sum of coordinate indicators. -/
theorem sum_ite_ne_two (x y : Fin n → Bool) :
    ∑ i : Fin n, (if x i ≠ y i then (2 : ℝ) else 0) = 2 * (hammingDist x y : ℝ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold hammingDist
  ring

/-- **The simple random walk on the hypercube `Q_n`** (`n ≥ 1`): the state space is
`Fin n → Bool` with the Hamming metric, and one step flips a uniformly random coordinate. -/
noncomputable def cubeWalk (n : ℕ) [NeZero n] : MetricWalk (Fin n → Bool) where
  d x y := (hammingDist x y : ℝ)
  d_self x := by rw [hammingDist_self, Nat.cast_zero]
  d_pos x y h := Nat.cast_pos.mpr (hammingDist_pos.mpr h)
  d_symm x y := by rw [hammingDist_comm]
  d_triangle x y z := by exact_mod_cast hammingDist_triangle x y z
  m x := uniformPush (flip x)
  m_nonneg x y :=
    div_nonneg (Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)
  m_sum x := by
    have h := sum_uniformPush_mul (flip x) (fun _ => (1 : ℝ))
    simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    rw [h, Fintype.card_fin]
    exact div_self (Nat.cast_ne_zero.mpr (NeZero.ne n))

variable [NeZero n]

/-- The cardinality `n` of the coordinate set is a positive real. -/
theorem cube_card_pos : (0 : ℝ) < (n : ℝ) :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))

/-- The metric of `cubeWalk n` is the Hamming distance. -/
theorem cubeWalk_d (x y : Fin n → Bool) : (cubeWalk n).d x y = (hammingDist x y : ℝ) :=
  rfl

/-- The averaging operator of `Q_n`: the mean over the `n` neighbours. -/
theorem cubeWalk_avg (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    (cubeWalk n).avg f x = (∑ i, f (flip x i)) / n := by
  have h := sum_uniformPush_mul (flip x) f
  rw [Fintype.card_fin] at h
  exact h

/-- The Laplacian of `Q_n` as a mean of coordinate-flip increments. -/
theorem cubeWalk_lap (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    (cubeWalk n).lap f x = (∑ i, (f (flip x i) - f x)) / n := by
  have hn := cube_card_pos (n := n)
  rw [MetricWalk.lap_eq, cubeWalk_avg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Every jump of the simple random walk on `Q_n` has length exactly `1`. -/
theorem cubeWalk_jump (x : Fin n → Bool) : (cubeWalk n).jump x = 1 := by
  have hn := cube_card_pos (n := n)
  have h := sum_uniformPush_mul (flip x) (fun z => (hammingDist x z : ℝ))
  have e : ∀ i, (hammingDist x (flip x i) : ℝ) = 1 := fun i => by
    rw [hammingDist_comm, hammingDist_flip_self, Nat.cast_one]
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  rw [div_self hn.ne'] at h
  exact h

/-- **Synchronous coupling on `Q_n`**: flipping the same coordinate in both walkers preserves
their Hamming distance, so `W₁(m_x, m_y) ≤ d(x, y)` for every pair. -/
theorem cubeWalk_W1_le (x y : Fin n → Bool) :
    W1 (cubeWalk n).d ((cubeWalk n).m x) ((cubeWalk n).m y) ≤ (hammingDist x y : ℝ) := by
  have hn := cube_card_pos (n := n)
  have h := W1_uniformPush_le (c := (cubeWalk n).d) (cubeWalk n).d_nonneg (flip x) (flip y)
  have e : (∑ i, (cubeWalk n).d (flip x i) (flip y i)) / (Fintype.card (Fin n) : ℝ)
      = (hammingDist x y : ℝ) := by
    simp only [cubeWalk_d, hammingDist_flip_flip, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [e] at h
  exact h

/-- The non-lazy Ollivier curvature of `Q_n` is nonnegative on every pair of distinct points. -/
theorem cubeWalk_ollivierCurv_nonneg {x y : Fin n → Bool} (hxy : x ≠ y) :
    0 ≤ (cubeWalk n).ollivierCurv x y := by
  apply (cubeWalk n).le_ollivierCurv_of_W1_le hxy
  rw [sub_zero, one_mul]
  exact cubeWalk_W1_le x y

/-- The Walsh character `χ_S(x) = ∏_{i ∈ S} (-1)^{x_i}` of the Boolean cube. -/
def cubeChar (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, (if x i then (-1 : ℝ) else 1)

omit [NeZero n] in
/-- Flipping coordinate `i` negates `χ_S` exactly when `i ∈ S`. -/
theorem cubeChar_flip (S : Finset (Fin n)) (x : Fin n → Bool) (i : Fin n) :
    cubeChar S (flip x i) = if i ∈ S then -cubeChar S x else cubeChar S x := by
  unfold cubeChar
  split_ifs with hi
  · rw [← Finset.mul_prod_erase S _ hi,
      ← Finset.mul_prod_erase S (fun k => if x k then (-1 : ℝ) else 1) hi]
    have e : ∏ k ∈ S.erase i, (if flip x i k then (-1 : ℝ) else 1)
        = ∏ k ∈ S.erase i, (if x k then (-1 : ℝ) else 1) :=
      Finset.prod_congr rfl fun k hk => by rw [flip_of_ne x (Finset.ne_of_mem_erase hk)]
    rw [e, flip_same]
    cases x i <;> simp
  · exact Finset.prod_congr rfl fun k hk => by
      rw [flip_of_ne x (fun h : k = i => hi (h ▸ hk))]

omit [NeZero n] in
/-- Walsh characters take values in `{±1}`: `χ_S(x)² = 1`. -/
theorem cubeChar_mul_self (S : Finset (Fin n)) (x : Fin n → Bool) :
    cubeChar S x * cubeChar S x = 1 := by
  unfold cubeChar
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => by split_ifs <;> norm_num

omit [NeZero n] in
/-- Walsh characters have absolute value `1`. -/
theorem abs_cubeChar (S : Finset (Fin n)) (x : Fin n → Bool) : |cubeChar S x| = 1 := by
  rcases mul_self_eq_one_iff.mp (cubeChar_mul_self S x) with h | h <;> rw [h] <;> norm_num

/-- **Walsh characters are eigenfunctions of the averaging operator of `Q_n`**:
`P χ_S = (1 - 2|S|/n) · χ_S`. -/
theorem cubeWalk_avg_cubeChar (S : Finset (Fin n)) (x : Fin n → Bool) :
    (cubeWalk n).avg (cubeChar S) x = (1 - 2 * (S.card : ℝ) / n) * cubeChar S x := by
  have hn := cube_card_pos (n := n)
  have e : ∀ i, cubeChar S (flip x i)
      = cubeChar S x - (if i ∈ S then 2 * cubeChar S x else 0) := fun i => by
    rw [cubeChar_flip]
    split_ifs <;> ring
  rw [cubeWalk_avg, Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  field_simp

/-- **Walsh characters are eigenfunctions of the Laplacian of `Q_n`**:
`Δ χ_S = -(2|S|/n) · χ_S`, so the Laplacian spectrum of `Q_n` contains `2k/n` for
`k = 0, …, n`. -/
theorem cubeWalk_lap_cubeChar (S : Finset (Fin n)) (x : Fin n → Bool) :
    (cubeWalk n).lap (cubeChar S) x = -(2 * (S.card : ℝ) / n) * cubeChar S x := by
  rw [MetricWalk.lap_eq, cubeWalk_avg_cubeChar]
  ring

/-- Any function bounded by `1/2` in absolute value is `1`-Lipschitz on `Q_n`, since distinct
points are at distance at least `1`. -/
theorem cubeWalk_isLip_of_abs_le_half {f : (Fin n → Bool) → ℝ} (hf : ∀ z, |f z| ≤ 1 / 2) :
    (cubeWalk n).IsLip 1 f := by
  intro a b
  by_cases hab : a = b
  · rw [hab, sub_self, abs_zero, (cubeWalk n).d_self, mul_zero]
  · have h1 : (1 : ℝ) ≤ (cubeWalk n).d a b := by
      rw [cubeWalk_d]
      exact_mod_cast hammingDist_pos.mpr hab
    have ha := abs_le.mp (hf a)
    have hb := abs_le.mp (hf b)
    rw [one_mul, abs_le]
    constructor <;> linarith

/-- **Bipartite lower bound for `W₁` on an edge of `Q_n`**: the parity potential
`z ↦ -χ(x) · χ(z) / 2` (with `χ` the full parity character) certifies `W₁(m_x, m_y) = 1` for
neighbours `x, y`: the synchronous coupling is optimal and no transport plan does better. -/
theorem cubeWalk_W1_edge {x y : Fin n → Bool} (h : hammingDist x y = 1) :
    W1 (cubeWalk n).d ((cubeWalk n).m x) ((cubeWalk n).m y) = 1 := by
  have hn := cube_card_pos (n := n)
  refine le_antisymm ?_ ?_
  · have h1 := cubeWalk_W1_le x y
    rwa [h, Nat.cast_one] at h1
  · obtain ⟨j, rfl⟩ := exists_flip_of_hammingDist_eq_one h
    let f : (Fin n → Bool) → ℝ := fun z => -(cubeChar Finset.univ x) / 2 * cubeChar Finset.univ z
    have hlip : (cubeWalk n).IsLip 1 f := cubeWalk_isLip_of_abs_le_half fun z => by
      simp only [f]
      rw [abs_mul, abs_div, abs_neg, abs_cubeChar, abs_cubeChar]
      norm_num
    have havg : ∀ z, (cubeWalk n).avg f z = -f z := by
      intro z
      have e : ∀ i, f (flip z i) = -f z := fun i => by
        simp only [f]
        rw [cubeChar_flip]
        simp only [Finset.mem_univ, ↓reduceIte]
        ring
      rw [cubeWalk_avg, Finset.sum_congr rfl fun i _ => e i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have hdual : (cubeWalk n).avg f x - (cubeWalk n).avg f (flip x j)
        ≤ W1 (cubeWalk n).d ((cubeWalk n).m x) ((cubeWalk n).m (flip x j)) :=
      kantorovich_weak_duality ((cubeWalk n).exists_coupling x (flip x j))
        (fun a b => by have h2 := hlip.sub_le a b; rwa [one_mul] at h2)
    have hgap : (cubeWalk n).avg f x - (cubeWalk n).avg f (flip x j) = 1 := by
      rw [havg, havg]
      simp only [f]
      rw [cubeChar_flip]
      simp only [Finset.mem_univ, ↓reduceIte]
      have hsq := cubeChar_mul_self Finset.univ x
      linarith
    rw [hgap] at hdual
    exact hdual

/-- **Non-lazy Ollivier curvature vanishes on every edge of `Q_n`** (bipartite cancellation):
`κ(x, y) = 0` for all neighbours `x, y`. -/
theorem cubeWalk_ollivierCurv_edge {x y : Fin n → Bool} (h : hammingDist x y = 1) :
    (cubeWalk n).ollivierCurv x y = 0 := by
  unfold MetricWalk.ollivierCurv
  rw [cubeWalk_W1_edge h, cubeWalk_d, h, Nat.cast_one, div_one, sub_self]

/-- **The non-lazy Ollivier hypothesis is vacuous on `Q_n`**: any constant `κ₀` that bounds the
non-lazy Ollivier curvature from below on all pairs of distinct points satisfies `κ₀ ≤ 0`, so
`lichnerowicz_eigen`, `IsReversible.poincare`, and `bonnet_myers` give no information there. -/
theorem cubeWalk_ollivier_lower_bound_nonpos {κ₀ : ℝ}
    (hκ : ∀ x y : Fin n → Bool, x ≠ y → κ₀ ≤ (cubeWalk n).ollivierCurv x y) : κ₀ ≤ 0 := by
  let x : Fin n → Bool := fun _ => false
  let j : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  have hd : hammingDist x (flip x j) = 1 := by rw [hammingDist_comm, hammingDist_flip_self]
  have hne : x ≠ flip x j := hammingDist_pos.mp (by rw [hd]; exact Nat.one_pos)
  have h1 := hκ x (flip x j) hne
  rwa [cubeWalk_ollivierCurv_edge hd] at h1

/-- **Lin-Lu-Yau curvature of `Q_n` is at least `2/n` on every pair.** For a `1`-Lipschitz `f`
tight on `(x, y)`, each coordinate on which `x` and `y` differ contributes at least `2` to
`n · (Δf(x) - Δf(y))` (tightness forces both flip increments), and every other coordinate
contributes at least `0` (the synchronous flip preserves the distance). -/
theorem cubeWalk_LLYCurvGE (x y : Fin n → Bool) : (cubeWalk n).LLYCurvGE (2 / n) x y := by
  intro f hf hfxy
  have hn := cube_card_pos (n := n)
  have hterm : ∀ i, (if x i ≠ y i then (2 : ℝ) else 0)
      ≤ (f (flip x i) - f x) - (f (flip y i) - f y) := by
    intro i
    split_ifs with hi
    · have h1 := hf.sub_le y (flip x i)
      have h2 := hf.sub_le (flip y i) x
      have e1 : (cubeWalk n).d y (flip x i) = (cubeWalk n).d x y - 1 := by
        rw [cubeWalk_d, cubeWalk_d, hammingDist_comm y, ← hammingDist_flip_add_one hi]
        push_cast
        ring
      have e2 : (cubeWalk n).d (flip y i) x = (cubeWalk n).d x y - 1 := by
        rw [cubeWalk_d, cubeWalk_d, hammingDist_comm x y,
          ← hammingDist_flip_add_one (Ne.symm hi)]
        push_cast
        ring
      rw [one_mul, e1] at h1
      rw [one_mul, e2] at h2
      linarith
    · have h3 := hf.sub_le (flip y i) (flip x i)
      have e3 : (cubeWalk n).d (flip y i) (flip x i) = (cubeWalk n).d x y := by
        rw [cubeWalk_d, cubeWalk_d, hammingDist_flip_flip, hammingDist_comm]
      rw [one_mul, e3] at h3
      linarith
  rw [cubeWalk_lap, cubeWalk_lap, ← sub_div, le_div_iff₀ hn, ← Finset.sum_sub_distrib]
  calc 2 / (n : ℝ) * (cubeWalk n).d x y * n = 2 * (hammingDist x y : ℝ) := by
        rw [cubeWalk_d]
        field_simp
    _ = ∑ i : Fin n, (if x i ≠ y i then (2 : ℝ) else 0) := (sum_ite_ne_two x y).symm
    _ ≤ ∑ i, ((f (flip x i) - f x) - (f (flip y i) - f y)) :=
        Finset.sum_le_sum fun i _ => hterm i

/-- **Extremal potential on `Q_n`**: for every pair `(x, y)` the potential `z ↦ -d(z, y)` is
admissible (`1`-Lipschitz and tight on the pair) and attains `Δf(x) - Δf(y) = (2/n) · d(x, y)`
exactly. -/
theorem cubeWalk_exists_tight_potential (x y : Fin n → Bool) :
    ∃ f : (Fin n → Bool) → ℝ, (cubeWalk n).IsLip 1 f ∧ f y - f x = (cubeWalk n).d x y ∧
      (cubeWalk n).lap f x - (cubeWalk n).lap f y = 2 / n * (cubeWalk n).d x y := by
  have hn := cube_card_pos (n := n)
  refine ⟨fun z => -(hammingDist z y : ℝ), ?_, ?_, ?_⟩
  · apply (cubeWalk n).isLip_of_sub_le
    intro a b
    have h := (cubeWalk n).d_triangle b a y
    rw [(cubeWalk n).d_symm b a] at h
    simp only [cubeWalk_d] at h ⊢
    linarith
  · simp only [cubeWalk_d, hammingDist_self, Nat.cast_zero]
    ring
  · have ex : ∀ i, -(hammingDist (flip x i) y : ℝ) - -(hammingDist x y : ℝ)
        = (if x i ≠ y i then (2 : ℝ) else 0) - 1 := by
      intro i
      split_ifs with hi
      · rw [← hammingDist_flip_add_one hi]
        push_cast
        ring
      · rw [hammingDist_flip_of_eq (not_not.mp hi)]
        push_cast
        ring
    have ey : ∀ i, -(hammingDist (flip y i) y : ℝ) - -(hammingDist y y : ℝ) = -1 := by
      intro i
      rw [hammingDist_flip_self, hammingDist_self]
      norm_num
    rw [cubeWalk_lap, cubeWalk_lap, Finset.sum_congr rfl fun i _ => ex i,
      Finset.sum_congr rfl fun i _ => ey i, Finset.sum_sub_distrib, sum_ite_ne_two,
      Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      nsmul_eq_mul, cubeWalk_d]
    field_simp
    ring

/-- **The Lin-Lu-Yau curvature of `Q_n` is exactly `2/n` on every pair of distinct points**:
`LLYCurvGE κ x y` holds if and only if `κ ≤ 2/n`. -/
theorem cubeWalk_LLYCurvGE_iff {x y : Fin n → Bool} (hxy : x ≠ y) (κ : ℝ) :
    (cubeWalk n).LLYCurvGE κ x y ↔ κ ≤ 2 / n := by
  constructor
  · intro h
    obtain ⟨f, hf, hfxy, hlap⟩ := cubeWalk_exists_tight_potential x y
    have h1 := h f hf hfxy
    rw [hlap] at h1
    exact le_of_mul_le_mul_right h1 ((cubeWalk n).d_pos x y hxy)
  · exact fun h => (cubeWalk_LLYCurvGE x y).mono h

/-- **Idleness upper bound on `Q_n`**: at every idleness `p`, the `p`-lazy Ollivier curvature of
a pair of distinct points is at most `(1 - p) · 2/n`. -/
theorem cubeWalk_lazy_ollivierCurv_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {x y : Fin n → Bool}
    (hxy : x ≠ y) : ((cubeWalk n).lazy p hp0 hp1).ollivierCurv x y ≤ (1 - p) * (2 / n) := by
  obtain ⟨f, hf, hfxy, hlap⟩ := cubeWalk_exists_tight_potential x y
  have h1 := (cubeWalk n).lazy_ollivierCurv_mul_dist_le hp0 hp1 hxy hf hfxy
  rw [hlap, ← mul_assoc] at h1
  exact le_of_mul_le_mul_right h1 ((cubeWalk n).d_pos x y hxy)

/-- **Lichnerowicz on `Q_n`**: every non-constant Laplacian eigenfunction `Δf = -lam · f` has
`lam ≥ 2/n`. -/
theorem cubeWalk_spectral_gap_ge {lam : ℝ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, (cubeWalk n).lap f x = -lam * f x) (hnc : ∃ x y, f x ≠ f y) : 2 / n ≤ lam :=
  (cubeWalk n).lly_lichnerowicz (fun x y _ => cubeWalk_LLYCurvGE x y) hf hnc

/-- The coordinate character `x ↦ (-1)^{x_j}` is a Laplacian eigenfunction of `Q_n` with
eigenvalue exactly `2/n`. -/
theorem cubeWalk_lap_coordChar (j : Fin n) (x : Fin n → Bool) :
    (cubeWalk n).lap (cubeChar {j}) x = -(2 / n) * cubeChar {j} x := by
  rw [cubeWalk_lap_cubeChar, Finset.card_singleton, Nat.cast_one, mul_one]

omit [NeZero n] in
/-- Coordinate characters are non-constant. -/
theorem cubeChar_singleton_nonconstant (j : Fin n) :
    ∃ x y : Fin n → Bool, cubeChar {j} x ≠ cubeChar {j} y :=
  ⟨fun _ => false, fun _ => true, by simp [cubeChar]; norm_num⟩

/-- **The spectral gap of `Q_n` is exactly `2/n`**: `2/n` is the least `lam` for which a
non-constant Laplacian eigenfunction `Δf = -lam · f` exists. The lower bound is Lichnerowicz under
the Lin-Lu-Yau curvature bound, and it is attained by the coordinate characters. -/
theorem cubeWalk_spectral_gap_isLeast :
    IsLeast {lam : ℝ | ∃ f : (Fin n → Bool) → ℝ, (∃ x y, f x ≠ f y) ∧
      ∀ x, (cubeWalk n).lap f x = -lam * f x} (2 / n) := by
  refine ⟨?_, ?_⟩
  · let j : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    exact ⟨cubeChar {j}, cubeChar_singleton_nonconstant j, cubeWalk_lap_coordChar j⟩
  · rintro lam ⟨f, hnc, hf⟩
    exact cubeWalk_spectral_gap_ge hf hnc

/-- **The Ollivier Lichnerowicz window `[κ₀, 2 - κ₀]` is attained at its top on `Q_n`**: the
parity character satisfies `P χ = -χ = (1 - 2) · χ`, i.e. `lam = 2 = 2 - 0`. Together with
`cubeWalk_ollivierCurv_edge` this is the bipartite obstruction: with `κ₀ = 0` the non-lazy
window `0 ≤ lam ≤ 2` cannot be narrowed. -/
theorem cubeWalk_avg_parity (x : Fin n → Bool) :
    (cubeWalk n).avg (cubeChar Finset.univ) x = (1 - 2) * cubeChar Finset.univ x := by
  have hn := cube_card_pos (n := n)
  rw [cubeWalk_avg_cubeChar, Finset.card_univ, Fintype.card_fin]
  field_simp

/-- **Diameter of `Q_n` from Lin-Lu-Yau Bonnet-Myers**: `d(x, y) ≤ 2 / (2/n) = n`. -/
theorem cubeWalk_dist_le (x y : Fin n → Bool) : (cubeWalk n).d x y ≤ 2 / (2 / (n : ℝ)) :=
  (cubeWalk_LLYCurvGE x y).dist_le_two_div (div_pos two_pos cube_card_pos) cubeWalk_jump

omit [NeZero n] in
/-- Antipodal points of the cube are at Hamming distance `n`. -/
theorem hammingDist_antipodal (x : Fin n → Bool) : hammingDist x (fun i => !x i) = n := by
  unfold hammingDist
  have e : (Finset.univ.filter fun i : Fin n => x i ≠ !x i) = Finset.univ := by
    ext i
    simp
  rw [e, Finset.card_univ, Fintype.card_fin]

/-- **Bonnet-Myers is sharp on `Q_n`**: the Lin-Lu-Yau diameter bound `2 / κ₀` with `κ₀ = 2/n` is
the exact diameter `n`, attained by antipodal pairs. -/
theorem cubeWalk_bonnet_myers_sharp :
    IsGreatest (Set.range fun p : (Fin n → Bool) × (Fin n → Bool) => (cubeWalk n).d p.1 p.2)
      (2 / (2 / (n : ℝ))) := by
  have hn := cube_card_pos (n := n)
  refine ⟨⟨(fun _ => false, fun _ => true), ?_⟩, ?_⟩
  · have h := hammingDist_antipodal (n := n) (fun _ => false)
    simp only [Bool.not_false] at h
    simp only [cubeWalk_d, h]
    field_simp
  · rintro t ⟨p, rfl⟩
    exact cubeWalk_dist_le p.1 p.2

/-! ### The `1/2`-lazy walk on `Q_n` (Ollivier '09) and the sharp Poincaré inequality -/

omit [NeZero n] in
/-- Summing over the two values of a resampled coordinate visits the point itself and its
flip. -/
theorem sum_bool_update (x : Fin n → Bool) (i : Fin n) (g : (Fin n → Bool) → ℝ) :
    ∑ b : Bool, g (Function.update x i b) = g x + g (flip x i) := by
  have e : ∀ c : Bool, ∑ b : Bool, g (Function.update x i b)
      = g (Function.update x i c) + g (Function.update x i (!c)) := by
    intro c
    rw [Fintype.sum_bool]
    cases c
    · exact add_comm _ _
    · rfl
  rw [e (x i), Function.update_eq_self]
  rfl

omit [NeZero n] in
/-- Resampling the same coordinate with the same bit in two points: summed over both bits, the
Hamming distance drops by `2` in total exactly when the two points differ at that coordinate. -/
theorem sum_bool_hammingDist_update (x y : Fin n → Bool) (i : Fin n) :
    ∑ b : Bool, (hammingDist (Function.update x i b) (Function.update y i b) : ℝ)
      = 2 * (hammingDist x y : ℝ) - (if x i ≠ y i then (2 : ℝ) else 0) := by
  have e : ∀ c : Bool,
      ∑ b : Bool, (hammingDist (Function.update x i b) (Function.update y i b) : ℝ)
      = (hammingDist (Function.update x i c) (Function.update y i c) : ℝ)
        + (hammingDist (Function.update x i (!c)) (Function.update y i (!c)) : ℝ) := by
    intro c
    rw [Fintype.sum_bool]
    cases c
    · exact add_comm _ _
    · rfl
  have hx : Function.update x i (!x i) = flip x i := rfl
  rw [e (x i), Function.update_eq_self, hx]
  split_ifs with hi
  · have h1 : Function.update y i (x i) = flip y i := by
      unfold flip
      congr 1
      revert hi
      cases x i <;> cases y i <;> simp
    have h2 : Function.update y i (!x i) = y := by
      have h3 : (!x i) = y i := by
        revert hi
        cases x i <;> cases y i <;> simp
      rw [h3, Function.update_eq_self]
    rw [h1, h2, hammingDist_comm x (flip y i)]
    have h4 := hammingDist_flip_add_one (Ne.symm hi)
    rw [hammingDist_comm y x] at h4
    have h5 := hammingDist_flip_add_one hi
    have h4' : (hammingDist (flip y i) x : ℝ) + 1 = (hammingDist x y : ℝ) := by exact_mod_cast h4
    have h5' : (hammingDist (flip x i) y : ℝ) + 1 = (hammingDist x y : ℝ) := by exact_mod_cast h5
    linarith
  · have hi' : x i = y i := not_not.mp hi
    have h1 : Function.update y i (x i) = y := by rw [hi', Function.update_eq_self]
    have h2 : Function.update y i (!x i) = flip y i := by rw [hi']; rfl
    rw [h1, h2, hammingDist_flip_flip]
    ring

/-- **Resampling description of the `1/2`-lazy walk on `Q_n`**: holding with probability `1/2`
and otherwise flipping a uniform coordinate is the same as choosing a uniform coordinate and
resampling it with a fresh uniform bit. -/
theorem cubeWalk_lazy_half_m (x : Fin n → Bool) :
    ((cubeWalk n).lazy (1 / 2) (by norm_num) (by norm_num)).m x
      = uniformPush (fun q : Fin n × Bool => Function.update x q.1 q.2) := by
  have hn := cube_card_pos (n := n)
  funext z
  show (1 / 2 : ℝ) * (if x = z then 1 else 0) + (1 - 1 / 2) * uniformPush (flip x) z = _
  unfold uniformPush
  have e : ∀ i : Fin n, ∑ b : Bool, (if z = Function.update x i b then (1 : ℝ) else 0)
      = (if x = z then 1 else 0) + (if z = flip x i then 1 else 0) := by
    intro i
    rw [sum_bool_update x i (fun w => if z = w then (1 : ℝ) else 0)]
    by_cases hxz : x = z
    · simp [hxz]
    · have hzx : ¬z = x := fun h => hxz h.symm
      simp [hxz, hzx]
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- **Synchronous resampling coupling on the `1/2`-lazy cube**: resampling the same coordinate
with the same bit in both walkers gives `W₁(m_x, m_y) ≤ (1 - 1/n) · d(x, y)` for every pair. -/
theorem cubeWalk_lazy_half_W1_le (x y : Fin n → Bool) :
    W1 (cubeWalk n).d (((cubeWalk n).lazy (1 / 2) (by norm_num) (by norm_num)).m x)
      (((cubeWalk n).lazy (1 / 2) (by norm_num) (by norm_num)).m y)
      ≤ (1 - 1 / (n : ℝ)) * (hammingDist x y : ℝ) := by
  have hn := cube_card_pos (n := n)
  rw [cubeWalk_lazy_half_m, cubeWalk_lazy_half_m]
  refine (W1_uniformPush_le (cubeWalk n).d_nonneg _ _).trans (le_of_eq ?_)
  simp only [cubeWalk_d]
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun i _ => sum_bool_hammingDist_update x y i,
    Finset.sum_sub_distrib, sum_ite_ne_two, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  field_simp

/-- **Lazy hypercube curvature (Ollivier '09)**: the `1/2`-lazy simple random walk on the
hypercube `Q_n` has coarse Ricci curvature exactly `1/n` on every pair of distinct points. The
lower bound is the synchronous resampling coupling; the upper bound is the idleness comparison with
the extremal Lin-Lu-Yau potential. -/
theorem cubeWalk_lazy_half_ollivierCurv {x y : Fin n → Bool} (hxy : x ≠ y) :
    ((cubeWalk n).lazy (1 / 2) (by norm_num) (by norm_num)).ollivierCurv x y = 1 / n := by
  apply le_antisymm
  · have h := cubeWalk_lazy_ollivierCurv_le (n := n) (p := 1 / 2) (by norm_num) (by norm_num) hxy
    have e : (1 - 1 / 2 : ℝ) * (2 / n) = 1 / n := by ring
    rwa [e] at h
  · exact MetricWalk.le_ollivierCurv_of_W1_le _ hxy (cubeWalk_lazy_half_W1_le x y)

/-- **Ollivier's Bonnet-Myers bound is sharp on the lazy hypercube**: the `1/2`-lazy walk on `Q_n`
has curvature `1/n` and jumps `1/2`, so `bonnet_myers` gives `d(x, y) ≤ 2 · (1/2) / (1/n) = n`,
the exact diameter. -/
theorem cubeWalk_lazy_half_dist_le (x y : Fin n → Bool) :
    (cubeWalk n).d x y ≤ 2 * (1 / 2) / (1 / (n : ℝ)) := by
  by_cases hxy : x = y
  · rw [hxy, (cubeWalk n).d_self]
    positivity
  · exact MetricWalk.bonnet_myers ((cubeWalk n).lazy (1 / 2) (by norm_num) (by norm_num))
      (div_pos one_pos cube_card_pos) hxy (cubeWalk_lazy_half_ollivierCurv hxy).ge
      (fun z => by rw [MetricWalk.lazy_jump, cubeWalk_jump]; norm_num)

/-- The uniform distribution on the cube is reversible for the simple random walk on `Q_n`. -/
theorem cubeWalk_isReversible :
    (cubeWalk n).IsReversible (fun _ => 1 / (2 : ℝ) ^ n) where
  pos _ := by positivity
  sum_one := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    field_simp
  detailed x y := by
    congr 1
    show uniformPush (flip x) y = uniformPush (flip y) x
    unfold uniformPush
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : y = flip x i ↔ x = flip y i :=
      ⟨fun h => by rw [h, flip_flip], fun h => by rw [h, flip_flip]⟩
    simp only [e]

/-- **Sharp Poincaré inequality on the hypercube from coarse Ricci curvature**: for the uniform
measure `π` and the simple random walk on `Q_n`, `(2/n) · Var_π(f) ≤ ℰ_π(f)`. It follows from
the Lichnerowicz Poincaré inequality applied to the `1/2`-lazy walk (curvature `1/n`); the
non-lazy Ollivier curvature, which vanishes on edges, gives nothing. -/
theorem cubeWalk_poincare (f : (Fin n → Bool) → ℝ) :
    2 / (n : ℝ) * variance (fun _ => 1 / (2 : ℝ) ^ n) f
      ≤ (cubeWalk n).dirichlet (fun _ => 1 / (2 : ℝ) ^ n) f :=
  cubeWalk_isReversible.poincare_of_lazy (p := 1 / 2) (by norm_num) (by norm_num)
    (fun x y hxy => by
      rw [cubeWalk_lazy_half_ollivierCurv hxy]
      exact le_of_eq (by ring)) f

/-- **The Poincaré constant `2/n` of `Q_n` is optimal**: coordinate characters achieve equality
in `cubeWalk_poincare`. -/
theorem cubeWalk_poincare_coordChar_eq (j : Fin n) :
    2 / (n : ℝ) * variance (fun _ => 1 / (2 : ℝ) ^ n) (cubeChar {j})
      = (cubeWalk n).dirichlet (fun _ => 1 / (2 : ℝ) ^ n) (cubeChar {j}) := by
  have hn := cube_card_pos (n := n)
  have hrev := cubeWalk_isReversible (n := n)
  have havg : (cubeWalk n).avg (cubeChar {j}) = fun x => (1 - 2 / (n : ℝ)) * cubeChar {j} x := by
    funext x
    rw [cubeWalk_avg_cubeChar, Finset.card_singleton, Nat.cast_one, mul_one]
  have hmean : ∑ x : Fin n → Bool, 1 / (2 : ℝ) ^ n * cubeChar {j} x = 0 := by
    have h1 := hrev.sum_mul_avg (cubeChar {j})
    rw [havg] at h1
    have h2 : ∑ x : Fin n → Bool, 1 / (2 : ℝ) ^ n * ((1 - 2 / (n : ℝ)) * cubeChar {j} x)
        = (1 - 2 / (n : ℝ)) * ∑ x : Fin n → Bool, 1 / (2 : ℝ) ^ n * cubeChar {j} x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [h2] at h1
    have h3 : (2 / (n : ℝ)) * ∑ x : Fin n → Bool, 1 / (2 : ℝ) ^ n * cubeChar {j} x = 0 := by
      linarith
    exact (mul_eq_zero.mp h3).resolve_left (div_pos two_pos hn).ne'
  have hip : ip (fun _ => 1 / (2 : ℝ) ^ n) (cubeChar {j}) (cubeChar {j}) = 1 := by
    unfold ip
    rw [Finset.sum_congr rfl fun x _ => by rw [cubeChar_mul_self, mul_one]]
    exact hrev.sum_one
  have hvar : variance (fun _ => 1 / (2 : ℝ) ^ n) (cubeChar {j}) = 1 := by
    have e : variance (fun _ => 1 / (2 : ℝ) ^ n) (cubeChar {j})
        = ip (fun _ => 1 / (2 : ℝ) ^ n) (cubeChar {j}) (cubeChar {j}) := by
      unfold variance ip
      rw [hmean]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e, hip]
  have hip2 : ip (fun _ => 1 / (2 : ℝ) ^ n) (cubeChar {j}) ((cubeWalk n).avg (cubeChar {j}))
      = 1 - 2 / (n : ℝ) := by
    have e : ip (fun _ => 1 / (2 : ℝ) ^ n) (cubeChar {j}) ((cubeWalk n).avg (cubeChar {j}))
        = (1 - 2 / (n : ℝ)) * ip (fun _ => 1 / (2 : ℝ) ^ n) (cubeChar {j}) (cubeChar {j}) := by
      rw [havg]
      unfold ip
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [e, hip, mul_one]
  rw [hrev.dirichlet_eq, hvar, hip, hip2]
  ring

/-- Coordinate characters are eigenfunctions of the `1/2`-lazy walk on `Q_n` with
`P χ = (1 - 1/n) · χ`. -/
theorem cubeWalk_lazy_half_avg_coordChar (j : Fin n) (x : Fin n → Bool) :
    ((cubeWalk n).lazy (1 / 2) (by norm_num) (by norm_num)).avg (cubeChar {j}) x
      = (1 - 1 / (n : ℝ)) * cubeChar {j} x := by
  rw [MetricWalk.lazy_avg, cubeWalk_avg_cubeChar, Finset.card_singleton, Nat.cast_one]
  ring

/-- **Ollivier's Lichnerowicz estimate is sharp on the lazy hypercube**: for the `1/2`-lazy walk
on `Q_n`, whose curvature is `1/n`, the least `lam` for which a non-constant eigenfunction
`P f = (1 - lam) · f` exists is exactly `1/n`. -/
theorem cubeWalk_lazy_half_spectral_gap_isLeast :
    IsLeast {lam : ℝ | ∃ f : (Fin n → Bool) → ℝ, (∃ x y, f x ≠ f y) ∧
      ∀ x, ((cubeWalk n).lazy (1 / 2) (by norm_num) (by norm_num)).avg f x = (1 - lam) * f x}
      (1 / n) := by
  refine ⟨?_, ?_⟩
  · let j : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
    exact ⟨cubeChar {j}, cubeChar_singleton_nonconstant j, cubeWalk_lazy_half_avg_coordChar j⟩
  · rintro lam ⟨f, hnc, hf⟩
    exact (MetricWalk.lichnerowicz_eigen _
      (fun x y hxy => (cubeWalk_lazy_half_ollivierCurv hxy).ge) hf hnc).1

end Hypercube

/-! ## Section 6: The Cube `Q_3` and Concrete Kernel `decide` Witnesses -/

section CubeThree

/-- **`Q_3`, non-lazy Ollivier curvature**: every edge of the cube `Q_3` has curvature exactly
`0`. -/
theorem q3_ollivierCurv_edge {x y : Fin 3 → Bool} (h : hammingDist x y = 1) :
    (cubeWalk 3).ollivierCurv x y = 0 :=
  cubeWalk_ollivierCurv_edge h

/-- **`Q_3`, Lin-Lu-Yau curvature**: the limit-free curvature of every pair of distinct points
is exactly `2/3`. -/
theorem q3_LLYCurvGE_iff {x y : Fin 3 → Bool} (hxy : x ≠ y) (κ : ℝ) :
    (cubeWalk 3).LLYCurvGE κ x y ↔ κ ≤ 2 / 3 := by
  have h := cubeWalk_LLYCurvGE_iff (n := 3) hxy κ
  rwa [Nat.cast_ofNat] at h

/-- **`Q_3`, spectral gap**: the least nonzero Laplacian eigenvalue of `Q_3` is exactly `2/3`. -/
theorem q3_spectral_gap_isLeast :
    IsLeast {lam : ℝ | ∃ f : (Fin 3 → Bool) → ℝ, (∃ x y, f x ≠ f y) ∧
      ∀ x, (cubeWalk 3).lap f x = -lam * f x} (2 / 3) := by
  have h := cubeWalk_spectral_gap_isLeast (n := 3)
  rwa [Nat.cast_ofNat] at h

/-- **`Q_3`, sharp Bonnet-Myers**: the diameter of `Q_3` is exactly `3 = 2 / (2/3)`. -/
theorem q3_bonnet_myers_sharp :
    IsGreatest (Set.range fun p : (Fin 3 → Bool) × (Fin 3 → Bool) => (cubeWalk 3).d p.1 p.2)
      3 := by
  have h := cubeWalk_bonnet_myers_sharp (n := 3)
  have e : (2 : ℝ) / (2 / ((3 : ℕ) : ℝ)) = 3 := by norm_num
  rwa [e] at h

/-- **`Q_3`, lazy Ollivier curvature**: the `1/2`-lazy walk on `Q_3` has curvature exactly `1/3`
on every pair of distinct points. -/
theorem q3_lazy_half_ollivierCurv {x y : Fin 3 → Bool} (hxy : x ≠ y) :
    ((cubeWalk 3).lazy (1 / 2) (by norm_num) (by norm_num)).ollivierCurv x y = 1 / 3 := by
  have h := cubeWalk_lazy_half_ollivierCurv (n := 3) hxy
  rwa [Nat.cast_ofNat] at h

/-- **`Q_3`, sharp Poincaré inequality**: `(2/3) · Var(f) ≤ ℰ(f)` for the uniform measure on the
`8` vertices of the cube. -/
theorem q3_poincare (f : (Fin 3 → Bool) → ℝ) :
    2 / 3 * variance (fun _ => 1 / 8) f ≤ (cubeWalk 3).dirichlet (fun _ => 1 / 8) f := by
  have h := cubeWalk_poincare (n := 3) f
  have e : (2 : ℝ) ^ 3 = 8 := by norm_num
  rwa [Nat.cast_ofNat, e] at h

/-- Adjacency of `Q_3` on the vertex set `Fin 8` (vertices are `3`-bit strings): two vertices are
adjacent when their bitwise XOR is a power of two. -/
def q3Adj (u v : Fin 8) : Bool :=
  let x := u.val ^^^ v.val
  decide (x = 1 ∨ x = 2 ∨ x = 4)

/-- Hamming distance on `Fin 8`: the number of set bits of the bitwise XOR. -/
def q3Dist (u v : Fin 8) : Nat :=
  let x := u.val ^^^ v.val
  x % 2 + x / 2 % 2 + x / 4 % 2

/-- The bipartition side of a vertex of `Q_3`: `true` when it has an odd number of set bits. -/
def q3Odd (u : Fin 8) : Bool :=
  decide ((u.val % 2 + u.val / 2 % 2 + u.val / 4 % 2) % 2 = 1)

/-- The parity character of `Q_3` as an integer-valued function on `Fin 8`. -/
def q3ParityChar (u : Fin 8) : Int :=
  if q3Odd u then -1 else 1

/-- The lowest-coordinate character of `Q_3` as an integer-valued function on `Fin 8`. -/
def q3CoordChar (u : Fin 8) : Int :=
  if u.val % 2 = 1 then -1 else 1

/-- Three times the random-walk Laplacian of `Q_3` (the unnormalized graph Laplacian with sign
`∑_{w ∼ u} (f w - f u)`), kept integral so that it can be evaluated by the kernel. -/
def q3LapNum (f : Fin 8 → Int) (u : Fin 8) : Int :=
  ∑ w : Fin 8, if q3Adj u w then f w - f u else 0

/-- **`Q_3` graph witnesses** via kernel `decide`: the XOR adjacency is symmetric and loopless,
every vertex has degree `3`, there are `12` undirected edges, and the graph is bipartite (every
edge joins vertices of opposite parity). -/
theorem q3_graph_witnesses_decide :
    (∀ u v : Fin 8, q3Adj u v = q3Adj v u) ∧
    (∀ u : Fin 8, q3Adj u u = false) ∧
    (∀ u : Fin 8, (Finset.univ.filter fun v : Fin 8 => q3Adj u v = true).card = 3) ∧
    (Finset.univ.filter fun p : Fin 8 × Fin 8 => q3Adj p.1 p.2 = true ∧ p.1 < p.2).card = 12 ∧
    (∀ u v : Fin 8, q3Adj u v = true → q3Odd u ≠ q3Odd v) := by
  decide

/-- **`Q_3` metric witnesses** via kernel `decide`: the XOR popcount is a metric whose unit
spheres are the adjacency relation, with diameter `3` attained exactly on antipodal pairs
`(u, 7 - u)`. -/
theorem q3_metric_witnesses_decide :
    (∀ u v : Fin 8, q3Dist u v = 0 ↔ u = v) ∧
    (∀ u v : Fin 8, q3Dist u v = q3Dist v u) ∧
    (∀ u v w : Fin 8, q3Dist u w ≤ q3Dist u v + q3Dist v w) ∧
    (∀ u v : Fin 8, q3Dist u v = 1 ↔ q3Adj u v = true) ∧
    (∀ u v : Fin 8, q3Dist u v ≤ 3) ∧
    (∀ u v : Fin 8, q3Dist u v = 3 ↔ u.val + v.val = 7) := by
  decide

/-- **`Q_3` synchronous-coupling witness** via kernel `decide`: for every edge `(u, v)` the
(involutive) translation `w ↦ w XOR (u XOR v)` sends every neighbour of `u` to a neighbour of `v`
at distance exactly `1` from it; hence the matched transport cost between the two neighbourhood
measures is `3 · (1/3) · 1 = 1 = d(u, v)`. -/
theorem q3_coupling_witness_decide :
    ∀ u v : Fin 8, q3Adj u v = true → ∀ w : Fin 8, q3Adj u w = true →
      q3Adj v (w ^^^ (u ^^^ v)) = true ∧ q3Dist w (w ^^^ (u ^^^ v)) = 1 := by
  decide

/-- **`Q_3` Lin-Lu-Yau tightness witness** via kernel `decide`: for every pair `(u, v)` the
admissible potential `f = -d(·, v)` has `3 · (Δf(u) - Δf(v)) = 2 · d(u, v)`, i.e.
`Δf(u) - Δf(v) = (2/3) · d(u, v)`. -/
theorem q3_lly_tight_witness_decide :
    ∀ u v : Fin 8,
      q3LapNum (fun w => -(q3Dist w v : Int)) u - q3LapNum (fun w => -(q3Dist w v : Int)) v
        = 2 * (q3Dist u v : Int) := by
  decide

/-- **`Q_3` spectral witnesses** via kernel `decide`: the coordinate character satisfies
`3 · Δχ = -2 · χ` (eigenvalue `2/3`, the spectral gap), and the parity character satisfies
`3 · Δχ = -6 · χ` (eigenvalue `2`, i.e. `P χ = -χ`, the bipartite eigenvalue). -/
theorem q3_spectral_witnesses_decide :
    (∀ u : Fin 8, q3LapNum q3CoordChar u = -2 * q3CoordChar u) ∧
    (∀ u : Fin 8, q3LapNum q3ParityChar u = -6 * q3ParityChar u) := by
  decide

end CubeThree

end PNP.OllivierLinLuYauSpectralDiameterCore
