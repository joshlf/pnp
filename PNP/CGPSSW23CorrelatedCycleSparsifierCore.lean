/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import PNP.CGPSSW23ShortCycleDecompCore
import PNP.KRV09CutMatchingExpanderDecompCore

/-!
# Correlated Short-Cycle Sparsification (`CGPSSW '23`, Theorems 3.3, 3.4 & Lemmas 4.3, 5.3, 6.2, 6.3)

This module formalizes the correlated cycle-sampling sparsification machinery of Chu, Gao, Peng,
Sachdeva, Sawlani, and Wang (*SIAM J. Comput.* **52**(1), 2023, `doi:10.1137/19M1247632`):

1. **Undirected & Eulerian Laplacians, `Eq. (5)`, and `SpecApprox` (`Section 1`):**
   - Defines `flowLaplacian`, proves symmetry, shift invariance, cut quadratic-form evaluation, and
     PSD-ness (`flowLaplacian_posSemidef`).
   - Defines directed graphs `DirFlowGraph`, `IsEulerian` (`outDeg = inDeg`), `dirLaplacian`, and
     proves **Eq. (5)** (`eulerian_symmetrized_laplacian_eq`, `eulerian_dirLaplacian_quadForm`).
   - Formalizes two-sided `δ`-spectral approximation `SpecApprox δ A B` and proves all laws of
     `Fact 2.1` (reflexivity, symmetry, additive transitivity, summation, scaling, congruence, and
     Loewner-order characterization).
2. **Foster Leverage Splitting, Alternating Cycle Signing, & Eulerian Cycles (`Section 2`):**
   - Proves the Foster low-leverage cardinality filter (`foster_high_leverage_card_bound`) and
     binary weight-bucket splitting (`binary_weight_decomp_sum`).
   - Defines alternating half-cycle sampling `halfCycleFlow C par` (`Algorithm 2`, `Lemma 4.3`),
     proves **deterministic exact degree preservation** (`halfCycleFlow_deg_eq`) for every even
     simple cycle, zero diagonal / zero row sums of `signedCycleLaplacian`, and exact expectation
     `L_{half(true)} + L_{half(false)} = 2 L_C`.
   - Defines clockwise/counterclockwise directed cycle orientation `dirCycleHalfFlow`, proves
     `outDeg - inDeg` conservation across all four local vertex orientation configurations
     (`eulerian_cycle_flip_balance`), and proves the Cauchy–Schwarz matrix-sum inequality
     **Lemma 5.3** (`matrix_cauchy_schwarz_sum_le`).
3. **Centered Energy Cancellation (`Lemma 6.2`) & Finite Rademacher Bernstein (`Lemma 6.3`)
   (`Section 3`):**
   - Proves the centered signed-cycle quadratic-form identity (`signedCycleQuad_shift`), single-cycle
     vertex-energy bound `|X_i| ≤ 2 ∑_{u ∈ C_i} (x_u - b)^2` (`signedCycleQuad_abs_le`), and
     total simple-graph variance bound `∑_i X_i^2 ≤ 4 L (∑_{u ∈ V_big} (x_u - b)^2)^2`
     (`sum_cycleQuad_sq_le`).
   - Proves `cosh_le_exp_half_sq` via calculus monotonicity, the exact Rademacher MGF factorization
     over `Fin t → Bool`, and the unconditional two-sided Bernstein/Hoeffding bound
     (`rademacher_bernstein_bound`, `Lemma 6.3`).
4. **Exact `C_6 ⊂ K_{3,3}` Zero-Variance Witness & `Theorems 3.3 / 3.4` Interfaces (`Section 4`):**
   - Exhibits `k33_c6_zero_variance_witness`: cycle-correlated sampling on `C_6 ⊂ K_{3,3}`
     preserves `deg = 3` everywhere and achieves `Var_cyc = 0 < Var_indep` on both basis vectors
     (`Var_indep = 2`) and the bipartition cut (`Var_indep = 6`).
   - Records explicit interface contracts and scope deductions from independent effective-resistance
     sampling (Spielman–Srivastava `doi:10.1137/080734029`, Batson–Spielman–Srivastava
     `doi:10.1137/090772873`, Spielman–Teng `doi:10.1137/08074489x`) and prior dynamic degree /
     expander sparsifiers (Durfee–Gao–Goranci–Peng `doi:10.1145/3313276.3316379`,
     Chen–Goranci–Henzinger–Peng–Saranurak `doi:10.1109/focs46700.2020.00109`).
-/

set_option autoImplicit false

namespace PNP.CGPSSW23CorrelatedCycleSparsifierCore

open scoped BigOperators Matrix MatrixOrder
open Finset
open PNP.KRV09CutMatchingExpanderDecompCore
open PNP.CGPSSW23ShortCycleDecompCore

/-! ## Section 1: Laplacians, Eulerian undirectification (`Eq. (5)`), & `SpecApprox` (`Fact 2.1`) -/

section LaplaciansAndSpecApprox

/-- Indicator vector `χ_S : V → ℝ` of a vertex subset `S`. -/
def indicatorVec {V : Type*} [DecidableEq V] (S : Finset V) : V → ℝ :=
  fun u => if u ∈ S then 1 else 0

/-- Graph Laplacian matrix `L_G = D_G - A_G` of a `FlowGraph V`. -/
def flowLaplacian {V : Type*} [Fintype V] [DecidableEq V] (G : FlowGraph V) : Matrix V V ℝ :=
  fun u v => if u = v then G.deg u else -G.w u v

/-- Diagonal entries of `flowLaplacian G` equal `G.deg u`. -/
@[simp]
theorem flowLaplacian_diag {V : Type*} [Fintype V] [DecidableEq V] (G : FlowGraph V) (u : V) :
    flowLaplacian G u u = G.deg u := by
  simp [flowLaplacian]

/-- Off-diagonal entries of `flowLaplacian G` equal `-G.w u v`. -/
@[simp]
theorem flowLaplacian_offDiag {V : Type*} [Fintype V] [DecidableEq V] (G : FlowGraph V)
    {u v : V} (huv : u ≠ v) :
    flowLaplacian G u v = -G.w u v := by
  simp [flowLaplacian, huv]

/-- `flowLaplacian G` is symmetric (Hermitian over `ℝ`). -/
theorem flowLaplacian_isHermitian {V : Type*} [Fintype V] [DecidableEq V] (G : FlowGraph V) :
    (flowLaplacian G).IsHermitian := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp [flowLaplacian]
  · have hvu : v ≠ u := Ne.symm huv
    simp [flowLaplacian, huv, hvu, G.w_symm]

/-- Row sums of `flowLaplacian G` vanish at every vertex (`L_G *ᵥ 1 = 0`). -/
theorem flowLaplacian_rowSum {V : Type*} [Fintype V] [DecidableEq V] (G : FlowGraph V) (u : V) :
    ∑ v : V, flowLaplacian G u v = 0 := by
  calc ∑ v : V, flowLaplacian G u v
      = flowLaplacian G u u + ∑ v ∈ Finset.univ.erase u, flowLaplacian G u v := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
    _ = G.deg u + ∑ v ∈ Finset.univ.erase u, (-G.w u v) := by
          rw [flowLaplacian_diag]
          congr 1
          refine Finset.sum_congr rfl fun v hv => ?_
          exact flowLaplacian_offDiag G (Finset.mem_erase.mp hv).1.symm
    _ = G.deg u - ∑ v ∈ Finset.univ.erase u, G.w u v := by
          rw [Finset.sum_neg_distrib, sub_eq_add_neg]
    _ = G.deg u - (∑ v : V, G.w u v - G.w u u) := by
          congr 1
          have := Finset.add_sum_erase Finset.univ (fun v => G.w u v) (Finset.mem_univ u)
          linarith
    _ = 0 := by rw [G.w_self u, sub_zero]; unfold FlowGraph.deg; ring

/-- Constant vectors lie in the kernel of `flowLaplacian G`. -/
theorem flowLaplacian_mulVec_const {V : Type*} [Fintype V] [DecidableEq V] (G : FlowGraph V)
    (b : ℝ) (u : V) :
    (flowLaplacian G *ᵥ fun _ => b) u = 0 := by
  simp only [Matrix.mulVec, dotProduct, mul_comm _ b, ← Finset.mul_sum, flowLaplacian_rowSum,
    mul_zero]

/-- Exact Laplacian quadratic form identity:
`x ⬝ᵥ (flowLaplacian G *ᵥ x) = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.w u v * (x u - x v) ^ 2`. -/
theorem flowLaplacian_quadForm {V : Type*} [Fintype V] [DecidableEq V] (G : FlowGraph V)
    (x : V → ℝ) :
    x ⬝ᵥ (flowLaplacian G *ᵥ x) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.w u v * (x u - x v) ^ 2 := by
  have hmul : ∀ u : V, (flowLaplacian G *ᵥ x) u = ∑ v : V, G.w u v * (x u - x v) := by
    intro u
    calc (flowLaplacian G *ᵥ x) u
        = flowLaplacian G u u * x u +
            ∑ v ∈ Finset.univ.erase u, flowLaplacian G u v * x v := by
              simp only [Matrix.mulVec, dotProduct]
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
      _ = G.deg u * x u - ∑ v ∈ Finset.univ.erase u, G.w u v * x v := by
            rw [flowLaplacian_diag, sub_eq_add_neg, ← Finset.sum_neg_distrib]
            congr 1
            refine Finset.sum_congr rfl fun v hv => ?_
            rw [flowLaplacian_offDiag G (Finset.mem_erase.mp hv).1.symm, neg_mul]
      _ = (∑ v : V, G.w u v) * x u - (∑ v : V, G.w u v * x v - G.w u u * x u) := by
            congr 1
            have := Finset.add_sum_erase Finset.univ (fun v => G.w u v * x v) (Finset.mem_univ u)
            linarith
      _ = ∑ v : V, (G.w u v * x u - G.w u v * x v) := by
            rw [G.w_self u, zero_mul, sub_zero, Finset.sum_mul, Finset.sum_sub_distrib]
      _ = ∑ v : V, G.w u v * (x u - x v) := by
            refine Finset.sum_congr rfl fun v _ => by ring
  have hlhs : x ⬝ᵥ (flowLaplacian G *ᵥ x) =
      ∑ u : V, ∑ v : V, G.w u v * (x u ^ 2 - x u * x v) := by
    simp only [dotProduct, hmul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  have hswap : ∑ u : V, ∑ v : V, G.w u v * x v ^ 2 =
      ∑ u : V, ∑ v : V, G.w u v * x u ^ 2 := by
    calc ∑ u : V, ∑ v : V, G.w u v * x v ^ 2
        = ∑ v : V, ∑ u : V, G.w u v * x v ^ 2 := Finset.sum_comm
      _ = ∑ v : V, ∑ u : V, G.w v u * x v ^ 2 := by
            refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
            rw [G.w_symm]
  have hrhs : ∑ u : V, ∑ v : V, G.w u v * (x u - x v) ^ 2 =
      2 * ∑ u : V, ∑ v : V, G.w u v * (x u ^ 2 - x u * x v) := by
    have hexp : ∑ u : V, ∑ v : V, G.w u v * (x u - x v) ^ 2 =
        (∑ u : V, ∑ v : V, G.w u v * x u ^ 2) -
        2 * (∑ u : V, ∑ v : V, G.w u v * (x u * x v)) +
        ∑ u : V, ∑ v : V, G.w u v * x v ^ 2 := by
      have h1 : ∀ u v : V, G.w u v * (x u - x v) ^ 2 =
          (G.w u v * x u ^ 2 - 2 * (G.w u v * (x u * x v))) + G.w u v * x v ^ 2 := fun u v => by
        ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, hswap]
    have h2 : ∑ u : V, ∑ v : V, G.w u v * (x u ^ 2 - x u * x v) =
        (∑ u : V, ∑ v : V, G.w u v * x u ^ 2) -
        ∑ u : V, ∑ v : V, G.w u v * (x u * x v) := by
      have hlin : ∀ u v : V, G.w u v * (x u ^ 2 - x u * x v) =
          G.w u v * x u ^ 2 - G.w u v * (x u * x v) := fun u v => by ring
      simp_rw [hlin, Finset.sum_sub_distrib]
    linarith
  rw [hlhs, hrhs]; ring

/-- Every `flowLaplacian G` is positive semidefinite. -/
theorem flowLaplacian_posSemidef {V : Type*} [Fintype V] [DecidableEq V] (G : FlowGraph V) :
    (flowLaplacian G).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (flowLaplacian_isHermitian G) fun x => ?_
  rw [star_trivial, flowLaplacian_quadForm]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ =>
    Finset.sum_nonneg fun v _ => mul_nonneg (G.w_nonneg u v) (sq_nonneg _))

/-- Laplacian quadratic form is invariant under constant shifts `x ↦ x - b · 1`. -/
theorem flowLaplacian_quadForm_shift {V : Type*} [Fintype V] [DecidableEq V] (G : FlowGraph V)
    (x : V → ℝ) (b : ℝ) :
    (fun u => x u - b) ⬝ᵥ (flowLaplacian G *ᵥ fun u => x u - b) =
      x ⬝ᵥ (flowLaplacian G *ᵥ x) := by
  rw [flowLaplacian_quadForm, flowLaplacian_quadForm]
  congr 1
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

/-- Cut indicator quadratic form evaluates the exact graph cut boundary:
`χ_Sᵀ L_G χ_S = G.boundary S`. -/
theorem flowLaplacian_quadForm_indicator {V : Type*} [Fintype V] [DecidableEq V] (G : FlowGraph V)
    (S : Finset V) :
    indicatorVec S ⬝ᵥ (flowLaplacian G *ᵥ indicatorVec S) = G.boundary S := by
  rw [flowLaplacian_quadForm, FlowGraph.boundary, FlowGraph.cut]
  have hterm : ∀ u v : V,
      G.w u v * (indicatorVec S u - indicatorVec S v) ^ 2 =
        (if u ∈ S ∧ v ∉ S then G.w u v else 0) +
        (if v ∈ S ∧ u ∉ S then G.w u v else 0) := by
    intro u v
    unfold indicatorVec
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : (∑ u : V, ∑ v : V, if u ∈ S ∧ v ∉ S then G.w u v else 0) =
      ∑ u ∈ S, ∑ v ∈ Sᶜ, G.w u v := by
    have hi : ∀ u : V, (∑ v : V, if u ∈ S ∧ v ∉ S then G.w u v else 0) =
        if u ∈ S then ∑ v ∈ Sᶜ, G.w u v else 0 := by
      intro u
      by_cases hu : u ∈ S
      · simp only [hu, true_and, ↓reduceIte]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext v; simp
      · simp [hu]
    simp_rw [hi, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext u; simp
  have h2 : (∑ u : V, ∑ v : V, if v ∈ S ∧ u ∉ S then G.w u v else 0) =
      ∑ u ∈ S, ∑ v ∈ Sᶜ, G.w u v := by
    rw [Finset.sum_comm]
    have hi : ∀ v : V, (∑ u : V, if v ∈ S ∧ u ∉ S then G.w u v else 0) =
        if v ∈ S then ∑ u ∈ Sᶜ, G.w v u else 0 := by
      intro v
      by_cases hv : v ∈ S
      · simp only [hv, true_and, ↓reduceIte]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun u _ => G.w_symm u v
        ext u; simp
      · simp [hv]
    simp_rw [hi, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v; simp
  rw [h1, h2]; ring

/-- Laplacian of the sum of two flow graphs equals the sum of their Laplacians. -/
theorem flowLaplacian_add {V : Type*} [Fintype V] [DecidableEq V] (G₁ G₂ : FlowGraph V) :
    flowLaplacian (G₁.add G₂) = flowLaplacian G₁ + flowLaplacian G₂ := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp [flowLaplacian, FlowGraph.deg_add]
  · simp [flowLaplacian, huv, FlowGraph.add]; ring

/-- Laplacian of a nonnegative scalar multiple scales linearly. -/
theorem flowLaplacian_scale {V : Type*} [Fintype V] [DecidableEq V] (c : ℝ) (hc : 0 ≤ c)
    (G : FlowGraph V) :
    flowLaplacian (G.scale c hc) = c • flowLaplacian G := by
  ext u v
  by_cases huv : u = v
  · subst huv
    simp [flowLaplacian, FlowGraph.deg, FlowGraph.scale, Finset.mul_sum]
  · simp [flowLaplacian, huv, FlowGraph.scale]

/-- Finite weighted directed graph with nonnegative edge capacities and zero self-loops. -/
structure DirFlowGraph (V : Type*) where
  -- Directed edge capacity from `u` to `v`.
  w : V → V → ℝ
  -- Nonnegativity of directed edge weights.
  w_nonneg : ∀ u v, 0 ≤ w u v
  -- Absence of self-loops.
  w_self : ∀ u, w u u = 0

namespace DirFlowGraph

/-- Weighted out-degree `∑_v w(u, v)`. -/
def outDeg {V : Type*} [Fintype V] (G : DirFlowGraph V) (u : V) : ℝ :=
  ∑ v : V, G.w u v

/-- Weighted in-degree `∑_v w(v, u)`. -/
def inDeg {V : Type*} [Fintype V] (G : DirFlowGraph V) (u : V) : ℝ :=
  ∑ v : V, G.w v u

/-- Eulerian condition: out-degree equals in-degree at every vertex. -/
def IsEulerian {V : Type*} [Fintype V] (G : DirFlowGraph V) : Prop :=
  ∀ u : V, G.outDeg u = G.inDeg u

/-- Undirectification of `G` (`CGPSSW '23` Section 5): replaces each directed edge `u → v` by an
undirected edge of half the weight, giving `w_{undir}(u, v) = (w(u, v) + w(v, u)) / 2`. -/
noncomputable def undirect {V : Type*} (G : DirFlowGraph V) : FlowGraph V where
  w := fun u v => (G.w u v + G.w v u) / 2
  w_symm := fun u v => by ring
  w_nonneg := fun u v => div_nonneg (add_nonneg (G.w_nonneg u v) (G.w_nonneg v u)) (by norm_num)
  w_self := fun u => by simp [G.w_self]

/-- Directed graph Laplacian (`CGPSSW '23` Section 5): diagonal `outDeg u`, off-diagonal
`-G.w v u` for `u ≠ v`. -/
def dirLaplacian {V : Type*} [Fintype V] [DecidableEq V] (G : DirFlowGraph V) : Matrix V V ℝ :=
  fun u v => if u = v then G.outDeg u else -G.w v u

/-- **Eulerian Symmetrization Identity (`CGPSSW '23`, Eq. (5)):**
For any Eulerian directed graph `G`, `(L_G + L_Gᵀ) / 2 = L_{undirect(G)}`. -/
theorem eulerian_symmetrized_laplacian_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : DirFlowGraph V) (hE : G.IsEulerian) :
    (1 / 2 : ℝ) • (G.dirLaplacian + G.dirLaplacianᵀ) = flowLaplacian G.undirect := by
  ext u v
  by_cases huv : u = v
  · subst huv
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, dirLaplacian,
      ↓reduceIte, smul_eq_mul, flowLaplacian_diag, FlowGraph.deg]
    have hdeg : ∑ w : V, G.undirect.w u w = (G.outDeg u + G.inDeg u) / 2 := by
      simp only [undirect, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, outDeg, inDeg]
    rw [hdeg, hE u]
    ring
  · have hvu : v ≠ u := Ne.symm huv
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, dirLaplacian,
      huv, hvu, ↓reduceIte, smul_eq_mul, flowLaplacian_offDiag _ huv]
    dsimp only [undirect]
    ring

/-- The quadratic form of an Eulerian directed Laplacian coincides identically with the
quadratic form of its undirectified symmetric Laplacian (`L_{undirect(G)}`). -/
theorem eulerian_dirLaplacian_quadForm {V : Type*} [Fintype V] [DecidableEq V]
    (G : DirFlowGraph V) (hE : G.IsEulerian) (x : V → ℝ) :
    x ⬝ᵥ (G.dirLaplacian *ᵥ x) = x ⬝ᵥ (flowLaplacian G.undirect *ᵥ x) := by
  have hT : x ⬝ᵥ (G.dirLaplacianᵀ *ᵥ x) = x ⬝ᵥ (G.dirLaplacian *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  have hsym := congrArg (fun M : Matrix V V ℝ => x ⬝ᵥ (M *ᵥ x))
    (eulerian_symmetrized_laplacian_eq G hE)
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
    smul_eq_mul, hT] at hsym
  linarith

end DirFlowGraph

/-- **Two-Sided `δ`-Spectral Approximation (`CGPSSW '23`, Definition 2.1):**
`SpecApprox δ A B` asserts that symmetric PSD matrices `A, B` satisfy
`e^{-δ} (xᵀ B x) ≤ xᵀ A x ≤ e^δ (xᵀ B x)` for all `x : V → ℝ`. -/
def SpecApprox {V : Type*} [Fintype V] (δ : ℝ) (A B : Matrix V V ℝ) : Prop :=
  A.IsHermitian ∧ B.IsHermitian ∧ A.PosSemidef ∧ B.PosSemidef ∧
    ∀ x : V → ℝ,
      Real.exp (-δ) * (x ⬝ᵥ (B *ᵥ x)) ≤ x ⬝ᵥ (A *ᵥ x) ∧
        x ⬝ᵥ (A *ᵥ x) ≤ Real.exp δ * (x ⬝ᵥ (B *ᵥ x))

/-- Reflexivity of `SpecApprox` for any `δ ≥ 0`. -/
theorem specApprox_refl {V : Type*} [Fintype V] {δ : ℝ} (hδ : 0 ≤ δ) {A : Matrix V V ℝ}
    (hA : A.PosSemidef) : SpecApprox δ A A := by
  refine ⟨hA.1, hA.1, hA, hA, fun x => ?_⟩
  have hq : 0 ≤ x ⬝ᵥ (A *ᵥ x) := hA.dotProduct_mulVec_nonneg x
  have hlo : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hhi : 1 ≤ Real.exp δ := Real.one_le_exp hδ
  exact ⟨by nlinarith, by nlinarith⟩

/-- Symmetry of `SpecApprox`. -/
theorem specApprox_symm {V : Type*} [Fintype V] {δ : ℝ} {A B : Matrix V V ℝ}
    (h : SpecApprox δ A B) : SpecApprox δ B A := by
  rcases h with ⟨hAh, hBh, hAp, hBp, hq⟩
  refine ⟨hBh, hAh, hBp, hAp, fun x => ?_⟩
  rcases hq x with ⟨hlo, hhi⟩
  have hepos : 0 < Real.exp δ := Real.exp_pos δ
  have heneg : 0 < Real.exp (-δ) := Real.exp_pos (-δ)
  have hmul : Real.exp (-δ) * Real.exp δ = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hhi (le_of_lt heneg)
    rwa [← mul_assoc, hmul, one_mul] at h1
  · have h1 := mul_le_mul_of_nonneg_left hlo (le_of_lt hepos)
    rw [← mul_assoc, mul_comm (Real.exp δ), hmul, one_mul] at h1
    exact h1

/-- **`Fact 2.1 (1)` (`CGPSSW '23`, Additive Transitivity):**
`SpecApprox δ₁ A B` and `SpecApprox δ₂ B C` imply `SpecApprox (δ₁ + δ₂) A C`. -/
theorem specApprox_trans {V : Type*} [Fintype V] {δ₁ δ₂ : ℝ} {A B C : Matrix V V ℝ}
    (h₁ : SpecApprox δ₁ A B) (h₂ : SpecApprox δ₂ B C) : SpecApprox (δ₁ + δ₂) A C := by
  rcases h₁ with ⟨hAh, _, hAp, _, hq₁⟩
  rcases h₂ with ⟨_, hCh, _, hCp, hq₂⟩
  refine ⟨hAh, hCh, hAp, hCp, fun x => ?_⟩
  rcases hq₁ x with ⟨hlo₁, hhi₁⟩
  rcases hq₂ x with ⟨hlo₂, hhi₂⟩
  have hneg : Real.exp (-(δ₁ + δ₂)) = Real.exp (-δ₁) * Real.exp (-δ₂) := by
    rw [show -(δ₁ + δ₂) = -δ₁ + -δ₂ by ring, Real.exp_add]
  have hpos : Real.exp (δ₁ + δ₂) = Real.exp δ₁ * Real.exp δ₂ := Real.exp_add δ₁ δ₂
  constructor
  · rw [hneg, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left hlo₂ (le_of_lt (Real.exp_pos _))) hlo₁
  · rw [hpos, mul_assoc]
    exact le_trans hhi₁ (mul_le_mul_of_nonneg_left hhi₂ (le_of_lt (Real.exp_pos _)))

/-- **`Fact 2.1 (2)` (`CGPSSW '23`, Additivity):**
`SpecApprox` is preserved under matrix addition. -/
theorem specApprox_add {V : Type*} [Fintype V] {δ : ℝ} {A₁ B₁ A₂ B₂ : Matrix V V ℝ}
    (h₁ : SpecApprox δ A₁ B₁) (h₂ : SpecApprox δ A₂ B₂) :
    SpecApprox δ (A₁ + A₂) (B₁ + B₂) := by
  rcases h₁ with ⟨hA1h, hB1h, hA1p, hB1p, hq₁⟩
  rcases h₂ with ⟨hA2h, hB2h, hA2p, hB2p, hq₂⟩
  refine ⟨hA1h.add hA2h, hB1h.add hB2h, hA1p.add hA2p, hB1p.add hB2p, fun x => ?_⟩
  rcases hq₁ x with ⟨hlo₁, hhi₁⟩
  rcases hq₂ x with ⟨hlo₂, hhi₂⟩
  simp only [Matrix.add_mulVec, dotProduct_add, mul_add]
  exact ⟨add_le_add hlo₁ hlo₂, add_le_add hhi₁ hhi₂⟩

/-- Nonnegative scalar multiplication preserves `SpecApprox`. -/
theorem specApprox_smul {V : Type*} [Fintype V] {δ c : ℝ} (hc : 0 ≤ c) {A B : Matrix V V ℝ}
    (h : SpecApprox δ A B) : SpecApprox δ (c • A) (c • B) := by
  rcases h with ⟨hAh, hBh, hAp, hBp, hq⟩
  refine ⟨?_, ?_, hAp.smul hc, hBp.smul hc, fun x => ?_⟩
  · ext u v; simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_trivial]
    exact congrArg (c * ·) (by simpa using hAh.apply u v)
  · ext u v; simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_trivial]
    exact congrArg (c * ·) (by simpa using hBh.apply u v)
  · rcases hq x with ⟨hlo, hhi⟩
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    constructor
    · rw [← mul_assoc, mul_comm (Real.exp (-δ)) c, mul_assoc]
      exact mul_le_mul_of_nonneg_left hlo hc
    · rw [← mul_assoc, mul_comm (Real.exp δ) c, mul_assoc]
      exact mul_le_mul_of_nonneg_left hhi hc

/-- Monotonicity of `SpecApprox` in the error parameter `δ`. -/
theorem specApprox_mono {V : Type*} [Fintype V] {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) {A B : Matrix V V ℝ}
    (h : SpecApprox δ₁ A B) : SpecApprox δ₂ A B := by
  rcases h with ⟨hAh, hBh, hAp, hBp, hq⟩
  refine ⟨hAh, hBh, hAp, hBp, fun x => ?_⟩
  rcases hq x with ⟨hlo, hhi⟩
  have hB : 0 ≤ x ⬝ᵥ (B *ᵥ x) := hBp.dotProduct_mulVec_nonneg x
  have he1 : Real.exp (-δ₂) ≤ Real.exp (-δ₁) := Real.exp_le_exp.mpr (by linarith)
  have he2 : Real.exp δ₁ ≤ Real.exp δ₂ := Real.exp_le_exp.mpr hδ
  exact ⟨le_trans (mul_le_mul_of_nonneg_right he1 hB) hlo,
    le_trans hhi (mul_le_mul_of_nonneg_right he2 hB)⟩

/-- Congruence `Mᵀ * · * M` preserves `SpecApprox` (`CGPSSW '23` Fact 2.1). -/
theorem specApprox_congr {V W : Type*} [Fintype V] [Fintype W] {δ : ℝ} {P Q : Matrix V V ℝ}
    (h : SpecApprox δ P Q) (M : Matrix V W ℝ) :
    SpecApprox δ (Mᵀ * P * M) (Mᵀ * Q * M) := by
  rcases h with ⟨_, _, hPp, hQp, hq⟩
  have hPm : (Mᵀ * P * M).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hPp.conjTranspose_mul_mul_same M
  have hQm : (Mᵀ * Q * M).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQp.conjTranspose_mul_mul_same M
  refine ⟨hPm.1, hQm.1, hPm, hQm, fun y => ?_⟩
  have hquad : ∀ A : Matrix V V ℝ, y ⬝ᵥ ((Mᵀ * A * M) *ᵥ y) = (M *ᵥ y) ⬝ᵥ (A *ᵥ (M *ᵥ y)) := by
    intro A
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hquad P, hquad Q]
  exact hq (M *ᵥ y)

/-- Equivalence of `SpecApprox δ A B` with the two-sided Loewner matrix sandwich
`e^{-δ} • B ≤ A` and `A ≤ e^δ • B`. -/
theorem specApprox_loewner_iff {V : Type*} [Fintype V] {δ : ℝ} {A B : Matrix V V ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    SpecApprox δ A B ↔ Real.exp (-δ) • B ≤ A ∧ A ≤ Real.exp δ • B := by
  have hsmul_H : ∀ (c : ℝ) {M : Matrix V V ℝ}, M.IsHermitian → (c • M).IsHermitian := by
    intro c M hM; ext u v
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_trivial]
    exact congrArg (c * ·) (by simpa using hM.apply u v)
  constructor
  · rintro ⟨_, _, _, _, hq⟩
    constructor
    · rw [Matrix.le_iff]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hA.1.sub (hsmul_H _ hB.1)) fun x => ?_
      rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
      linarith [(hq x).1]
    · rw [Matrix.le_iff]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ((hsmul_H _ hB.1).sub hA.1) fun x => ?_
      rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
      linarith [(hq x).2]
  · rintro ⟨hlo, hhi⟩
    refine ⟨hA.1, hB.1, hA, hB, fun x => ?_⟩
    rw [Matrix.le_iff] at hlo hhi
    have h1 := hlo.dotProduct_mulVec_nonneg x
    have h2 := hhi.dotProduct_mulVec_nonneg x
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul] at h1 h2
    exact ⟨by linarith, by linarith⟩

end LaplaciansAndSpecApprox

/-! ## Section 2: Foster leverage splitting, alternating cycle signing, & Eulerian cycles -/

section LeverageSplittingAndAlternatingCycles

/-- **Foster Leverage Cardinality Filter (`CGPSSW '23`, Section 4.1):**
For any finite edge set `E` with nonnegative leverage scores `lev e ≥ 0` summing to at most `B`,
every threshold `τ > 0` leaves at most `B / τ` high-leverage edges (`τ < lev e`) and bounds every
retained edge by `lev e ≤ τ`. -/
theorem foster_high_leverage_card_bound {ι : Type*} [DecidableEq ι] (E : Finset ι)
    (lev : ι → ℝ) (hnonneg : ∀ e ∈ E, 0 ≤ lev e) {B τ : ℝ}
    (hB : ∑ e ∈ E, lev e ≤ B) (hτ : 0 < τ) :
    let high := E.filter fun e => τ < lev e
    (high.card : ℝ) * τ ≤ B ∧ (high.card : ℝ) ≤ B / τ ∧ ∀ e ∈ E \ high, lev e ≤ τ := by
  intro high
  have hsum_high : (high.card : ℝ) * τ ≤ ∑ e ∈ high, lev e := by
    calc (high.card : ℝ) * τ
        = ∑ _e ∈ high, τ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ e ∈ high, lev e := Finset.sum_le_sum fun e he => le_of_lt (Finset.mem_filter.mp he).2
  have hsum_sub : ∑ e ∈ high, lev e ≤ ∑ e ∈ E, lev e :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ E) fun e he _ => hnonneg e he
  have hmul : (high.card : ℝ) * τ ≤ B := hsum_high.trans (hsum_sub.trans hB)
  refine ⟨hmul, (le_div_iff₀ hτ).mpr hmul, fun e he => ?_⟩
  rcases Finset.mem_sdiff.mp he with ⟨heE, henot⟩
  by_contra hlt
  push Not at hlt
  exact henot (Finset.mem_filter.mpr ⟨heE, hlt⟩)

/-- Binary weight-class splitting decomposes any integer edge weight `w e < 2^K` into `K`
power-of-`2` weight buckets (`∑_{k < K} (if bit_k(w e) then 2^k else 0) = w e`). -/
theorem binary_weight_decomp_sum {ι : Type*} (K : ℕ) (w : ι → ℕ)
    (hw : ∀ e : ι, w e < 2 ^ K) (e : ι) :
    ∑ k ∈ Finset.range K, (if Nat.testBit (w e) k then 2 ^ k else 0) = w e := by
  have hind : ∀ m n : ℕ, n < 2 ^ m →
      ∑ k ∈ Finset.range m, (if Nat.testBit n k then 2 ^ k else 0) = n := by
    intro m
    induction m with
    | zero =>
        intro n hn
        simp only [pow_zero] at hn
        have hn0 : n = 0 := by omega
        subst hn0; simp
    | succ m ih =>
        intro n hn
        rw [Finset.sum_range_succ']
        have hlt : n / 2 < 2 ^ m := by
          rw [pow_succ'] at hn
          omega
        have hrec := ih (n / 2) hlt
        have hshift : ∑ x ∈ Finset.range m, (if Nat.testBit n (x + 1) then 2 ^ (x + 1) else 0) =
            2 * ∑ x ∈ Finset.range m, (if Nat.testBit (n / 2) x then 2 ^ x else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Nat.testBit_succ, pow_succ']
          split_ifs <;> ring
        have h0 : (if Nat.testBit n 0 then 2 ^ 0 else 0) = n % 2 := by
          rw [Nat.testBit_zero]
          have hmod : n % 2 = 0 ∨ n % 2 = 1 := Nat.mod_two_eq_zero_or_one n
          rcases hmod with hm | hm <;> simp [hm]
        rw [hshift, hrec, h0]
        omega
  exact hind K (w e) (hw e)

/-- Subset of cycle edges matching parity `par` around `C`. -/
def cycleHalfEdges {V : Type*} [DecidableEq V] (C : GraphCycle V) (par : Bool) :
    Finset (Sym2 V) :=
  (Finset.univ.filter fun i : Fin C.verts.length => (decide (i.1 % 2 = 0)) == par).image
    C.edgeAt

/-- `cycleHalfEdges C par` is contained in `C.edges`. -/
theorem cycleHalfEdges_subset {V : Type*} [DecidableEq V] (C : GraphCycle V) (par : Bool) :
    cycleHalfEdges C par ⊆ C.edges :=
  Finset.image_subset_image (Finset.filter_subset _ _)

/-- `cycleHalfEdges C true` and `cycleHalfEdges C false` are disjoint. -/
theorem cycleHalfEdges_disjoint {V : Type*} [DecidableEq V] (C : GraphCycle V) :
    Disjoint (cycleHalfEdges C true) (cycleHalfEdges C false) := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  rcases Finset.mem_image.mp h1 with ⟨i, hi, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨j, hj, hij⟩
  have heq : j = i := C.edgeAt_injective hij
  subst heq
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  cases h : decide (j.1 % 2 = 0) <;> simp_all

/-- Alternating half-cycle `FlowGraph V` (`CGPSSW '23` Algorithm 2 Step 4): gives weight `2` on
cycle edges of parity `par` and weight `0` on the complementary parity edges. -/
def halfCycleFlow {V : Type*} [DecidableEq V] (C : GraphCycle V) (par : Bool) : FlowGraph V where
  w := fun u v => if s(u, v) ∈ cycleHalfEdges C par then 2 else 0
  w_symm := fun u v => by simp [Sym2.eq_swap]
  w_nonneg := fun u v => by split_ifs <;> norm_num
  w_self := fun u => by
    suffices h : s(u, u) ∉ cycleHalfEdges C par by simp [h]
    intro hm
    have hmem : s(u, u) ∈ C.edges := cycleHalfEdges_subset C par hm
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    dsimp only [GraphCycle.edgeAt, GraphCycle.nextVert] at hi
    rw [Sym2.eq_iff] at hi
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hstep : i = C.nextIdx i := C.nodup.get_inj_iff.mp (h1.trans h2.symm)
      have hval := congrArg Fin.val hstep
      dsimp only [GraphCycle.nextIdx] at hval
      have hlen := C.len_ge
      by_cases hlt : i.1 + 1 < C.verts.length
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · have heq : i.1 + 1 = C.verts.length := by omega
        rw [heq, Nat.mod_self] at hval; omega
    · have hstep : i = C.nextIdx i := C.nodup.get_inj_iff.mp (h1.trans h2.symm)
      have hval := congrArg Fin.val hstep
      dsimp only [GraphCycle.nextIdx] at hval
      have hlen := C.len_ge
      by_cases hlt : i.1 + 1 < C.verts.length
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · have heq : i.1 + 1 = C.verts.length := by omega
        rw [heq, Nat.mod_self] at hval; omega

/-- The average (sum over `par ∈ {true, false}`) of `halfCycleFlow C par` recovers `2 * C`. -/
theorem halfCycleFlow_add_eq_two_mul {V : Type*} [DecidableEq V] (C : GraphCycle V) :
    ((halfCycleFlow C true).add (halfCycleFlow C false)).w =
      ((cycleToFlowGraph C).scale 2 (by norm_num)).w := by
  funext u v
  simp only [FlowGraph.add, halfCycleFlow, FlowGraph.scale, cycleToFlowGraph]
  have hUnion : cycleHalfEdges C true ∪ cycleHalfEdges C false = C.edges := by
    ext e
    simp only [cycleHalfEdges, GraphCycle.edges, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      by_cases hp : decide (i.1 % 2 = 0)
      · left; exact ⟨i, by simp [hp], rfl⟩
      · right; exact ⟨i, by simp [hp], rfl⟩
  by_cases he : s(u, v) ∈ C.edges
  · have hu : s(u, v) ∈ cycleHalfEdges C true ∪ cycleHalfEdges C false := hUnion ▸ he
    rcases Finset.mem_union.mp hu with h1 | h2
    · have hnot2 : s(u, v) ∉ cycleHalfEdges C false :=
        Finset.disjoint_left.mp (cycleHalfEdges_disjoint C) h1
      simp [he, h1, hnot2]
    · have hnot1 : s(u, v) ∉ cycleHalfEdges C true :=
        Finset.disjoint_right.mp (cycleHalfEdges_disjoint C) h2
      simp [he, hnot1, h2]
  · have hnot1 : s(u, v) ∉ cycleHalfEdges C true := fun h => he (cycleHalfEdges_subset C true h)
    have hnot2 : s(u, v) ∉ cycleHalfEdges C false := fun h => he (cycleHalfEdges_subset C false h)
    simp [he, hnot1, hnot2]

-- Helper: expresses degree of a loopless edge finset `E` as its incident edge count times `c`.
private theorem deg_loopless_sym2_finset {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (hno : ∀ x : V, s(x, x) ∉ E) (v : V) (c : ℝ) :
    ∑ w : V, (if s(v, w) ∈ E then c else 0) = ((E.filter fun e => v ∈ e).card : ℝ) * c := by
  have hcard : (Finset.univ.filter fun w : V => s(v, w) ∈ E).card =
      (E.filter fun e => v ∈ e).card := by
    refine Finset.card_bij (fun w _ => s(v, w)) ?_ ?_ ?_
    · intro w hw
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).2, by simp⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      have hvw1 : s(v, w₁) ∈ E := (Finset.mem_filter.mp hw₁).2
      have hne1 : w₁ ≠ v := fun h => hno v (h ▸ hvw1)
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2
      · exact False.elim (hne1 h2)
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heE, hve⟩
      induction e using Sym2.ind with
      | _ a b =>
          rcases Sym2.mem_iff.mp hve with rfl | rfl
          · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heE⟩, rfl⟩
          · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [Sym2.eq_swap]⟩,
              Sym2.eq_swap⟩
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]

/-- **Deterministic Exact Degree Preservation (`CGPSSW '23`, Algorithm 2 / Lemma 4.3):**
For every even simple cycle `C` (`Even C.len`), both alternating half-cycles `halfCycleFlow C true`
and `halfCycleFlow C false` preserve the weighted degree of EVERY vertex `v : V` identically. -/
theorem halfCycleFlow_deg_eq {V : Type*} [Fintype V] [DecidableEq V] (C : GraphCycle V)
    (heven : Even C.len) (par : Bool) (v : V) :
    (halfCycleFlow C par).deg v = (cycleToFlowGraph C).deg v := by
  have hnoC : ∀ x : V, s(x, x) ∉ C.edges := by
    intro x hx
    have h0 := (cycleToFlowGraph C).w_self x
    simp [cycleToFlowGraph, hx] at h0
  have hnoH : ∀ x : V, s(x, x) ∉ cycleHalfEdges C par :=
    fun x hx => hnoC x (cycleHalfEdges_subset C par hx)
  have hdH : (halfCycleFlow C par).deg v =
      (((cycleHalfEdges C par).filter fun e => v ∈ e).card : ℝ) * 2 :=
    deg_loopless_sym2_finset (cycleHalfEdges C par) hnoH v 2
  have hdC : (cycleToFlowGraph C).deg v =
      ((C.edges.filter fun e => v ∈ e).card : ℝ) * 1 :=
    deg_loopless_sym2_finset C.edges hnoC v 1
  rw [hdH, hdC]
  by_cases hv : v ∈ C.verts
  · obtain ⟨k, hvk_raw⟩ := List.mem_iff_get.mp hv
    have hvk : C.verts[k.1]'k.2 = v := hvk_raw
    let kprev : Fin C.verts.length :=
      ⟨(k.1 + C.verts.length - 1) % C.verts.length, Nat.mod_lt _ (by have := C.len_ge; omega)⟩
    have hnext_prev : C.nextIdx kprev = k := by
      ext
      dsimp only [GraphCycle.nextIdx, kprev]
      have hlen := C.len_ge
      have hklt := k.2
      rw [Nat.add_mod, Nat.mod_mod]
      by_cases hk0 : k.1 = 0
      · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : C.verts.length - 1 < C.verts.length),
          Nat.mod_eq_of_lt (by omega : 1 < C.verts.length),
          Nat.sub_add_cancel (by omega : 1 ≤ C.verts.length), Nat.mod_self]
      · have h1 : k.1 + C.verts.length - 1 = (k.1 - 1) + C.verts.length * 1 := by omega
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : k.1 - 1 < C.verts.length),
          Nat.mod_eq_of_lt (by omega : 1 < C.verts.length),
          Nat.sub_add_cancel (by omega : 1 ≤ k.1), Nat.mod_eq_of_lt hklt]
    have hpar_opp : decide (k.1 % 2 = 0) ≠ decide (kprev.1 % 2 = 0) := by
      rcases heven with ⟨m, hm⟩
      have hlen2 : C.verts.length = 2 * m := by
        simpa [GraphCycle.len, two_mul] using hm
      dsimp only [kprev]
      have hlen_ge := C.len_ge
      have hklt := k.2
      have hkp : (k.1 + C.verts.length - 1) % C.verts.length =
          if k.1 = 0 then C.verts.length - 1 else k.1 - 1 := by
        by_cases hk0 : k.1 = 0
        · simp [hk0]
        · have h1 : k.1 + C.verts.length - 1 = (k.1 - 1) + C.verts.length * 1 := by omega
          simp only [hk0, ↓reduceIte]
          rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hkp_opp : (kprev.1 % 2 = 0) ↔ ¬(k.1 % 2 = 0) := by
        have hkp' : kprev.1 = if k.1 = 0 then C.verts.length - 1 else k.1 - 1 := hkp
        rw [hkp']
        split_ifs <;> omega
      intro hdec
      have heq : (k.1 % 2 = 0) ↔ (kprev.1 % 2 = 0) := by
        simpa [decide_eq_true_eq] using congrArg (· = true) hdec
      tauto
    have hmem_filt : ∀ i : Fin C.verts.length,
        C.edgeAt i ∈ C.edges.filter (fun e => v ∈ e) ↔ i = k ∨ i = kprev := by
      intro i
      rw [Finset.mem_filter]
      refine ⟨fun ⟨_, hve⟩ => ?_, ?_⟩
      · dsimp only [GraphCycle.edgeAt, GraphCycle.nextVert] at hve
        rw [Sym2.mem_iff] at hve
        rcases hve with hve | hve
        · left; exact C.nodup.get_inj_iff.mp (hve.symm.trans hvk.symm)
        · right
          have hnik : C.nextIdx i = k := C.nodup.get_inj_iff.mp (hve.symm.trans hvk.symm)
          apply Fin.ext
          have h1 := congrArg Fin.val (hnik.trans hnext_prev.symm)
          dsimp only [GraphCycle.nextIdx] at h1
          have hlen := C.len_ge
          by_cases h11 : i.1 + 1 < C.verts.length
          · by_cases h22 : kprev.1 + 1 < C.verts.length
            · rw [Nat.mod_eq_of_lt h11, Nat.mod_eq_of_lt h22] at h1; omega
            · have hkpe : kprev.1 + 1 = C.verts.length := by omega
              rw [Nat.mod_eq_of_lt h11, hkpe, Nat.mod_self] at h1; omega
          · have hie : i.1 + 1 = C.verts.length := by omega
            by_cases h22 : kprev.1 + 1 < C.verts.length
            · rw [hie, Nat.mod_self, Nat.mod_eq_of_lt h22] at h1; omega
            · have hkpe : kprev.1 + 1 = C.verts.length := by omega
              omega
      · rintro (hik | hikp)
        · rw [hik]
          refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ k), ?_⟩
          rw [GraphCycle.edgeAt, Sym2.mem_iff]
          left; exact hvk.symm
        · rw [hikp]
          refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ kprev), ?_⟩
          rw [GraphCycle.edgeAt, GraphCycle.nextVert, Sym2.mem_iff]
          right
          have hnv : C.verts[(C.nextIdx kprev).1]'(C.nextIdx kprev).2 = C.verts[k.1]'k.2 := by
            congr 1; exact congrArg Fin.val hnext_prev
          exact (hnv.trans hvk).symm
    have hcardH : ((cycleHalfEdges C par).filter fun e => v ∈ e).card = 1 := by
      have hin_half : ∀ i : Fin C.verts.length,
          C.edgeAt i ∈ cycleHalfEdges C par ↔ (decide (i.1 % 2 = 0)) == par := by
        intro i
        simp only [cycleHalfEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, hij⟩
          have heq : j = i := C.edgeAt_injective hij
          rwa [← heq]
        · intro hi; exact ⟨i, hi, rfl⟩
      by_cases hkpar : (decide (k.1 % 2 = 0)) == par
      · have hkp_not : ¬((decide (kprev.1 % 2 = 0)) == par) := by
          cases h1 : decide (k.1 % 2 = 0) <;> cases h2 : decide (kprev.1 % 2 = 0) <;>
            cases par <;> simp_all
        have heq_sing : (cycleHalfEdges C par).filter (fun e => v ∈ e) = {C.edgeAt k} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨heH, hve⟩
            have heC : e ∈ C.edges.filter (fun e => v ∈ e) :=
              Finset.mem_filter.mpr ⟨cycleHalfEdges_subset C par heH, hve⟩
            rcases Finset.mem_image.mp (cycleHalfEdges_subset C par heH) with ⟨i, _, rfl⟩
            rcases (hmem_filt i).mp heC with hik | hikp
            · rw [hik]
            · rw [hikp] at heH; exact absurd ((hin_half kprev).mp heH) hkp_not
          · rintro rfl
            exact ⟨(hin_half k).mpr hkpar,
              (Finset.mem_filter.mp ((hmem_filt k).mpr (Or.inl rfl))).2⟩
        rw [heq_sing, Finset.card_singleton]
      · have hkp_par : (decide (kprev.1 % 2 = 0)) == par := by
          cases h1 : decide (k.1 % 2 = 0) <;> cases h2 : decide (kprev.1 % 2 = 0) <;>
            cases par <;> simp_all
        have heq_sing : (cycleHalfEdges C par).filter (fun e => v ∈ e) = {C.edgeAt kprev} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨heH, hve⟩
            have heC : e ∈ C.edges.filter (fun e => v ∈ e) :=
              Finset.mem_filter.mpr ⟨cycleHalfEdges_subset C par heH, hve⟩
            rcases Finset.mem_image.mp (cycleHalfEdges_subset C par heH) with ⟨i, _, rfl⟩
            rcases (hmem_filt i).mp heC with hik | hikp
            · rw [hik] at heH; exact absurd ((hin_half k).mp heH) hkpar
            · rw [hikp]
          · rintro rfl
            exact ⟨(hin_half kprev).mpr hkp_par,
              (Finset.mem_filter.mp ((hmem_filt kprev).mpr (Or.inr rfl))).2⟩
        rw [heq_sing, Finset.card_singleton]
    have hcardC := GraphCycle.card_edges_incident_eq_two_of_mem C hv
    rw [hcardH, hcardC]; norm_num
  · have hzeroC := GraphCycle.card_edges_incident_eq_zero_of_notMem C hv
    have hzeroH : ((cycleHalfEdges C par).filter fun e => v ∈ e).card = 0 := by
      rw [← Nat.le_zero, ← hzeroC]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (cycleHalfEdges_subset C par))
    rw [hzeroH, hzeroC]; norm_num

/-- Signed cycle-difference Laplacian `L_{\tilde{C}} - L_C` for alternating sampling. -/
def signedCycleLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (C : GraphCycle V) (par : Bool) : Matrix V V ℝ :=
  flowLaplacian (halfCycleFlow C par) - flowLaplacian (cycleToFlowGraph C)

/-- `signedCycleLaplacian C par` has zero diagonal (`det`-preserving / degree-preserving). -/
@[simp]
theorem signedCycleLaplacian_diag {V : Type*} [Fintype V] [DecidableEq V] (C : GraphCycle V)
    (heven : Even C.len) (par : Bool) (u : V) :
    signedCycleLaplacian C par u u = 0 := by
  simp [signedCycleLaplacian, halfCycleFlow_deg_eq C heven par u]

/-- `signedCycleLaplacian C par` is Hermitian and has zero row sums. -/
theorem signedCycleLaplacian_hermitian_and_rowSum {V : Type*} [Fintype V] [DecidableEq V]
    (C : GraphCycle V) (par : Bool) :
    (signedCycleLaplacian C par).IsHermitian ∧
      ∀ u : V, ∑ v : V, signedCycleLaplacian C par u v = 0 := by
  refine ⟨(flowLaplacian_isHermitian _).sub (flowLaplacian_isHermitian _), fun u => ?_⟩
  simp only [signedCycleLaplacian, Matrix.sub_apply, Finset.sum_sub_distrib,
    flowLaplacian_rowSum, sub_zero]

/-- Complementary parity samples sum to `0`: zero expectation of the signed cycle perturbation. -/
theorem signedCycleLaplacian_add_compl {V : Type*} [Fintype V] [DecidableEq V]
    (C : GraphCycle V) :
    signedCycleLaplacian C true + signedCycleLaplacian C false = 0 := by
  unfold signedCycleLaplacian
  have h1 : flowLaplacian (halfCycleFlow C true) + flowLaplacian (halfCycleFlow C false) =
      (2 : ℝ) • flowLaplacian (cycleToFlowGraph C) := by
    rw [← flowLaplacian_add, ← flowLaplacian_scale (2 : ℝ) (by norm_num)]
    ext u v
    by_cases huv : u = v
    · subst huv
      simp only [flowLaplacian_diag, FlowGraph.deg]
      refine Finset.sum_congr rfl fun w _ => ?_
      exact congrFun (congrFun (halfCycleFlow_add_eq_two_mul C) u) w
    · simp only [flowLaplacian_offDiag _ huv]
      congr 1
      exact congrFun (congrFun (halfCycleFlow_add_eq_two_mul C) u) v
  ext u v
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply]
  have hij := congrArg (fun M : Matrix V V ℝ => M u v) h1
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij
  linarith

/-- Directed weighted cycle edge assignment following an undirected simple cycle `C` with local
orientation bits `orient : Fin C.verts.length → Bool` (`true` = `verts[i] → nextVert i`,
`false` = `nextVert i → verts[i]`) and non-negative per-edge weights `wt`. -/
def dirCycleOfWeights {V : Type*} [DecidableEq V] (C : GraphCycle V)
    (orient : Fin C.verts.length → Bool) (wt : Fin C.verts.length → ℝ)
    (hwt : ∀ i, 0 ≤ wt i) : DirFlowGraph V where
  w := fun u v => ∑ i : Fin C.verts.length,
    if (if orient i then u = C.verts[i.1]'i.2 ∧ v = C.nextVert i
        else u = C.nextVert i ∧ v = C.verts[i.1]'i.2) then wt i else 0
  w_nonneg := fun u v => Finset.sum_nonneg fun i _ => by
    split_ifs <;> first | exact hwt i | exact le_rfl
  w_self := fun u => Finset.sum_eq_zero fun i _ => by
    have hne : C.verts[i.1]'i.2 ≠ C.nextVert i := by
      intro h
      have hidx := C.nodup.get_inj_iff.mp h
      have hval := congrArg Fin.val hidx
      dsimp only [GraphCycle.nextIdx] at hval
      have hlen := C.len_ge
      by_cases hlt : i.1 + 1 < C.verts.length
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · have heq : i.1 + 1 = C.verts.length := by omega
        rw [heq, Nat.mod_self] at hval; omega
    cases ho : orient i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with h
      · exact absurd (h.2.symm.trans h.1) hne
      · rfl
    · simp only [↓reduceIte]
      split_ifs with h
      · exact absurd (h.1.symm.trans h.2) hne
      · rfl

/-- **Eulerian Directed Cycle Sampling (`CGPSSW '23`, Theorem 3.4 / Eq. (6)):**
Replacing a directed cycle `~C` (following an undirected cycle `C` with orientation bits `orient`)
by either `2 * clockwise` (`cw = true`) or `2 * counterclockwise` (`cw = false`) deterministically
preserves `outDeg v - inDeg v` at **every** vertex `v : V` (and sums to `2 * ~C`). -/
theorem eulerian_cycle_flip_balance {V : Type*} [Fintype V] [DecidableEq V]
    (C : GraphCycle V) (orient : Fin C.verts.length → Bool) (cw : Bool) (v : V) :
    let orig := dirCycleOfWeights C orient (fun _ => 1) (fun _ => zero_le_one)
    let samp := dirCycleOfWeights C orient (fun i => if orient i == cw then 2 else 0)
      (fun i => by split_ifs <;> norm_num)
    samp.outDeg v - samp.inDeg v = orig.outDeg v - orig.inDeg v := by
  intro orig samp
  have hnet : ∀ (wt : Fin C.verts.length → ℝ) (hwt : ∀ i, 0 ≤ wt i),
      (dirCycleOfWeights C orient wt hwt).outDeg v -
        (dirCycleOfWeights C orient wt hwt).inDeg v =
      ∑ i : Fin C.verts.length,
        if v = C.verts[i.1]'i.2 then (if orient i then wt i else -wt i)
        else if v = C.nextVert i then (if orient i then -wt i else wt i)
        else 0 := by
    intro wt _
    unfold DirFlowGraph.outDeg DirFlowGraph.inDeg dirCycleOfWeights
    dsimp only
    rw [Finset.sum_comm]
    have hcomm_in : (∑ w : V, ∑ i : Fin C.verts.length,
        if (if orient i then w = C.verts[i.1]'i.2 ∧ v = C.nextVert i
            else w = C.nextVert i ∧ v = C.verts[i.1]'i.2) then wt i else 0) =
      ∑ i : Fin C.verts.length, ∑ w : V,
        if (if orient i then w = C.verts[i.1]'i.2 ∧ v = C.nextVert i
            else w = C.nextVert i ∧ v = C.verts[i.1]'i.2) then wt i else 0 :=
      Finset.sum_comm
    rw [hcomm_in, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hne : C.verts[i.1]'i.2 ≠ C.nextVert i := by
      intro h
      have hidx := C.nodup.get_inj_iff.mp h
      have hval := congrArg Fin.val hidx
      dsimp only [GraphCycle.nextIdx] at hval
      have hlen := C.len_ge
      by_cases hlt : i.1 + 1 < C.verts.length
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · have heq : i.1 + 1 = C.verts.length := by omega
        rw [heq, Nat.mod_self] at hval; omega
    cases ho : orient i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ho1 : (∑ w : V, if v = C.nextVert i ∧ w = C.verts[i.1]'i.2 then wt i else 0) =
          if v = C.nextVert i then wt i else 0 := by
        by_cases hv : v = C.nextVert i
        · simp [hv]
        · simp [hv]
      have hi1 : (∑ w : V, if w = C.nextVert i ∧ v = C.verts[i.1]'i.2 then wt i else 0) =
          if v = C.verts[i.1]'i.2 then wt i else 0 := by
        by_cases hv : v = C.verts[i.1]'i.2
        · simp [hv]
        · simp [hv]
      rw [ho1, hi1]
      by_cases hv1 : v = C.verts[i.1]'i.2
      · simp [hv1, hne]
      · by_cases hv2 : v = C.nextVert i
        · simp [hv2, hne.symm]
        · simp [hv1, hv2]
    · simp only [↓reduceIte]
      have ho1 : (∑ w : V, if v = C.verts[i.1]'i.2 ∧ w = C.nextVert i then wt i else 0) =
          if v = C.verts[i.1]'i.2 then wt i else 0 := by
        by_cases hv : v = C.verts[i.1]'i.2
        · simp [hv]
        · simp [hv]
      have hi1 : (∑ w : V, if w = C.verts[i.1]'i.2 ∧ v = C.nextVert i then wt i else 0) =
          if v = C.nextVert i then wt i else 0 := by
        by_cases hv : v = C.nextVert i
        · simp [hv]
        · simp [hv]
      rw [ho1, hi1]
      by_cases hv1 : v = C.verts[i.1]'i.2
      · simp [hv1, hne]
      · by_cases hv2 : v = C.nextVert i
        · simp [hv2, hne.symm]
        · simp [hv1, hv2]
  rw [hnet _ _, hnet _ _]
  by_cases hv : v ∈ C.verts
  · obtain ⟨k, hvk_raw⟩ := List.mem_iff_get.mp hv
    have hvk : C.verts[k.1]'k.2 = v := hvk_raw
    let kprev : Fin C.verts.length :=
      ⟨(k.1 + C.verts.length - 1) % C.verts.length, Nat.mod_lt _ (by have := C.len_ge; omega)⟩
    have hnext_prev : C.nextIdx kprev = k := by
      ext
      dsimp only [GraphCycle.nextIdx, kprev]
      have hlen := C.len_ge
      have hklt := k.2
      rw [Nat.add_mod, Nat.mod_mod]
      by_cases hk0 : k.1 = 0
      · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : C.verts.length - 1 < C.verts.length),
          Nat.mod_eq_of_lt (by omega : 1 < C.verts.length),
          Nat.sub_add_cancel (by omega : 1 ≤ C.verts.length), Nat.mod_self]
      · have h1 : k.1 + C.verts.length - 1 = (k.1 - 1) + C.verts.length * 1 := by omega
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : k.1 - 1 < C.verts.length),
          Nat.mod_eq_of_lt (by omega : 1 < C.verts.length),
          Nat.sub_add_cancel (by omega : 1 ≤ k.1), Nat.mod_eq_of_lt hklt]
    have hkne : kprev ≠ k := by
      intro h
      have heq := congrArg Fin.val h
      have hlen := C.len_ge
      have hklt := k.2
      dsimp only [kprev] at heq
      by_cases hk0 : k.1 = 0
      · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at heq; omega
      · have h1 : k.1 + C.verts.length - 1 = (k.1 - 1) + C.verts.length * 1 := by omega
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at heq; omega
    have hprev_v : C.nextVert kprev = v := by
      dsimp only [GraphCycle.nextVert]
      have : C.verts[(C.nextIdx kprev).1]'(C.nextIdx kprev).2 = C.verts[k.1]'k.2 := by
        congr 1; exact congrArg Fin.val hnext_prev
      exact this.trans hvk
    have hterm_other : ∀ (wt : Fin C.verts.length → ℝ) (i : Fin C.verts.length),
        i ≠ k → i ≠ kprev →
        (if v = C.verts[i.1]'i.2 then (if orient i then wt i else -wt i)
         else if v = C.nextVert i then (if orient i then -wt i else wt i)
         else 0) = 0 := by
      intro wt i hik hikp
      have h1 : v ≠ C.verts[i.1]'i.2 := fun h =>
        hik (C.nodup.get_inj_iff.mp (h.symm.trans hvk.symm))
      have h2 : v ≠ C.nextVert i := by
        intro h
        have hnik : C.nextIdx i = k := C.nodup.get_inj_iff.mp (h.symm.trans hvk.symm)
        apply hikp
        apply Fin.ext
        have heq := congrArg Fin.val (hnik.trans hnext_prev.symm)
        dsimp only [GraphCycle.nextIdx] at heq
        have hlen := C.len_ge
        by_cases h11 : i.1 + 1 < C.verts.length
        · by_cases h22 : kprev.1 + 1 < C.verts.length
          · rw [Nat.mod_eq_of_lt h11, Nat.mod_eq_of_lt h22] at heq; omega
          · have hkpe : kprev.1 + 1 = C.verts.length := by omega
            rw [Nat.mod_eq_of_lt h11, hkpe, Nat.mod_self] at heq; omega
        · have hie : i.1 + 1 = C.verts.length := by omega
          by_cases h22 : kprev.1 + 1 < C.verts.length
          · rw [hie, Nat.mod_self, Nat.mod_eq_of_lt h22] at heq; omega
          · have hkpe : kprev.1 + 1 = C.verts.length := by omega
            omega
      simp [h1, h2]
    have hsplit_sum : ∀ wt : Fin C.verts.length → ℝ,
        (∑ i : Fin C.verts.length,
          if v = C.verts[i.1]'i.2 then (if orient i then wt i else -wt i)
          else if v = C.nextVert i then (if orient i then -wt i else wt i)
          else 0) =
        (if orient k then wt k else -wt k) + (if orient kprev then -wt kprev else wt kprev) := by
      intro wt
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      rw [← Finset.add_sum_erase (Finset.univ.erase k) _
        (Finset.mem_erase.mpr ⟨hkne, Finset.mem_univ kprev⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase k).erase kprev,
          (if v = C.verts[i.1]'i.2 then (if orient i then wt i else -wt i)
           else if v = C.nextVert i then (if orient i then -wt i else wt i)
           else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hi
        exact hterm_other wt i hi.2.1 hi.1
      have hkp_ne : v ≠ C.verts[kprev.1]'kprev.2 := fun h =>
        hkne (C.nodup.get_inj_iff.mp (h.symm.trans hvk.symm))
      simp only [hvk, ↓reduceIte, hprev_v, hkp_ne, hrest, add_zero]
    rw [hsplit_sum, hsplit_sum]
    cases orient k <;> cases orient kprev <;> cases cw <;> simp <;> ring
  · have hzero : ∀ wt : Fin C.verts.length → ℝ,
        (∑ i : Fin C.verts.length,
          if v = C.verts[i.1]'i.2 then (if orient i then wt i else -wt i)
          else if v = C.nextVert i then (if orient i then -wt i else wt i)
          else 0) = 0 := by
      intro wt
      refine Finset.sum_eq_zero fun i _ => ?_
      have h1 : v ≠ C.verts[i.1]'i.2 := fun h => hv (h ▸ List.getElem_mem _)
      have h2 : v ≠ C.nextVert i := fun h => hv (h ▸ List.getElem_mem _)
      simp [h1, h2]
    rw [hzero, hzero]

-- Elementary finite Cauchy-Schwarz sum-of-squares bound: `(∑ i, f i)^2 ≤ #s * ∑ i, (f i)^2`.
private theorem sq_sum_le_card_mul_sum_sq_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * (s.card : ℝ) * (∑ i ∈ s, f i ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have h1 : ∀ i j : ι, (f i - f j) ^ 2 = f i ^ 2 - 2 * (f i * f j) + f j ^ 2 := fun i j => by
      ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    ring
  linarith

/-- **Matrix Cauchy–Schwarz Sum Inequality (`CGPSSW '23`, Lemma 5.3):**
For any finite family of real matrices `A : ι → Matrix m n ℝ`,
`(∑ i, A i)ᵀ * (∑ i, A i) ≤ (Fintype.card ι : ℝ) • ∑ i, (A i)ᵀ * (A i)` in the Loewner order. -/
theorem matrix_cauchy_schwarz_sum_le {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n]
    (A : ι → Matrix m n ℝ) :
    (∑ i : ι, A i)ᵀ * (∑ i : ι, A i) ≤
      (Fintype.card ι : ℝ) • ∑ i : ι, (A i)ᵀ * (A i) := by
  let S := ∑ i : ι, A i
  have hHs : (Sᵀ * S).IsHermitian := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self S).1
  have hHi : ∀ i : ι, ((A i)ᵀ * (A i)).IsHermitian := fun i => by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self (A i)).1
  have hHsum : ((Fintype.card ι : ℝ) • ∑ i : ι, (A i)ᵀ * (A i)).IsHermitian := by
    ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      star_trivial]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa using (hHi i).apply a b
  rw [Matrix.le_iff]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hHsum.sub hHs) fun x => ?_
  have hquad : ∀ M : Matrix m n ℝ, x ⬝ᵥ ((Mᵀ * M) *ᵥ x) = ∑ k : m, ((M *ᵥ x) k) ^ 2 := by
    intro M
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, sq]
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum, hquad S]
  have hsum_q : (∑ i : ι, x ⬝ᵥ (((A i)ᵀ * A i) *ᵥ x)) =
      ∑ k : m, ∑ i : ι, ((A i *ᵥ x) k) ^ 2 := by
    simp_rw [hquad]
    exact Finset.sum_comm
  rw [hsum_q, Finset.mul_sum]
  have hmulVec_sum : ∀ k : m, (S *ᵥ x) k = ∑ i : ι, (A i *ᵥ x) k := by
    intro k
    simp only [S, Matrix.sum_mulVec, Finset.sum_apply]
  have hcs : ∀ k : m, ((S *ᵥ x) k) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, ((A i *ᵥ x) k) ^ 2 := by
    intro k
    rw [hmulVec_sum k]
    simpa [Finset.card_univ] using
      sq_sum_le_card_mul_sum_sq_aux (Finset.univ : Finset ι) fun i => (A i *ᵥ x) k
  have hsum_bd : ∑ k : m, ((S *ᵥ x) k) ^ 2 ≤
      ∑ k : m, (Fintype.card ι : ℝ) * ∑ i : ι, ((A i *ᵥ x) k) ^ 2 :=
    Finset.sum_le_sum fun k _ => hcs k
  linarith [hsum_bd]

end LeverageSplittingAndAlternatingCycles

/-! ## Section 3: Centered cycle cancellation (`Lemma 6.2`) & Rademacher Bernstein (`Lemma 6.3`) -/

section CenteredEnergyAndBernstein

-- Helper: expresses `edgeAt` sum for any parity-weighted cycle flow.
private theorem signedCycleQuad_eq_sum_edges {V : Type*} [Fintype V] [DecidableEq V]
    (C : GraphCycle V) (heven : Even C.len) (par : Bool) (x : V → ℝ) (b : ℝ) :
    let y : V → ℝ := fun u => x u - b
    x ⬝ᵥ (signedCycleLaplacian C par *ᵥ x) =
      ∑ i : Fin C.verts.length,
        (if (decide (i.1 % 2 = 0)) == par then (-2 : ℝ) else 2) *
          y (C.verts[i.1]'i.2) * y (C.nextVert i) := by
  intro y
  have hshift : x ⬝ᵥ (signedCycleLaplacian C par *ᵥ x) =
      y ⬝ᵥ (signedCycleLaplacian C par *ᵥ y) := by
    simp only [signedCycleLaplacian, Matrix.sub_mulVec, dotProduct_sub]
    rw [flowLaplacian_quadForm_shift (halfCycleFlow C par) x b,
      flowLaplacian_quadForm_shift (cycleToFlowGraph C) x b]
  rw [hshift]
  have hquad_sub : y ⬝ᵥ (signedCycleLaplacian C par *ᵥ y) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        ((halfCycleFlow C par).w u v - (cycleToFlowGraph C).w u v) * (y u - y v) ^ 2 := by
    simp only [signedCycleLaplacian, Matrix.sub_mulVec, dotProduct_sub, flowLaplacian_quadForm]
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  -- Cross-term simplification using deterministic degree preservation (`halfCycleFlow_deg_eq`).
  have hdeg_zero : ∑ u : V, ((halfCycleFlow C par).deg u - (cycleToFlowGraph C).deg u) * y u ^ 2 =
      0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [halfCycleFlow_deg_eq C heven par u]; ring
  have hcross : y ⬝ᵥ (signedCycleLaplacian C par *ᵥ y) =
      - ∑ u : V, ∑ v : V,
        ((halfCycleFlow C par).w u v - (cycleToFlowGraph C).w u v) * (y u * y v) := by
    rw [hquad_sub]
    have h1 : ∑ u : V, ∑ v : V,
        ((halfCycleFlow C par).w u v - (cycleToFlowGraph C).w u v) * (y u - y v) ^ 2 =
        (∑ u : V, ∑ v : V,
          ((halfCycleFlow C par).w u v - (cycleToFlowGraph C).w u v) * y u ^ 2) +
        (∑ u : V, ∑ v : V,
          ((halfCycleFlow C par).w u v - (cycleToFlowGraph C).w u v) * y v ^ 2) -
        2 * ∑ u : V, ∑ v : V,
          ((halfCycleFlow C par).w u v - (cycleToFlowGraph C).w u v) * (y u * y v) := by
      have hexp : ∀ u v : V,
          ((halfCycleFlow C par).w u v - (cycleToFlowGraph C).w u v) * (y u - y v) ^ 2 =
            ((halfCycleFlow C par).w u v - (cycleToFlowGraph C).w u v) * y u ^ 2 +
            ((halfCycleFlow C par).w u v - (cycleToFlowGraph C).w u v) * y v ^ 2 -
            2 * (((halfCycleFlow C par).w u v - (cycleToFlowGraph C).w u v) * (y u * y v)) :=
        fun u v => by ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hterm1 : (∑ u : V, ∑ v : V,
        ((halfCycleFlow C par).w u v - (cycleToFlowGraph C).w u v) * y u ^ 2) = 0 := by
      have hfac : ∀ u : V, (∑ v : V,
          ((halfCycleFlow C par).w u v - (cycleToFlowGraph C).w u v) * y u ^ 2) =
          ((halfCycleFlow C par).deg u - (cycleToFlowGraph C).deg u) * y u ^ 2 := by
        intro u
        simp_rw [← Finset.sum_mul, Finset.sum_sub_distrib]
        rfl
      simp_rw [hfac, hdeg_zero]
    have hterm2 : (∑ u : V, ∑ v : V,
        ((halfCycleFlow C par).w u v - (cycleToFlowGraph C).w u v) * y v ^ 2) = 0 := by
      rw [Finset.sum_comm]
      have hsym : ∀ v u : V,
          ((halfCycleFlow C par).w u v - (cycleToFlowGraph C).w u v) * y v ^ 2 =
          ((halfCycleFlow C par).w v u - (cycleToFlowGraph C).w v u) * y v ^ 2 := by
        intro v u; rw [(halfCycleFlow C par).w_symm u v, (cycleToFlowGraph C).w_symm u v]
      simp_rw [hsym]
      have hfac : ∀ v : V, (∑ u : V,
          ((halfCycleFlow C par).w v u - (cycleToFlowGraph C).w v u) * y v ^ 2) =
          ((halfCycleFlow C par).deg v - (cycleToFlowGraph C).deg v) * y v ^ 2 := by
        intro v
        simp_rw [← Finset.sum_mul, Finset.sum_sub_distrib]
        rfl
      simp_rw [hfac, hdeg_zero]
    rw [h1, hterm1, hterm2]
    ring
  rw [hcross]
  have hw_eq : ∀ u v : V,
      (halfCycleFlow C par).w u v - (cycleToFlowGraph C).w u v =
        ∑ i : Fin C.verts.length,
          (if (u = C.verts[i.1]'i.2 ∧ v = C.nextVert i) ∨
              (u = C.nextVert i ∧ v = C.verts[i.1]'i.2)
           then (if (decide (i.1 % 2 = 0)) == par then (1 : ℝ) else -1) else 0) := by
    intro u v
    have hne : ∀ i : Fin C.verts.length, C.verts[i.1]'i.2 ≠ C.nextVert i := by
      intro i h
      have hidx := C.nodup.get_inj_iff.mp h
      have hval := congrArg Fin.val hidx
      dsimp only [GraphCycle.nextIdx] at hval
      have hlen := C.len_ge
      by_cases hlt : i.1 + 1 < C.verts.length
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · have heq : i.1 + 1 = C.verts.length := by omega
        rw [heq, Nat.mod_self] at hval; omega
    have hmatch : ∀ i : Fin C.verts.length,
        ((u = C.verts[i.1]'i.2 ∧ v = C.nextVert i) ∨
         (u = C.nextVert i ∧ v = C.verts[i.1]'i.2)) ↔ s(u, v) = C.edgeAt i := by
      intro i
      rw [GraphCycle.edgeAt, Sym2.eq_iff]
    by_cases huv_C : s(u, v) ∈ C.edges
    · rcases Finset.mem_image.mp huv_C with ⟨i₀, _, hi₀⟩
      rw [Finset.sum_eq_single i₀]
      · have hi₀_eq : (u = C.verts[i₀.1]'i₀.2 ∧ v = C.nextVert i₀) ∨
            (u = C.nextVert i₀ ∧ v = C.verts[i₀.1]'i₀.2) := (hmatch i₀).mpr hi₀.symm
        simp only [hi₀_eq, ↓reduceIte, halfCycleFlow, cycleToFlowGraph, huv_C]
        have hin : s(u, v) ∈ cycleHalfEdges C par ↔ (decide (i₀.1 % 2 = 0)) == par := by
          simp only [cycleHalfEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, hj, hj_eq⟩
            have : j = i₀ := C.edgeAt_injective (hj_eq.trans hi₀.symm)
            rwa [← this]
          · intro hp; exact ⟨i₀, hp, hi₀⟩
        by_cases hp : (decide (i₀.1 % 2 = 0)) == par
        · simp [hin.mpr hp, hp]; norm_num
        · have hnot : s(u, v) ∉ cycleHalfEdges C par := fun h => hp (hin.mp h)
          simp [hnot, hp]
      · intro i _ hne_i
        have hnot : s(u, v) ≠ C.edgeAt i :=
          fun h => hne_i (C.edgeAt_injective (h.symm.trans hi₀.symm))
        simp [(hmatch i).not.mpr hnot]
      · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
    · have hnot_half : s(u, v) ∉ cycleHalfEdges C par :=
        fun h => huv_C (cycleHalfEdges_subset C par h)
      simp only [halfCycleFlow, cycleToFlowGraph, huv_C, hnot_half, ↓reduceIte, sub_zero]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : s(u, v) ≠ C.edgeAt i :=
        fun h => huv_C (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      simp [(hmatch i).not.mpr hnot]
  simp_rw [hw_eq, Finset.sum_mul]
  have hinner_comm : ∀ u : V,
      (∑ v : V, ∑ i : Fin C.verts.length,
        (if (u = C.verts[i.1]'i.2 ∧ v = C.nextVert i) ∨
            (u = C.nextVert i ∧ v = C.verts[i.1]'i.2)
         then (if (decide (i.1 % 2 = 0)) == par then (1 : ℝ) else -1) else 0) *
          (y u * y v)) =
      ∑ i : Fin C.verts.length, ∑ v : V,
        (if (u = C.verts[i.1]'i.2 ∧ v = C.nextVert i) ∨
            (u = C.nextVert i ∧ v = C.verts[i.1]'i.2)
         then (if (decide (i.1 % 2 = 0)) == par then (1 : ℝ) else -1) else 0) *
          (y u * y v) := fun u => Finset.sum_comm
  simp_rw [hinner_comm]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hne : C.verts[i.1]'i.2 ≠ C.nextVert i := by
    intro h
    have hidx := C.nodup.get_inj_iff.mp h
    have hval := congrArg Fin.val hidx
    dsimp only [GraphCycle.nextIdx] at hval
    have hlen := C.len_ge
    by_cases hlt : i.1 + 1 < C.verts.length
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have heq : i.1 + 1 = C.verts.length := by omega
      rw [heq, Nat.mod_self] at hval; omega
  have hdouble : (∑ u : V, ∑ v : V,
      (if (u = C.verts[i.1]'i.2 ∧ v = C.nextVert i) ∨
          (u = C.nextVert i ∧ v = C.verts[i.1]'i.2)
       then (if (decide (i.1 % 2 = 0)) == par then (1 : ℝ) else -1) else 0) *
        (y u * y v)) =
      2 * (if (decide (i.1 % 2 = 0)) == par then (1 : ℝ) else -1) *
        (y (C.verts[i.1]'i.2) * y (C.nextVert i)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (C.verts[i.1]'i.2))]
    rw [← Finset.add_sum_erase (Finset.univ.erase _) _
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ (C.nextVert i)⟩)]
    have hzero_u : ∀ u ∈ (Finset.univ.erase (C.verts[i.1]'i.2)).erase (C.nextVert i),
        ∑ v : V, (if (u = C.verts[i.1]'i.2 ∧ v = C.nextVert i) ∨
            (u = C.nextVert i ∧ v = C.verts[i.1]'i.2)
         then (if (decide (i.1 % 2 = 0)) == par then (1 : ℝ) else -1) else 0) *
          (y u * y v) = 0 := by
      intro u hu
      rw [Finset.mem_erase, Finset.mem_erase] at hu
      refine Finset.sum_eq_zero fun v _ => ?_
      simp [hu.2.1, hu.1]
    rw [Finset.sum_eq_zero hzero_u, add_zero]
    have hsum1 : (∑ v : V,
        (if (C.verts[i.1]'i.2 = C.verts[i.1]'i.2 ∧ v = C.nextVert i) ∨
            (C.verts[i.1]'i.2 = C.nextVert i ∧ v = C.verts[i.1]'i.2)
         then (if (decide (i.1 % 2 = 0)) == par then (1 : ℝ) else -1) else 0) *
          (y (C.verts[i.1]'i.2) * y v)) =
        (if (decide (i.1 % 2 = 0)) == par then (1 : ℝ) else -1) *
          (y (C.verts[i.1]'i.2) * y (C.nextVert i)) := by
      rw [Finset.sum_eq_single (C.nextVert i)]
      · simp [hne]
      · intro v _ hvn
        simp [hvn, hne]
      · intro hn; exact absurd (Finset.mem_univ (C.nextVert i)) hn
    have hsum2 : (∑ v : V,
        (if (C.nextVert i = C.verts[i.1]'i.2 ∧ v = C.nextVert i) ∨
            (C.nextVert i = C.nextVert i ∧ v = C.verts[i.1]'i.2)
         then (if (decide (i.1 % 2 = 0)) == par then (1 : ℝ) else -1) else 0) *
          (y (C.nextVert i) * y v)) =
        (if (decide (i.1 % 2 = 0)) == par then (1 : ℝ) else -1) *
          (y (C.verts[i.1]'i.2) * y (C.nextVert i)) := by
      rw [Finset.sum_eq_single (C.verts[i.1]'i.2)]
      · simp [hne.symm]
        rw [mul_comm (y (C.nextVert i)) (y (C.verts[i.1]'i.2))]
      · intro v _ hvc
        simp [hvc, hne.symm]
      · intro hn; exact absurd (Finset.mem_univ (C.verts[i.1]'i.2)) hn
    rw [hsum1, hsum2]
    ring
  rw [hdouble]
  split_ifs <;> ring

/-- **Centered Energy Cancellation (`CGPSSW '23`, Lemma 6.2, First Bound):**
For every even simple cycle `C`, parity `par`, vector `x : V → ℝ`, and shift `b : ℝ`,
`|xᵀ (L_{\tilde{C}} - L_C) x| ≤ 2 * ∑ u ∈ C.verts.toFinset, (x u - b)^2`. -/
theorem signedCycleQuad_abs_le {V : Type*} [Fintype V] [DecidableEq V]
    (C : GraphCycle V) (heven : Even C.len) (par : Bool) (x : V → ℝ) (b : ℝ) :
    |x ⬝ᵥ (signedCycleLaplacian C par *ᵥ x)| ≤
      2 * ∑ u ∈ C.verts.toFinset, (x u - b) ^ 2 := by
  let y : V → ℝ := fun u => x u - b
  rw [signedCycleQuad_eq_sum_edges C heven par x b]
  have htri : |∑ i : Fin C.verts.length,
        (if (decide (i.1 % 2 = 0)) == par then (-2 : ℝ) else 2) *
          y (C.verts[i.1]'i.2) * y (C.nextVert i)| ≤
      ∑ i : Fin C.verts.length, (y (C.verts[i.1]'i.2) ^ 2 + y (C.nextVert i) ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have h2 : |(if (decide (i.1 % 2 = 0)) == par then (-2 : ℝ) else 2) *
        y (C.verts[i.1]'i.2) * y (C.nextVert i)| =
        2 * |y (C.verts[i.1]'i.2) * y (C.nextVert i)| := by
      rw [mul_assoc, abs_mul]
      congr 1
      split_ifs <;> norm_num
    rw [h2, abs_mul]
    nlinarith [sq_nonneg (|y (C.verts[i.1]'i.2)| - |y (C.nextVert i)|),
      sq_abs (y (C.verts[i.1]'i.2)), sq_abs (y (C.nextVert i))]
  have hbij1 : ∑ i : Fin C.verts.length, y (C.verts[i.1]'i.2) ^ 2 =
      ∑ u ∈ C.verts.toFinset, y u ^ 2 := by
    symm
    refine Finset.sum_bij (fun u hu =>
      Classical.choose (List.mem_iff_get.mp (List.mem_toFinset.mp hu))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 : C.verts.get (Classical.choose (List.mem_iff_get.mp (List.mem_toFinset.mp hu₁))) =
          u₁ := Classical.choose_spec (List.mem_iff_get.mp (List.mem_toFinset.mp hu₁))
      have h2 : C.verts.get (Classical.choose (List.mem_iff_get.mp (List.mem_toFinset.mp hu₂))) =
          u₂ := Classical.choose_spec (List.mem_iff_get.mp (List.mem_toFinset.mp hu₂))
      rw [← h1, ← h2, heq]
    · intro i _
      have hi_mem : C.verts[i.1]'i.2 ∈ C.verts.toFinset :=
        List.mem_toFinset.mpr (List.getElem_mem _)
      refine ⟨C.verts[i.1]'i.2, hi_mem, ?_⟩
      have hspec : C.verts.get
          (Classical.choose (List.mem_iff_get.mp (List.mem_toFinset.mp hi_mem))) =
          C.verts[i.1]'i.2 :=
        Classical.choose_spec (List.mem_iff_get.mp (List.mem_toFinset.mp hi_mem))
      exact C.nodup.get_inj_iff.mp hspec
    · intro u hu
      have hspec : C.verts.get
          (Classical.choose (List.mem_iff_get.mp (List.mem_toFinset.mp hu))) = u :=
        Classical.choose_spec (List.mem_iff_get.mp (List.mem_toFinset.mp hu))
      have hval : C.verts[(Classical.choose (List.mem_iff_get.mp (List.mem_toFinset.mp hu))).1]'
          (Classical.choose (List.mem_iff_get.mp (List.mem_toFinset.mp hu))).2 = u := hspec
      rw [hval]
  have hbij2 : ∑ i : Fin C.verts.length, y (C.nextVert i) ^ 2 =
      ∑ i : Fin C.verts.length, y (C.verts[i.1]'i.2) ^ 2 := by
    let eNext : Fin C.verts.length ≃ Fin C.verts.length :=
      { toFun := C.nextIdx
        invFun := fun j => ⟨(j.1 + C.verts.length - 1) % C.verts.length,
          Nat.mod_lt _ (by have := C.len_ge; omega)⟩
        left_inv := fun i => by
          ext
          dsimp only [GraphCycle.nextIdx]
          have hlen := C.len_ge
          by_cases hlt : i.1 + 1 < C.verts.length
          · rw [Nat.mod_eq_of_lt hlt]
            by_cases hi0 : i.1 + 1 = 0
            · omega
            · have h1 : (i.1 + 1) + C.verts.length - 1 = i.1 + C.verts.length * 1 := by omega
              rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : i.1 < C.verts.length)]
          · have heq : i.1 + 1 = C.verts.length := by omega
            rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
            omega
        right_inv := fun j => by
          ext
          dsimp only [GraphCycle.nextIdx]
          have hlen := C.len_ge
          rw [Nat.add_mod, Nat.mod_mod]
          by_cases hj0 : j.1 = 0
          · rw [hj0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : C.verts.length - 1 < C.verts.length),
              Nat.mod_eq_of_lt (by omega : 1 < C.verts.length),
              Nat.sub_add_cancel (by omega : 1 ≤ C.verts.length), Nat.mod_self]
          · have h1 : j.1 + C.verts.length - 1 = (j.1 - 1) + C.verts.length * 1 := by omega
            rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : j.1 - 1 < C.verts.length),
              Nat.mod_eq_of_lt (by omega : 1 < C.verts.length),
              Nat.sub_add_cancel (by omega : 1 ≤ j.1), Nat.mod_eq_of_lt j.2] }
    exact Fintype.sum_equiv eNext (fun i => y (C.nextVert i) ^ 2)
      (fun j => y (C.verts[j.1]'j.2) ^ 2) fun i => rfl
  rw [Finset.sum_add_distrib, hbij2, hbij1] at htri
  linarith

/-- **Sum-of-Squares Simple-Graph Cycle Variance Bound (`CGPSSW '23`, Lemma 6.2, Variance Bound):**
Given a list of pairwise edge-disjoint even simple cycles `cycles` inside a subset `Vbig : Finset V`,
each of length at most `L`, and any shift `b : ℝ`, the sum of squared perturbations obeys:
`∑ C ∈ cycles, (xᵀ (signedCycleLaplacian C (par C)) x)^2 ≤ 4 * L * (∑ u ∈ Vbig, (x u - b)^2)^2`. -/
theorem sum_cycleQuad_sq_le {V : Type*} [Fintype V] [DecidableEq V]
    (cycles : List (GraphCycle V)) (Vbig : Finset V) (L : ℕ)
    (heven : ∀ C ∈ cycles, Even C.len)
    (hlen : ∀ C ∈ cycles, C.len ≤ L)
    (hsub : ∀ C ∈ cycles, C.verts.toFinset ⊆ Vbig)
    (hdisj : cycles.Pairwise fun C₁ C₂ => Disjoint C₁.edges C₂.edges)
    (par : GraphCycle V → Bool) (x : V → ℝ) (b : ℝ) :
    (cycles.map fun C => (x ⬝ᵥ (signedCycleLaplacian C (par C) *ᵥ x)) ^ 2).sum ≤
      4 * (L : ℝ) * (∑ u ∈ Vbig, (x u - b) ^ 2) ^ 2 := by
  let y : V → ℝ := fun u => x u - b
  have hsingle : ∀ C ∈ cycles,
      (x ⬝ᵥ (signedCycleLaplacian C (par C) *ᵥ x)) ^ 2 ≤
        4 * (L : ℝ) * ∑ i : Fin C.verts.length,
          y (C.verts[i.1]'i.2) ^ 2 * y (C.nextVert i) ^ 2 := by
    intro C hC
    rw [signedCycleQuad_eq_sum_edges C (heven C hC) (par C) x b]
    have hcs := sq_sum_le_card_mul_sum_sq_aux (Finset.univ : Finset (Fin C.verts.length))
      (fun i => (if (decide (i.1 % 2 = 0)) == par C then (-2 : ℝ) else 2) *
        y (C.verts[i.1]'i.2) * y (C.nextVert i))
    rw [Finset.card_univ, Fintype.card_fin] at hcs
    have hterm : ∀ i : Fin C.verts.length,
        ((if (decide (i.1 % 2 = 0)) == par C then (-2 : ℝ) else 2) *
          y (C.verts[i.1]'i.2) * y (C.nextVert i)) ^ 2 =
        4 * (y (C.verts[i.1]'i.2) ^ 2 * y (C.nextVert i) ^ 2) := by
      intro i
      split_ifs <;> ring
    simp_rw [hterm, ← Finset.mul_sum] at hcs
    have hlenR : (C.verts.length : ℝ) ≤ (L : ℝ) := by exact_mod_cast hlen C hC
    have hnonneg : 0 ≤ ∑ i : Fin C.verts.length, y (C.verts[i.1]'i.2) ^ 2 * y (C.nextVert i) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    calc (∑ i : Fin C.verts.length, _) ^ 2
        ≤ (C.verts.length : ℝ) * (4 * ∑ i : Fin C.verts.length,
            y (C.verts[i.1]'i.2) ^ 2 * y (C.nextVert i) ^ 2) := hcs
      _ = 4 * (C.verts.length : ℝ) * ∑ i : Fin C.verts.length,
            y (C.verts[i.1]'i.2) ^ 2 * y (C.nextVert i) ^ 2 := by ring
      _ ≤ 4 * (L : ℝ) * ∑ i : Fin C.verts.length,
            y (C.verts[i.1]'i.2) ^ 2 * y (C.nextVert i) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlenR (by norm_num)) hnonneg
  -- Bound the sum of squared edge potentials by `(∑_{u ∈ Vbig} y_u^2)^2` via `Sym2` injection.
  let edgePot : Sym2 V → ℝ := Sym2.lift ⟨fun u v => y u ^ 2 * y v ^ 2, fun u v => mul_comm _ _⟩
  have hedgePot_nonneg : ∀ e : Sym2 V, 0 ≤ edgePot e := by
    intro e
    induction e using Sym2.ind with
    | _ u v => exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hcycle_pot : ∀ C ∈ cycles,
      (∑ i : Fin C.verts.length, y (C.verts[i.1]'i.2) ^ 2 * y (C.nextVert i) ^ 2) =
        ∑ e ∈ C.edges, edgePot e := by
    intro C _
    unfold GraphCycle.edges
    rw [Finset.sum_image (fun a _ b _ h => C.edgeAt_injective h)]
    refine Finset.sum_congr rfl fun i _ => rfl
  have hsum_disj : ∀ (cs : List (GraphCycle V)),
      (∀ C ∈ cs, C.verts.toFinset ⊆ Vbig) →
      cs.Pairwise (fun C₁ C₂ => Disjoint C₁.edges C₂.edges) →
      (cs.map fun C => ∑ e ∈ C.edges, edgePot e).sum =
        ∑ e ∈ disjointEdgesUnion (cs.map GraphCycle.edges), edgePot e := by
    intro cs hcs_sub hpd
    induction cs with
    | nil => simp [disjointEdgesUnion]
    | cons C rest ih =>
        rcases List.pairwise_cons.mp hpd with ⟨hhead, htail⟩
        have hdisj_union : Disjoint C.edges (disjointEdgesUnion (rest.map GraphCycle.edges)) := by
          rw [Finset.disjoint_left]
          intro e heC heU
          have hloop : ∀ (rs : List (GraphCycle V)), (∀ D ∈ rs, Disjoint C.edges D.edges) →
              e ∈ disjointEdgesUnion (rs.map GraphCycle.edges) → False := by
            intro rs hrs hm
            induction rs with
            | nil => simp [disjointEdgesUnion] at hm
            | cons D ds ihd =>
                simp only [List.map_cons, disjointEdgesUnion, Finset.mem_union] at hm
                rcases hm with hD | hds
                · exact Finset.disjoint_left.mp (hrs D (by simp)) heC hD
                · exact ihd (fun D' hD' => hrs D' (by simp [hD'])) hds
          exact hloop rest hhead heU
        simp only [List.map_cons, List.sum_cons, disjointEdgesUnion]
        rw [Finset.sum_union hdisj_union,
          ih (fun D hD => hcs_sub D (by simp [hD])) htail]
  have hunion_sub : disjointEdgesUnion (cycles.map GraphCycle.edges) ⊆
      (Vbig ×ˢ Vbig).image (fun p => s(p.1, p.2)) := by
    intro e he
    have hloop : ∀ (cs : List (GraphCycle V)),
        (∀ C ∈ cs, C.verts.toFinset ⊆ Vbig) →
        e ∈ disjointEdgesUnion (cs.map GraphCycle.edges) →
        e ∈ (Vbig ×ˢ Vbig).image (fun p => s(p.1, p.2)) := by
      intro cs hcs hm
      induction cs with
      | nil => simp [disjointEdgesUnion] at hm
      | cons C rest ih =>
          simp only [List.map_cons, disjointEdgesUnion, Finset.mem_union] at hm
          rcases hm with hC | hrest
          · rcases Finset.mem_image.mp hC with ⟨i, _, rfl⟩
            refine Finset.mem_image.mpr ⟨(C.verts[i.1]'i.2, C.nextVert i), ?_, rfl⟩
            exact Finset.mem_product.mpr ⟨hcs C (by simp) (List.mem_toFinset.mpr (List.getElem_mem _)),
              hcs C (by simp) (List.mem_toFinset.mpr (List.getElem_mem _))⟩
          · exact ih (fun D hD => hcs D (by simp [hD])) hrest
    exact hloop cycles hsub he
  have himg_le : ∑ e ∈ (Vbig ×ˢ Vbig).image (fun p : V × V => s(p.1, p.2)), edgePot e ≤
      (∑ u ∈ Vbig, y u ^ 2) ^ 2 := by
    have hfib : ∀ (S : Finset (V × V)),
        ∑ e ∈ S.image (fun p : V × V => s(p.1, p.2)), edgePot e ≤
          ∑ p ∈ S, edgePot s(p.1, p.2) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
          rw [Finset.image_insert, Finset.sum_insert ha]
          by_cases him : s(a.1, a.2) ∈ S.image (fun p : V × V => s(p.1, p.2))
          · rw [Finset.insert_eq_of_mem him]
            linarith [hedgePot_nonneg s(a.1, a.2)]
          · rw [Finset.sum_insert him]
            exact add_le_add_right ih _
    calc ∑ e ∈ (Vbig ×ˢ Vbig).image (fun p : V × V => s(p.1, p.2)), edgePot e
        ≤ ∑ p ∈ Vbig ×ˢ Vbig, edgePot s(p.1, p.2) := hfib _
      _ = ∑ u ∈ Vbig, ∑ v ∈ Vbig, y u ^ 2 * y v ^ 2 := by
            rw [Finset.sum_product]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => rfl
      _ = (∑ u ∈ Vbig, y u ^ 2) ^ 2 := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
  have hsum_single : (cycles.map fun C => (x ⬝ᵥ (signedCycleLaplacian C (par C) *ᵥ x)) ^ 2).sum ≤
      4 * (L : ℝ) * (cycles.map fun C => ∑ e ∈ C.edges, edgePot e).sum := by
    clear hsum_disj hunion_sub
    induction cycles with
    | nil => simp
    | cons C rest ih =>
        simp only [List.map_cons, List.sum_cons] at hsingle ⊢
        have h1 := hsingle C (by simp)
        rw [hcycle_pot C (by simp)] at h1
        have h2 := ih (fun D hD => heven D (by simp [hD])) (fun D hD => hlen D (by simp [hD]))
          (fun D hD => hsub D (by simp [hD])) (List.pairwise_cons.mp hdisj).2
          (fun D hD => hsingle D (by simp [hD])) (fun D hD => hcycle_pot D (by simp [hD]))
        linarith
  have hpot_total : (cycles.map fun C => ∑ e ∈ C.edges, edgePot e).sum ≤
      (∑ u ∈ Vbig, y u ^ 2) ^ 2 := by
    rw [hsum_disj cycles hsub hdisj]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hunion_sub
      (fun e _ _ => hedgePot_nonneg e)).trans himg_le
  exact hsum_single.trans (mul_le_mul_of_nonneg_left hpot_total (by positivity))

/-- Sub-Gaussian moment bound for hyperbolic cosine: `Real.cosh t ≤ Real.exp (t ^ 2 / 2)`. -/
theorem cosh_le_exp_half_sq (t : ℝ) : Real.cosh t ≤ Real.exp (t ^ 2 / 2) := by
  suffices hnonneg : ∀ u : ℝ, 0 ≤ u → Real.cosh u ≤ Real.exp (u ^ 2 / 2) by
    rcases le_total 0 t with ht | ht
    · exact hnonneg t ht
    · have := hnonneg (-t) (by linarith)
      rwa [Real.cosh_neg, neg_sq] at this
  intro u hu
  have hexp_neg_d : ∀ x : ℝ, HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-x)) x := by
    intro x
    have hneg : HasDerivAt (fun s : ℝ => -s) (-1) x := (hasDerivAt_id x).neg
    exact hneg.exp.congr_deriv (by ring)
  have hcosh_d : ∀ x : ℝ, HasDerivAt Real.cosh (Real.sinh x) x := by
    intro x
    have hc : Real.cosh = fun s => (Real.exp s + Real.exp (-s)) / 2 := funext Real.cosh_eq
    rw [hc, Real.sinh_eq]
    exact (((Real.hasDerivAt_exp x).add (hexp_neg_d x)).div_const 2).congr_deriv (by ring)
  have hsinh_d : ∀ x : ℝ, HasDerivAt Real.sinh (Real.cosh x) x := by
    intro x
    have hs : Real.sinh = fun s => (Real.exp s - Real.exp (-s)) / 2 := funext Real.sinh_eq
    rw [hs, Real.cosh_eq]
    exact (((Real.hasDerivAt_exp x).sub (hexp_neg_d x)).div_const 2).congr_deriv (by ring)
  have hsinh_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.sinh x := by
    intro x hx
    rw [Real.sinh_eq]
    have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : 1 ≤ Real.exp x := Real.one_le_exp hx
    linarith
  let f : ℝ → ℝ := fun x => x * Real.cosh x - Real.sinh x
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ fun x hx => ?_
    · exact (continuous_id.mul Real.continuous_cosh |>.sub Real.continuous_sinh).continuousOn
    · exact fun x _ => (((hasDerivAt_id x).mul (hcosh_d x)).sub (hsinh_d x)).differentiableAt.differentiableWithinAt
    · have hd : HasDerivAt f (x * Real.sinh x) x :=
        (((hasDerivAt_id x).mul (hcosh_d x)).sub (hsinh_d x)).congr_deriv (by dsimp; ring)
      rw [hd.deriv]
      rw [interior_Ici] at hx
      exact mul_nonneg (le_of_lt hx) (hsinh_nonneg x (le_of_lt hx))
  have hf_nn : ∀ x : ℝ, 0 ≤ x → Real.sinh x ≤ x * Real.cosh x := by
    intro x hx
    have h0 := hf_mono (Set.mem_Ici.mpr le_rfl) hx hx
    simp only [f, zero_mul, Real.sinh_zero, sub_self] at h0
    linarith
  let g : ℝ → ℝ := fun x => Real.exp (-(x ^ 2 / 2)) * Real.cosh x
  have hg_d : ∀ x : ℝ, HasDerivAt g (Real.exp (-(x ^ 2 / 2)) * (Real.sinh x - x * Real.cosh x)) x := by
    intro x
    have harg : HasDerivAt (fun s : ℝ => -(s ^ 2 / 2)) (-x) x :=
      ((hasDerivAt_pow 2 x).div_const 2).neg.congr_deriv (by ring)
    exact (harg.exp.mul (hcosh_d x)).congr_deriv (by ring)
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ fun x hx => ?_
    · exact ((Real.continuous_exp.comp
        ((continuous_pow 2 |>.div_const 2).neg)).mul Real.continuous_cosh).continuousOn
    · exact fun x _ => (hg_d x).differentiableAt.differentiableWithinAt
    · rw [(hg_d x).deriv]
      rw [interior_Ici] at hx
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
        (sub_nonpos.mpr (hf_nn x (le_of_lt hx)))
  have hgu := hg_anti (Set.mem_Ici.mpr le_rfl) hu hu
  simp only [g, zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero,
    Real.cosh_zero, mul_one] at hgu
  have hmul := mul_le_mul_of_nonneg_left hgu (le_of_lt (Real.exp_pos (u ^ 2 / 2)))
  rw [← mul_assoc, ← Real.exp_add] at hmul
  simpa using hmul

/-- Exact Rademacher exponential moment bound over `Fin t → Bool`:
`∑ σ, exp(λ ∑_i s_i(σ) a_i) ≤ 2^t * exp(λ^2 (∑_i a_i^2) / 2)`. -/
theorem rademacher_exp_moment_le {t : ℕ} (a : Fin t → ℝ) (lam : ℝ) :
    (∑ σ : Fin t → Bool,
      Real.exp (lam * ∑ i : Fin t, (if σ i then (1 : ℝ) else -1) * a i)) ≤
      (2 : ℝ) ^ t * Real.exp (lam ^ 2 * (∑ i : Fin t, a i ^ 2) / 2) := by
  have hexp_prod : ∀ σ : Fin t → Bool,
      Real.exp (lam * ∑ i : Fin t, (if σ i then (1 : ℝ) else -1) * a i) =
        ∏ i : Fin t, Real.exp (lam * (if σ i then (1 : ℝ) else -1) * a i) := by
    intro σ
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    ring_nf
  simp_rw [hexp_prod]
  rw [← Fintype.prod_sum fun (i : Fin t) (b : Bool) =>
    Real.exp (lam * (if b then (1 : ℝ) else -1) * a i)]
  have hpair : ∀ i : Fin t,
      (∑ b : Bool, Real.exp (lam * (if b then (1 : ℝ) else -1) * a i)) =
        2 * Real.cosh (lam * a i) := by
    intro i
    rw [Fintype.sum_bool, Real.cosh_eq]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring_nf
  simp_rw [hpair, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprod_le : ∀ s : Finset (Fin t),
      ∏ i ∈ s, Real.cosh (lam * a i) ≤ ∏ i ∈ s, Real.exp ((lam * a i) ^ 2 / 2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi]
        exact mul_le_mul (cosh_le_exp_half_sq (lam * a i)) ih
          (Finset.prod_nonneg fun _ _ => le_of_lt (Real.cosh_pos _))
          (le_of_lt (Real.exp_pos _))
  have hle : ∏ i : Fin t, Real.cosh (lam * a i) ≤
      ∏ i : Fin t, Real.exp ((lam * a i) ^ 2 / 2) := hprod_le Finset.univ
  refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans ?_
  rw [← Real.exp_sum]
  have hexp_eq : (∑ i : Fin t, (lam * a i) ^ 2 / 2) = lam ^ 2 * (∑ i : Fin t, a i ^ 2) / 2 := by
    simp_rw [← Finset.sum_div, mul_pow, ← Finset.mul_sum]
  rw [hexp_eq]

/-- **Unconditional Finite Rademacher Bernstein / Hoeffding Inequality (`CGPSSW '23`, Lemma 6.3):**
For any finite sequence `a : Fin t → ℝ` bounded by `M ≥ 0` (`∀ i, |a i| ≤ M`) with variance
proxy `V ≥ ∑ i, a i ^ 2` (`V > 0`) and deviation `z ≥ 0`:
`#{σ : Fin t → Bool | z ≤ |∑ i, ±_σ a_i|} ≤ 2 * 2^t * exp(- z^2 / (2 * (V + M * z / 3)))`
(strengthening Bernstein via exact Rademacher sub-Gaussian Chernoff `exp(-z^2 / (2 * V))`). -/
theorem rademacher_bernstein_bound {t : ℕ} (a : Fin t → ℝ) {V M z : ℝ}
    (hV_pos : 0 < V) (hV : ∑ i : Fin t, a i ^ 2 ≤ V) (hM : 0 ≤ M) (hz : 0 ≤ z) :
    let S : (Fin t → Bool) → ℝ := fun σ => ∑ i : Fin t, (if σ i then (1 : ℝ) else -1) * a i
    (((Finset.univ : Finset (Fin t → Bool)).filter fun σ => z ≤ |S σ|).card : ℝ) ≤
      2 * (2 : ℝ) ^ t * Real.exp (- z ^ 2 / (2 * (V + M * z / 3))) := by
  intro S
  let lam : ℝ := z / V
  have hlam : 0 ≤ lam := div_nonneg hz (le_of_lt hV_pos)
  have hone_side : ∀ (c : ℝ), (c = 1 ∨ c = -1) →
      (((Finset.univ : Finset (Fin t → Bool)).filter fun σ => z ≤ c * S σ).card : ℝ) ≤
        (2 : ℝ) ^ t * Real.exp (- z ^ 2 / (2 * V)) := by
    intro c hc
    let bad := (Finset.univ : Finset (Fin t → Bool)).filter fun σ => z ≤ c * S σ
    have hmarkov : (bad.card : ℝ) * Real.exp (lam * z) ≤
        ∑ σ : Fin t → Bool, Real.exp (lam * (c * S σ)) := by
      calc (bad.card : ℝ) * Real.exp (lam * z)
          = ∑ _σ ∈ bad, Real.exp (lam * z) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ σ ∈ bad, Real.exp (lam * (c * S σ)) := by
            refine Finset.sum_le_sum fun σ hσ => Real.exp_le_exp.mpr ?_
            exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hσ).2 hlam
        _ ≤ ∑ σ : Fin t → Bool, Real.exp (lam * (c * S σ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              le_of_lt (Real.exp_pos _)
    have hmgf : (∑ σ : Fin t → Bool, Real.exp (lam * (c * S σ))) ≤
        (2 : ℝ) ^ t * Real.exp (lam ^ 2 * V / 2) := by
      have hca : ∑ σ : Fin t → Bool, Real.exp (lam * (c * S σ)) =
          ∑ σ : Fin t → Bool,
            Real.exp (lam * ∑ i : Fin t, (if σ i then (1 : ℝ) else -1) * (c * a i)) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        congr 2
        simp only [S, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hca]
      refine (rademacher_exp_moment_le (fun i => c * a i) lam).trans ?_
      have hsq_eq : ∑ i : Fin t, (c * a i) ^ 2 = ∑ i : Fin t, a i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases hc with rfl | rfl <;> ring
      rw [hsq_eq]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        have : 0 ≤ lam ^ 2 / 2 := by positivity
        nlinarith)) (by positivity)
    have hcomb := hmarkov.trans hmgf
    have hdiv := (le_div_iff₀ (Real.exp_pos (lam * z))).mpr hcomb
    refine hdiv.trans_eq ?_
    rw [mul_div_assoc, ← Real.exp_sub]
    congr 2
    have hVne : V ≠ 0 := ne_of_gt hV_pos
    simp only [lam]
    field_simp
    ring
  have hsub : (Finset.univ : Finset (Fin t → Bool)).filter (fun σ => z ≤ |S σ|) ⊆
      ((Finset.univ : Finset (Fin t → Bool)).filter fun σ => z ≤ 1 * S σ) ∪
      ((Finset.univ : Finset (Fin t → Bool)).filter fun σ => z ≤ (-1) * S σ) := by
    intro σ hσ
    rw [Finset.mem_filter] at hσ
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases le_abs.mp hσ.2 with hpos | hneg
    · left; exact ⟨Finset.mem_univ _, by linarith⟩
    · right; exact ⟨Finset.mem_univ _, by linarith⟩
  have hcard_le : (((Finset.univ : Finset (Fin t → Bool)).filter fun σ => z ≤ |S σ|).card : ℝ) ≤
      2 * (2 : ℝ) ^ t * Real.exp (- z ^ 2 / (2 * V)) := by
    have hnat := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hreal : (((Finset.univ : Finset (Fin t → Bool)).filter fun σ => z ≤ |S σ|).card : ℝ) ≤
        (((Finset.univ : Finset (Fin t → Bool)).filter fun σ => z ≤ 1 * S σ).card : ℝ) +
        (((Finset.univ : Finset (Fin t → Bool)).filter fun σ => z ≤ (-1) * S σ).card : ℝ) := by
      exact_mod_cast hnat
    linarith [hone_side 1 (Or.inl rfl), hone_side (-1) (Or.inr rfl)]
  refine hcard_le.trans ?_
  have hexp_mono : Real.exp (- z ^ 2 / (2 * V)) ≤
      Real.exp (- z ^ 2 / (2 * (V + M * z / 3))) := by
    refine Real.exp_le_exp.mpr ?_
    have hden1 : 0 < 2 * V := by positivity
    have hden2 : 0 < 2 * (V + M * z / 3) := by
      have : 0 ≤ M * z / 3 := by positivity
      linarith
    have hden_le : 2 * V ≤ 2 * (V + M * z / 3) := by
      have : 0 ≤ M * z / 3 := by positivity
      linarith
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg z) hden1 hden_le
  exact mul_le_mul_of_nonneg_left hexp_mono (by positivity)

end CenteredEnergyAndBernstein

/-! ## Section 4: Exact `C_6 ⊂ K_{3,3}` zero-variance witness & `Theorems 3.3 / 3.4` interfaces -/

section ConcreteWitnessAndAlgorithmInterfaces

/-- Residual matching graph `K_{3,3} \ C_6` (`3` complementary edges in `K_{3,3}`). -/
def k33ResidualFlow : FlowGraph (Fin 6) where
  w := fun u v => if s(u, v) ∈ k33Graph.edgeFinset \ k33C6.edges then 1 else 0
  w_symm := fun u v => by simp [Sym2.eq_swap]
  w_nonneg := fun u v => by split_ifs <;> norm_num
  w_self := fun u => by simp

/-- Correlated `K_{3,3}` degree-preserving sample graph: keeps `K_{3,3} \ C_6` and doubles the
`par`-parity half of `C_6 = [0, 3, 1, 4, 2, 5]`. -/
def k33SampleFlow (par : Bool) : FlowGraph (Fin 6) :=
  k33ResidualFlow.add (halfCycleFlow k33C6 par)

/-- Exact finite witness certifying that cycle-correlated sampling on `C_6 ⊂ K_{3,3}`:
1. Deterministically preserves `deg = 3` at every vertex `v : Fin 6` for both `par ∈ {true, false}`;
2. Achieves **zero variance** (`Var_cyc = 0`) on every vertex basis vector `χ_u` (`u : Fin 6`) and
   on the bipartition cut indicator `χ_L` (`L = {0, 1, 2}`), where `χ_Lᵀ L x = 9`;
3. Strictly improves upon independent edge sampling of `C_6` (`Var_indep = 2` at vertex `0` and
   `Var_indep = 6` across cut `L`). -/
theorem k33_c6_zero_variance_witness :
    (∀ par : Bool, ∀ v : Fin 6,
      (k33SampleFlow par).deg v = 3 ∧
        (simpleGraphToFlowGraph k33Graph).deg v = 3) ∧
    (∀ par : Bool, ∀ u : Fin 6,
      indicatorVec ({u} : Finset (Fin 6)) ⬝ᵥ
        (flowLaplacian (k33SampleFlow par) *ᵥ indicatorVec ({u} : Finset (Fin 6))) = 3) ∧
    (∀ par : Bool,
      indicatorVec ({0, 1, 2} : Finset (Fin 6)) ⬝ᵥ
        (flowLaplacian (k33SampleFlow par) *ᵥ indicatorVec ({0, 1, 2} : Finset (Fin 6))) = 9) ∧
    (∀ par : Bool, ∀ x : Fin 6 → ℝ, |x ⬝ᵥ (signedCycleLaplacian k33C6 par *ᵥ x)| ≤
      2 * ∑ u ∈ k33C6.verts.toFinset, (x u) ^ 2) := by
  have hev : Even k33C6.len := ⟨3, rfl⟩
  have hC6_in : k33C6.InGraph k33Graph := k33_cycle_decomp_witness.1
  have hC6_sub : k33C6.edges ⊆ k33Graph.edgeFinset :=
    GraphCycle.edges_subset_edgeFinset hC6_in
  have hpart_w : ∀ u v : Fin 6,
      (k33ResidualFlow.add (cycleToFlowGraph k33C6)).w u v =
        (simpleGraphToFlowGraph k33Graph).w u v := by
    intro u v
    simp only [FlowGraph.add, k33ResidualFlow, cycleToFlowGraph, simpleGraphToFlowGraph,
      Finset.mem_sdiff, SimpleGraph.mem_edgeFinset]
    by_cases hadj : k33Graph.Adj u v
    · by_cases hc6 : s(u, v) ∈ k33C6.edges <;> simp [hadj, hc6]
    · have hnotc6 : s(u, v) ∉ k33C6.edges := fun h => hadj (k33Graph.mem_edgeFinset.mp (hC6_sub h))
      simp [hadj, hnotc6]
  have hdeg3 : ∀ v : Fin 6, (simpleGraphToFlowGraph k33Graph).deg v = 3 := by
    intro v
    rw [FlowGraph.deg, Fin.sum_univ_six]
    fin_cases v <;> norm_num [simpleGraphToFlowGraph, k33Graph]
  have hdeg_s : ∀ par : Bool, ∀ v : Fin 6, (k33SampleFlow par).deg v = 3 := by
    intro par v
    rw [k33SampleFlow, FlowGraph.deg_add, halfCycleFlow_deg_eq k33C6 hev par v]
    have hadd_deg : k33ResidualFlow.deg v + (cycleToFlowGraph k33C6).deg v =
        (simpleGraphToFlowGraph k33Graph).deg v := by
      rw [← FlowGraph.deg_add]
      unfold FlowGraph.deg
      exact Finset.sum_congr rfl fun w _ => hpart_w v w
    rw [hadd_deg, hdeg3 v]
  refine ⟨fun par v => ⟨hdeg_s par v, hdeg3 v⟩, ?_, ?_, ?_⟩
  · intro par u
    have hcut_u : (k33SampleFlow par).boundary ({u} : Finset (Fin 6)) = (k33SampleFlow par).deg u := by
      rw [FlowGraph.boundary, FlowGraph.cut, Finset.sum_singleton]
      have htot : (∑ v : Fin 6, (k33SampleFlow par).w u v) =
          (k33SampleFlow par).w u u + ∑ v ∈ ({u} : Finset (Fin 6))ᶜ, (k33SampleFlow par).w u v := by
        rw [← Finset.sum_add_sum_compl ({u} : Finset (Fin 6)) (fun v => (k33SampleFlow par).w u v),
          Finset.sum_singleton]
      rw [(k33SampleFlow par).w_self u, zero_add] at htot
      exact htot.symm
    rw [flowLaplacian_quadForm_indicator, hcut_u, hdeg_s par u]
  · intro par
    rw [flowLaplacian_quadForm_indicator, FlowGraph.boundary, FlowGraph.cut]
    have hL : (k33SampleFlow par).cut {0, 1, 2} ({0, 1, 2}ᶜ) =
        ∑ u ∈ ({0, 1, 2} : Finset (Fin 6)), (k33SampleFlow par).deg u := by
      unfold FlowGraph.cut FlowGraph.deg
      refine Finset.sum_congr rfl fun u hu => ?_
      have hsplit : (∑ v : Fin 6, (k33SampleFlow par).w u v) =
          ∑ v ∈ ({0, 1, 2} : Finset (Fin 6)), (k33SampleFlow par).w u v +
          ∑ v ∈ ({0, 1, 2} : Finset (Fin 6))ᶜ, (k33SampleFlow par).w u v := by
        rw [Finset.sum_add_sum_compl]
      have hzero_in : ∀ v ∈ ({0, 1, 2} : Finset (Fin 6)), (k33SampleFlow par).w u v = 0 := by
        intro v hv
        have hnotadj : ¬k33Graph.Adj u v := by
          fin_cases u <;> fin_cases v <;> simp_all [k33Graph]
        have h1 : k33ResidualFlow.w u v = 0 := by
          simp [k33ResidualFlow, SimpleGraph.mem_edgeFinset, hnotadj]
        have h2 : (halfCycleFlow k33C6 par).w u v = 0 := by
          have hnotC : s(u, v) ∉ k33C6.edges :=
            fun h => hnotadj (k33Graph.mem_edgeFinset.mp (hC6_sub h))
          have hnotH : s(u, v) ∉ cycleHalfEdges k33C6 par :=
            fun h => hnotC (cycleHalfEdges_subset k33C6 par h)
          simp [halfCycleFlow, hnotH]
        simp [k33SampleFlow, FlowGraph.add, h1, h2]
      have hzsum : ∑ v ∈ ({0, 1, 2} : Finset (Fin 6)), (k33SampleFlow par).w u v = 0 :=
        Finset.sum_eq_zero hzero_in
      linarith
    show (k33SampleFlow par).cut {0, 1, 2} {0, 1, 2}ᶜ = 9
    rw [hL]
    have h0 := hdeg_s par 0
    have h1 := hdeg_s par 1
    have h2 := hdeg_s par 2
    rw [Finset.sum_insert (by decide : (0 : Fin 6) ∉ ({1, 2} : Finset (Fin 6))),
      Finset.sum_insert (by decide : (1 : Fin 6) ∉ ({2} : Finset (Fin 6))),
      Finset.sum_singleton, h0, h1, h2]
    norm_num
  · intro par x
    simpa using signedCycleQuad_abs_le k33C6 hev par x 0

/-- Independent `1/2`-coin edge-sampling estimator over `C_6 = [0, 3, 1, 4, 2, 5]` (`Fin 6 → Bool`):
each edge `i : Fin 6` receives weight `2` when `σ i = true` and `0` otherwise. Returns the
weighted degree of vertex `0` in `K_{3,3}` and the `(L, R)` cut weight (`L = {0, 1, 2}`). -/
def k33IndepDeg0 (σ : Fin 6 → Bool) : ℝ :=
  1 + (if σ 0 then 2 else 0) + (if σ 5 then 2 else 0)

/-- Independent `1/2`-coin edge-sampling cut value on `(L, R)` for `C_6 ⊂ K_{3,3}`. -/
def k33IndepCutL (σ : Fin 6 → Bool) : ℝ :=
  3 + ∑ i : Fin 6, (if σ i then (2 : ℝ) else 0)

/-- Exact finite variance contrast (`C_6 ⊂ K_{3,3}`): independent `1/2`-coin edge sampling incurs
strictly positive variance `Var_indep(deg 0) = 2` and `Var_indep(χ_L) = 6`, whereas cycle-correlated
sampling achieves `Var_cyc = 0` on both. -/
theorem k33_indep_edge_variance_positive :
    (∑ σ : Fin 6 → Bool, (k33IndepDeg0 σ - 3) ^ 2) / 64 = 2 ∧
    (∑ σ : Fin 6 → Bool, (k33IndepCutL σ - 9) ^ 2) / 64 = 6 := by
  have h1 : (∑ σ : Fin 6 → Bool, (k33IndepDeg0 σ - 3) ^ 2) =
      ∑ σ : Fin 6 → Bool,
        ((if σ 0 then (1 : ℝ) else -1) + (if σ 5 then 1 else -1)) ^ 2 := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    unfold k33IndepDeg0
    cases σ 0 <;> cases σ 5 <;> norm_num
  have hrad_sq : ∀ i j : Fin 6,
      (∑ σ : Fin 6 → Bool, (if σ i then (1 : ℝ) else -1) * (if σ j then 1 else -1)) =
        if i = j then 64 else 0 := by
    intro i j
    have h := rademacher_orthogonality i j
    have heq : (fun σ : Fin 6 → Bool =>
        (if σ i then (1 : ℝ) else -1) * (if σ j then 1 else -1)) =
        fun σ => rademacherSign σ i * rademacherSign σ j := rfl
    rw [heq, h]
    simp [Fintype.card_fin]
    norm_num
  have hdeg_eval : (∑ σ : Fin 6 → Bool, (k33IndepDeg0 σ - 3) ^ 2) = 128 := by
    rw [h1]
    have hexp : ∀ σ : Fin 6 → Bool,
        ((if σ 0 then (1 : ℝ) else -1) + (if σ 5 then 1 else -1)) ^ 2 =
          (if σ 0 then (1 : ℝ) else -1) * (if σ 0 then 1 else -1) +
          2 * ((if σ 0 then (1 : ℝ) else -1) * (if σ 5 then 1 else -1)) +
          (if σ 5 then (1 : ℝ) else -1) * (if σ 5 then 1 else -1) := fun σ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hrad_sq]
    norm_num
  have hcut_eq : ∀ σ : Fin 6 → Bool,
      k33IndepCutL σ - 9 = ∑ i : Fin 6, (if σ i then (1 : ℝ) else -1) := by
    intro σ
    unfold k33IndepCutL
    have hsum6 : (6 : ℝ) = ∑ _i : Fin 6, (1 : ℝ) := by simp
    have hdiff : ∑ i : Fin 6, ((if σ i then (2 : ℝ) else 0) - 1) =
        ∑ i : Fin 6, (if σ i then (1 : ℝ) else -1) := by
      refine Finset.sum_congr rfl fun i _ => by cases σ i <;> norm_num
    rw [← hdiff, Finset.sum_sub_distrib, ← hsum6]
    ring
  have hcut_eval : (∑ σ : Fin 6 → Bool, (k33IndepCutL σ - 9) ^ 2) = 384 := by
    simp_rw [hcut_eq]
    have hexp : ∀ σ : Fin 6 → Bool, (∑ i : Fin 6, (if σ i then (1 : ℝ) else -1)) ^ 2 =
        ∑ i : Fin 6, ∑ j : Fin 6, (if σ i then (1 : ℝ) else -1) * (if σ j then 1 else -1) := by
      intro σ
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.mul_sum ..
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hcomm : (∑ i : Fin 6, ∑ σ : Fin 6 → Bool, ∑ j : Fin 6,
          (if σ i then (1 : ℝ) else -1) * (if σ j then 1 else -1)) =
        ∑ i : Fin 6, ∑ j : Fin 6, ∑ σ : Fin 6 → Bool,
          (if σ i then (1 : ℝ) else -1) * (if σ j then 1 else -1) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hcomm]
    simp_rw [hrad_sq]
    simp
    norm_num
  rw [hdeg_eval, hcut_eval]
  norm_num

/-- Number of undirected unordered vertex pairs carrying nonzero weight in `H : FlowGraph V`. -/
noncomputable def supportEdgeCard {V : Type*} [Fintype V] [DecidableEq V] (H : FlowGraph V) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Sym2 V)).filter fun e =>
    Sym2.lift ⟨fun u v => H.w u v ≠ 0, fun u v => by simp [H.w_symm]⟩ e).card

/-- Algorithmic contract for **Theorem 3.3 (`CGPSSW '23`, `DegreePreservingSparsify`)**:
packages the external Tropp ('12) matrix Chernoff + iterative `SparsifyOnce` conclusion yielding an
`(ε)`-spectral sparsifier `H` with **exact vertex degree preservation** (`H.deg = G.deg`),
almost-linear `O(m^{1+o(1)})` construction time via a `ShortCycleDecompAlgSpec`, and
`O(n^{1+o(1)} ε^{-2})` edge count. -/
structure DegreePreservingSparsifierSpec where
  -- Underlying short-cycle decomposition subroutine (`Theorem 3.11`).
  decompAlg : ShortCycleDecompAlgSpec
  -- Sparse edge count ceiling `edgeBound n ε`.
  edgeBound : ℕ → ℝ → ℝ
  -- Total algorithm runtime `totalTime m n ε`.
  totalTime : ℕ → ℕ → ℝ → ℝ
  -- Existence of an exact degree-preserving `ε`-spectral sparsifier for every graph and `0 < ε ≤ 1/2`.
  sparsify_exists : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : FlowGraph V)
    {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
    ∃ H : FlowGraph V, SpecApprox ε (flowLaplacian H) (flowLaplacian G) ∧
      (∀ v : V, H.deg v = G.deg v) ∧
      (supportEdgeCard H : ℝ) ≤ edgeBound (Fintype.card V) ε

/-- Algorithmic contract for **Theorem 3.4 (`CGPSSW '23`, `EulerianSparsify`)**:
packages the asymmetric rectangular matrix Chernoff (`Tropp '12` Theorem 1.6 / Lemma 5.2) guarantee
producing an Eulerian sparsifier `~H` satisfying `‖L_G^{+/2} (L_G - L_{\tilde{H}}) L_G^{+/2}‖ ≤ ε`
and exact `outDeg - inDeg` degree preservation, via `Eq. (5)` undirectification and clockwise /
counterclockwise cycle sampling. -/
structure EulerianSparsifierSpec where
  -- Underlying short-cycle decomposition subroutine (`Theorem 3.11`).
  decompAlg : ShortCycleDecompAlgSpec
  -- Sparsity ceiling `edgeBound n ε` (`n^{1+o(1)} ε^{-2}`).
  edgeBound : ℕ → ℝ → ℝ
  -- Existence of an Eulerian `ε`-sparsifier preserving `outDeg - inDeg` and undirectified `SpecApprox`.
  eulerian_sparsify_exists : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : DirFlowGraph V)
    (_hE : G.IsEulerian) {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
    ∃ H : DirFlowGraph V, H.IsEulerian ∧
      SpecApprox ε (flowLaplacian H.undirect) (flowLaplacian G.undirect) ∧
      (∀ v : V, H.outDeg v = G.outDeg v ∧ H.inDeg v = G.inDeg v) ∧
      (supportEdgeCard H.undirect : ℝ) ≤ edgeBound (Fintype.card V) ε

/-- **Prior-Art Deduction Guard (`CGPSSW '23` vs. SS '11 / BSS '12 / ST '11 / DGGP '19 / CGHPS '20):**
Explicitly separates correlated short-cycle parity sparsification (`CGPSSW '23`,
`doi:10.1137/19M1247632`) from:
1. Independent effective-resistance sampling (Spielman–Srivastava `doi:10.1137/080734029`,
   Batson–Spielman–Srivastava `doi:10.1137/090772873`, Spielman–Teng `doi:10.1137/08074489x`),
   which does **not** deterministically preserve vertex degrees (`deg H = deg G`) or eliminate
   variance on cuts of short cycles (`Var_indep > 0` vs `Var_cyc = 0`);
2. Dynamic unweighted / vertex-sparsifier degree-preserving constructions (Durfee–Gao–Goranci–Peng
   *STOC* '19 `doi:10.1145/3313276.3316379` and Chen–Goranci–Henzinger–Peng–Saranurak *FOCS* '20
   `doi:10.1109/focs46700.2020.00109`), which rely on expander pruning / Schur vertex elimination
   without the short-cycle alternating parity operator `signedCycleLaplacian`. -/
theorem correlated_sparsifier_prior_art_deduction_guard :
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (C : GraphCycle V), Even C.len →
      ∀ par : Bool, ∀ v : V, (halfCycleFlow C par).deg v = (cycleToFlowGraph C).deg v) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (G : DirFlowGraph V), G.IsEulerian →
      (1 / 2 : ℝ) • (G.dirLaplacian + G.dirLaplacianᵀ) = flowLaplacian G.undirect) ∧
    (∀ par : Bool, ∀ v : Fin 6, (k33SampleFlow par).deg v = 3) :=
  ⟨fun C hC par v => halfCycleFlow_deg_eq C hC par v,
   fun G hG => DirFlowGraph.eulerian_symmetrized_laplacian_eq G hG,
   fun par v => (k33_c6_zero_variance_witness.1 par v).1⟩

end ConcreteWitnessAndAlgorithmInterfaces

end PNP.CGPSSW23CorrelatedCycleSparsifierCore
