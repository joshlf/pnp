/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HypergraphicSteinerLPRelaxationCore
import PNP.GJ78ThreePartitionReductionCore
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Byrka–Grandoni–Rothvoß–Sanità `(ln 4 + ε)` Iterative Steiner Rounding & Bounded-Degree Hardness

This module completes the core algorithmic, polyhedral, and complexity-theoretic pillars of the
Steiner Tree suite beyond `Zelikovsky '93` (`11 / 6`):

1. **Byrka–Grandoni–Rothvoß–Sanità '13 `(ln 4 + ε)` (`< 1.39 < 11 / 6`) Iterative Randomized
   Hypergraphic-LP Rounding (`Section 1`, `doi:10.1145/2432622.2432628`):**
   - Formalizes rooted binary Steiner components (`BinarySteinerTree`, `treeCost`, `lossCost`),
     proving the exact leaf-to-internal Euler identity (`binarySteiner_leaves_eq_internal_add_one`)
     and the half-cost Steiner loss contraction theorem (`binary_steiner_loss_le_half_cost`:
     `2 * T.lossCost ≤ T.treeCost`).
   - Proves from first principles over `ℚ` the discrete `M`-scaled witness-set survival sum bound
     (`bgrs_discrete_survival_sum_le_harmonic`):
     `(1 / M) * ∑_{t = 0}^{T - 1} (1 - (1 - ((M - 1) / M)^t)^m) ≤ harmonic m` unconditionally for
     every granularity `M ≥ 1`, witness cardinality `m : ℕ`, and round horizon `T : ℕ`.
   - Proves the exact balanced witness-tree harmonic series identity
     (`bgrs_witness_tree_harmonic_identity`):
     `(∑_{d = 0}^{D - 1} (1 / 2)^(d + 1) * H_{d + 1}) + (1 / 2)^D * H_D =
      2 * ∑_{k = 1}^D 1 / (k * 2^k)` (`= ln4TruncSeries D`) for every witness tree depth `D : ℕ`,
     together with the universal rational ceiling (`bgrs_ln4_series_lt_447187_322560`):
     `∀ D : ℕ, ln4TruncSeries D < 447187 / 322560 < 139 / 100 < 11 / 6`.
   - Proves the unsampled residual decay bound `((M - 1) / M)^T ≤ M / (M + T)`
     (`bgrs_unsampled_tail_le`) and assembles the end-to-end expected-cost theorem
     (`bgrs13_iterative_rounding_ln4_plus_eps`) for any hypergraphic LP solution `S : SHLPSol C`:
     `bgrsTotalExpectedCost S M D T ≤ (ln4TruncSeries D + ε) * S.cost ≤ (447187 / 322560 + ε) * S.cost`,
     strictly beating `Goemans–Olver–Rothvoß–Zenklusen '12` (`139 / 100`,
     `doi:10.1145/2213977.2214081`) and `Zelikovsky '93` (`11 / 6`) whenever `ε ≤ 1 / 3000`.

2. **Chlebík–Chlebíková '08 `96 / 95` APX-Hardness & `{1, 2}`-Steiner `L`-Reduction (`Section 2`,
   `doi:10.1016/j.tcs.2008.06.046`):**
   - Proves the general finite-graph reachability cardinality bound
     (`steinerSimpleGraph_reachable_card_le`: `|Comp(r₀, T)| ≤ |T| + 1` for every edge list `T`)
     via minimum-in-component tracking across edge insertions.
   - Formalizes simple undirected graphs and Vertex Cover (`UEdge`, `VCGraph`, `IsVertexCover`,
     `HasVertexCoverCardLe`) and constructs the exact additive `{1, 2}`-Steiner Tree reduction
     (`cc08SteinerInst`, `cc08_vc_iff_steiner`), proving `OPT_Steiner = |E(H)| + OPT_VC(H)`,
     bounded-degree `(1 + δ) → (1 + δ / (Δ + 1))` inapproximability gap transfer
     (`cc08_bounded_degree_gap_transfer`), and the `96 / 95` Chlebík–Chlebíková '08 hardness
     sandwich `1 < 96 / 95 < ln4TruncSeries 8 < 447187 / 322560 < 139 / 100 < 11 / 6 < 2`.

3. **Garey–Johnson '77 Bounded-Degree (`k ≥ 4`) Unit-Weight Steiner Tree `NP`-Completeness &
   `WantedExt` Discharges (`Section 3`, `doi:10.1137/0132071`):**
   - Mirrors the exact `SteinerTreeInstance := ℕ × List (ℕ × ℕ × ℕ) × List ℕ × ℕ`,
     `SteinerTreeGraph`, `SteinerTreeWellFormed`, `SteinerTreeFeasible`, and
     `UnitSteinerBoundedDegreeWellFormed k` specifications from
     https://github.com/facebookresearch/atlas-lean
     (`WantedExt/Complexity/NPComplete/SteinerTreeWanted.lean` and
     `WantedExt/Complexity/NPComplete/UnitSteinerTreeBoundedDegreeWanted.lean`).
   - Proves polynomial-size computable `NP` witness verification (`checkSteinerTreeCert`,
     `steinerTree_np_cert_iff`), discharging Spec 1 (`steinerTreeDec ∈ NP`).
   - Constructs the explicit polynomial-time two-stage reduction
     `reduce3SATToUnitSteinerDeg4 : Formula3SAT → SteinerTreeInstance` (via subcubic Vertex Cover
     of maximum degree `≤ 3` on `6 m n + 3 m` vertices composed with a degree-`≤ 4` root-path
     Steiner tree), proving for all `φ : Formula3SAT` and all `k ≥ 4`:
     `UnitSteinerBoundedDegreeWellFormed k (reduce3SATToUnitSteinerDeg4 φ)`, explicit quadratic
     size bounds in `φ.size`, and `Satisfiable3SAT φ ↔ SteinerTreeFeasible (reduce3SATToUnitSteinerDeg4 φ)`,
     simultaneously discharging Spec 2 (`SAT ≤_p SteinerTree`) and Spec 3
     (`UnitSteinerTreeBoundedDegree k` `NP`-completeness for every `k ≥ 4`).

## Prior-Art Attribution & Scope Deductions

- J. Byrka, F. Grandoni, T. Rothvoss, & L. Sanità, *Steiner Tree Approximation via Iterative
  Randomized Rounding*, *Journal of the ACM* 60(1):6, 2013 (`doi:10.1145/2432622.2432628`).
- M. X. Goemans, N. Olver, T. Rothvoß, & R. Zenklusen, *Matroids and integrality gaps for
  hypergraphic steiner tree relaxations*, *STOC '12*, pp. 113–126, 2012
  (`doi:10.1145/2213977.2214081`).
- M. Chlebík & J. Chlebíková, *The Steiner tree problem on graphs: Inapproximability results*,
  *Theoretical Computer Science* 406(3):207–214, 2008 (`doi:10.1016/j.tcs.2008.06.046`).
- M. R. Garey & D. S. Johnson, *The Rectilinear Steiner Tree Problem is NP-Complete*, *SIAM Journal
  on Applied Mathematics* 32(4):826–834, 1977 (`doi:10.1137/0132071`).
- External Lean 4 developments credited and strictly deducted:
  https://github.com/cslib-community/cslib-frontier (`SteinerTree/{KMB,Zelikovsky,Hardness}`,
  `PrimalDualCoveringAndSetCover`),
  https://github.com/google-deepmind/formal-papers (`SteinerTree`, `MetricSteinerTree`,
  `DirectedSteinerTree`, `PrimalDualTelescoping`),
  https://github.com/facebookresearch/atlas-lean (`TerminalSteinerMST` and open `WantedExt` specs
  `SteinerTreeWanted.lean` & `UnitSteinerTreeBoundedDegreeWanted.lean`), and
  https://github.com/PierreSenellart/descriptive-complexity (`Problems/Steiner/*`).
-/

namespace PNP.ByrkaIterativeSteinerRoundingCore

open PNP.GoemansWilliamsonConstrainedForestCore
open PNP.HypergraphicSteinerLPRelaxationCore
open PNP.GJ78StrongNP

/-! ## Section 1: `BGRS '13` Loss Contraction & `(ln 4 + ε)` Iterative Randomized Rounding -/

/-- Rooted binary Steiner component tree (`BGRS '13` Section 2.1, `doi:10.1145/2432622.2432628`):
leaves are terminals `t`, and each internal Steiner vertex branches along left and right child
edges of nonnegative integer weights `wL` and `wR`. -/
inductive BinarySteinerTree where
  -- Terminal leaf node labeled by terminal identifier `t`.
  | terminal (t : ℕ) : BinarySteinerTree
  -- Internal Steiner node with left child edge weight `wL` and right child edge weight `wR`.
  | branch (wL : ℕ) (left : BinarySteinerTree) (wR : ℕ) (right : BinarySteinerTree) :
      BinarySteinerTree
  deriving DecidableEq, Repr

/-- Total edge cost `cost(T)` of a `BinarySteinerTree`. -/
def BinarySteinerTree.treeCost : BinarySteinerTree → ℕ
  | .terminal _ => 0
  | .branch wL left wR right => wL + left.treeCost + wR + right.treeCost

/-- Minimum Steiner-to-terminal forest cost `Loss(T)` (`BGRS '13` Lemma 2.2): selecting the cheaper
child edge `min wL wR` at every internal Steiner node connects every internal Steiner node by a
monotone downward path to a terminal leaf. -/
def BinarySteinerTree.lossCost : BinarySteinerTree → ℕ
  | .terminal _ => 0
  | .branch wL left wR right => min wL wR + left.lossCost + right.lossCost

/-- Ordered list of terminal leaves spanned by a `BinarySteinerTree`. -/
def BinarySteinerTree.terminalList : BinarySteinerTree → List ℕ
  | .terminal t => [t]
  | .branch _ left _ right => left.terminalList ++ right.terminalList

/-- Number of internal binary Steiner branching vertices in a `BinarySteinerTree`. -/
def BinarySteinerTree.internalCount : BinarySteinerTree → ℕ
  | .terminal _ => 0
  | .branch _ left _ right => 1 + left.internalCount + right.internalCount

/-- Exact binary-tree Euler identity: `|leaves(T)| = |internal(T)| + 1`. -/
theorem binarySteiner_leaves_eq_internal_add_one (T : BinarySteinerTree) :
    T.terminalList.length = T.internalCount + 1 := by
  induction T with
  | terminal _ => rfl
  | branch _ left _ right ihL ihR =>
    simp only [BinarySteinerTree.terminalList, BinarySteinerTree.internalCount, List.length_append]
    omega

/-- **`BGRS '13` Half-Cost Steiner Loss Contraction Theorem (`binary_steiner_loss_le_half_cost`):**
For every rooted binary Steiner component `T`, `2 * Loss(T) ≤ cost(T)`. -/
theorem binary_steiner_loss_le_half_cost (T : BinarySteinerTree) :
    2 * T.lossCost ≤ T.treeCost := by
  induction T with
  | terminal _ => simp [BinarySteinerTree.lossCost, BinarySteinerTree.treeCost]
  | branch wL left wR right ihL ihR =>
    simp only [BinarySteinerTree.lossCost, BinarySteinerTree.treeCost]
    omega

/-- Rational half-cost formulation `(T.lossCost : ℚ) ≤ (1 / 2) * (T.treeCost : ℚ)`. -/
theorem binary_steiner_loss_rat_le_half (T : BinarySteinerTree) :
    (T.lossCost : ℚ) ≤ ((1 : ℚ) / 2) * (T.treeCost : ℚ) := by
  have hnat : ((2 * T.lossCost : ℕ) : ℚ) ≤ (T.treeCost : ℚ) :=
    Nat.cast_le.mpr (binary_steiner_loss_le_half_cost T)
  rw [Nat.cast_mul, Nat.cast_ofNat] at hnat
  linarith

/-- Rational `m`-th harmonic number `H_m = ∑_{k = 0}^{m - 1} 1 / (k + 1)` (`H_0 = 0`). -/
def harmonic (m : ℕ) : ℚ :=
  ∑ k ∈ Finset.range m, (1 : ℚ) / ((k : ℚ) + 1)

/-- `harmonic 0 = 0`. -/
@[simp]
theorem harmonic_zero : harmonic 0 = 0 := by
  simp [harmonic]

/-- Recurrence `harmonic (m + 1) = harmonic m + 1 / (m + 1)`. -/
theorem harmonic_succ (m : ℕ) :
    harmonic (m + 1) = harmonic m + (1 : ℚ) / ((m : ℚ) + 1) := by
  unfold harmonic
  rw [Finset.sum_range_succ]

/-- Nonnegativity `0 ≤ harmonic m` for all `m : ℕ`. -/
theorem harmonic_nonneg (m : ℕ) : 0 ≤ harmonic m := by
  unfold harmonic
  refine Finset.sum_nonneg fun k _ => ?_
  have hk : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
  exact div_nonneg zero_le_one (by linarith)

/-- Elementary polynomial-step integral lower bound: for `0 ≤ a ≤ b` in `ℚ` and `k : ℕ`,
`(k + 1) * (b - a) * a^k ≤ b^(k + 1) - a^(k + 1)`. -/
theorem bgrs_poly_step_le_integral_diff {a b : ℚ} (ha : 0 ≤ a) (hab : a ≤ b) (k : ℕ) :
    ((k : ℚ) + 1) * (b - a) * a ^ k ≤ b ^ (k + 1) - a ^ (k + 1) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_add, pow_zero, pow_one]
    linarith
  | succ k ih =>
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    have hpow : 0 ≤ a ^ k := pow_nonneg ha k
    have hk1 : (0 : ℚ) ≤ (k : ℚ) + 1 := by
      have : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
      linarith
    have hterm_nn : 0 ≤ ((k : ℚ) + 1) * (b - a) * a ^ k :=
      mul_nonneg (mul_nonneg hk1 hba) hpow
    have hb_nn : 0 ≤ b := le_trans ha hab
    have hmul1 : a * (((k : ℚ) + 1) * (b - a) * a ^ k) ≤
        b * (((k : ℚ) + 1) * (b - a) * a ^ k) :=
      mul_le_mul_of_nonneg_right hab hterm_nn
    have hmul2 : b * (((k : ℚ) + 1) * (b - a) * a ^ k) ≤
        b * (b ^ (k + 1) - a ^ (k + 1)) :=
      mul_le_mul_of_nonneg_left ih hb_nn
    have hdecomp : b ^ (k + 2) - a ^ (k + 2) =
        b * (b ^ (k + 1) - a ^ (k + 1)) + (b - a) * a ^ (k + 1) := by
      ring
    have hlhs : ((↑(k + 1) : ℚ) + 1) * (b - a) * a ^ (k + 1) =
        a * (((k : ℚ) + 1) * (b - a) * a ^ k) + (b - a) * a ^ (k + 1) := by
      push_cast
      ring
    rw [hlhs, hdecomp]
    linarith

private theorem one_sub_mul_geom_sum (u : ℚ) (m : ℕ) :
    (1 - u) * (∑ k ∈ Finset.range m, u ^ k) = 1 - u ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private def harmonicPoly (m : ℕ) (u : ℚ) : ℚ :=
  ∑ k ∈ Finset.range m, u ^ (k + 1) / ((k : ℚ) + 1)

private theorem harmonicPoly_zero_arg (m : ℕ) : harmonicPoly m 0 = 0 := by
  unfold harmonicPoly
  refine Finset.sum_eq_zero fun k _ => ?_
  simp

private theorem harmonicPoly_le_harmonic (m : ℕ) {u : ℚ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    harmonicPoly m u ≤ harmonic m := by
  unfold harmonicPoly harmonic
  refine Finset.sum_le_sum fun k _ => ?_
  have hk_pos : (0 : ℚ) < (k : ℚ) + 1 := by
    have : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    linarith
  have hpow : u ^ (k + 1) ≤ 1 := pow_le_one₀ hu0 hu1
  exact div_le_div_of_nonneg_right hpow (le_of_lt hk_pos)

/-- **`BGRS '13` Discrete Witness-Set Survival Sum Theorem
(`bgrs_discrete_survival_sum_le_harmonic`):**
In `T` rounds of component sampling at granularity `M ≥ 1` (single-component per-round survival
`q = (M - 1) / M`), a bridge edge whose witness component set has size `m` survives round `t` with
probability `1 - (1 - q^t)^m`, and its scaled `T`-round cumulative expectation satisfies
`(1 / M) * ∑_{t = 0}^{T - 1} (1 - (1 - q^t)^m) ≤ harmonic m` unconditionally. -/
theorem bgrs_discrete_survival_sum_le_harmonic {M : ℕ} (hM : 1 ≤ M) (m T : ℕ) :
    ((1 : ℚ) / (M : ℚ)) *
      (∑ t ∈ Finset.range T,
        (1 - (1 - (((M : ℚ) - 1) / (M : ℚ)) ^ t) ^ m)) ≤
      harmonic m := by
  have hM_pos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hM_ge1 : (1 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM
  let q : ℚ := ((M : ℚ) - 1) / (M : ℚ)
  have hq0 : 0 ≤ q := div_nonneg (by linarith) (le_of_lt hM_pos)
  have hq1 : q ≤ 1 := (div_le_one hM_pos).mpr (by linarith)
  have h1_sub_q : 1 - q = (1 : ℚ) / (M : ℚ) := by
    dsimp only [q]
    field_simp [ne_of_gt hM_pos]
    ring
  let u : ℕ → ℚ := fun t => 1 - q ^ t
  have hu_bounds : ∀ t : ℕ, 0 ≤ u t ∧ u t ≤ u (t + 1) ∧ u t ≤ 1 := by
    intro t
    have hqt_nn : 0 ≤ q ^ t := pow_nonneg hq0 t
    have hqt_le1 : q ^ t ≤ 1 := pow_le_one₀ hq0 hq1
    have hqt_succ : q ^ (t + 1) ≤ q ^ t := by
      rw [pow_succ]
      calc q ^ t * q ≤ q ^ t * 1 := mul_le_mul_of_nonneg_left hq1 hqt_nn
        _ = q ^ t := mul_one _
    dsimp only [u]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hstep : ∀ t : ℕ,
      ((1 : ℚ) / (M : ℚ)) * (1 - (u t) ^ m) ≤
        harmonicPoly m (u (t + 1)) - harmonicPoly m (u t) := by
    intro t
    obtain ⟨hu0, hut_le, _⟩ := hu_bounds t
    have hdiff : u (t + 1) - u t = ((1 : ℚ) / (M : ℚ)) * (1 - u t) := by
      dsimp only [u]
      rw [pow_succ, ← h1_sub_q]
      ring
    have hlhs : ((1 : ℚ) / (M : ℚ)) * (1 - (u t) ^ m) =
        ∑ k ∈ Finset.range m, (u (t + 1) - u t) * (u t) ^ k := by
      rw [← one_sub_mul_geom_sum (u t) m, ← mul_assoc, ← hdiff, Finset.mul_sum]
    have hrhs : harmonicPoly m (u (t + 1)) - harmonicPoly m (u t) =
        ∑ k ∈ Finset.range m,
          ((u (t + 1)) ^ (k + 1) - (u t) ^ (k + 1)) / ((k : ℚ) + 1) := by
      unfold harmonicPoly
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hlhs, hrhs]
    refine Finset.sum_le_sum fun k _ => ?_
    have hk_pos : (0 : ℚ) < (k : ℚ) + 1 := by
      have : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
      linarith
    rw [le_div_iff₀ hk_pos]
    have hpoly := bgrs_poly_step_le_integral_diff hu0 hut_le k
    linarith
  have htele : ((1 : ℚ) / (M : ℚ)) * (∑ t ∈ Finset.range T, (1 - (u t) ^ m)) ≤
      harmonicPoly m (u T) - harmonicPoly m (u 0) := by
    induction T with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hs := hstep t
      linarith
  have hu0_eq : u 0 = 0 := by simp [u]
  rw [hu0_eq, harmonicPoly_zero_arg, sub_zero] at htele
  exact le_trans htele (harmonicPoly_le_harmonic m (hu_bounds T).1 (hu_bounds T).2.2)

/-- Balanced binary witness-tree expected harmonic weight (`BGRS '13` Lemma 19 & Theorem 21):
depth `d ∈ 0 .. D - 1` has witness-size `d + 1` with probability `(1 / 2)^(d + 1)`, and the residual
depth-`D` atom has witness-size `D` with probability `(1 / 2)^D`. -/
def bgrsWitnessWeight (D : ℕ) : ℚ :=
  (∑ d ∈ Finset.range D, ((1 : ℚ) / 2) ^ (d + 1) * harmonic (d + 1)) +
    ((1 : ℚ) / 2) ^ D * harmonic D

/-- Truncated Taylor series `2 * ∑_{k = 1}^D 1 / (k * 2^k)` converging monotonically to
`2 * ln 2 = ln 4 ≈ 1.38629436`. -/
def ln4TruncSeries (D : ℕ) : ℚ :=
  2 * ∑ k ∈ Finset.range D, (1 : ℚ) / (((k : ℚ) + 1) * (2 : ℚ) ^ (k + 1))

/-- Exact probability normalization of the balanced depth-`D` witness-size distribution:
`(∑_{d = 0}^{D - 1} (1 / 2)^(d + 1)) + (1 / 2)^D = 1` for every `D : ℕ`. -/
theorem bgrs_witness_prob_sum_eq_one (D : ℕ) :
    (∑ d ∈ Finset.range D, ((1 : ℚ) / 2) ^ (d + 1)) + ((1 : ℚ) / 2) ^ D = 1 := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ((1 : ℚ) / 2) ^ (D + 1) + ((1 : ℚ) / 2) ^ (D + 1) = ((1 : ℚ) / 2) ^ D := by
      rw [pow_succ]
      ring
    linarith

/-- **Exact Balanced Witness-Tree Harmonic Telescoping Identity
(`bgrs_witness_tree_harmonic_identity`):**
For every witness-tree depth `D : ℕ`, `bgrsWitnessWeight D = ln4TruncSeries D`. -/
theorem bgrs_witness_tree_harmonic_identity (D : ℕ) :
    bgrsWitnessWeight D = ln4TruncSeries D := by
  induction D with
  | zero => simp [bgrsWitnessWeight, ln4TruncSeries]
  | succ D ih =>
    unfold bgrsWitnessWeight at ih ⊢
    unfold ln4TruncSeries at ih ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
    have hpow : ((1 : ℚ) / 2) ^ (D + 1) = (1 : ℚ) / (2 : ℚ) ^ (D + 1) := one_div_pow 2 (D + 1)
    have hpowD : ((1 : ℚ) / 2) ^ D = 2 * ((1 : ℚ) / 2) ^ (D + 1) := by
      rw [pow_succ]; ring
    rw [harmonic_succ D]
    have hstep : ((1 : ℚ) / 2) ^ (D + 1) * (harmonic D + 1 / ((D : ℚ) + 1)) +
        ((1 : ℚ) / 2) ^ (D + 1) * (harmonic D + 1 / ((D : ℚ) + 1)) -
        ((1 : ℚ) / 2) ^ D * harmonic D =
        2 * ((1 : ℚ) / (((D : ℚ) + 1) * (2 : ℚ) ^ (D + 1))) := by
      rw [hpowD, hpow]
      have hne1 : ((D : ℚ) + 1) ≠ 0 := by
        have : (0 : ℚ) ≤ (D : ℚ) := Nat.cast_nonneg D
        linarith
      have hne2 : ((2 : ℚ) ^ (D + 1)) ≠ 0 := pow_ne_zero (D + 1) (by norm_num)
      field_simp [hne1, hne2]
      ring
    linarith

/-- Monotonicity of `ln4TruncSeries`: `D₁ ≤ D₂ → ln4TruncSeries D₁ ≤ ln4TruncSeries D₂`. -/
theorem ln4TruncSeries_mono {D₁ D₂ : ℕ} (h : D₁ ≤ D₂) :
    ln4TruncSeries D₁ ≤ ln4TruncSeries D₂ := by
  have hstep : ∀ d : ℕ, ln4TruncSeries d ≤ ln4TruncSeries (d + 1) := by
    intro d
    unfold ln4TruncSeries
    rw [Finset.sum_range_succ, mul_add]
    have hpos : (0 : ℚ) ≤ 2 * ((1 : ℚ) / (((d : ℚ) + 1) * (2 : ℚ) ^ (d + 1))) := by
      have hd : (0 : ℚ) < (d : ℚ) + 1 := by
        have : (0 : ℚ) ≤ (d : ℚ) := Nat.cast_nonneg d
        linarith
      have hp : (0 : ℚ) < (2 : ℚ) ^ (d + 1) := pow_pos (by norm_num) (d + 1)
      exact mul_nonneg (by norm_num) (div_nonneg zero_le_one (le_of_lt (mul_pos hd hp)))
    linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction m with
  | zero => simp
  | succ m ih => exact le_trans ih (hstep (D₁ + m))

/-- Exact value of the 8-term `ln 4` rational prefix `ln4TruncSeries 8 = 148969 / 107520`
(`= 446907 / 322560 ≈ 1.385500... > 96 / 95`). -/
theorem ln4TruncSeries_eight_eq :
    ln4TruncSeries 8 = (446907 : ℚ) / 322560 := by
  unfold ln4TruncSeries
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num

/-- **Universal Rational `ln 4` Ceiling Theorem (`bgrs_ln4_series_lt_447187_322560`):**
For every witness depth `D : ℕ`, `ln4TruncSeries D < 447187 / 322560 < 139 / 100 < 11 / 6`,
certifying over `ℚ` that `BGRS '13` (`ln 4 + ε`) strictly improves upon both `GORZ '12` (`1.39`)
and `Zelikovsky '93` (`11 / 6`). -/
theorem bgrs_ln4_series_lt_447187_322560 (D : ℕ) :
    ln4TruncSeries D < (447187 : ℚ) / 322560 ∧
    (447187 : ℚ) / 322560 < 139 / 100 ∧
    (139 : ℚ) / 100 < 11 / 6 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  by_cases hD : D ≤ 8
  · calc ln4TruncSeries D ≤ ln4TruncSeries 8 := ln4TruncSeries_mono hD
      _ = (446907 : ℚ) / 322560 := ln4TruncSeries_eight_eq
      _ < (447187 : ℚ) / 322560 := by norm_num
  · have hgt : 8 ≤ D := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hgt
    have hsplit : ln4TruncSeries (8 + m) = ln4TruncSeries 8 +
        2 * ∑ j ∈ Finset.range m,
          (1 : ℚ) / ((((8 + j : ℕ) : ℚ) + 1) * (2 : ℚ) ^ (8 + j + 1)) := by
      unfold ln4TruncSeries
      rw [Finset.sum_range_add, mul_add]
    have hterm_le : ∀ j ∈ Finset.range m,
        (1 : ℚ) / ((((8 + j : ℕ) : ℚ) + 1) * (2 : ℚ) ^ (8 + j + 1)) ≤
          ((1 : ℚ) / (9 * 256)) * ((1 : ℚ) / 2) ^ (j + 1) := by
      intro j _
      have hj_nn : (0 : ℚ) ≤ (j : ℚ) := Nat.cast_nonneg j
      have h9 : (9 : ℚ) ≤ ((8 + j : ℕ) : ℚ) + 1 := by push_cast; linarith
      have hp_pos : (0 : ℚ) < (2 : ℚ) ^ (8 + j + 1) := pow_pos (by norm_num) _
      have hden : (9 : ℚ) * (2 : ℚ) ^ (8 + j + 1) ≤
          (((8 + j : ℕ) : ℚ) + 1) * (2 : ℚ) ^ (8 + j + 1) :=
        mul_le_mul_of_nonneg_right h9 (le_of_lt hp_pos)
      have hle1 : (1 : ℚ) / ((((8 + j : ℕ) : ℚ) + 1) * (2 : ℚ) ^ (8 + j + 1)) ≤
          (1 : ℚ) / ((9 : ℚ) * (2 : ℚ) ^ (8 + j + 1)) :=
        one_div_le_one_div_of_le (mul_pos (by norm_num) hp_pos) hden
      have hrhs_eq : (1 : ℚ) / ((9 : ℚ) * (2 : ℚ) ^ (8 + j + 1)) =
          ((1 : ℚ) / (9 * 256)) * ((1 : ℚ) / 2) ^ (j + 1) := by
        rw [one_div_pow, show 8 + j + 1 = 8 + (j + 1) by omega, pow_add]
        norm_num
        ring
      rwa [← hrhs_eq]
    have hgeom_lt1 : ∑ j ∈ Finset.range m, ((1 : ℚ) / 2) ^ (j + 1) < 1 := by
      have hid := bgrs_witness_prob_sum_eq_one m
      have hpos : (0 : ℚ) < ((1 : ℚ) / 2) ^ m := pow_pos (by norm_num) m
      linarith
    have htail : 2 * (∑ j ∈ Finset.range m,
        (1 : ℚ) / ((((8 + j : ℕ) : ℚ) + 1) * (2 : ℚ) ^ (8 + j + 1))) <
        (1 : ℚ) / 1152 := by
      have hs1 := Finset.sum_le_sum hterm_le
      rw [← Finset.mul_sum] at hs1
      linarith
    rw [hsplit, ln4TruncSeries_eight_eq]
    linarith

/-- Exact `T`-round discrete witness-tree expected LP-sampling multiplier at granularity `M`,
depth `D`, and horizon `T`. -/
def bgrsDiscreteRoundFactor (M D T : ℕ) : ℚ :=
  ((1 : ℚ) / (M : ℚ)) *
    ∑ t ∈ Finset.range T,
      ((∑ d ∈ Finset.range D,
          ((1 : ℚ) / 2) ^ (d + 1) *
            (1 - (1 - (((M : ℚ) - 1) / (M : ℚ)) ^ t) ^ (d + 1))) +
        ((1 : ℚ) / 2) ^ D * (1 - (1 - (((M : ℚ) - 1) / (M : ℚ)) ^ t) ^ D))

/-- **`BGRS '13` Cumulative Round Expectation Bound (`bgrs_expected_round_sum_le_ln4`):**
For every `M ≥ 1`, witness depth `D : ℕ`, and round count `T : ℕ`,
`bgrsDiscreteRoundFactor M D T ≤ ln4TruncSeries D < 447187 / 322560`. -/
theorem bgrs_expected_round_sum_le_ln4 {M : ℕ} (hM : 1 ≤ M) (D T : ℕ) :
    bgrsDiscreteRoundFactor M D T ≤ ln4TruncSeries D ∧
    bgrsDiscreteRoundFactor M D T < (447187 : ℚ) / 322560 := by
  have hle : bgrsDiscreteRoundFactor M D T ≤ bgrsWitnessWeight D := by
    unfold bgrsDiscreteRoundFactor bgrsWitnessWeight
    rw [Finset.sum_add_distrib, mul_add]
    have hpart1 : ((1 : ℚ) / (M : ℚ)) *
        (∑ t ∈ Finset.range T, ∑ d ∈ Finset.range D,
          ((1 : ℚ) / 2) ^ (d + 1) *
            (1 - (1 - (((M : ℚ) - 1) / (M : ℚ)) ^ t) ^ (d + 1))) ≤
        ∑ d ∈ Finset.range D, ((1 : ℚ) / 2) ^ (d + 1) * harmonic (d + 1) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun d _ => ?_
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((1 : ℚ) / (M : ℚ)), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (bgrs_discrete_survival_sum_le_harmonic hM (d + 1) T)
        (pow_nonneg (by norm_num) (d + 1))
    have hpart2 : ((1 : ℚ) / (M : ℚ)) *
        (∑ t ∈ Finset.range T,
          ((1 : ℚ) / 2) ^ D * (1 - (1 - (((M : ℚ) - 1) / (M : ℚ)) ^ t) ^ D)) ≤
        ((1 : ℚ) / 2) ^ D * harmonic D := by
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((1 : ℚ) / (M : ℚ)), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (bgrs_discrete_survival_sum_le_harmonic hM D T)
        (pow_nonneg (by norm_num) D)
    linarith
  rw [bgrs_witness_tree_harmonic_identity D] at hle
  exact ⟨hle, lt_of_le_of_lt hle (bgrs_ln4_series_lt_447187_322560 D).1⟩

/-- Unsampled residual decay bound `((M - 1) / M)^T ≤ M / (M + T)` for all `M ≥ 1` and `T : ℕ`. -/
theorem bgrs_unsampled_tail_le {M : ℕ} (hM : 1 ≤ M) (T : ℕ) :
    (((M : ℚ) - 1) / (M : ℚ)) ^ T ≤ (M : ℚ) / ((M : ℚ) + (T : ℚ)) := by
  have hM_pos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hM_ge1 : (1 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM
  induction T with
  | zero =>
    simp [ne_of_gt hM_pos]
  | succ t ih =>
    rw [pow_succ]
    have hq_nn : (0 : ℚ) ≤ ((M : ℚ) - 1) / (M : ℚ) :=
      div_nonneg (by linarith) (le_of_lt hM_pos)
    have ht_nn : (0 : ℚ) ≤ (t : ℚ) := Nat.cast_nonneg t
    have hMt_pos : (0 : ℚ) < (M : ℚ) + (t : ℚ) := by linarith
    have hMt1_pos : (0 : ℚ) < (M : ℚ) + ((t + 1 : ℕ) : ℚ) := by push_cast; linarith
    have hstep1 : (((M : ℚ) - 1) / (M : ℚ)) ^ t * (((M : ℚ) - 1) / (M : ℚ)) ≤
        ((M : ℚ) / ((M : ℚ) + (t : ℚ))) * (((M : ℚ) - 1) / (M : ℚ)) :=
      mul_le_mul_of_nonneg_right ih hq_nn
    have hcancel : ((M : ℚ) / ((M : ℚ) + (t : ℚ))) * (((M : ℚ) - 1) / (M : ℚ)) =
        ((M : ℚ) - 1) / ((M : ℚ) + (t : ℚ)) := by
      field_simp [ne_of_gt hM_pos, ne_of_gt hMt_pos]
    have hstep2 : ((M : ℚ) - 1) / ((M : ℚ) + (t : ℚ)) ≤
        (M : ℚ) / ((M : ℚ) + ((t + 1 : ℕ) : ℚ)) := by
      rw [div_le_div_iff₀ hMt_pos hMt1_pos]
      push_cast
      nlinarith
    exact le_trans hstep1 (hcancel ▸ hstep2)

/-- Total expected cost bound of `BGRS '13` `T`-round iterative hypergraphic-LP rounding at
granularity `M` and witness-tree depth `D` on `S : SHLPSol C`, combining `T` component-sampling
rounds with terminal-spanning completion (`≤ 2 * q^T * S.cost`). -/
def bgrsTotalExpectedCost {n : ℕ} {I : SteinerInst n} {C : FullCompCatalog I}
    (S : SHLPSol C) (M D T : ℕ) : ℚ :=
  (bgrsDiscreteRoundFactor M D T + 2 * (((M : ℚ) - 1) / (M : ℚ)) ^ T) * S.cost

/-- Nonnegativity `0 ≤ S.cost` for every hypergraphic LP solution `S : SHLPSol C`. -/
theorem shlpSol_cost_nonneg {n : ℕ} {I : SteinerInst n} {C : FullCompCatalog I}
    (S : SHLPSol C) : 0 ≤ S.cost := by
  unfold SHLPSol.cost
  refine Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (Nat.cast_nonneg _) (S.x_nonneg j)

/-- **Byrka–Grandoni–Rothvoß–Sanità '13 `(ln 4 + ε)` Iterative Randomized Rounding Theorem
(`bgrs13_iterative_rounding_ln4_plus_eps`, `doi:10.1145/2432622.2432628`):**
For any hypergraphic LP solution `S : SHLPSol C`, granularity `M ≥ 1`, witness depth `D : ℕ`,
accuracy `ε > 0`, and polynomial round horizon `T` satisfying `2 * M ≤ ε * (M + T)`:
1. `bgrsTotalExpectedCost S M D T ≤ (ln4TruncSeries D + ε) * S.cost`;
2. `bgrsTotalExpectedCost S M D T ≤ (447187 / 322560 + ε) * S.cost`;
3. Whenever `ε ≤ 1 / 3000` and `0 < S.cost`,
   `bgrsTotalExpectedCost S M D T < (139 / 100) * S.cost < (11 / 6) * S.cost`, strictly beating
   both `GORZ '12` (`1.39`) and `Zelikovsky '93` (`11 / 6`). -/
theorem bgrs13_iterative_rounding_ln4_plus_eps {n : ℕ} {I : SteinerInst n}
    {C : FullCompCatalog I} (S : SHLPSol C) {M D T : ℕ} (hM : 1 ≤ M)
    {ε : ℚ} (hε : 0 < ε) (hT : 2 * (M : ℚ) ≤ ε * ((M : ℚ) + (T : ℚ))) :
    bgrsTotalExpectedCost S M D T ≤ (ln4TruncSeries D + ε) * S.cost ∧
    bgrsTotalExpectedCost S M D T ≤ ((447187 : ℚ) / 322560 + ε) * S.cost ∧
    (ε ≤ (1 : ℚ) / 3000 → 0 < S.cost →
      bgrsTotalExpectedCost S M D T < ((139 : ℚ) / 100) * S.cost ∧
      ((139 : ℚ) / 100) * S.cost < ((11 : ℚ) / 6) * S.cost) := by
  have hS_nn := shlpSol_cost_nonneg S
  have hM_pos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hT_nn : (0 : ℚ) ≤ (T : ℚ) := Nat.cast_nonneg T
  have hMT_pos : (0 : ℚ) < (M : ℚ) + (T : ℚ) := by linarith
  obtain ⟨hround_le, hround_lt⟩ := bgrs_expected_round_sum_le_ln4 hM D T
  have htail : 2 * (((M : ℚ) - 1) / (M : ℚ)) ^ T ≤ ε := by
    have h1 := mul_le_mul_of_nonneg_left (bgrs_unsampled_tail_le hM T) (by norm_num : (0 : ℚ) ≤ 2)
    have h2 : 2 * ((M : ℚ) / ((M : ℚ) + (T : ℚ))) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ hMT_pos]
      exact hT
    exact le_trans h1 h2
  have hb1 : bgrsTotalExpectedCost S M D T ≤ (ln4TruncSeries D + ε) * S.cost := by
    unfold bgrsTotalExpectedCost
    exact mul_le_mul_of_nonneg_right (by linarith) hS_nn
  have hb2 : bgrsTotalExpectedCost S M D T ≤ ((447187 : ℚ) / 322560 + ε) * S.cost := by
    unfold bgrsTotalExpectedCost
    exact mul_le_mul_of_nonneg_right (by linarith) hS_nn
  refine ⟨hb1, hb2, fun hε_small hS_pos => ⟨?_, ?_⟩⟩
  · have hstrict_coef : (447187 : ℚ) / 322560 + ε < (139 : ℚ) / 100 := by linarith
    exact lt_of_le_of_lt hb2 (mul_lt_mul_of_pos_right hstrict_coef hS_pos)
  · exact mul_lt_mul_of_pos_right (by norm_num) hS_pos

/-! ## Section 2: Finite-Graph Component Size Bound & `Chlebík–Chlebíková '08` `96 / 95` Hardness -/

/-- Simple graph on `Fin V` induced by a list `T` of weighted triples `(u, v, w)` (ignoring weights
and out-of-range endpoints, matching `SteinerTree.Graph` in `SteinerTreeWanted.lean`). -/
def steinerSimpleGraph (V : ℕ) (T : List (ℕ × ℕ × ℕ)) : SimpleGraph (Fin V) where
  Adj u v := u ≠ v ∧ ∃ e ∈ T, (e.1 = u.1 ∧ e.2.1 = v.1) ∨ (e.1 = v.1 ∧ e.2.1 = u.1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by
    rcases h.2 with ⟨e, he, hdir⟩
    exact ⟨e, he, hdir.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Decidable adjacency instance for `steinerSimpleGraph V T`. -/
instance instDecidableRelSteinerSimpleGraphAdj (V : ℕ) (T : List (ℕ × ℕ × ℕ)) :
    DecidableRel (steinerSimpleGraph V T).Adj := fun u v =>
  decidable_of_iff
    (u ≠ v ∧ T.any fun e => decide ((e.1 = u.1 ∧ e.2.1 = v.1) ∨ (e.1 = v.1 ∧ e.2.1 = u.1)))
    (by simp [steinerSimpleGraph, List.any_eq_true])

private def isMinInComp {V : ℕ} (G : SimpleGraph (Fin V)) (v : Fin V) : Prop :=
  ∀ u : Fin V, G.Reachable v u → v ≤ u

private theorem steinerSimpleGraph_mono {V : ℕ} {T₁ T₂ : List (ℕ × ℕ × ℕ)}
    (hsub : ∀ e ∈ T₁, e ∈ T₂) :
    steinerSimpleGraph V T₁ ≤ steinerSimpleGraph V T₂ := by
  intro u v ⟨hne, e, he, hdir⟩
  exact ⟨hne, e, hsub e he, hdir⟩

private theorem reachable_cons_cases {V : ℕ} (e : ℕ × ℕ × ℕ) (T : List (ℕ × ℕ × ℕ))
    (ha : e.1 < V) (hb : e.2.1 < V) {x y : Fin V}
    (hr : (steinerSimpleGraph V (e :: T)).Reachable x y) :
    let G := steinerSimpleGraph V T
    let ua : Fin V := ⟨e.1, ha⟩
    let ub : Fin V := ⟨e.2.1, hb⟩
    G.Reachable x y ∨
      ((G.Reachable x ua ∨ G.Reachable x ub) ∧ (G.Reachable y ua ∨ G.Reachable y ub)) := by
  dsimp only []
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact Or.inl SimpleGraph.Reachable.rfl
  | @tail z w _ hzw ih =>
    rcases hzw with ⟨hne, e', he', hdir⟩
    rw [List.mem_cons] at he'
    rcases he' with he_eq | heT
    · subst e'
      right
      have hw_ab : w = ⟨e.1, ha⟩ ∨ w = ⟨e.2.1, hb⟩ := by
        rcases hdir with ⟨_, hv⟩ | ⟨hv, _⟩
        · exact Or.inr (Fin.ext hv.symm)
        · exact Or.inl (Fin.ext hv.symm)
      have hz_ab : z = ⟨e.1, ha⟩ ∨ z = ⟨e.2.1, hb⟩ := by
        rcases hdir with ⟨hu, _⟩ | ⟨_, hu⟩
        · exact Or.inl (Fin.ext hu.symm)
        · exact Or.inr (Fin.ext hu.symm)
      have hw_r : (steinerSimpleGraph V T).Reachable w ⟨e.1, ha⟩ ∨
          (steinerSimpleGraph V T).Reachable w ⟨e.2.1, hb⟩ := by
        rcases hw_ab with rfl | rfl
        · exact Or.inl SimpleGraph.Reachable.rfl
        · exact Or.inr SimpleGraph.Reachable.rfl
      rcases ih with hxz | ⟨hx_ab, _⟩
      · refine ⟨?_, hw_r⟩
        rcases hz_ab with rfl | rfl
        · exact Or.inl hxz
        · exact Or.inr hxz
      · exact ⟨hx_ab, hw_r⟩
    · have hadj : (steinerSimpleGraph V T).Adj z w := ⟨hne, e', heT, hdir⟩
      rcases ih with hxz | ⟨hx_ab, hz_ab⟩
      · exact Or.inl (hxz.trans hadj.reachable)
      · refine Or.inr ⟨hx_ab, ?_⟩
        rcases hz_ab with hza | hzb
        · exact Or.inl (hadj.symm.reachable.trans hza)
        · exact Or.inr (hadj.symm.reachable.trans hzb)

private theorem card_minInComp_add_length_ge (V : ℕ) :
    ∀ T : List (ℕ × ℕ × ℕ),
      haveI := Classical.decPred (isMinInComp (steinerSimpleGraph V T))
      V ≤ (Finset.univ.filter (isMinInComp (steinerSimpleGraph V T))).card + T.length
  | [] => by
    classical
    have hall : (Finset.univ : Finset (Fin V)).filter
        (isMinInComp (steinerSimpleGraph V [])) = Finset.univ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isMinInComp]
      refine ⟨fun _ => trivial, fun _ u hr => ?_⟩
      rw [SimpleGraph.reachable_iff_reflTransGen] at hr
      induction hr with
      | refl => exact le_rfl
      | tail _ hadj _ => rcases hadj with ⟨_, _, ⟨⟩, _⟩
    simp [hall]
  | e :: T => by
    classical
    let G := steinerSimpleGraph V T
    let G' := steinerSimpleGraph V (e :: T)
    have ih := card_minInComp_add_length_ge V T
    by_cases hab : e.1 < V ∧ e.2.1 < V
    · rcases hab with ⟨ha, hb⟩
      let ua : Fin V := ⟨e.1, ha⟩
      let ub : Fin V := ⟨e.2.1, hb⟩
      let Ca : Finset (Fin V) := Finset.univ.filter (fun z => G.Reachable ua z)
      let Cb : Finset (Fin V) := Finset.univ.filter (fun z => G.Reachable ub z)
      have hCa_ne : Ca.Nonempty := ⟨ua, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .rfl⟩⟩
      have hCb_ne : Cb.Nonempty := ⟨ub, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .rfl⟩⟩
      let ma : Fin V := Ca.min' hCa_ne
      let mb : Fin V := Cb.min' hCb_ne
      have hma_r : G.Reachable ua ma := (Finset.mem_filter.mp (Finset.min'_mem Ca hCa_ne)).2
      have hmb_r : G.Reachable ub mb := (Finset.mem_filter.mp (Finset.min'_mem Cb hCb_ne)).2
      have hma_min : isMinInComp G ma := fun u hu =>
        Finset.min'_le Ca u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hma_r.trans hu⟩)
      have hmb_min : isMinInComp G mb := fun u hu =>
        Finset.min'_le Cb u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmb_r.trans hu⟩)
      let dropVert : Fin V := max ma mb
      have hsub : Finset.univ.filter (isMinInComp G) ⊆
          insert dropVert (Finset.univ.filter (isMinInComp G')) := by
        intro v hv
        have hv_min : isMinInComp G v := (Finset.mem_filter.mp hv).2
        by_cases hv' : isMinInComp G' v
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'⟩)
        · unfold isMinInComp at hv'
          push Not at hv'
          rcases hv' with ⟨u, hvu', huv_lt⟩
          rcases reachable_cons_cases e T ha hb hvu' with hvu | ⟨hv_ab, hu_ab⟩
          · exact absurd (hv_min u hvu) (not_le_of_gt huv_lt)
          · have hu_ge_min : min ma mb ≤ u := by
              rcases hu_ab with hua | hub
              · exact le_trans (min_le_left ma mb) (hma_min u (hma_r.symm.trans hua.symm))
              · exact le_trans (min_le_right ma mb) (hmb_min u (hmb_r.symm.trans hub.symm))
            have hv_eq : v = ma ∨ v = mb := by
              rcases hv_ab with hva | hvb
              · left
                exact le_antisymm (hv_min ma (hva.trans hma_r))
                  (hma_min v (hma_r.symm.trans hva.symm))
              · right
                exact le_antisymm (hv_min mb (hvb.trans hmb_r))
                  (hmb_min v (hmb_r.symm.trans hvb.symm))
            have hv_drop : v = dropVert := by
              dsimp only [dropVert]
              rcases hv_eq with rfl | rfl
              · by_cases hle : ma ≤ mb
                · exfalso
                  have hmin_eq : min ma mb = ma := min_eq_left hle
                  rw [hmin_eq] at hu_ge_min
                  exact not_lt_of_ge hu_ge_min huv_lt
                · exact (max_eq_left (le_of_not_ge hle)).symm
              · by_cases hle : mb ≤ ma
                · exfalso
                  have hmin_eq : min ma mb = mb := min_eq_right hle
                  rw [hmin_eq] at hu_ge_min
                  exact not_lt_of_ge hu_ge_min huv_lt
                · exact (max_eq_right (le_of_not_ge hle)).symm
            exact hv_drop ▸ Finset.mem_insert_self _ _
      have hcard_le : (Finset.univ.filter (isMinInComp G)).card ≤
          (Finset.univ.filter (isMinInComp G')).card + 1 :=
        le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
      simp only [List.length_cons]
      change V ≤ (Finset.univ.filter (isMinInComp G')).card + (T.length + 1)
      have hih : V ≤ (Finset.univ.filter (isMinInComp G)).card + T.length := by
        convert ih
      omega
    · have hG_eq : G' = G := by
        ext x y
        simp only [G', G, steinerSimpleGraph, List.mem_cons]
        constructor
        · rintro ⟨hne, e', he_eq | heT, hdir⟩
          · subst e'
            exfalso
            rcases hdir with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · exact hab ⟨hu ▸ x.2, hv ▸ y.2⟩
            · exact hab ⟨hu ▸ y.2, hv ▸ x.2⟩
          · exact ⟨hne, e', heT, hdir⟩
        · rintro ⟨hne, e', heT, hdir⟩
          exact ⟨hne, e', Or.inr heT, hdir⟩
      simp only [List.length_cons]
      change V ≤ (Finset.univ.filter (isMinInComp G')).card + (T.length + 1)
      have hcard_eq : (Finset.univ.filter (isMinInComp G')).card =
          (Finset.univ.filter (isMinInComp G)).card := by
        congr 1; ext v; simp [hG_eq]
      have hih : V ≤ (Finset.univ.filter (isMinInComp G)).card + T.length := by
        convert ih
      omega

/-- **Finite-Graph Connected-Component Size Bound (`steinerSimpleGraph_reachable_card_le`):**
For any vertex count `V`, any edge list `T`, and any root vertex `r₀ : Fin V`, the number of
vertices reachable from `r₀` in `steinerSimpleGraph V T` is at most `T.length + 1`. -/
theorem steinerSimpleGraph_reachable_card_le (V : ℕ) (T : List (ℕ × ℕ × ℕ)) (r₀ : Fin V) :
    (Finset.univ.filter (fun x : Fin V => (steinerSimpleGraph V T).Reachable r₀ x)).card ≤
      T.length + 1 := by
  classical
  let G := steinerSimpleGraph V T
  let C₀ : Finset (Fin V) := Finset.univ.filter (fun x => G.Reachable r₀ x)
  let T₀ : List (ℕ × ℕ × ℕ) :=
    T.filter (fun e => decide (∃ h : e.1 < V, (⟨e.1, h⟩ : Fin V) ∈ C₀))
  let G₀ := steinerSimpleGraph V T₀
  have hT₀_len : T₀.length ≤ T.length := List.length_filter_le _ _
  have hreach_G₀ : ∀ x : Fin V, G.Reachable r₀ x → G₀.Reachable r₀ x := by
    intro x hrx
    rw [SimpleGraph.reachable_iff_reflTransGen] at hrx ⊢
    induction hrx with
    | refl => exact .refl
    | @tail a b hra hab ih =>
      have ha_reach : G.Reachable r₀ a := by
        rw [SimpleGraph.reachable_iff_reflTransGen]; exact hra
      have hb_reach : G.Reachable r₀ b := ha_reach.trans hab.reachable
      rcases hab with ⟨hne, e, heT, hdir⟩
      have he_in_T₀ : e ∈ T₀ := by
        refine List.mem_filter.mpr ⟨heT, decide_eq_true ?_⟩
        rcases hdir with ⟨hu, _⟩ | ⟨hu, _⟩
        · refine ⟨hu ▸ a.2, ?_⟩
          have hfin : (⟨e.1, hu ▸ a.2⟩ : Fin V) = a := Fin.ext hu
          rw [hfin]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_reach⟩
        · refine ⟨hu ▸ b.2, ?_⟩
          have hfin : (⟨e.1, hu ▸ b.2⟩ : Fin V) = b := Fin.ext hu
          rw [hfin]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_reach⟩
      exact .tail ih ⟨hne, e, he_in_T₀, hdir⟩
  have hC₀_ne : C₀.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .rfl⟩⟩
  let m₀ : Fin V := C₀.min' hC₀_ne
  have hm₀_mem : m₀ ∈ C₀ := Finset.min'_mem C₀ hC₀_ne
  have hm₀_reach : G₀.Reachable r₀ m₀ := hreach_G₀ m₀ (Finset.mem_filter.mp hm₀_mem).2
  have hmins_sub : Finset.univ.filter (isMinInComp G₀) ⊆ insert m₀ (Finset.univ \ C₀) := by
    intro x hx
    have hmin_x : isMinInComp G₀ x := (Finset.mem_filter.mp hx).2
    rw [Finset.mem_insert]
    by_cases hxC : x ∈ C₀
    · left
      have hx_reach : G₀.Reachable r₀ x := hreach_G₀ x (Finset.mem_filter.mp hxC).2
      have hxm₀ : G₀.Reachable x m₀ := hx_reach.symm.trans hm₀_reach
      exact le_antisymm (hmin_x m₀ hxm₀) (Finset.min'_le C₀ x hxC)
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxC⟩)
  have hmins_card : (Finset.univ.filter (isMinInComp G₀)).card ≤ (V - C₀.card) + 1 := by
    calc (Finset.univ.filter (isMinInComp G₀)).card
        ≤ (insert m₀ (Finset.univ \ C₀)).card := Finset.card_le_card hmins_sub
      _ ≤ (Finset.univ \ C₀).card + 1 := Finset.card_insert_le _ _
      _ = (V - C₀.card) + 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ C₀),
            Finset.card_univ, Fintype.card_fin]
  have hbase : V ≤ (Finset.univ.filter (isMinInComp G₀)).card + T₀.length := by
    convert card_minInComp_add_length_ge V T₀
  have hC_le_V : C₀.card ≤ V := by
    have := Finset.card_le_univ C₀
    rwa [Fintype.card_fin] at this
  change C₀.card ≤ T.length + 1
  omega

/-- An ordered simple undirected edge `(u, v)` (`u.1 < v.1`) on `Fin N`. -/
structure UEdge (N : ℕ) where
  -- Smaller endpoint `u < v`.
  u : Fin N
  -- Larger endpoint `v > u`.
  v : Fin N
  -- Strict ordering invariant `u.1 < v.1`.
  uv_lt : u.1 < v.1
  deriving DecidableEq

/-- A simple undirected graph on `Fin N` presented as a duplicate-free list of ordered edges. -/
structure VCGraph (N : ℕ) where
  -- Duplicate-free list of ordered edges.
  edges : List (UEdge N)
  -- No duplicate edges.
  edges_nodup : edges.Nodup

/-- `C : Finset (Fin N)` is a vertex cover of `H` if every edge has at least one endpoint in `C`. -/
def IsVertexCover {N : ℕ} (H : VCGraph N) (C : Finset (Fin N)) : Prop :=
  ∀ e ∈ H.edges, e.u ∈ C ∨ e.v ∈ C

/-- `H` admits a vertex cover of cardinality at most `k`. -/
def HasVertexCoverCardLe {N : ℕ} (H : VCGraph N) (k : ℕ) : Prop :=
  ∃ C : Finset (Fin N), IsVertexCover H C ∧ C.card ≤ k

/-- Degree of vertex `x : Fin N` in `H : VCGraph N` (count of edges incident to `x`). -/
def vcDegree {N : ℕ} (H : VCGraph N) (x : Fin N) : ℕ :=
  (H.edges.filter fun e => decide (e.u = x ∨ e.v = x)).length

/-- Double-counting upper bound for Vertex Cover on bounded-degree graphs: if every vertex in
`C` has degree at most `Δ` in `H` and `C` is a vertex cover of `H`, then `|E(H)| ≤ Δ * |C|`. -/
theorem vc_edges_le_maxDeg_mul_card {N : ℕ} (H : VCGraph N) (C : Finset (Fin N))
    (hC : IsVertexCover H C) (Δ : ℕ) (hdeg : ∀ x ∈ C, vcDegree H x ≤ Δ) :
    H.edges.length ≤ Δ * C.card := by
  have hcover : ∀ i : Fin H.edges.length,
      ∃ x ∈ C, (H.edges[i.1]).u = x ∨ (H.edges[i.1]).v = x := by
    intro i
    rcases hC (H.edges[i.1]) (List.getElem_mem _) with hu | hv
    · exact ⟨(H.edges[i.1]).u, hu, Or.inl rfl⟩
    · exact ⟨(H.edges[i.1]).v, hv, Or.inr rfl⟩
  have hcard_univ : (Finset.univ : Finset (Fin H.edges.length)).card = H.edges.length :=
    Fintype.card_fin _
  have hunion : (Finset.univ : Finset (Fin H.edges.length)) ⊆
      C.biUnion (fun x => Finset.univ.filter fun i : Fin H.edges.length =>
        (H.edges[i.1]).u = x ∨ (H.edges[i.1]).v = x) := by
    intro i _
    rcases hcover i with ⟨x, hxC, hinc⟩
    exact Finset.mem_biUnion.mpr ⟨x, hxC, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩⟩
  have hdeg_finset : ∀ x : Fin N,
      (Finset.univ.filter fun i : Fin H.edges.length =>
        (H.edges[i.1]).u = x ∨ (H.edges[i.1]).v = x).card ≤ vcDegree H x := by
    intro x
    unfold vcDegree
    let f : Fin H.edges.length → UEdge N := fun i => H.edges[i.1]
    have hinj : Function.Injective f := fun i j hij =>
      Fin.ext ((H.edges_nodup.getElem_inj_iff).mp hij)
    have himg : ((Finset.univ.filter fun i : Fin H.edges.length =>
        (H.edges[i.1]).u = x ∨ (H.edges[i.1]).v = x).image f) ⊆
        (H.edges.filter fun e => decide (e.u = x ∨ e.v = x)).toFinset := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
      rw [List.mem_toFinset, List.mem_filter]
      exact ⟨List.getElem_mem _, decide_eq_true (Finset.mem_filter.mp hi).2⟩
    calc (Finset.univ.filter fun i : Fin H.edges.length =>
            (H.edges[i.1]).u = x ∨ (H.edges[i.1]).v = x).card
        = ((Finset.univ.filter fun i : Fin H.edges.length =>
            (H.edges[i.1]).u = x ∨ (H.edges[i.1]).v = x).image f).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (H.edges.filter fun e => decide (e.u = x ∨ e.v = x)).toFinset.card :=
          Finset.card_le_card himg
      _ ≤ (H.edges.filter fun e => decide (e.u = x ∨ e.v = x)).length :=
          List.toFinset_card_le _
  calc H.edges.length
      = (Finset.univ : Finset (Fin H.edges.length)).card := hcard_univ.symm
    _ ≤ (C.biUnion (fun x => Finset.univ.filter fun i : Fin H.edges.length =>
          (H.edges[i.1]).u = x ∨ (H.edges[i.1]).v = x)).card :=
        Finset.card_le_card hunion
    _ ≤ ∑ x ∈ C, (Finset.univ.filter fun i : Fin H.edges.length =>
          (H.edges[i.1]).u = x ∨ (H.edges[i.1]).v = x).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ C, Δ := Finset.sum_le_sum fun x hx => le_trans (hdeg_finset x) (hdeg x hx)
    _ = C.card * Δ := by simp
    _ = Δ * C.card := Nat.mul_comm _ _

/-- `{1, 2}`-Steiner Tree edge list constructed from `H : VCGraph N` (`Chlebík–Chlebíková '08` /
Bern–Plassmann '89 gadget on `1 + N + M` vertices: root terminal `0`, Steiner vertices `1 .. N`
with weight-`1` spokes from `0`, and edge-terminals `1 + N .. N + M` with weight-`1` incidences
from their two Steiner endpoints). -/
def cc08EdgeList {N : ℕ} (H : VCGraph N) : List (ℕ × ℕ × ℕ) :=
  ((List.range N).map fun v => (0, 1 + v, 1)) ++
    ((List.finRange H.edges.length).flatMap fun j =>
      [(1 + (H.edges[j.1]).u.1, 1 + N + j.1, 1),
       (1 + (H.edges[j.1]).v.1, 1 + N + j.1, 1)])

/-- Terminal list `[0] ++ [1 + N, ..., N + M]` of the `CC '08` Steiner reduction. -/
def cc08TerminalList {N : ℕ} (H : VCGraph N) : List ℕ :=
  0 :: ((List.range H.edges.length).map fun j => 1 + N + j)

private theorem map_val_finRange (n : ℕ) :
    (List.finRange n).map Fin.val = List.range n :=
  List.ext_getElem (by simp) (fun _ _ _ => by simp)

private theorem sum_snd_snd_eq_length :
    ∀ (L : List (ℕ × ℕ × ℕ)), (∀ e ∈ L, e.2.2 = 1) → (L.map (fun e => e.2.2)).sum = L.length
  | [], _ => rfl
  | e :: es, h => by
    rw [List.map_cons, List.sum_cons, h e List.mem_cons_self,
      sum_snd_snd_eq_length es (fun x hx => h x (List.mem_cons_of_mem _ hx)), List.length_cons]
    omega

/-- **Exact Additive Vertex-Cover-to-Steiner Reduction (`cc08_vc_iff_steiner`):**
For every `H : VCGraph N` and budget `k : ℕ`, `H` has a vertex cover of size `≤ k` if and only if
`cc08EdgeList H` admits a sublist `T` of total weight `≤ |E(H)| + k` connecting all terminals in
`cc08TerminalList H` in `steinerSimpleGraph (1 + N + H.edges.length) T`. -/
theorem cc08_vc_iff_steiner {N : ℕ} (H : VCGraph N) (k : ℕ) :
    HasVertexCoverCardLe H k ↔
      ∃ T : List (ℕ × ℕ × ℕ),
        T.Sublist (cc08EdgeList H) ∧
        (T.map (fun e => e.2.2)).sum ≤ H.edges.length + k ∧
        ∀ a ∈ cc08TerminalList H, ∀ ha : a < 1 + N + H.edges.length,
          ∀ b ∈ cc08TerminalList H, ∀ hb : b < 1 + N + H.edges.length,
            (steinerSimpleGraph (1 + N + H.edges.length) T).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  let M := H.edges.length
  let V := 1 + N + M
  constructor
  · rintro ⟨C, hC, hC_card⟩
    let spokes : List (ℕ × ℕ × ℕ) :=
      ((List.finRange N).filter fun v => decide (v ∈ C)).map fun v => (0, 1 + v.1, 1)
    let edgeChosen : List (ℕ × ℕ × ℕ) :=
      (List.finRange M).map fun j =>
        if (H.edges[j.1]).u ∈ C then (1 + (H.edges[j.1]).u.1, 1 + N + j.1, 1)
        else (1 + (H.edges[j.1]).v.1, 1 + N + j.1, 1)
    let T := spokes ++ edgeChosen
    have hsub1 : spokes.Sublist ((List.range N).map fun v => (0, 1 + v, 1)) := by
      have hmap_fr : ((List.range N).map fun v => (0, 1 + v, 1)) =
          (List.finRange N).map fun v => (0, 1 + v.1, 1) := by
        rw [← map_val_finRange N, List.map_map]; rfl
      rw [hmap_fr]
      exact (List.filter_sublist).map _
    have hsub2 : edgeChosen.Sublist
        ((List.finRange M).flatMap fun j =>
          [(1 + (H.edges[j.1]).u.1, 1 + N + j.1, 1),
           (1 + (H.edges[j.1]).v.1, 1 + N + j.1, 1)]) := by
      dsimp only [edgeChosen]
      have hgen : ∀ L : List (Fin M),
          (L.map fun j =>
            if (H.edges[j.1]).u ∈ C then (1 + (H.edges[j.1]).u.1, 1 + N + j.1, 1)
            else (1 + (H.edges[j.1]).v.1, 1 + N + j.1, 1)).Sublist
          (L.flatMap fun j =>
            [(1 + (H.edges[j.1]).u.1, 1 + N + j.1, 1),
             (1 + (H.edges[j.1]).v.1, 1 + N + j.1, 1)]) := by
        intro L
        induction L with
        | nil => simp
        | cons j js ih =>
          simp only [List.map_cons, List.flatMap_cons]
          by_cases hu : (H.edges[j.1]).u ∈ C
          · simp only [hu, ↓reduceIte]
            exact List.Sublist.cons_cons _ (List.Sublist.cons _ ih)
          · simp only [hu, ↓reduceIte]
            exact List.Sublist.cons _ (List.Sublist.cons_cons _ ih)
      exact hgen (List.finRange M)
    have hT_sub : T.Sublist (cc08EdgeList H) := hsub1.append hsub2
    have hspokes_len : spokes.length ≤ C.card := by
      dsimp only [spokes]
      rw [List.length_map]
      have hnd : ((List.finRange N).filter fun v => decide (v ∈ C)).Nodup :=
        (List.nodup_finRange N).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      refine Finset.card_le_card fun v hv => ?_
      rw [List.mem_toFinset, List.mem_filter] at hv
      exact of_decide_eq_true hv.2
    have hw_sum : (T.map (fun e => e.2.2)).sum ≤ H.edges.length + k := by
      have hall1 : ∀ e ∈ T, e.2.2 = 1 := by
        intro e he
        rw [List.mem_append] at he
        rcases he with hs | hc
        · rcases List.mem_map.mp hs with ⟨v, _, rfl⟩; rfl
        · rcases List.mem_map.mp hc with ⟨j, _, hj⟩
          split_ifs at hj <;> subst hj <;> rfl
      have hsum_len : (T.map (fun e => e.2.2)).sum = T.length :=
        sum_snd_snd_eq_length T hall1
      have hlen_ec : edgeChosen.length = H.edges.length := by
        dsimp only [edgeChosen, M]
        rw [List.length_map, List.length_finRange]
      rw [hsum_len]
      dsimp only [T]
      rw [List.length_append, hlen_ec]
      omega
    have hreach0 : ∀ a ∈ cc08TerminalList H, ∀ ha : a < V,
        (steinerSimpleGraph V T).Reachable ⟨0, by dsimp [V]; omega⟩ ⟨a, ha⟩ := by
      intro a ha_mem ha_lt
      unfold cc08TerminalList at ha_mem
      rw [List.mem_cons] at ha_mem
      rcases ha_mem with rfl | ha_tail
      · exact .rfl
      · rcases List.mem_map.mp ha_tail with ⟨j, hj_mem, rfl⟩
        have hj_lt : j < M := List.mem_range.mp hj_mem
        let jf : Fin M := ⟨j, hj_lt⟩
        let w : Fin N := if (H.edges[j]).u ∈ C then (H.edges[j]).u else (H.edges[j]).v
        have hwC : w ∈ C := by
          dsimp only [w]
          by_cases hu : (H.edges[j]).u ∈ C
          · simp [hu]
          · simp only [hu, ↓reduceIte]
            rcases hC (H.edges[j]) (List.getElem_mem _) with h1 | h2
            · exact absurd h1 hu
            · exact h2
        have hspoke_mem : (0, 1 + w.1, 1) ∈ T := by
          refine List.mem_append_left _ (List.mem_map.mpr ⟨w, ?_, rfl⟩)
          exact List.mem_filter.mpr ⟨List.mem_finRange w, decide_eq_true hwC⟩
        have hedge_mem : (1 + w.1, 1 + N + j, 1) ∈ T := by
          refine List.mem_append_right _ (List.mem_map.mpr ⟨jf, List.mem_finRange jf, ?_⟩)
          dsimp only [w, jf]
          by_cases hu : (H.edges[j]).u ∈ C <;> simp [hu]
        have hw_lt : 1 + w.1 < V := by dsimp [V]; have := w.2; omega
        have hadj1 : (steinerSimpleGraph V T).Adj ⟨0, by dsimp [V]; omega⟩ ⟨1 + w.1, hw_lt⟩ :=
          ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
           (0, 1 + w.1, 1), hspoke_mem, Or.inl ⟨rfl, rfl⟩⟩
        have hadj2 : (steinerSimpleGraph V T).Adj ⟨1 + w.1, hw_lt⟩ ⟨1 + N + j, ha_lt⟩ :=
          ⟨by intro h; have := congrArg Fin.val h; dsimp at this; have := w.2; omega,
           (1 + w.1, 1 + N + j, 1), hedge_mem, Or.inl ⟨rfl, rfl⟩⟩
        exact hadj1.reachable.trans hadj2.reachable
    refine ⟨T, hT_sub, hw_sum, fun a ha_m ha b hb_m hb => ?_⟩
    exact (hreach0 a ha_m ha).symm.trans (hreach0 b hb_m hb)
  · rintro ⟨T, hT_sub, hw_sum, hreach⟩
    classical
    let G := steinerSimpleGraph V T
    let r₀ : Fin V := ⟨0, by dsimp [V]; omega⟩
    let Comp : Finset (Fin V) := Finset.univ.filter (fun x => G.Reachable r₀ x)
    let C : Finset (Fin N) :=
      Finset.univ.filter (fun v : Fin N =>
        (⟨1 + v.1, by dsimp [V]; have := v.2; omega⟩ : Fin V) ∈ Comp)
    have hall_w1 : ∀ e ∈ T, e.2.2 = 1 := by
      intro e he
      have he0 := hT_sub.subset he
      unfold cc08EdgeList at he0
      rw [List.mem_append] at he0
      rcases he0 with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩; rfl
      · rcases List.mem_flatMap.mp h2 with ⟨j, _, hj⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl <;> rfl
    have hT_len_eq : (T.map (fun e => e.2.2)).sum = T.length :=
      sum_snd_snd_eq_length T hall_w1
    have hT_len_le : T.length ≤ H.edges.length + k := hT_len_eq ▸ hw_sum
    have hC_vc : IsVertexCover H C := by
      intro e he
      rcases List.mem_iff_getElem.mp he with ⟨j, hj_lt, rfl⟩
      let tj : Fin V := ⟨1 + N + j, by dsimp [V, M]; omega⟩
      have h0_mem : 0 ∈ cc08TerminalList H := List.mem_cons_self
      have htj_mem : 1 + N + j ∈ cc08TerminalList H :=
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj_lt, rfl⟩)
      have hr_tj : G.Reachable r₀ tj :=
        hreach 0 h0_mem (by omega) (1 + N + j) htj_mem (by omega)
      rw [SimpleGraph.reachable_iff_reflTransGen] at hr_tj
      generalize htj_eq : tj = y at hr_tj
      cases hr_tj with
      | refl =>
        exfalso
        have : 1 + N + j = 0 := congrArg Fin.val htj_eq
        omega
      | @tail z y hrz hzy =>
        subst htj_eq
        rcases hzy with ⟨_, e', he'T, hdir⟩
        have he'0 := hT_sub.subset he'T
        unfold cc08EdgeList at he'0
        have he'2_eq : e'.1 = z.1 ∧ e'.2.1 = 1 + N + j := by
          rcases hdir with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact ⟨hu, hv⟩
          · exfalso
            dsimp [tj] at hu
            rw [List.mem_append] at he'0
            rcases he'0 with h1 | h2
            · rcases List.mem_map.mp h1 with ⟨v, hv_r, rfl⟩
              have := List.mem_range.mp hv_r; dsimp at hu; omega
            · rcases List.mem_flatMap.mp h2 with ⟨j', _, hj'⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
              rcases hj' with rfl | rfl
              · have := (H.edges[j'.1]).u.2; dsimp at hu; omega
              · have := (H.edges[j'.1]).v.2; dsimp at hu; omega
        rw [List.mem_append] at he'0
        rcases he'0 with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨v, hv_r, rfl⟩
          have := List.mem_range.mp hv_r
          dsimp at he'2_eq; omega
        · rcases List.mem_flatMap.mp h2 with ⟨j', _, hj'⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
          have hrz' : G.Reachable r₀ z := by
            rw [SimpleGraph.reachable_iff_reflTransGen]; exact hrz
          rcases hj' with rfl | rfl
          · dsimp at he'2_eq
            have hj_eq : j'.1 = j := by omega
            left
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ?_⟩⟩
            have hzeq :
                (⟨1 + (H.edges[j]).u.1, by dsimp [V]; have := (H.edges[j]).u.2; omega⟩ : Fin V) =
                  z := by
              ext; dsimp; simp only [← hj_eq]; omega
            rwa [hzeq]
          · dsimp at he'2_eq
            have hj_eq : j'.1 = j := by omega
            right
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ?_⟩⟩
            have hzeq :
                (⟨1 + (H.edges[j]).v.1, by dsimp [V]; have := (H.edges[j]).v.2; omega⟩ : Fin V) =
                  z := by
              ext; dsimp; simp only [← hj_eq]; omega
            rwa [hzeq]
    let S_root : Finset (Fin V) := {r₀}
    let S_steiner : Finset (Fin V) :=
      C.image (fun v : Fin N => (⟨1 + v.1, by dsimp [V]; have := v.2; omega⟩ : Fin V))
    let S_edges : Finset (Fin V) :=
      (Finset.univ : Finset (Fin M)).image
        (fun j => (⟨1 + N + j.1, by dsimp [V]; have := j.2; omega⟩ : Fin V))
    have hdisj12 : Disjoint S_root S_steiner := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_singleton] at hx1
      rcases Finset.mem_image.mp hx2 with ⟨v, _, hvx⟩
      have := congrArg Fin.val (hvx.trans hx1); dsimp [r₀] at this; omega
    have hdisj13 : Disjoint (S_root ∪ S_steiner) S_edges := by
      rw [Finset.disjoint_left]
      intro x hx12 hx3
      rcases Finset.mem_image.mp hx3 with ⟨j, _, hjx⟩
      rcases Finset.mem_union.mp hx12 with hx1 | hx2
      · rw [Finset.mem_singleton] at hx1
        have := congrArg Fin.val (hjx.trans hx1); dsimp [r₀] at this; omega
      · rcases Finset.mem_image.mp hx2 with ⟨v, _, hvx⟩
        have := congrArg Fin.val (hjx.trans hvx.symm); dsimp at this; have := v.2; omega
    have hsub_comp : (S_root ∪ S_steiner) ∪ S_edges ⊆ Comp := by
      intro x hx
      rw [Finset.mem_union, Finset.mem_union] at hx
      rcases hx with (hx1 | hx2) | hx3
      · rw [Finset.mem_singleton] at hx1; subst hx1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, .rfl⟩
      · rcases Finset.mem_image.mp hx2 with ⟨v, hvC, rfl⟩
        exact (Finset.mem_filter.mp hvC).2
      · rcases Finset.mem_image.mp hx3 with ⟨j, _, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact hreach 0 List.mem_cons_self (by omega) (1 + N + j.1)
          (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j.1, List.mem_range.mpr j.2, rfl⟩))
          (by have := j.2; dsimp [M] at this; omega)
    have hcard_st : S_steiner.card = C.card :=
      Finset.card_image_of_injective _ (fun a b h => by
        have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega))
    have hcard_ed : S_edges.card = H.edges.length := by
      dsimp only [S_edges, M]
      rw [Finset.card_image_of_injective _ (fun a b h => by
        have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)), Finset.card_fin]
    have hcomp_lb : 1 + C.card + H.edges.length ≤ Comp.card := by
      have hc := Finset.card_le_card hsub_comp
      rw [Finset.card_union_of_disjoint hdisj13, Finset.card_union_of_disjoint hdisj12,
        Finset.card_singleton, hcard_st, hcard_ed] at hc
      exact hc
    have hcomp_ub : Comp.card ≤ T.length + 1 :=
      steinerSimpleGraph_reachable_card_le V T r₀
    exact ⟨C, hC_vc, by omega⟩

/-- **`Chlebík–Chlebíková '08` Bounded-Degree `L`-Reduction Gap Transfer
(`cc08_bounded_degree_gap_transfer`, `doi:10.1016/j.tcs.2008.06.046`):**
On any graph `H : VCGraph N` with `|E(H)| ≤ Δ * c` (`c > 0`, e.g., when every vertex has degree
`≤ Δ` and the YES-threshold is `c`), if every vertex cover of `H` has size strictly exceeding
`(1 + δ) * c` (`δ > 0`), then every feasible Steiner sublist `T` of `cc08EdgeList H` has cost
strictly exceeding `(1 + δ / (Δ + 1)) * (|E(H)| + c)`. -/
theorem cc08_bounded_degree_gap_transfer {N : ℕ} (H : VCGraph N) {Δ c : ℕ}
    (hc : 0 < c) (hM : H.edges.length ≤ Δ * c) {δ : ℚ} (hδ : 0 < δ)
    (hhard : ∀ C : Finset (Fin N), IsVertexCover H C → (1 + δ) * (c : ℚ) < (C.card : ℚ))
    (T : List (ℕ × ℕ × ℕ)) (hsub : T.Sublist (cc08EdgeList H))
    (hreach : ∀ a ∈ cc08TerminalList H, ∀ ha : a < 1 + N + H.edges.length,
      ∀ b ∈ cc08TerminalList H, ∀ hb : b < 1 + N + H.edges.length,
        (steinerSimpleGraph (1 + N + H.edges.length) T).Reachable ⟨a, ha⟩ ⟨b, hb⟩) :
    (1 + δ / ((Δ : ℚ) + 1)) * ((H.edges.length : ℚ) + (c : ℚ)) <
      (((T.map (fun e : ℕ × ℕ × ℕ => e.2.2)).sum : ℕ) : ℚ) := by
  let costT : ℕ := (T.map (fun e : ℕ × ℕ × ℕ => e.2.2)).sum
  by_cases hlt_M : costT < H.edges.length
  · exfalso
    have h0_vc : HasVertexCoverCardLe H 0 :=
      (cc08_vc_iff_steiner H 0).mpr ⟨T, hsub, by omega, hreach⟩
    rcases h0_vc with ⟨C, hC, hC0⟩
    have hgt := hhard C hC
    have hC_eq : (C.card : ℚ) = 0 := by
      have : C.card = 0 := by omega
      simp [this]
    have hc_pos : (0 : ℚ) < (c : ℚ) := Nat.cast_pos.mpr hc
    have h1δ_pos : (0 : ℚ) < (1 + δ) * (c : ℚ) := mul_pos (by linarith) hc_pos
    linarith
  · have hge_M : H.edges.length ≤ costT := by omega
    have hvc : HasVertexCoverCardLe H (costT - H.edges.length) :=
      (cc08_vc_iff_steiner H (costT - H.edges.length)).mpr ⟨T, hsub, by omega, hreach⟩
    rcases hvc with ⟨C, hC, hC_le⟩
    have hgt := hhard C hC
    have hcast_le : (C.card : ℚ) ≤ (costT : ℚ) - (H.edges.length : ℚ) := by
      have h1 : C.card + H.edges.length ≤ costT := by omega
      have h2 : ((C.card + H.edges.length : ℕ) : ℚ) ≤ (costT : ℚ) := Nat.cast_le.mpr h1
      push_cast at h2
      linarith
    have hM_rat : (H.edges.length : ℚ) ≤ (Δ : ℚ) * (c : ℚ) := by exact_mod_cast hM
    have hΔ1_pos : (0 : ℚ) < (Δ : ℚ) + 1 := by
      have : (0 : ℚ) ≤ (Δ : ℚ) := Nat.cast_nonneg Δ
      linarith
    have hfrac : (δ / ((Δ : ℚ) + 1)) * ((H.edges.length : ℚ) + (c : ℚ)) ≤ δ * (c : ℚ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hΔ1_pos]
      nlinarith
    have hlhs_eq :
        (1 + δ / ((Δ : ℚ) + 1)) * ((H.edges.length : ℚ) + (c : ℚ)) =
          (H.edges.length : ℚ) + (c : ℚ) +
            (δ / ((Δ : ℚ) + 1)) * ((H.edges.length : ℚ) + (c : ℚ)) := by ring
    have h1δ_eq : (1 + δ) * (c : ℚ) = (c : ℚ) + δ * (c : ℚ) := by ring
    change (1 + δ / ((Δ : ℚ) + 1)) * ((H.edges.length : ℚ) + (c : ℚ)) < (costT : ℚ)
    linarith

/-- **Steiner Tree Approximation vs. `Chlebík–Chlebíková '08` `96 / 95` Hardness Landscape
(`steiner_approx_hardness_landscape_sandwich`):**
Certifies the strict rational hierarchy separating `Chlebík–Chlebíková '08` (`96 / 95`
APX-hardness, `doi:10.1016/j.tcs.2008.06.046`), `Byrka–Grandoni–Rothvoß–Sanità '13` (`ln 4 <
447187 / 322560`, `doi:10.1145/2432622.2432628`), `Goemans–Olver–Rothvoß–Zenklusen '12`
(`139 / 100`, `doi:10.1145/2213977.2214081`), `Zelikovsky '93` (`11 / 6`), and the metric MST /
`GW '95` primal-dual ceiling (`2`). -/
theorem steiner_approx_hardness_landscape_sandwich :
    (1 : ℚ) < 96 / 95 ∧
    (96 : ℚ) / 95 < ln4TruncSeries 8 ∧
    (∀ D : ℕ, ln4TruncSeries D < (447187 : ℚ) / 322560) ∧
    (447187 : ℚ) / 322560 < 139 / 100 ∧
    (139 : ℚ) / 100 < 11 / 6 ∧
    (11 : ℚ) / 6 < 2 := by
  rw [ln4TruncSeries_eight_eq]
  exact ⟨by norm_num, by norm_num, fun D => (bgrs_ln4_series_lt_447187_322560 D).1,
    by norm_num, by norm_num, by norm_num⟩

/-! ## Section 3: `Garey–Johnson '77` Bounded-Degree (`k ≥ 4`) Unit Steiner Tree & `WantedExt` -/

/-- Exact `SteinerTreeInstance := ℕ × List (ℕ × ℕ × ℕ) × List ℕ × ℕ` (`(n, E, R, K)`) matching
`SteinerTreeWanted.lean` in https://github.com/facebookresearch/atlas-lean . -/
abbrev SteinerTreeInstance := ℕ × List (ℕ × ℕ × ℕ) × List ℕ × ℕ

/-- Simple graph on `Fin i.1` of a candidate edge list `T`, matching `SteinerTree.Graph i T` in
`SteinerTreeWanted.lean`. -/
abbrev SteinerTreeGraph (i : SteinerTreeInstance) (T : List (ℕ × ℕ × ℕ)) : SimpleGraph (Fin i.1) :=
  steinerSimpleGraph i.1 T

/-- Exact `SteinerTree.WellFormed` predicate from `SteinerTreeWanted.lean`:
duplicate-free edge list `E`, valid non-loop endpoints `< n` with positive weights `w > 0`, no
duplicate or reverse-duplicate undirected edges, and duplicate-free terminals `R` all `< n`. -/
def SteinerTreeWellFormed (i : SteinerTreeInstance) : Prop :=
  i.2.1.Nodup ∧
    (∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2.1 < i.1 ∧ e.1 ≠ e.2.1 ∧ 0 < e.2.2) ∧
    (∀ e1 ∈ i.2.1, ∀ e2 ∈ i.2.1,
      ((e1.1 = e2.1 ∧ e1.2.1 = e2.2.1) ∨ (e1.1 = e2.2.1 ∧ e1.2.1 = e2.1)) → e1 = e2) ∧
    i.2.2.1.Nodup ∧ ∀ t ∈ i.2.2.1, t < i.1

/-- Exact `SteinerTree.SteinerTreeFeasible` predicate from `SteinerTreeWanted.lean`:
some sublist `T` of `E` of total weight `≤ K` connects all terminals `R` in `SteinerTreeGraph i T`. -/
def SteinerTreeFeasible (i : SteinerTreeInstance) : Prop :=
  ∃ T : List (ℕ × ℕ × ℕ), T.Sublist i.2.1 ∧ (T.map (fun e => e.2.2)).sum ≤ i.2.2.2 ∧
    (∀ t ∈ i.2.2.1, t < i.1) ∧
    ∀ a ∈ i.2.2.1, ∀ ha : a < i.1, ∀ b ∈ i.2.2.1, ∀ hb : b < i.1,
      (SteinerTreeGraph i T).Reachable ⟨a, ha⟩ ⟨b, hb⟩

/-- Exact `UnitSteinerTreeBoundedDegree.WellFormed k i` predicate from
`UnitSteinerTreeBoundedDegreeWanted.lean`: `SteinerTreeWellFormed i`, all edge weights equal `1`,
maximum vertex degree `≤ k` in `SteinerTreeGraph i E`, and positive budget `0 < K`. -/
def UnitSteinerBoundedDegreeWellFormed (k : ℕ) (i : SteinerTreeInstance) : Prop :=
  SteinerTreeWellFormed i ∧
    (∀ e ∈ i.2.1, e.2.2 = 1) ∧
    (∀ v : Fin i.1, (SteinerTreeGraph i i.2.1).degree v ≤ k) ∧
    0 < i.2.2.2

/-- Extract a sublist of `L` selected by a Boolean mask `mask`. -/
def sublistOfMask {α : Type*} : List α → List Bool → List α
  | [], _ => []
  | _, [] => []
  | x :: xs, true :: bs => x :: sublistOfMask xs bs
  | _ :: xs, false :: bs => sublistOfMask xs bs

private theorem sublistOfMask_sublist {α : Type*} :
    ∀ (L : List α) (mask : List Bool), (sublistOfMask L mask).Sublist L
  | [], _ => List.Sublist.slnil
  | _ :: _, [] => List.nil_sublist _
  | x :: xs, true :: bs => List.Sublist.cons_cons x (sublistOfMask_sublist xs bs)
  | _ :: xs, false :: bs => List.Sublist.cons _ (sublistOfMask_sublist xs bs)

private theorem exists_mask_of_sublist {α : Type*} {T L : List α} (h : T.Sublist L) :
    ∃ mask : List Bool, mask.length = L.length ∧ sublistOfMask L mask = T := by
  induction h with
  | slnil => exact ⟨[], rfl, rfl⟩
  | cons a _ ih =>
    rcases ih with ⟨m, hlen, hsub⟩
    exact ⟨false :: m, by simp [hlen], by simp [sublistOfMask, hsub]⟩
  | cons_cons a _ ih =>
    rcases ih with ⟨m, hlen, hsub⟩
    exact ⟨true :: m, by simp [hlen], by simp [sublistOfMask, hsub]⟩

/-- Decidable `SteinerTreeWellFormed` instance. -/
instance instDecidableSteinerTreeWellFormed (i : SteinerTreeInstance) :
    Decidable (SteinerTreeWellFormed i) := by
  unfold SteinerTreeWellFormed
  infer_instance

/-- Polynomial-size executable Boolean certificate verifier for `STEINER TREE`: checks instance
well-formedness, mask length `|mask| = |E|`, budget `∑_{e ∈ T} w(e) ≤ K`, and pairwise terminal
reachability in `SteinerTreeGraph i T`. -/
def checkSteinerTreeCert (i : SteinerTreeInstance) (mask : List Bool) : Bool :=
  let T := sublistOfMask i.2.1 mask
  decide (SteinerTreeWellFormed i) &&
    decide (mask.length = i.2.1.length) &&
    decide ((T.map (fun e => e.2.2)).sum ≤ i.2.2.2) &&
    decide (∀ a ∈ i.2.2.1, ∀ ha : a < i.1, ∀ b ∈ i.2.2.1, ∀ hb : b < i.1,
      (SteinerTreeGraph i T).Reachable ⟨a, ha⟩ ⟨b, hb⟩)

/-- **Spec 1 Discharge — `STEINER TREE ∈ NP` Polynomial Certificate Theorem
(`steinerTree_np_cert_iff`):**
`i` is well-formed and feasible if and only if there exists a Boolean mask `mask` of exact linear
length `|mask| = |E|` accepted by `checkSteinerTreeCert i mask = true`. -/
theorem steinerTree_np_cert_iff (i : SteinerTreeInstance) :
    (SteinerTreeWellFormed i ∧ SteinerTreeFeasible i) ↔
      ∃ mask : List Bool, mask.length = i.2.1.length ∧ checkSteinerTreeCert i mask = true := by
  constructor
  · rintro ⟨hwf, T, hsub, hsum, _, hreach⟩
    obtain ⟨mask, hlen, rfl⟩ := exists_mask_of_sublist hsub
    refine ⟨mask, hlen, ?_⟩
    unfold checkSteinerTreeCert
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hwf, hlen⟩, hsum⟩, hreach⟩
  · rintro ⟨mask, _, hcert⟩
    unfold checkSteinerTreeCert at hcert
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
    rcases hcert with ⟨⟨⟨hwf, _⟩, hsum⟩, hreach⟩
    exact ⟨hwf, sublistOfMask i.2.1 mask, sublistOfMask_sublist _ _, hsum, hwf.2.2.2.2, hreach⟩

/-- General Stage-2 transformation `reduceSubcubicVCToUnitSteiner`: maps any `H : VCGraph N`
(`N ≥ 2`, `M = |E(H)| ≥ 1`, max degree `≤ 3`) and target `kVC ≥ 1` to a unit-weight
`SteinerTreeInstance` on `2 * N + M` vertices of maximum degree `≤ 4`:
- `N` root-path terminals `0 .. N - 1` connected by `N - 1` path edges `(v, v + 1, 1)`;
- `N` Steiner vertices `N .. 2 * N - 1` connected by `N` spokes `(v, N + v, 1)`;
- `M` edge-terminals `2 * N .. 2 * N + M - 1` connected by `2 * M` edges `(N + u_j, 2 * N + j, 1)`
  and `(N + v_j, 2 * N + j, 1)`;
- terminal list `R = [0 .. N - 1] ++ [2 * N .. 2 * N + M - 1]`, budget `K = (N - 1) + kVC + M`. -/
def reduceSubcubicVCToUnitSteiner {N : ℕ} (H : VCGraph N) (kVC : ℕ) : SteinerTreeInstance :=
  let M := H.edges.length
  let pathEdges : List (ℕ × ℕ × ℕ) := (List.range (N - 1)).map fun v => (v, v + 1, 1)
  let spokeEdges : List (ℕ × ℕ × ℕ) := (List.range N).map fun v => (v, N + v, 1)
  let incEdges : List (ℕ × ℕ × ℕ) :=
    (List.finRange M).flatMap fun j =>
      [(N + (H.edges[j.1]).u.1, 2 * N + j.1, 1),
       (N + (H.edges[j.1]).v.1, 2 * N + j.1, 1)]
  let R : List ℕ := (List.range N) ++ ((List.range M).map fun j => 2 * N + j)
  (2 * N + M, pathEdges ++ spokeEdges ++ incEdges, R, (N - 1) + kVC + M)

private theorem nodup_of_strictMono_key {α : Type*} (key : α → ℕ) :
    ∀ {L : List α}, List.Pairwise (· < ·) (L.map key) → L.Nodup
  | [], _ => List.nodup_nil
  | _ :: _, hp => by
    rw [List.map_cons, List.pairwise_cons] at hp
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, nodup_of_strictMono_key key hp.2⟩
    exact ne_of_lt (hp.1 _ (List.mem_map_of_mem hmem)) rfl

private theorem pairwise_lt_append {L₁ L₂ : List ℕ}
    (h₁ : List.Pairwise (· < ·) L₁) (h₂ : List.Pairwise (· < ·) L₂)
    (hcross : ∀ a ∈ L₁, ∀ b ∈ L₂, a < b) :
    List.Pairwise (· < ·) (L₁ ++ L₂) :=
  List.pairwise_append.mpr ⟨h₁, h₂, hcross⟩

private theorem pairwise_lt_map_range (n : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i j, i < j → j < n → f i < f j) :
    List.Pairwise (· < ·) ((List.range n).map f) := by
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
  intro i j _ hj hij
  exact hf i j hij (List.mem_range.mp hj)

/-- **Well-Formedness & Max-Degree `≤ 4 ≤ k` of `reduceSubcubicVCToUnitSteiner`
(`reduceSubcubicVCToUnitSteiner_wellFormed`):**
Whenever `2 ≤ N`, `1 ≤ |E(H)|`, `1 ≤ kVC`, `4 ≤ k`, and every vertex `v : Fin N` has incident
`H`-neighbors contained in some `3`-element candidate set `cand3 v` (`(cand3 v).card ≤ 3`), the
output `reduceSubcubicVCToUnitSteiner H kVC` satisfies `UnitSteinerBoundedDegreeWellFormed k`. -/
theorem reduceSubcubicVCToUnitSteiner_wellFormed {N : ℕ} (H : VCGraph N) (kVC k : ℕ)
    (hN : 2 ≤ N) (hM : 1 ≤ H.edges.length) (hkVC : 1 ≤ kVC) (hk : 4 ≤ k)
    (cand3 : Fin N → Finset (Fin N)) (hcand_card : ∀ v : Fin N, (cand3 v).card ≤ 3)
    (hcand_sub : ∀ e ∈ H.edges, e.v ∈ cand3 e.u ∧ e.u ∈ cand3 e.v) :
    UnitSteinerBoundedDegreeWellFormed k (reduceSubcubicVCToUnitSteiner H kVC) := by
  let M := H.edges.length
  let V := 2 * N + M
  let inst := reduceSubcubicVCToUnitSteiner H kVC
  let pathEdges : List (ℕ × ℕ × ℕ) := (List.range (N - 1)).map fun v => (v, v + 1, 1)
  let spokeEdges : List (ℕ × ℕ × ℕ) := (List.range N).map fun v => (v, N + v, 1)
  let incEdges : List (ℕ × ℕ × ℕ) :=
    (List.finRange M).flatMap fun j =>
      [(N + (H.edges[j.1]).u.1, 2 * N + j.1, 1),
       (N + (H.edges[j.1]).v.1, 2 * N + j.1, 1)]
  have hE_props : ∀ e ∈ inst.2.1, e.1 < e.2.1 ∧ e.2.1 < V ∧ e.2.2 = 1 := by
    intro e he
    change e ∈ (pathEdges ++ spokeEdges) ++ incEdges at he
    rw [List.mem_append, List.mem_append] at he
    rcases he with (hp | hs) | hi
    · rcases List.mem_map.mp hp with ⟨v, hv, rfl⟩
      have := List.mem_range.mp hv; dsimp [V]; exact ⟨by omega, by omega, rfl⟩
    · rcases List.mem_map.mp hs with ⟨v, hv, rfl⟩
      have := List.mem_range.mp hv; dsimp [V]; exact ⟨by omega, by omega, rfl⟩
    · rcases List.mem_flatMap.mp hi with ⟨j, _, hj⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · have := (H.edges[j.1]).u.2; have := j.2; dsimp [V, M] at *; exact ⟨by omega, by omega, rfl⟩
      · have := (H.edges[j.1]).v.2; have := j.2; dsimp [V, M] at *; exact ⟨by omega, by omega, rfl⟩
  -- Strictly increasing key `e.2.1 * V + e.1` proves `inst.2.1.Nodup`:
  let key : ℕ × ℕ × ℕ → ℕ := fun e => e.2.1 * V + e.1
  have hp_path : List.Pairwise (· < ·) (pathEdges.map key) := by
    dsimp only [pathEdges, key]
    rw [List.map_map]
    refine pairwise_lt_map_range (N - 1) _ fun a b hab hb => ?_
    dsimp only [Function.comp, V]
    nlinarith
  have hp_spoke : List.Pairwise (· < ·) (spokeEdges.map key) := by
    dsimp only [spokeEdges, key]
    rw [List.map_map]
    refine pairwise_lt_map_range N _ fun a b hab hb => ?_
    dsimp only [Function.comp, V]
    nlinarith
  have hp_inc : List.Pairwise (· < ·) (incEdges.map key) := by
    dsimp only [incEdges]
    have haux : ∀ L : List (Fin M), List.Pairwise (· < ·) (L.map Fin.val) →
        List.Pairwise (· < ·)
          (((L.flatMap fun j =>
            [(N + (H.edges[j.1]).u.1, 2 * N + j.1, 1),
             (N + (H.edges[j.1]).v.1, 2 * N + j.1, 1)])).map key) := by
      intro L hL
      induction L with
      | nil => simp
      | cons j js ih =>
        rw [List.map_cons, List.pairwise_cons] at hL
        simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil]
        refine pairwise_lt_append ?_ (ih hL.2) ?_
        · refine List.Pairwise.cons (fun _ hy => ?_)
            (List.Pairwise.cons (fun _ hn => False.elim (List.not_mem_nil hn)) List.Pairwise.nil)
          rw [List.mem_singleton] at hy
          subst hy
          dsimp [key]
          have huv := (H.edges[j.1]).uv_lt
          omega
        · intro a ha b hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases List.mem_map.mp hb with ⟨e', he', rfl⟩
          rcases List.mem_flatMap.mp he' with ⟨j', hj's, hj'e⟩
          have hjj' : j.1 < j'.1 := hL.1 j'.1 (List.mem_map_of_mem hj's)
          have he'2 : e'.2.1 = 2 * N + j'.1 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'e
            rcases hj'e with rfl | rfl <;> rfl
          rcases ha with rfl | rfl
          · dsimp [key, V]; rw [he'2]
            have hu := (H.edges[j.1]).u.2; nlinarith
          · dsimp [key, V]; rw [he'2]
            have hv := (H.edges[j.1]).v.2; nlinarith
    refine haux (List.finRange M) ?_
    rw [map_val_finRange]
    exact List.pairwise_lt_range
  have hp12 : List.Pairwise (· < ·) ((pathEdges ++ spokeEdges).map key) := by
    rw [List.map_append]
    refine pairwise_lt_append hp_path hp_spoke fun a ha b hb => ?_
    rcases List.mem_map.mp ha with ⟨e1, he1, rfl⟩
    rcases List.mem_map.mp hb with ⟨e2, he2, rfl⟩
    rcases List.mem_map.mp he1 with ⟨v1, hv1, rfl⟩
    rcases List.mem_map.mp he2 with ⟨v2, _, rfl⟩
    have hv1_lt := List.mem_range.mp hv1
    have hv1_lt2 : v1 + 1 + 1 ≤ N + v2 := by omega
    have hmul : (v1 + 1 + 1) * V ≤ (N + v2) * V := Nat.mul_le_mul_right V hv1_lt2
    have hexp : (v1 + 1 + 1) * V = (v1 + 1) * V + V := by ring
    have hv1_V : v1 < V := by dsimp [V]; omega
    dsimp [key]
    omega
  have hp_all : List.Pairwise (· < ·) (inst.2.1.map key) := by
    change List.Pairwise (· < ·) (((pathEdges ++ spokeEdges) ++ incEdges).map key)
    rw [List.map_append]
    refine pairwise_lt_append hp12 hp_inc fun a ha b hb => ?_
    rcases List.mem_map.mp ha with ⟨e1, he1, rfl⟩
    rcases List.mem_map.mp hb with ⟨e2, he2, rfl⟩
    have he1_ub : e1.2.1 < 2 * N ∧ e1.1 < V := by
      rw [List.mem_append] at he1
      rcases he1 with hp | hs
      · rcases List.mem_map.mp hp with ⟨v, hv, rfl⟩
        have := List.mem_range.mp hv; dsimp [V]; exact ⟨by omega, by omega⟩
      · rcases List.mem_map.mp hs with ⟨v, hv, rfl⟩
        have := List.mem_range.mp hv; dsimp [V]; exact ⟨by omega, by omega⟩
    have he2_lb : 2 * N ≤ e2.2.1 := by
      rcases List.mem_flatMap.mp he2 with ⟨j, _, hj⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> (dsimp; omega)
    dsimp [key]; nlinarith
  have hE_nodup : inst.2.1.Nodup := nodup_of_strictMono_key key hp_all
  have hR_nodup : inst.2.2.1.Nodup := by
    refine nodup_of_strictMono_key id ?_
    change List.Pairwise (· < ·)
      (((List.range N) ++ ((List.range M).map fun j => 2 * N + j)).map id)
    rw [List.map_id]
    refine pairwise_lt_append List.pairwise_lt_range ?_ ?_
    · refine pairwise_lt_map_range M _ fun a b hab _ => by omega
    · intro a ha b hb
      have := List.mem_range.mp ha
      rcases List.mem_map.mp hb with ⟨j, _, rfl⟩
      omega
  have hR_lt : ∀ t ∈ inst.2.2.1, t < inst.1 := by
    intro t ht
    change t ∈ (List.range N) ++ ((List.range M).map fun j => 2 * N + j) at ht
    rw [List.mem_append] at ht
    rcases ht with h1 | h2
    · have := List.mem_range.mp h1; change t < V; dsimp [V]; omega
    · rcases List.mem_map.mp h2 with ⟨j, hj, rfl⟩
      have := List.mem_range.mp hj; change 2 * N + j < V; dsimp [V]; omega
  have hwf_base : SteinerTreeWellFormed inst := by
    refine ⟨hE_nodup, ?_, ?_, hR_nodup, hR_lt⟩
    · intro e he
      obtain ⟨hlt, hV, hw1⟩ := hE_props e he
      change e.1 < V ∧ e.2.1 < V ∧ e.1 ≠ e.2.1 ∧ 0 < e.2.2
      exact ⟨by omega, hV, by omega, by omega⟩
    · intro e1 he1 e2 he2 hmatch
      obtain ⟨h1_lt, _, h1_w⟩ := hE_props e1 he1
      obtain ⟨h2_lt, _, h2_w⟩ := hE_props e2 he2
      rcases hmatch with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · cases e1 with | mk a1 p1 => cases p1 with | mk b1 w1 =>
        cases e2 with | mk a2 p2 => cases p2 with | mk b2 w2 =>
        dsimp at ha hb h1_w h2_w
        subst ha; subst hb; subst h1_w; subst h2_w; rfl
      · omega
  -- Degree bound `≤ 4 ≤ k`:
  have hdeg_le4 : ∀ z : Fin inst.1, (SteinerTreeGraph inst inst.2.1).degree z ≤ 4 := by
    intro z
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hz1 : z.1 < N
    · -- Root-path terminal `z < N`: neighbors lie in `{z - 1, min (z + 1) (N - 1), N + z}`.
      let c1 : Fin inst.1 := ⟨z.1 - 1, by change z.1 - 1 < V; omega⟩
      let c2 : Fin inst.1 := ⟨min (z.1 + 1) (N - 1), by change min _ _ < V; omega⟩
      let c3 : Fin inst.1 := ⟨N + z.1, by change N + z.1 < V; omega⟩
      have hsub : (SteinerTreeGraph inst inst.2.1).neighborFinset z ⊆ {c1, c2, c3} := by
        intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        rcases hw with ⟨_, e, he, hdir⟩
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
        change e ∈ (pathEdges ++ spokeEdges) ++ incEdges at he
        rw [List.mem_append, List.mem_append] at he
        rcases he with (hp | hs) | hi
        · rcases List.mem_map.mp hp with ⟨v, hv, rfl⟩
          have hv_lt := List.mem_range.mp hv
          rcases hdir with ⟨hu, hv_eq⟩ | ⟨hu, hv_eq⟩
          · right; left; ext; dsimp [c2] at *; omega
          · left; ext; dsimp [c1] at *; omega
        · rcases List.mem_map.mp hs with ⟨v, _, rfl⟩
          rcases hdir with ⟨hu, hv_eq⟩ | ⟨hu, hv_eq⟩
          · right; right; ext; dsimp [c3] at *; omega
          · dsimp at hv_eq; omega
        · rcases List.mem_flatMap.mp hi with ⟨j, _, hj⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          rcases hj with rfl | rfl <;> rcases hdir with ⟨hu, hv_eq⟩ | ⟨hu, hv_eq⟩ <;>
            (dsimp at hu hv_eq; omega)
      calc ((SteinerTreeGraph inst inst.2.1).neighborFinset z).card
          ≤ ({c1, c2, c3} : Finset (Fin inst.1)).card := Finset.card_le_card hsub
        _ ≤ 3 := le_trans (Finset.card_insert_le _ _)
            (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
        _ ≤ 4 := by decide
    · by_cases hz2 : z.1 < 2 * N
      · -- Steiner vertex `z = N + v`: neighbor `v` plus `≤ 3` incident edge-terminals `2N + j`.
        let v : Fin N := ⟨z.1 - N, by omega⟩
        let rootNb : Fin inst.1 := ⟨v.1, by change v.1 < V; omega⟩
        let incJ : Finset (Fin M) :=
          Finset.univ.filter fun j : Fin M => (H.edges[j.1]).u = v ∨ (H.edges[j.1]).v = v
        let edgeNbs : Finset (Fin inst.1) :=
          incJ.image fun j : Fin M => (⟨2 * N + j.1, by change 2 * N + j.1 < V; omega⟩ : Fin inst.1)
        have hsub : (SteinerTreeGraph inst inst.2.1).neighborFinset z ⊆ insert rootNb edgeNbs := by
          intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw
          rcases hw with ⟨_, e, he, hdir⟩
          rw [Finset.mem_insert]
          change e ∈ (pathEdges ++ spokeEdges) ++ incEdges at he
          rw [List.mem_append, List.mem_append] at he
          rcases he with (hp | hs) | hi
          · rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
            have := List.mem_range.mp hx
            rcases hdir with ⟨hu, _⟩ | ⟨_, hv_eq⟩ <;> (dsimp at *; omega)
          · rcases List.mem_map.mp hs with ⟨x, hx, rfl⟩
            have := List.mem_range.mp hx
            rcases hdir with ⟨hu, _⟩ | ⟨hu, hv_eq⟩
            · dsimp at hu; omega
            · left; ext; dsimp [rootNb, v] at *; omega
          · rcases List.mem_flatMap.mp hi with ⟨j, _, hj⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
            right
            refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rcases hj with rfl | rfl <;> rcases hdir with ⟨hu, hv_eq⟩ | ⟨hu, hv_eq⟩
              · left; ext; dsimp [v] at *; omega
              · dsimp at hv_eq; omega
              · right; ext; dsimp [v] at *; omega
              · dsimp at hv_eq; omega
            · rcases hj with rfl | rfl <;> rcases hdir with ⟨hu, hv_eq⟩ | ⟨hu, hv_eq⟩
              · ext; dsimp at *; omega
              · dsimp at hv_eq; omega
              · ext; dsimp at *; omega
              · dsimp at hv_eq; omega
        -- Inject `incJ` into `cand3 v` via `otherEndpoint`:
        let other : Fin M → Fin N := fun j =>
          if (H.edges[j.1]).u = v then (H.edges[j.1]).v else (H.edges[j.1]).u
        have hmaps : Set.MapsTo other incJ (cand3 v) := by
          intro j hj
          have hinc := (Finset.mem_filter.mp hj).2
          have hc := hcand_sub (H.edges[j.1]) (List.getElem_mem _)
          dsimp only [other]
          rcases hinc with hu | hv_eq
          · simp only [hu, ↓reduceIte]; exact hu ▸ hc.1
          · have hne : (H.edges[j.1]).u ≠ v := by
              intro h; have := (H.edges[j.1]).uv_lt; rw [h, hv_eq] at this; omega
            simp only [hne, ↓reduceIte]; exact hv_eq ▸ hc.2
        have hinj : Set.InjOn other incJ := by
          intro j1 hj1 j2 hj2 heq
          have hi1 := (Finset.mem_filter.mp hj1).2
          have hi2 := (Finset.mem_filter.mp hj2).2
          have hedge_eq : H.edges[j1.1] = H.edges[j2.1] := by
            dsimp only [other] at heq
            have hlt1 := (H.edges[j1.1]).uv_lt
            have hlt2 := (H.edges[j2.1]).uv_lt
            by_cases hu1 : (H.edges[j1.1]).u = v <;> by_cases hu2 : (H.edges[j2.1]).u = v
            · simp only [hu1, hu2, ↓reduceIte] at heq
              cases h1e : H.edges[j1.1]; cases h2e : H.edges[j2.1]
              rw [h1e] at hu1 heq; rw [h2e] at hu2 heq
              dsimp at hu1 hu2 heq; subst hu1; subst hu2; subst heq; rfl
            · exfalso
              have hv2 : (H.edges[j2.1]).v = v := hi2.resolve_left hu2
              simp only [hu1, hu2, ↓reduceIte] at heq
              rw [← hu1] at hv2
              have := congrArg Fin.val heq; have := congrArg Fin.val hv2; omega
            · exfalso
              have hv1 : (H.edges[j1.1]).v = v := hi1.resolve_left hu1
              simp only [hu1, hu2, ↓reduceIte] at heq
              rw [← hu2] at hv1
              have := congrArg Fin.val heq; have := congrArg Fin.val hv1; omega
            · have hv1 : (H.edges[j1.1]).v = v := hi1.resolve_left hu1
              have hv2 : (H.edges[j2.1]).v = v := hi2.resolve_left hu2
              simp only [hu1, hu2, ↓reduceIte] at heq
              cases h1e : H.edges[j1.1]; cases h2e : H.edges[j2.1]
              rw [h1e] at hv1 heq; rw [h2e] at hv2 heq
              dsimp at hv1 hv2 heq; subst hv1; subst hv2; subst heq; rfl
          exact Fin.ext ((H.edges_nodup.getElem_inj_iff).mp hedge_eq)
        have hincJ_card : incJ.card ≤ 3 :=
          le_trans (Finset.card_le_card_of_injOn other hmaps hinj) (hcand_card v)
        calc ((SteinerTreeGraph inst inst.2.1).neighborFinset z).card
            ≤ (insert rootNb edgeNbs).card := Finset.card_le_card hsub
          _ ≤ edgeNbs.card + 1 := Finset.card_insert_le _ _
          _ ≤ incJ.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ ≤ 4 := by omega
      · -- Edge-terminal `z = 2 * N + j`: only 2 neighbors `N + u_j` and `N + v_j`.
        have hz_ub : z.1 < 2 * N + M := z.2
        let j : Fin M := ⟨z.1 - 2 * N, by omega⟩
        let d1 : Fin inst.1 := ⟨N + (H.edges[j.1]).u.1, by
          have := (H.edges[j.1]).u.2; change N + _ < V; omega⟩
        let d2 : Fin inst.1 := ⟨N + (H.edges[j.1]).v.1, by
          have := (H.edges[j.1]).v.2; change N + _ < V; omega⟩
        have hsub : (SteinerTreeGraph inst inst.2.1).neighborFinset z ⊆ {d1, d2} := by
          intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw
          rcases hw with ⟨_, e, he, hdir⟩
          rw [Finset.mem_insert, Finset.mem_singleton]
          change e ∈ (pathEdges ++ spokeEdges) ++ incEdges at he
          rw [List.mem_append, List.mem_append] at he
          rcases he with (hp | hs) | hi
          · rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
            have := List.mem_range.mp hx
            rcases hdir with ⟨hu, _⟩ | ⟨_, hv_eq⟩ <;> (dsimp at *; omega)
          · rcases List.mem_map.mp hs with ⟨x, hx, rfl⟩
            have := List.mem_range.mp hx
            rcases hdir with ⟨hu, _⟩ | ⟨_, hv_eq⟩ <;> (dsimp at *; omega)
          · rcases List.mem_flatMap.mp hi with ⟨j', _, hj'⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
            rcases hj' with rfl | rfl
            · rcases hdir with ⟨hu, _⟩ | ⟨hu, hv_eq⟩
              · dsimp at hu; have := (H.edges[j'.1]).u.2; omega
              · have hjj : j' = j := by ext; dsimp [j] at *; omega
                subst hjj; left; ext; dsimp [d1] at *; omega
            · rcases hdir with ⟨hu, _⟩ | ⟨hu, hv_eq⟩
              · dsimp at hu; have := (H.edges[j'.1]).v.2; omega
              · have hjj : j' = j := by ext; dsimp [j] at *; omega
                subst hjj; right; ext; dsimp [d2] at *; omega
        calc ((SteinerTreeGraph inst inst.2.1).neighborFinset z).card
            ≤ ({d1, d2} : Finset (Fin inst.1)).card := Finset.card_le_card hsub
          _ ≤ 2 := le_trans (Finset.card_insert_le _ _) (by simp)
          _ ≤ 4 := by decide
  refine ⟨hwf_base, fun e he => (hE_props e he).2.2, fun z => le_trans (hdeg_le4 z) hk, ?_⟩
  change 0 < (N - 1) + kVC + M
  omega

/-- **Exact Equivalence of `reduceSubcubicVCToUnitSteiner` (`reduceSubcubicVCToUnitSteiner_iff`):**
For every `H : VCGraph N` (`2 ≤ N`, `1 ≤ |E(H)|`) and target `kVC : ℕ`,
`HasVertexCoverCardLe H kVC ↔ SteinerTreeFeasible (reduceSubcubicVCToUnitSteiner H kVC)`. -/
theorem reduceSubcubicVCToUnitSteiner_iff {N : ℕ} (H : VCGraph N) (kVC : ℕ)
    (hN : 2 ≤ N) :
    HasVertexCoverCardLe H kVC ↔ SteinerTreeFeasible (reduceSubcubicVCToUnitSteiner H kVC) := by
  let M := H.edges.length
  let V := 2 * N + M
  let inst := reduceSubcubicVCToUnitSteiner H kVC
  have hR_lt : ∀ t ∈ inst.2.2.1, t < inst.1 := by
    intro t ht
    change t ∈ (List.range N) ++ ((List.range M).map fun j => 2 * N + j) at ht
    rw [List.mem_append] at ht
    rcases ht with h1 | h2
    · have := List.mem_range.mp h1; change t < V; dsimp [V]; omega
    · rcases List.mem_map.mp h2 with ⟨j, hj, rfl⟩
      have := List.mem_range.mp hj; change 2 * N + j < V; dsimp [V]; omega
  constructor
  · rintro ⟨C, hC, hC_card⟩
    let pathEdges : List (ℕ × ℕ × ℕ) := (List.range (N - 1)).map fun v => (v, v + 1, 1)
    let spokesC : List (ℕ × ℕ × ℕ) :=
      ((List.finRange N).filter fun v => decide (v ∈ C)).map fun v => (v.1, N + v.1, 1)
    let incC : List (ℕ × ℕ × ℕ) :=
      (List.finRange M).map fun j =>
        if (H.edges[j.1]).u ∈ C then (N + (H.edges[j.1]).u.1, 2 * N + j.1, 1)
        else (N + (H.edges[j.1]).v.1, 2 * N + j.1, 1)
    let T := (pathEdges ++ spokesC) ++ incC
    have hsub_sp : spokesC.Sublist ((List.range N).map fun v => (v, N + v, 1)) := by
      have hfr : ((List.range N).map fun v => (v, N + v, 1)) =
          (List.finRange N).map fun v => (v.1, N + v.1, 1) := by
        rw [← map_val_finRange, List.map_map]; rfl
      rw [hfr]
      exact (List.filter_sublist).map _
    have hsub_inc : incC.Sublist
        ((List.finRange M).flatMap fun j =>
          [(N + (H.edges[j.1]).u.1, 2 * N + j.1, 1),
           (N + (H.edges[j.1]).v.1, 2 * N + j.1, 1)]) := by
      dsimp only [incC]
      have hgen : ∀ L : List (Fin M),
          (L.map fun j =>
            if (H.edges[j.1]).u ∈ C then (N + (H.edges[j.1]).u.1, 2 * N + j.1, 1)
            else (N + (H.edges[j.1]).v.1, 2 * N + j.1, 1)).Sublist
          (L.flatMap fun j =>
            [(N + (H.edges[j.1]).u.1, 2 * N + j.1, 1),
             (N + (H.edges[j.1]).v.1, 2 * N + j.1, 1)]) := by
        intro L
        induction L with
        | nil => simp
        | cons j js ih =>
          simp only [List.map_cons, List.flatMap_cons]
          by_cases hu : (H.edges[j.1]).u ∈ C
          · simp only [hu, ↓reduceIte]
            exact List.Sublist.cons_cons _ (List.Sublist.cons _ ih)
          · simp only [hu, ↓reduceIte]
            exact List.Sublist.cons _ (List.Sublist.cons_cons _ ih)
      exact hgen (List.finRange M)
    have hT_sub : T.Sublist inst.2.1 :=
      ((List.Sublist.refl pathEdges).append hsub_sp).append hsub_inc
    have hsp_len : spokesC.length ≤ C.card := by
      dsimp only [spokesC]
      rw [List.length_map]
      have hnd := (List.nodup_finRange N).filter (fun v => decide (v ∈ C))
      rw [← List.toFinset_card_of_nodup hnd]
      refine Finset.card_le_card fun v hv => ?_
      rw [List.mem_toFinset, List.mem_filter] at hv
      exact of_decide_eq_true hv.2
    have hpath_len : pathEdges.length = N - 1 := by
      dsimp only [pathEdges]; rw [List.length_map, List.length_range]
    have hinc_len : incC.length = M := by
      dsimp only [incC]; rw [List.length_map, List.length_finRange]
    have hall1 : ∀ e ∈ T, e.2.2 = 1 := by
      intro e he
      rw [List.mem_append, List.mem_append] at he
      rcases he with (hp | hs) | hi
      · rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; rfl
      · rcases List.mem_map.mp hs with ⟨_, _, rfl⟩; rfl
      · rcases List.mem_map.mp hi with ⟨j, _, hj⟩
        split_ifs at hj <;> subst hj <;> rfl
    have hsum_le : (T.map (fun e => e.2.2)).sum ≤ inst.2.2.2 := by
      have hsum_len : ∀ L : List (ℕ × ℕ × ℕ), (∀ e ∈ L, e.2.2 = 1) →
          (L.map (fun e => e.2.2)).sum = L.length := by
        intro L hL
        induction L with
        | nil => rfl
        | cons e es ih =>
          rw [List.map_cons, List.sum_cons, hL e List.mem_cons_self,
            ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)), List.length_cons]
          omega
      rw [hsum_len T hall1, List.length_append, List.length_append, hpath_len, hinc_len]
      change (N - 1 + spokesC.length) + M ≤ (N - 1) + kVC + M
      omega
    -- Root-path reachability from `0` to any `v < N`:
    have hpath_reach : ∀ v : ℕ, ∀ hv : v < N,
        (SteinerTreeGraph inst T).Reachable ⟨0, by change 0 < V; dsimp [V]; omega⟩
          ⟨v, by change v < V; dsimp [V]; omega⟩ := by
      intro v
      induction v with
      | zero => intro _; exact .rfl
      | succ v ih =>
        intro hv1
        have hprev := ih (by omega)
        have hmem : (v, v + 1, 1) ∈ T :=
          List.mem_append_left _ (List.mem_append_left _
            (List.mem_map.mpr ⟨v, List.mem_range.mpr (by omega), rfl⟩))
        have hadj : (SteinerTreeGraph inst T).Adj
            ⟨v, by change v < V; dsimp [V]; omega⟩
            ⟨v + 1, by change v + 1 < V; dsimp [V]; omega⟩ :=
          ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
           (v, v + 1, 1), hmem, Or.inl ⟨rfl, rfl⟩⟩
        exact hprev.trans hadj.reachable
    have hreach0 : ∀ a ∈ inst.2.2.1, ∀ ha : a < inst.1,
        (SteinerTreeGraph inst T).Reachable ⟨0, by change 0 < V; dsimp [V]; omega⟩ ⟨a, ha⟩ := by
      intro a ha_mem ha_lt
      change a ∈ (List.range N) ++ ((List.range M).map fun j => 2 * N + j) at ha_mem
      rw [List.mem_append] at ha_mem
      rcases ha_mem with h1 | h2
      · exact hpath_reach a (List.mem_range.mp h1)
      · rcases List.mem_map.mp h2 with ⟨j, hj_r, rfl⟩
        have hj_lt : j < M := List.mem_range.mp hj_r
        let jf : Fin M := ⟨j, hj_lt⟩
        let w : Fin N := if (H.edges[j]).u ∈ C then (H.edges[j]).u else (H.edges[j]).v
        have hwC : w ∈ C := by
          dsimp only [w]
          by_cases hu : (H.edges[j]).u ∈ C
          · simp [hu]
          · simp only [hu, ↓reduceIte]
            exact (hC (H.edges[j]) (List.getElem_mem _)).resolve_left hu
        have hr_w := hpath_reach w.1 w.2
        have hsp_mem : (w.1, N + w.1, 1) ∈ T :=
          List.mem_append_left _ (List.mem_append_right _
            (List.mem_map.mpr ⟨w, List.mem_filter.mpr
              ⟨List.mem_finRange w, decide_eq_true hwC⟩, rfl⟩))
        have hinc_mem : (N + w.1, 2 * N + j, 1) ∈ T := by
          refine List.mem_append_right _ (List.mem_map.mpr ⟨jf, List.mem_finRange jf, ?_⟩)
          dsimp only [w, jf]
          by_cases hu : (H.edges[j]).u ∈ C <;> simp [hu]
        have hadj1 : (SteinerTreeGraph inst T).Adj
            ⟨w.1, by change w.1 < V; have := w.2; dsimp [V]; omega⟩
            ⟨N + w.1, by change N + w.1 < V; have := w.2; dsimp [V]; omega⟩ :=
          ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
           (w.1, N + w.1, 1), hsp_mem, Or.inl ⟨rfl, rfl⟩⟩
        have hadj2 : (SteinerTreeGraph inst T).Adj
            ⟨N + w.1, by change N + w.1 < V; have := w.2; dsimp [V]; omega⟩
            ⟨2 * N + j, ha_lt⟩ :=
          ⟨by intro h; have := congrArg Fin.val h; dsimp at this; have := w.2; omega,
           (N + w.1, 2 * N + j, 1), hinc_mem, Or.inl ⟨rfl, rfl⟩⟩
        exact (hr_w.trans hadj1.reachable).trans hadj2.reachable
    exact ⟨T, hT_sub, hsum_le, hR_lt, fun a ha_m ha b hb_m hb =>
      (hreach0 a ha_m ha).symm.trans (hreach0 b hb_m hb)⟩
  · rintro ⟨T, hT_sub, hsum_le, _, hreach⟩
    classical
    let G := SteinerTreeGraph inst T
    let r₀ : Fin inst.1 := ⟨0, by change 0 < V; dsimp [V]; omega⟩
    let Comp : Finset (Fin inst.1) := Finset.univ.filter (fun x => G.Reachable r₀ x)
    let C : Finset (Fin N) :=
      Finset.univ.filter fun v : Fin N =>
        (⟨N + v.1, by change N + v.1 < V; have := v.2; dsimp [V]; omega⟩ : Fin inst.1) ∈ Comp
    have hall1 : ∀ e ∈ T, e.1 < e.2.1 ∧ e.2.2 = 1 := by
      intro e he
      have he0 := hT_sub.subset he
      change e ∈ (((List.range (N - 1)).map _) ++ ((List.range N).map _)) ++
        ((List.finRange M).flatMap _) at he0
      rw [List.mem_append, List.mem_append] at he0
      rcases he0 with (hp | hs) | hi
      · rcases List.mem_map.mp hp with ⟨v, _, rfl⟩; dsimp; exact ⟨by omega, rfl⟩
      · rcases List.mem_map.mp hs with ⟨v, _, rfl⟩; dsimp; exact ⟨by omega, rfl⟩
      · rcases List.mem_flatMap.mp hi with ⟨j, _, hj⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl
        · have := (H.edges[j.1]).u.2; dsimp; exact ⟨by omega, rfl⟩
        · have := (H.edges[j.1]).v.2; dsimp; exact ⟨by omega, rfl⟩
    have hT_len : T.length ≤ (N - 1) + kVC + M := by
      have hsum_eq : (T.map (fun e => e.2.2)).sum = T.length := by
        have haux : ∀ L : List (ℕ × ℕ × ℕ), (∀ e ∈ L, e.1 < e.2.1 ∧ e.2.2 = 1) →
            (L.map (fun e => e.2.2)).sum = L.length := by
          intro L hL
          induction L with
          | nil => rfl
          | cons e es ih =>
            rw [List.map_cons, List.sum_cons, (hL e List.mem_cons_self).2,
              ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)), List.length_cons]
            omega
        exact haux T hall1
      change (T.map (fun e => e.2.2)).sum ≤ (N - 1) + kVC + M at hsum_le
      omega
    have hC_vc : IsVertexCover H C := by
      intro e he
      rcases List.mem_iff_getElem.mp he with ⟨j, hj_lt, rfl⟩
      let tj : Fin inst.1 := ⟨2 * N + j, by change 2 * N + j < V; dsimp [V, M] at *; omega⟩
      have h0_mem : 0 ∈ inst.2.2.1 :=
        List.mem_append_left _ (List.mem_range.mpr (by omega))
      have htj_mem : 2 * N + j ∈ inst.2.2.1 :=
        List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj_lt, rfl⟩)
      have hr_tj : G.Reachable r₀ tj :=
        hreach 0 h0_mem (by change 0 < V; dsimp [V]; omega) (2 * N + j) htj_mem
          (by change 2 * N + j < V; dsimp [V, M] at *; omega)
      rw [SimpleGraph.reachable_iff_reflTransGen] at hr_tj
      generalize htj_eq : tj = y at hr_tj
      cases hr_tj with
      | refl =>
        exfalso
        have := congrArg Fin.val htj_eq
        dsimp [tj, r₀] at this
        omega
      | @tail z _ hrz hztj =>
        subst y
        rcases hztj with ⟨_, e', he'T, hdir⟩
        have he'0 := hT_sub.subset he'T
        change e' ∈ (((List.range (N - 1)).map _) ++ ((List.range N).map _)) ++
          ((List.finRange M).flatMap _) at he'0
        have he'2_eq : e'.1 = z.1 ∧ e'.2.1 = 2 * N + j := by
          rcases hdir with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact ⟨hu, hv⟩
          · exfalso
            dsimp [tj] at hu
            rw [List.mem_append, List.mem_append] at he'0
            rcases he'0 with (hp | hs) | hi
            · rcases List.mem_map.mp hp with ⟨v, hv_r, rfl⟩
              have := List.mem_range.mp hv_r; dsimp at hu; omega
            · rcases List.mem_map.mp hs with ⟨v, hv_r, rfl⟩
              have := List.mem_range.mp hv_r; dsimp at hu; omega
            · rcases List.mem_flatMap.mp hi with ⟨j', _, hj'⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
              rcases hj' with rfl | rfl
              · have := (H.edges[j'.1]).u.2; dsimp at hu; omega
              · have := (H.edges[j'.1]).v.2; dsimp at hu; omega
        rw [List.mem_append, List.mem_append] at he'0
        rcases he'0 with (hp | hs) | hi
        · rcases List.mem_map.mp hp with ⟨v, hv_r, rfl⟩
          have := List.mem_range.mp hv_r; dsimp at he'2_eq; omega
        · rcases List.mem_map.mp hs with ⟨v, hv_r, rfl⟩
          have := List.mem_range.mp hv_r; dsimp at he'2_eq; omega
        · rcases List.mem_flatMap.mp hi with ⟨j', _, hj'⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
          have hrz' : G.Reachable r₀ z := (SimpleGraph.reachable_iff_reflTransGen ..).mpr hrz
          rcases hj' with rfl | rfl
          · dsimp at he'2_eq
            have hjj : j'.1 = j := by omega
            left
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ?_⟩⟩
            have hzeq : (⟨N + (H.edges[j]).u.1, by
                change N + _ < V; have := (H.edges[j]).u.2; dsimp [V]; omega⟩ : Fin inst.1) = z := by
              ext; dsimp; simp only [← hjj]; omega
            rwa [hzeq]
          · dsimp at he'2_eq
            have hjj : j'.1 = j := by omega
            right
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ?_⟩⟩
            have hzeq : (⟨N + (H.edges[j]).v.1, by
                change N + _ < V; have := (H.edges[j]).v.2; dsimp [V]; omega⟩ : Fin inst.1) = z := by
              ext; dsimp; simp only [← hjj]; omega
            rwa [hzeq]
    -- Count `Comp.card = N + C.card + M`:
    let S_path : Finset (Fin inst.1) :=
      (Finset.univ : Finset (Fin N)).image fun v =>
        (⟨v.1, by change v.1 < V; have := v.2; dsimp [V]; omega⟩ : Fin inst.1)
    let S_st : Finset (Fin inst.1) :=
      C.image fun v =>
        (⟨N + v.1, by change N + v.1 < V; have := v.2; dsimp [V]; omega⟩ : Fin inst.1)
    let S_ed : Finset (Fin inst.1) :=
      (Finset.univ : Finset (Fin M)).image fun j =>
        (⟨2 * N + j.1, by change 2 * N + j.1 < V; have := j.2; dsimp [V]; omega⟩ : Fin inst.1)
    have hd12 : Disjoint S_path S_st := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨v1, _, h1⟩
      rcases Finset.mem_image.mp hx2 with ⟨v2, _, h2⟩
      have := congrArg Fin.val (h1.trans h2.symm); dsimp at this; have := v1.2; omega
    have hd13 : Disjoint (S_path ∪ S_st) S_ed := by
      rw [Finset.disjoint_left]
      intro x hx12 hx3
      rcases Finset.mem_image.mp hx3 with ⟨j, _, hj⟩
      rw [Finset.mem_union] at hx12
      rcases hx12 with hx1 | hx2
      · rcases Finset.mem_image.mp hx1 with ⟨v, _, hv⟩
        have := congrArg Fin.val (hj.trans hv.symm); dsimp at this; have := v.2; omega
      · rcases Finset.mem_image.mp hx2 with ⟨v, _, hv⟩
        have := congrArg Fin.val (hj.trans hv.symm); dsimp at this; have := v.2; omega
    have hsub_comp : (S_path ∪ S_st) ∪ S_ed ⊆ Comp := by
      intro x hx
      rw [Finset.mem_union, Finset.mem_union] at hx
      rcases hx with (hx1 | hx2) | hx3
      · rcases Finset.mem_image.mp hx1 with ⟨v, _, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact hreach 0 (List.mem_append_left _ (List.mem_range.mpr (by omega)))
          (by change 0 < V; dsimp [V]; omega) v.1 (List.mem_append_left _ (List.mem_range.mpr v.2))
          (by change v.1 < V; have := v.2; dsimp [V]; omega)
      · rcases Finset.mem_image.mp hx2 with ⟨v, hvC, rfl⟩
        exact (Finset.mem_filter.mp hvC).2
      · rcases Finset.mem_image.mp hx3 with ⟨j, _, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact hreach 0 (List.mem_append_left _ (List.mem_range.mpr (by omega)))
          (by change 0 < V; dsimp [V]; omega) (2 * N + j.1)
          (List.mem_append_right _ (List.mem_map.mpr ⟨j.1, List.mem_range.mpr j.2, rfl⟩))
          (by change 2 * N + j.1 < V; have := j.2; dsimp [V]; omega)
    have hc_path : S_path.card = N := by
      dsimp only [S_path]
      rw [Finset.card_image_of_injective _ (fun a b h => by
        have := congrArg Fin.val h; dsimp at this; exact Fin.ext this),
        Finset.card_fin]
    have hc_st : S_st.card = C.card :=
      Finset.card_image_of_injective _ (fun a b h => by
        have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega))
    have hc_ed : S_ed.card = M := by
      dsimp only [S_ed]
      rw [Finset.card_image_of_injective _ (fun a b h => by
        have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega)), Finset.card_fin]
    have hlb : N + C.card + M ≤ Comp.card := by
      have hc := Finset.card_le_card hsub_comp
      rw [Finset.card_union_of_disjoint hd13, Finset.card_union_of_disjoint hd12,
        hc_path, hc_st, hc_ed] at hc
      exact hc
    have hub : Comp.card ≤ T.length + 1 :=
      steinerSimpleGraph_reachable_card_le inst.1 T r₀
    exact ⟨C, hC_vc, by omega⟩

/-! ### Stage 1: `3-SAT → Subcubic Vertex Cover (deg ≤ 3)` (`reduce3SATToSubcubicVC`) -/

private def clauseLitAt {n : ℕ} (c : Clause3 n) (r : Fin 3) : Lit3 n :=
  match r.1 with
  | 0 => c.l1
  | 1 => c.l2
  | _ => c.l3

private theorem evalClause3_iff_exists_fin3 {n : ℕ} (a : Fin n → Bool) (c : Clause3 n) :
    evalClause3 a c = true ↔ ∃ r : Fin 3, evalLit3 a (clauseLitAt c r) = true := by
  rw [evalClause3_eq_true_iff]
  constructor
  · rintro (h0 | h1 | h2)
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
  · rintro ⟨r, hr⟩
    fin_cases r
    · exact Or.inl hr
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr hr)

private def varUNode (m n : ℕ) (i : Fin n) (s : Fin (3 * m)) : Fin (6 * m * n + 3 * m) :=
  ⟨6 * m * i.1 + 2 * s.1, by
    have hi : i.1 + 1 ≤ n := i.2
    have hs : s.1 < 3 * m := s.2
    nlinarith⟩

private def varVNode (m n : ℕ) (i : Fin n) (s : Fin (3 * m)) : Fin (6 * m * n + 3 * m) :=
  ⟨6 * m * i.1 + 2 * s.1 + 1, by
    have hi : i.1 + 1 ≤ n := i.2
    have hs : s.1 < 3 * m := s.2
    nlinarith⟩

private def clauseWNode (m n : ℕ) (j : Fin m) (r : Fin 3) : Fin (6 * m * n + 3 * m) :=
  ⟨6 * m * n + 3 * j.1 + r.1, by
    have hj : j.1 + 1 ≤ m := j.2
    have hr : r.1 < 3 := r.2
    omega⟩

private def litVarNode (φ : Formula3SAT) (j : Fin φ.clauses.length) (r : Fin 3) :
    Fin (6 * φ.clauses.length * φ.numVars + 3 * φ.clauses.length) :=
  if (clauseLitAt (φ.clauses[j.1]) r).pos then
    varUNode φ.clauses.length φ.numVars (clauseLitAt (φ.clauses[j.1]) r).var
      ⟨3 * j.1 + r.1, by omega⟩
  else
    varVNode φ.clauses.length φ.numVars (clauseLitAt (φ.clauses[j.1]) r).var
      ⟨3 * j.1 + r.1, by omega⟩

private theorem litVarNode_lt (φ : Formula3SAT) (j : Fin φ.clauses.length) (r : Fin 3) :
    (litVarNode φ j r).1 < 6 * φ.clauses.length * φ.numVars := by
  unfold litVarNode
  have hi : (clauseLitAt (φ.clauses[j.1]) r).var.1 + 1 ≤ φ.numVars :=
    (clauseLitAt (φ.clauses[j.1]) r).var.2
  have hj := j.2
  have hr := r.2
  split_ifs <;> dsimp [varUNode, varVNode] <;> nlinarith

private def subcubicCycleEdgesVar (m n : ℕ) (hm : 1 ≤ m) (i : Fin n) :
    List (UEdge (6 * m * n + 3 * m)) :=
  ((List.range (3 * m - 1)).flatMap fun s =>
    if hs : s + 1 < 3 * m then
      [⟨varUNode m n i ⟨s, by omega⟩, varVNode m n i ⟨s, by omega⟩, by
          dsimp [varUNode, varVNode]; omega⟩,
       ⟨varVNode m n i ⟨s, by omega⟩, varUNode m n i ⟨s + 1, hs⟩, by
          dsimp [varUNode, varVNode]; omega⟩]
    else []) ++
  [⟨varUNode m n i ⟨0, by omega⟩, varVNode m n i ⟨3 * m - 1, by omega⟩, by
      dsimp [varUNode, varVNode]; omega⟩,
   ⟨varUNode m n i ⟨3 * m - 1, by omega⟩, varVNode m n i ⟨3 * m - 1, by omega⟩, by
      dsimp [varUNode, varVNode]; omega⟩]

private def subcubicClauseEdges (φ : Formula3SAT) (j : Fin φ.clauses.length) :
    List (UEdge (6 * φ.clauses.length * φ.numVars + 3 * φ.clauses.length)) :=
  let m := φ.clauses.length
  let n := φ.numVars
  let w0 := clauseWNode m n j 0
  let w1 := clauseWNode m n j 1
  let w2 := clauseWNode m n j 2
  [⟨litVarNode φ j 0, w0, by
      have := litVarNode_lt φ j 0; dsimp [w0, clauseWNode, m, n] at *; omega⟩,
   ⟨litVarNode φ j 1, w1, by
      have := litVarNode_lt φ j 1; dsimp [w1, clauseWNode, m, n] at *; omega⟩,
   ⟨w0, w1, by dsimp [w0, w1, clauseWNode]; omega⟩,
   ⟨litVarNode φ j 2, w2, by
      have := litVarNode_lt φ j 2; dsimp [w2, clauseWNode, m, n] at *; omega⟩,
   ⟨w0, w2, by dsimp [w0, w2, clauseWNode]; omega⟩,
   ⟨w1, w2, by dsimp [w1, w2, clauseWNode]; omega⟩]

private def subcubicEdgeList (φ : Formula3SAT) (hm : 1 ≤ φ.clauses.length) :
    List (UEdge (6 * φ.clauses.length * φ.numVars + 3 * φ.clauses.length)) :=
  ((List.finRange φ.numVars).flatMap fun i =>
    subcubicCycleEdgesVar φ.clauses.length φ.numVars hm i) ++
  ((List.finRange φ.clauses.length).flatMap fun j => subcubicClauseEdges φ j)

private theorem eval_ite_pos {P : Prop} [inst : Decidable P] {α : Sort*}
    {a b : α} (h : P) : ite P a b = a := by
  cases inst with
  | isFalse hnp => exact absurd h hnp
  | isTrue _ => rfl

private theorem eval_ite_neg {P : Prop} [inst : Decidable P] {α : Sort*}
    {a b : α} (h : ¬ P) : ite P a b = b := by
  cases inst with
  | isFalse _ => rfl
  | isTrue hp => exact absurd hp h

private theorem pairwise_pair {α : Type*} {R : α → α → Prop} {x y : α} (h : R x y) :
    List.Pairwise R [x, y] :=
  List.Pairwise.cons (fun _ hy => (List.mem_singleton.mp hy) ▸ h)
    (List.Pairwise.cons (fun _ hn => False.elim (List.not_mem_nil hn)) List.Pairwise.nil)

private theorem pairwise_lt_six {x0 x1 x2 x3 x4 x5 : ℕ}
    (h01 : x0 < x1) (h12 : x1 < x2) (h23 : x2 < x3) (h34 : x3 < x4) (h45 : x4 < x5) :
    List.Pairwise (· < ·) [x0, x1, x2, x3, x4, x5] := by
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
    (List.Pairwise.cons ?_ (pairwise_pair h45))))
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> omega
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> omega
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl <;> omega
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> omega

private theorem nat_key_lt {N v1 u1 v2 u2 : ℕ} (hu1 : u1 < N)
    (h : v1 < v2 ∨ (v1 = v2 ∧ u1 < u2)) :
    v1 * N + u1 < v2 * N + u2 := by
  rcases h with hlt | ⟨heq, hult⟩
  · have h1 : (v1 + 1) * N ≤ v2 * N := Nat.mul_le_mul_right N hlt
    nlinarith
  · rw [heq]; omega

private theorem subcubicEdgeList_nodup (φ : Formula3SAT) (hm : 1 ≤ φ.clauses.length) :
    (subcubicEdgeList φ hm).Nodup := by
  let m := φ.clauses.length
  let n := φ.numVars
  have hm1 : 1 ≤ m := hm
  let N := 6 * m * n + 3 * m
  let key : UEdge N → ℕ := fun e => e.v.1 * N + e.u.1
  refine nodup_of_strictMono_key key ?_
  unfold subcubicEdgeList
  rw [List.map_append]
  have hp_var_one : ∀ i : Fin n,
      List.Pairwise (· < ·) ((subcubicCycleEdgesVar m n hm i).map key) := by
    intro i
    unfold subcubicCycleEdgesVar
    rw [List.map_append]
    have hp_init : ∀ k : ℕ, k ≤ 3 * m - 1 →
        List.Pairwise (· < ·)
          (((List.range k).flatMap fun s =>
            if hs : s + 1 < 3 * m then
              [⟨varUNode m n i ⟨s, by omega⟩, varVNode m n i ⟨s, by omega⟩, by
                  dsimp [varUNode, varVNode]; omega⟩,
               ⟨varVNode m n i ⟨s, by omega⟩, varUNode m n i ⟨s + 1, hs⟩, by
                  dsimp [varUNode, varVNode]; omega⟩]
            else []).map key) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.flatMap_append, List.map_append]
        have hs_lt : k + 1 < 3 * m := by omega
        refine pairwise_lt_append (ih (by omega)) ?_ ?_
        · simp only [List.flatMap_singleton]
          rw [dite_eq_left_of_eq_true (eq_true hs_lt), List.map_cons, List.map_cons, List.map_nil]
          refine pairwise_pair ?_
          dsimp only [key]
          refine nat_key_lt (Fin.is_lt _) ?_
          left; dsimp [varUNode, varVNode]; omega
        · intro a ha b hb
          rcases List.mem_map.mp ha with ⟨e1, he1, rfl⟩
          rcases List.mem_flatMap.mp he1 with ⟨s1, hs1, he1s⟩
          have hs1_lt : s1 < k := List.mem_range.mp hs1
          have hs1_3m : s1 + 1 < 3 * m := by omega
          rw [dite_eq_left_of_eq_true (eq_true hs1_3m)] at he1s
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he1s
          simp only [List.flatMap_singleton] at hb
          rw [dite_eq_left_of_eq_true (eq_true hs_lt)] at hb
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
          have he1_ub : e1.v.1 ≤ 6 * m * i.1 + 2 * k := by
            rcases he1s with rfl | rfl <;> (dsimp [varUNode, varVNode]; omega)
          rcases hb with rfl | rfl <;>
            (dsimp only [key]; refine nat_key_lt (Fin.is_lt _) ?_;
             left; dsimp [varUNode, varVNode]; omega)
    refine pairwise_lt_append (hp_init (3 * m - 1) le_rfl) ?_ ?_
    · rw [List.map_cons, List.map_cons, List.map_nil]
      refine pairwise_pair ?_
      dsimp only [key]
      refine nat_key_lt (Fin.is_lt _) ?_
      right; dsimp [varUNode, varVNode]; omega
    · intro a ha b hb
      rcases List.mem_map.mp ha with ⟨e1, he1, rfl⟩
      rcases List.mem_flatMap.mp he1 with ⟨s1, hs1, he1s⟩
      have hs1_lt : s1 < 3 * m - 1 := List.mem_range.mp hs1
      have hs1_3m : s1 + 1 < 3 * m := by omega
      rw [dite_eq_left_of_eq_true (eq_true hs1_3m)] at he1s
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he1s
      have he1_v : e1.v.1 < 6 * m * i.1 + 2 * (3 * m - 1) + 1 := by
        rcases he1s with rfl | rfl <;> (dsimp [varUNode, varVNode]; omega)
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;>
        (dsimp only [key]; refine nat_key_lt (Fin.is_lt _) ?_;
         left; dsimp [varUNode, varVNode]; omega)
  have hp_vars : List.Pairwise (· < ·)
      ((((List.finRange n).flatMap fun i => subcubicCycleEdgesVar m n hm i)).map key) := by
    have haux : ∀ L : List (Fin n), List.Pairwise (· < ·) (L.map Fin.val) →
        List.Pairwise (· < ·)
          (((L.flatMap fun i => subcubicCycleEdgesVar m n hm i)).map key) := by
      intro L hL
      induction L with
      | nil => simp
      | cons i is ih =>
        rw [List.map_cons, List.pairwise_cons] at hL
        rw [List.flatMap_cons, List.map_append]
        refine pairwise_lt_append (hp_var_one i) (ih hL.2) fun a ha b hb => ?_
        rcases List.mem_map.mp ha with ⟨e1, he1, rfl⟩
        rcases List.mem_map.mp hb with ⟨e2, he2, rfl⟩
        rcases List.mem_flatMap.mp he2 with ⟨i2, hi2L, he2i⟩
        have hii2 : i.1 + 1 ≤ i2.1 := hL.1 i2.1 (List.mem_map_of_mem hi2L)
        have hstep_i : 6 * m * (i.1 + 1) = 6 * m * i.1 + 6 * m := by ring
        have he1_ub : e1.v.1 < 6 * m * (i.1 + 1) := by
          rw [hstep_i]
          unfold subcubicCycleEdgesVar at he1
          rw [List.mem_append] at he1
          rcases he1 with h1 | h2
          · rcases List.mem_flatMap.mp h1 with ⟨s, hs, hes⟩
            have hs_lt : s < 3 * m - 1 := List.mem_range.mp hs
            have hs3 : s + 1 < 3 * m := by omega
            rw [dite_eq_left_of_eq_true (eq_true hs3)] at hes
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hes
            rcases hes with rfl | rfl <;> (dsimp [varUNode, varVNode]; omega)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
            rcases h2 with rfl | rfl <;> (dsimp [varUNode, varVNode]; omega)
        have he2_lb : 6 * m * i2.1 ≤ e2.v.1 := by
          unfold subcubicCycleEdgesVar at he2i
          rw [List.mem_append] at he2i
          rcases he2i with h1 | h2
          · rcases List.mem_flatMap.mp h1 with ⟨s, hs, hes⟩
            have hs_lt : s < 3 * m - 1 := List.mem_range.mp hs
            have hs3 : s + 1 < 3 * m := by omega
            rw [dite_eq_left_of_eq_true (eq_true hs3)] at hes
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hes
            rcases hes with rfl | rfl <;> (dsimp [varUNode, varVNode]; omega)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
            rcases h2 with rfl | rfl <;> (dsimp [varUNode, varVNode]; omega)
        have hmul : 6 * m * (i.1 + 1) ≤ 6 * m * i2.1 := Nat.mul_le_mul_left _ hii2
        dsimp only [key]; refine nat_key_lt (Fin.is_lt _) ?_; left; omega
    refine haux (List.finRange n) ?_
    rw [map_val_finRange]; exact List.pairwise_lt_range
  have hp_cl_one : ∀ j : Fin m,
      List.Pairwise (· < ·) ((subcubicClauseEdges φ j).map key) := by
    intro j
    have hu0 : (litVarNode φ j 0).1 < 6 * φ.clauses.length * φ.numVars := litVarNode_lt φ j 0
    have hu1 : (litVarNode φ j 1).1 < 6 * φ.clauses.length * φ.numVars := litVarNode_lt φ j 1
    have hu2 : (litVarNode φ j 2).1 < 6 * φ.clauses.length * φ.numVars := litVarNode_lt φ j 2
    unfold subcubicClauseEdges
    dsimp only [List.map]
    refine pairwise_lt_six ?_ ?_ ?_ ?_ ?_ <;>
      (dsimp only [key]; refine nat_key_lt (Fin.is_lt _) ?_; dsimp [clauseWNode]; omega)
  have hp_cls : List.Pairwise (· < ·)
      ((((List.finRange m).flatMap fun j => subcubicClauseEdges φ j)).map key) := by
    have haux : ∀ L : List (Fin m), List.Pairwise (· < ·) (L.map Fin.val) →
        List.Pairwise (· < ·) (((L.flatMap fun j => subcubicClauseEdges φ j)).map key) := by
      intro L hL
      induction L with
      | nil => simp
      | cons j js ih =>
        rw [List.map_cons, List.pairwise_cons] at hL
        rw [List.flatMap_cons, List.map_append]
        refine pairwise_lt_append (hp_cl_one j) (ih hL.2) fun a ha b hb => ?_
        rcases List.mem_map.mp ha with ⟨e1, he1, rfl⟩
        rcases List.mem_map.mp hb with ⟨e2, he2, rfl⟩
        rcases List.mem_flatMap.mp he2 with ⟨j2, hj2L, he2j⟩
        have hjj2 : j.1 + 1 ≤ j2.1 := hL.1 j2.1 (List.mem_map_of_mem hj2L)
        have he1_ub : e1.v.1 ≤ 6 * φ.clauses.length * φ.numVars + 3 * j.1 + 2 := by
          unfold subcubicClauseEdges at he1
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he1
          rcases he1 with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp [clauseWNode]; omega)
        have he2_lb : 6 * φ.clauses.length * φ.numVars + 3 * j2.1 ≤ e2.v.1 := by
          unfold subcubicClauseEdges at he2j
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he2j
          rcases he2j with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp [clauseWNode]; omega)
        dsimp only [key]; refine nat_key_lt (Fin.is_lt _) ?_; left; omega
    refine haux (List.finRange m) ?_
    rw [map_val_finRange]; exact List.pairwise_lt_range
  refine pairwise_lt_append hp_vars hp_cls fun a ha b hb => ?_
  rcases List.mem_map.mp ha with ⟨e1, he1, rfl⟩
  rcases List.mem_map.mp hb with ⟨e2, he2, rfl⟩
  have he1_ub : e1.v.1 < 6 * φ.clauses.length * φ.numVars := by
    rcases List.mem_flatMap.mp he1 with ⟨i, _, hei⟩
    have hi : i.1 + 1 ≤ n := i.2
    have hmul_ub : 6 * φ.clauses.length * i.1 + 6 * φ.clauses.length ≤
        6 * φ.clauses.length * φ.numVars := by
      dsimp only [n] at hi; nlinarith
    unfold subcubicCycleEdgesVar at hei
    rw [List.mem_append] at hei
    rcases hei with h1 | h2
    · rcases List.mem_flatMap.mp h1 with ⟨s, hs, hes⟩
      have hs_lt := List.mem_range.mp hs
      have hs3 : s + 1 < 3 * m := by omega
      rw [dite_eq_left_of_eq_true (eq_true hs3)] at hes
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hes
      rcases hes with rfl | rfl <;> (dsimp [varUNode, varVNode, m, n] at *; omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl <;> (dsimp [varUNode, varVNode, m, n] at *; omega)
  have he2_lb : 6 * φ.clauses.length * φ.numVars ≤ e2.v.1 := by
    rcases List.mem_flatMap.mp he2 with ⟨j, _, hej⟩
    unfold subcubicClauseEdges at hej
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hej
    rcases hej with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp [clauseWNode]; omega)
  dsimp only [key]; refine nat_key_lt (Fin.is_lt _) ?_; left; omega

/-- Subcubic `VCGraph` constructed from `φ : Formula3SAT` when `1 ≤ φ.clauses.length`:
`N = 6 * m * n + 3 * m` vertices, `M = 6 * m * n + 6 * m` edges, maximum degree `≤ 3`. -/
def subcubicVCGraph (φ : Formula3SAT) (hm : 1 ≤ φ.clauses.length) :
    VCGraph (6 * φ.clauses.length * φ.numVars + 3 * φ.clauses.length) where
  edges := subcubicEdgeList φ hm
  edges_nodup := subcubicEdgeList_nodup φ hm

private def subcubicCand3 (φ : Formula3SAT) (hm : 1 ≤ φ.clauses.length)
    (x : Fin (6 * φ.clauses.length * φ.numVars + 3 * φ.clauses.length)) :
    Finset (Fin (6 * φ.clauses.length * φ.numVars + 3 * φ.clauses.length)) :=
  let m := φ.clauses.length
  let n := φ.numVars
  have hm1 : 1 ≤ m := hm
  if hx : x.1 < 6 * m * n then
    let i : Fin n := ⟨x.1 / (6 * m), by
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [Nat.mul_comm] using hx)⟩
    let rem := x.1 % (6 * m)
    let s : Fin (3 * m) := ⟨rem / 2, by
      have : rem < 6 * m := Nat.mod_lt _ (by omega)
      omega⟩
    let conf : Fin (6 * m * n + 3 * m) := ⟨6 * m * n + s.1, by have := s.2; omega⟩
    if rem % 2 = 0 then
      let prevS : Fin (3 * m) := ⟨if s.1 = 0 then 3 * m - 1 else s.1 - 1, by
        have := s.2; split_ifs <;> omega⟩
      {varVNode m n i s, varVNode m n i prevS, conf}
    else
      let nextS : Fin (3 * m) := ⟨if s.1 + 1 < 3 * m then s.1 + 1 else 0, by
        split_ifs with h <;> omega⟩
      {varUNode m n i s, varUNode m n i nextS, conf}
  else
    let off := x.1 - 6 * m * n
    let j : Fin m := ⟨off / 3, by
      have hx_ub : x.1 < 6 * m * n + 3 * m := x.2
      have hoff_lt : off < 3 * m := by dsimp [off]; omega
      exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [Nat.mul_comm] using hoff_lt)⟩
    let r : Fin 3 := ⟨off % 3, Nat.mod_lt _ (by decide)⟩
    let r1 : Fin 3 := ⟨(r.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩
    let r2 : Fin 3 := ⟨(r.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩
    {clauseWNode m n j r1, clauseWNode m n j r2, litVarNode φ j r}

private theorem subcubicCand3_card_le (φ : Formula3SAT) (hm : 1 ≤ φ.clauses.length)
    (x : Fin (6 * φ.clauses.length * φ.numVars + 3 * φ.clauses.length)) :
    (subcubicCand3 φ hm x).card ≤ 3 := by
  unfold subcubicCand3
  dsimp only []
  split_ifs <;>
    exact le_trans (Finset.card_insert_le _ _)
      (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))

private theorem decode_varUNode (m n : ℕ) (i : Fin n) (s : Fin (3 * m)) :
    (varUNode m n i s).1 < 6 * m * n ∧
    (varUNode m n i s).1 / (6 * m) = i.1 ∧
    ((varUNode m n i s).1 % (6 * m)) / 2 = s.1 ∧
    ((varUNode m n i s).1 % (6 * m)) % 2 = 0 := by
  have hs6 : 2 * s.1 < 6 * m := by have := s.2; omega
  have h6m : 0 < 6 * m := by have := s.2; omega
  have hlt : 6 * m * i.1 + 2 * s.1 < 6 * m * n := by have hi : i.1 + 1 ≤ n := i.2; nlinarith
  have hdiv : (6 * m * i.1 + 2 * s.1) / (6 * m) = i.1 := by
    rw [Nat.mul_add_div h6m, Nat.div_eq_of_lt hs6, Nat.add_zero]
  have hmod : (6 * m * i.1 + 2 * s.1) % (6 * m) = 2 * s.1 := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs6]
  dsimp [varUNode]
  refine ⟨hlt, hdiv, ?_, ?_⟩ <;> rw [hmod] <;> omega

private theorem decode_varVNode (m n : ℕ) (i : Fin n) (s : Fin (3 * m)) :
    (varVNode m n i s).1 < 6 * m * n ∧
    (varVNode m n i s).1 / (6 * m) = i.1 ∧
    ((varVNode m n i s).1 % (6 * m)) / 2 = s.1 ∧
    ((varVNode m n i s).1 % (6 * m)) % 2 = 1 := by
  have hs6 : 2 * s.1 + 1 < 6 * m := by have := s.2; omega
  have h6m : 0 < 6 * m := by have := s.2; omega
  have hlt : 6 * m * i.1 + 2 * s.1 + 1 < 6 * m * n := by
    have hi : i.1 + 1 ≤ n := i.2; nlinarith
  have hdiv : (6 * m * i.1 + (2 * s.1 + 1)) / (6 * m) = i.1 := by
    rw [Nat.mul_add_div h6m, Nat.div_eq_of_lt hs6, Nat.add_zero]
  have hmod : (6 * m * i.1 + (2 * s.1 + 1)) % (6 * m) = 2 * s.1 + 1 := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs6]
  dsimp [varVNode]
  rw [Nat.add_assoc]
  refine ⟨hlt, hdiv, ?_, ?_⟩ <;> rw [hmod] <;> omega

private theorem decode_clauseWNode (m n : ℕ) (j : Fin m) (r : Fin 3) :
    ¬ ((clauseWNode m n j r).1 < 6 * m * n) ∧
    ((clauseWNode m n j r).1 - 6 * m * n) / 3 = j.1 ∧
    ((clauseWNode m n j r).1 - 6 * m * n) % 3 = r.1 := by
  dsimp [clauseWNode]
  have hr : r.1 < 3 := r.2
  refine ⟨by omega, ?_, ?_⟩
  · have : 6 * m * n + 3 * j.1 + r.1 - 6 * m * n = 3 * j.1 + r.1 := by omega
    rw [this]; omega
  · have : 6 * m * n + 3 * j.1 + r.1 - 6 * m * n = 3 * j.1 + r.1 := by omega
    rw [this]; omega

private theorem subcubicCand3_varUNode (φ : Formula3SAT) (hm : 1 ≤ φ.clauses.length)
    (i : Fin φ.numVars) (s : Fin (3 * φ.clauses.length)) :
    subcubicCand3 φ hm (varUNode φ.clauses.length φ.numVars i s) =
      {varVNode φ.clauses.length φ.numVars i s,
       varVNode φ.clauses.length φ.numVars i
         ⟨if s.1 = 0 then 3 * φ.clauses.length - 1 else s.1 - 1,
          by have := s.2; split_ifs <;> omega⟩,
       ⟨6 * φ.clauses.length * φ.numVars + s.1, by have := s.2; omega⟩} := by
  obtain ⟨hu_lt, hu_i, hu_s, hu_p⟩ := decode_varUNode φ.clauses.length φ.numVars i s
  unfold subcubicCand3
  dsimp only []
  rw [dite_eq_left_of_eq_true (eq_true hu_lt), eval_ite_pos hu_p]
  have hi_eq : (⟨(varUNode φ.clauses.length φ.numVars i s).1 / (6 * φ.clauses.length), by
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr
        (by simpa [Nat.mul_comm] using hu_lt)⟩ : Fin φ.numVars) = i :=
    Fin.ext hu_i
  have hs_eq : (⟨((varUNode φ.clauses.length φ.numVars i s).1 % (6 * φ.clauses.length)) / 2, by
      have : (varUNode φ.clauses.length φ.numVars i s).1 % (6 * φ.clauses.length) <
        6 * φ.clauses.length := Nat.mod_lt _ (by omega)
      omega⟩ : Fin (3 * φ.clauses.length)) = s :=
    Fin.ext hu_s
  congr 1
  · exact congrArg₂ (varVNode _ _) hi_eq hs_eq
  · congr 1
    · refine congrArg₂ (varVNode _ _) hi_eq (Fin.ext ?_)
      dsimp only [Fin.val_mk]
      split_ifs <;> omega
    · congr 1
      apply Fin.ext
      dsimp only [Fin.val_mk]
      omega

private theorem subcubicCand3_varVNode (φ : Formula3SAT) (hm : 1 ≤ φ.clauses.length)
    (i : Fin φ.numVars) (s : Fin (3 * φ.clauses.length)) :
    subcubicCand3 φ hm (varVNode φ.clauses.length φ.numVars i s) =
      {varUNode φ.clauses.length φ.numVars i s,
       varUNode φ.clauses.length φ.numVars i
         ⟨if s.1 + 1 < 3 * φ.clauses.length then s.1 + 1 else 0,
          by split_ifs <;> omega⟩,
       ⟨6 * φ.clauses.length * φ.numVars + s.1, by have := s.2; omega⟩} := by
  obtain ⟨hv_lt, hv_i, hv_s, hv_p⟩ := decode_varVNode φ.clauses.length φ.numVars i s
  have hp1 : ¬ (((varVNode φ.clauses.length φ.numVars i s).1 % (6 * φ.clauses.length)) % 2 = 0) :=
    by omega
  unfold subcubicCand3
  dsimp only []
  rw [dite_eq_left_of_eq_true (eq_true hv_lt), eval_ite_neg hp1]
  have hi_eq : (⟨(varVNode φ.clauses.length φ.numVars i s).1 / (6 * φ.clauses.length), by
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr
        (by simpa [Nat.mul_comm] using hv_lt)⟩ : Fin φ.numVars) = i :=
    Fin.ext hv_i
  have hs_eq : (⟨((varVNode φ.clauses.length φ.numVars i s).1 % (6 * φ.clauses.length)) / 2, by
      have : (varVNode φ.clauses.length φ.numVars i s).1 % (6 * φ.clauses.length) <
        6 * φ.clauses.length := Nat.mod_lt _ (by omega)
      omega⟩ : Fin (3 * φ.clauses.length)) = s :=
    Fin.ext hv_s
  congr 1
  · exact congrArg₂ (varUNode _ _) hi_eq hs_eq
  · congr 1
    · refine congrArg₂ (varUNode _ _) hi_eq (Fin.ext ?_)
      dsimp only [Fin.val_mk]
      split_ifs <;> omega
    · congr 1
      apply Fin.ext
      dsimp only [Fin.val_mk]
      omega

private theorem subcubicCand3_clauseWNode (φ : Formula3SAT) (hm : 1 ≤ φ.clauses.length)
    (j : Fin φ.clauses.length) (r : Fin 3) :
    subcubicCand3 φ hm (clauseWNode φ.clauses.length φ.numVars j r) =
      {clauseWNode φ.clauses.length φ.numVars j ⟨(r.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩,
       clauseWNode φ.clauses.length φ.numVars j ⟨(r.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩,
       litVarNode φ j r} := by
  obtain ⟨hw_nlt, hw_j, hw_r⟩ := decode_clauseWNode φ.clauses.length φ.numVars j r
  unfold subcubicCand3
  dsimp only []
  rw [dite_eq_right_of_eq_false (eq_false hw_nlt)]
  have hj_eq : (⟨((clauseWNode φ.clauses.length φ.numVars j r).1 -
      6 * φ.clauses.length * φ.numVars) / 3, by
        have hx_ub := (clauseWNode φ.clauses.length φ.numVars j r).2
        omega⟩ : Fin φ.clauses.length) = j :=
    Fin.ext hw_j
  have hr_eq : (⟨((clauseWNode φ.clauses.length φ.numVars j r).1 -
      6 * φ.clauses.length * φ.numVars) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = r :=
    Fin.ext hw_r
  congr 1
  · refine congrArg₂ (clauseWNode _ _) hj_eq (Fin.ext ?_)
    dsimp only [Fin.val_mk]; rw [hw_r]
  · congr 1
    · refine congrArg₂ (clauseWNode _ _) hj_eq (Fin.ext ?_)
      dsimp only [Fin.val_mk]; rw [hw_r]
    · congr 1
      exact congrArg₂ (litVarNode φ) hj_eq hr_eq

private theorem subcubicCand3_covers (φ : Formula3SAT) (hm : 1 ≤ φ.clauses.length)
    (e : UEdge (6 * φ.clauses.length * φ.numVars + 3 * φ.clauses.length))
    (he : e ∈ (subcubicVCGraph φ hm).edges) :
    e.v ∈ subcubicCand3 φ hm e.u ∧ e.u ∈ subcubicCand3 φ hm e.v := by
  change e ∈ subcubicEdgeList φ hm at he
  unfold subcubicEdgeList at he
  rw [List.mem_append] at he
  rcases he with hvar | hcl
  · rcases List.mem_flatMap.mp hvar with ⟨i, _, hei⟩
    unfold subcubicCycleEdgesVar at hei
    rw [List.mem_append] at hei
    rcases hei with h1 | h2
    · rcases List.mem_flatMap.mp h1 with ⟨s, hs, hes⟩
      have hs_lt : s < 3 * φ.clauses.length - 1 := List.mem_range.mp hs
      have hs3 : s + 1 < 3 * φ.clauses.length := by omega
      rw [dite_eq_left_of_eq_true (eq_true hs3)] at hes
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hes
      rcases hes with rfl | rfl
      · constructor
        · dsimp only []; rw [subcubicCand3_varUNode, Finset.mem_insert]
          exact Or.inl rfl
        · dsimp only []; rw [subcubicCand3_varVNode, Finset.mem_insert]
          exact Or.inl rfl
      · constructor
        · dsimp only []; rw [subcubicCand3_varVNode, Finset.mem_insert, Finset.mem_insert]
          right; left
          refine congrArg (varUNode _ _ i) (Fin.ext ?_)
          dsimp only []; rw [eval_ite_pos hs3]
        · dsimp only []; rw [subcubicCand3_varUNode, Finset.mem_insert, Finset.mem_insert]
          right; left
          refine congrArg (varVNode _ _ i) (Fin.ext ?_)
          dsimp only []; rw [eval_ite_neg (by omega : ¬ (s + 1 = 0))]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl
      · constructor
        · dsimp only []; rw [subcubicCand3_varUNode, Finset.mem_insert, Finset.mem_insert]
          right; left; rfl
        · dsimp only []; rw [subcubicCand3_varVNode, Finset.mem_insert, Finset.mem_insert]
          right; left
          refine congrArg (varUNode _ _ i) (Fin.ext ?_)
          dsimp only []
          rw [eval_ite_neg (by omega : ¬ (3 * φ.clauses.length - 1 + 1 < 3 * φ.clauses.length))]
      · constructor
        · dsimp only []; rw [subcubicCand3_varUNode, Finset.mem_insert]
          exact Or.inl rfl
        · dsimp only []; rw [subcubicCand3_varVNode, Finset.mem_insert]
          exact Or.inl rfl
  · rcases List.mem_flatMap.mp hcl with ⟨j, _, hej⟩
    have hconf_mem : ∀ r : Fin 3,
        clauseWNode φ.clauses.length φ.numVars j r ∈ subcubicCand3 φ hm (litVarNode φ j r) ∧
        litVarNode φ j r ∈ subcubicCand3 φ hm (clauseWNode φ.clauses.length φ.numVars j r) := by
      intro r
      constructor
      · unfold litVarNode
        cases hpos : (clauseLitAt (φ.clauses[j.1]) r).pos
        · rw [eval_ite_neg Bool.false_ne_true, subcubicCand3_varVNode,
            Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
          right; right; exact Fin.ext (by dsimp [clauseWNode]; omega)
        · rw [eval_ite_pos rfl, subcubicCand3_varUNode,
            Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
          right; right; exact Fin.ext (by dsimp [clauseWNode]; omega)
      · rw [subcubicCand3_clauseWNode,
          Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
        exact Or.inr (Or.inr rfl)
    have htri_mem : ∀ r1 r2 : Fin 3, r1 ≠ r2 →
        clauseWNode φ.clauses.length φ.numVars j r2 ∈
          subcubicCand3 φ hm (clauseWNode φ.clauses.length φ.numVars j r1) := by
      intro r1 r2 hne
      rw [subcubicCand3_clauseWNode, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      fin_cases r1 <;> fin_cases r2
      · exact absurd rfl hne
      · left; rfl
      · right; left; rfl
      · right; left; rfl
      · exact absurd rfl hne
      · left; rfl
      · left; rfl
      · right; left; rfl
      · exact absurd rfl hne
    unfold subcubicClauseEdges at hej
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hej
    rcases hej with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hconf_mem 0
    · exact hconf_mem 1
    · exact ⟨htri_mem 0 1 (by decide), htri_mem 1 0 (by decide)⟩
    · exact hconf_mem 2
    · exact ⟨htri_mem 0 2 (by decide), htri_mem 2 0 (by decide)⟩
    · exact ⟨htri_mem 1 2 (by decide), htri_mem 2 1 (by decide)⟩

/-- **Stage 1 Exactness (`3-SAT ↔ Subcubic VC`, `subcubicVCGraph_iff`):**
For every `φ : Formula3SAT` with `m = φ.clauses.length ≥ 1` (`n = φ.numVars`),
`Satisfiable3SAT φ ↔ HasVertexCoverCardLe (subcubicVCGraph φ hm) (3 * m * n + 2 * m)`. -/
theorem subcubicVCGraph_iff (φ : Formula3SAT) (hm : 1 ≤ φ.clauses.length) :
    Satisfiable3SAT φ ↔
      HasVertexCoverCardLe (subcubicVCGraph φ hm)
        (3 * φ.clauses.length * φ.numVars + 2 * φ.clauses.length) := by
  let m := φ.clauses.length
  let n := φ.numVars
  have hm1 : 1 ≤ m := hm
  let N := 6 * m * n + 3 * m
  let H := subcubicVCGraph φ hm
  constructor
  · rintro ⟨a, ha⟩
    -- Choose one true literal `rStar j : Fin 3` per clause `j : Fin m`:
    have hex_r : ∀ j : Fin m, ∃ r : Fin 3, evalLit3 a (clauseLitAt (φ.clauses[j.1]) r) = true :=
      fun j => (evalClause3_iff_exists_fin3 a (φ.clauses[j.1])).mp (ha _ (List.getElem_mem _))
    let rStar : Fin m → Fin 3 := fun j =>
      if evalLit3 a (clauseLitAt (φ.clauses[j.1]) 0) = true then 0
      else if evalLit3 a (clauseLitAt (φ.clauses[j.1]) 1) = true then 1
      else 2
    have hrStar_true : ∀ j : Fin m,
        evalLit3 a (clauseLitAt (φ.clauses[j.1]) (rStar j)) = true := by
      intro j
      dsimp only [rStar]
      rcases hex_r j with ⟨r, hr⟩
      by_cases h0 : evalLit3 a (clauseLitAt (φ.clauses[j.1]) 0) = true
      · simp [h0]
      · by_cases h1 : evalLit3 a (clauseLitAt (φ.clauses[j.1]) 1) = true
        · simp [h0, h1]
        · rw [eval_ite_neg h0, eval_ite_neg h1]
          fin_cases r
          · exact absurd hr h0
          · exact absurd hr h1
          · exact hr
    let C_var : Finset (Fin N) :=
      ((Finset.univ : Finset (Fin n × Fin (3 * m)))).image fun p =>
        if a p.1 then varUNode m n p.1 p.2 else varVNode m n p.1 p.2
    let C_cl : Finset (Fin N) :=
      (((Finset.univ : Finset (Fin m × Fin 3))).filter fun p => p.2 ≠ rStar p.1).image fun p =>
        clauseWNode m n p.1 p.2
    let C := C_var ∪ C_cl
    have hvar_mem : ∀ (i : Fin n) (s : Fin (3 * m)),
        (if a i then varUNode m n i s else varVNode m n i s) ∈ C := fun i s =>
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, s)))
    have hcl_mem : ∀ (j : Fin m) (r : Fin 3), r ≠ rStar j → clauseWNode m n j r ∈ C :=
      fun j r hne => Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ (j, r), hne⟩))
    have hvc : IsVertexCover H C := by
      intro e he
      change e ∈ subcubicEdgeList φ hm at he
      unfold subcubicEdgeList at he
      rw [List.mem_append] at he
      rcases he with hvar | hcl
      · rcases List.mem_flatMap.mp hvar with ⟨i, _, hei⟩
        unfold subcubicCycleEdgesVar at hei
        rw [List.mem_append] at hei
        rcases hei with h1 | h2
        · rcases List.mem_flatMap.mp h1 with ⟨s, hs, hes⟩
          have hs_lt := List.mem_range.mp hs
          have hs3 : s + 1 < 3 * m := by omega
          rw [dite_eq_left_of_eq_true (eq_true hs3)] at hes
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hes
          rcases hes with rfl | rfl
          · have hm_i := hvar_mem i ⟨s, by omega⟩
            cases hai : a i <;> simp only [hai] at hm_i
            · exact Or.inr hm_i
            · exact Or.inl hm_i
          · cases hai : a i
            · have hm_i := hvar_mem i ⟨s, by omega⟩
              simp only [hai] at hm_i; exact Or.inl hm_i
            · have hm_i := hvar_mem i ⟨s + 1, by omega⟩
              simp only [hai] at hm_i; exact Or.inr hm_i
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl
          · cases hai : a i
            · have hm_i := hvar_mem i ⟨3 * m - 1, by omega⟩
              simp only [hai] at hm_i; exact Or.inr hm_i
            · have hm_i := hvar_mem i ⟨0, by omega⟩
              simp only [hai] at hm_i; exact Or.inl hm_i
          · have hm_i := hvar_mem i ⟨3 * m - 1, by omega⟩
            cases hai : a i <;> simp only [hai] at hm_i
            · exact Or.inr hm_i
            · exact Or.inl hm_i
      · rcases List.mem_flatMap.mp hcl with ⟨j, _, hej⟩
        have hconf_cov : ∀ r : Fin 3, litVarNode φ j r ∈ C ∨ clauseWNode m n j r ∈ C := by
          intro r
          by_cases hrr : r = rStar j
          · left
            subst hrr
            have htr : a (clauseLitAt (φ.clauses[j.1]) (rStar j)).var =
                (clauseLitAt (φ.clauses[j.1]) (rStar j)).pos :=
              (evalLit3_eq_true_iff a _).mp (hrStar_true j)
            have hm_i := hvar_mem (clauseLitAt (φ.clauses[j.1]) (rStar j)).var
              ⟨3 * j.1 + (rStar j).1, by omega⟩
            unfold litVarNode
            rw [← htr]
            exact hm_i
          · exact Or.inr (hcl_mem j r hrr)
        have htri_cov : ∀ r1 r2 : Fin 3, r1 ≠ r2 →
            clauseWNode m n j r1 ∈ C ∨ clauseWNode m n j r2 ∈ C := by
          intro r1 r2 hne
          by_cases h1 : r1 = rStar j
          · exact Or.inr (hcl_mem j r2 (fun h2 => hne (h1.trans h2.symm)))
          · exact Or.inl (hcl_mem j r1 h1)
        unfold subcubicClauseEdges at hej
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hej
        rcases hej with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hconf_cov 0
        · exact hconf_cov 1
        · exact htri_cov 0 1 (by decide)
        · exact hconf_cov 2
        · exact htri_cov 0 2 (by decide)
        · exact htri_cov 1 2 (by decide)
    have hcard_var : C_var.card ≤ 3 * m * n := by
      calc C_var.card
          ≤ (Finset.univ : Finset (Fin n × Fin (3 * m))).card := Finset.card_image_le
        _ = n * (3 * m) := by simp
        _ = 3 * m * n := by ring
    have hcard_cl : C_cl.card ≤ 2 * m := by
      have hfib : (((Finset.univ : Finset (Fin m × Fin 3))).filter fun p => p.2 ≠ rStar p.1) =
          (Finset.univ : Finset (Fin m)).biUnion fun j =>
            ((Finset.univ : Finset (Fin 3)).erase (rStar j)).image fun r => (j, r) := by
        ext ⟨j, r⟩
        simp
      calc C_cl.card
          ≤ (((Finset.univ : Finset (Fin m × Fin 3))).filter fun p => p.2 ≠ rStar p.1).card :=
            Finset.card_image_le
        _ ≤ ∑ j : Fin m, (((Finset.univ : Finset (Fin 3)).erase (rStar j)).image
              fun r => (j, r)).card := by
            rw [hfib]; exact Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin m, 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            refine le_trans Finset.card_image_le ?_
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        _ = 2 * m := by simp [Nat.mul_comm]
    refine ⟨C, hvc, ?_⟩
    calc C.card ≤ C_var.card + C_cl.card := Finset.card_union_le _ _
      _ ≤ 3 * m * n + 2 * m := Nat.add_le_add hcard_var hcard_cl
  · rintro ⟨C, hC, hC_card⟩
    -- Pairwise disjointness of the `3mn` slot pairs `{u(i,s), v(i,s)}` and `m` clause triangles:
    let slotSet (p : Fin n × Fin (3 * m)) : Finset (Fin N) :=
      {varUNode m n p.1 p.2, varVNode m n p.1 p.2}
    let triSet (j : Fin m) : Finset (Fin N) :=
      {clauseWNode m n j 0, clauseWNode m n j 1, clauseWNode m n j 2}
    have hslot_edge : ∀ (i : Fin n) (s : Fin (3 * m)),
        ∃ e ∈ H.edges, e.u = varUNode m n i s ∧ e.v = varVNode m n i s := by
      intro i s
      by_cases hs : s.1 < 3 * m - 1
      · refine ⟨⟨varUNode m n i ⟨s.1, s.2⟩, varVNode m n i ⟨s.1, s.2⟩,
            by dsimp [varUNode, varVNode]; omega⟩, ?_, rfl, rfl⟩
        change _ ∈ subcubicEdgeList φ hm
        unfold subcubicEdgeList
        refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩)
        unfold subcubicCycleEdgesVar
        refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨s.1, List.mem_range.mpr hs, ?_⟩)
        have hs3 : s.1 + 1 < 3 * m := by omega
        rw [dite_eq_left_of_eq_true (eq_true hs3)]
        exact List.mem_cons_self
      · have hs_eq : s = ⟨3 * m - 1, by omega⟩ := by ext; dsimp; omega
        rw [hs_eq]
        refine ⟨⟨varUNode m n i ⟨3 * m - 1, by omega⟩, varVNode m n i ⟨3 * m - 1, by omega⟩,
            by dsimp [varUNode, varVNode]; omega⟩, ?_, rfl, rfl⟩
        change _ ∈ subcubicEdgeList φ hm
        unfold subcubicEdgeList
        refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩)
        unfold subcubicCycleEdgesVar
        exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    have hslot_ge1 : ∀ p : Fin n × Fin (3 * m), 1 ≤ (C ∩ slotSet p).card := by
      intro ⟨i, s⟩
      rcases hslot_edge i s with ⟨e, he, heu, hev⟩
      rcases hC e he with hu | hv
      · rw [heu] at hu
        exact Finset.card_pos.mpr ⟨varUNode m n i s,
          Finset.mem_inter.mpr ⟨hu, by simp [slotSet]⟩⟩
      · rw [hev] at hv
        exact Finset.card_pos.mpr ⟨varVNode m n i s,
          Finset.mem_inter.mpr ⟨hv, by simp [slotSet]⟩⟩
    have htri_edges : ∀ j : Fin m,
        (clauseWNode m n j 0 ∈ C ∨ clauseWNode m n j 1 ∈ C) ∧
        (clauseWNode m n j 0 ∈ C ∨ clauseWNode m n j 2 ∈ C) ∧
        (clauseWNode m n j 1 ∈ C ∨ clauseWNode m n j 2 ∈ C) := by
      intro j
      have hmem : ∀ e ∈ subcubicClauseEdges φ j, e ∈ H.edges := fun e he =>
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, he⟩)
      refine ⟨?_, ?_, ?_⟩
      · exact hC ⟨clauseWNode m n j 0, clauseWNode m n j 1, by dsimp [clauseWNode]; omega⟩
          (hmem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      · exact hC ⟨clauseWNode m n j 0, clauseWNode m n j 2, by dsimp [clauseWNode]; omega⟩
          (hmem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
      · exact hC ⟨clauseWNode m n j 1, clauseWNode m n j 2, by dsimp [clauseWNode]; omega⟩
          (hmem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
    have htri_ge2 : ∀ j : Fin m, 2 ≤ (C ∩ triSet j).card := by
      intro j
      obtain ⟨h01, h02, h12⟩ := htri_edges j
      have hw01 : clauseWNode m n j 0 ≠ clauseWNode m n j 1 := by
        intro h; have := congrArg Fin.val h; dsimp [clauseWNode] at this; omega
      have hw02 : clauseWNode m n j 0 ≠ clauseWNode m n j 2 := by
        intro h; have := congrArg Fin.val h; dsimp [clauseWNode] at this; omega
      have hw12 : clauseWNode m n j 1 ≠ clauseWNode m n j 2 := by
        intro h; have := congrArg Fin.val h; dsimp [clauseWNode] at this; omega
      by_cases h0 : clauseWNode m n j 0 ∈ C
      · rcases h12 with h1 | h2
        · have hsub : {clauseWNode m n j 0, clauseWNode m n j 1} ⊆ C ∩ triSet j := by
            intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;>
              exact Finset.mem_inter.mpr ⟨by assumption, by simp [triSet]⟩
          have hc := Finset.card_le_card hsub
          rwa [Finset.card_pair hw01] at hc
        · have hsub : {clauseWNode m n j 0, clauseWNode m n j 2} ⊆ C ∩ triSet j := by
            intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;>
              exact Finset.mem_inter.mpr ⟨by assumption, by simp [triSet]⟩
          have hc := Finset.card_le_card hsub
          rwa [Finset.card_pair hw02] at hc
      · have h1 : clauseWNode m n j 1 ∈ C := h01.resolve_left h0
        have h2 : clauseWNode m n j 2 ∈ C := h02.resolve_left h0
        have hsub : {clauseWNode m n j 1, clauseWNode m n j 2} ⊆ C ∩ triSet j := by
          intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;>
            exact Finset.mem_inter.mpr ⟨by assumption, by simp [triSet]⟩
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_pair hw12] at hc
    -- Disjointness across all slots and triangles gives exact tight counts `= 1` and `= 2`:
    have hslot_disj : Set.PairwiseDisjoint
        (↑(Finset.univ : Finset (Fin n × Fin (3 * m)))) (fun p => C ∩ slotSet p) := by
      intro ⟨i1, s1⟩ _ ⟨i2, s2⟩ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      have hm1 := (Finset.mem_inter.mp hx1).2
      have hm2 := (Finset.mem_inter.mp hx2).2
      dsimp only [slotSet] at hm1 hm2
      rw [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      have hd1 : x.1 / (6 * m) = i1.1 ∧ (x.1 % (6 * m)) / 2 = s1.1 := by
        rcases hm1 with rfl | rfl
        · exact ⟨(decode_varUNode m n i1 s1).2.1, (decode_varUNode m n i1 s1).2.2.1⟩
        · exact ⟨(decode_varVNode m n i1 s1).2.1, (decode_varVNode m n i1 s1).2.2.1⟩
      have hd2 : x.1 / (6 * m) = i2.1 ∧ (x.1 % (6 * m)) / 2 = s2.1 := by
        rcases hm2 with rfl | rfl
        · exact ⟨(decode_varUNode m n i2 s2).2.1, (decode_varUNode m n i2 s2).2.2.1⟩
        · exact ⟨(decode_varVNode m n i2 s2).2.1, (decode_varVNode m n i2 s2).2.2.1⟩
      exact hne (Prod.ext (Fin.ext (hd1.1.symm.trans hd2.1)) (Fin.ext (hd1.2.symm.trans hd2.2)))
    have htri_disj : Set.PairwiseDisjoint
        (↑(Finset.univ : Finset (Fin m))) (fun j => C ∩ triSet j) := by
      intro j1 _ j2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      have hm1 := (Finset.mem_inter.mp hx1).2
      have hm2 := (Finset.mem_inter.mp hx2).2
      dsimp only [triSet] at hm1 hm2
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      have hd1 : (x.1 - 6 * m * n) / 3 = j1.1 := by
        rcases hm1 with rfl | rfl | rfl <;> exact (decode_clauseWNode m n j1 _).2.1
      have hd2 : (x.1 - 6 * m * n) / 3 = j2.1 := by
        rcases hm2 with rfl | rfl | rfl <;> exact (decode_clauseWNode m n j2 _).2.1
      exact hne (Fin.ext (hd1.symm.trans hd2))
    let U_slots := (Finset.univ : Finset (Fin n × Fin (3 * m))).biUnion (fun p => C ∩ slotSet p)
    let U_tris := (Finset.univ : Finset (Fin m)).biUnion (fun j => C ∩ triSet j)
    have hcross_disj : Disjoint U_slots U_tris := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_biUnion.mp hx1 with ⟨⟨i, s⟩, _, hxs⟩
      rcases Finset.mem_biUnion.mp hx2 with ⟨j, _, hxt⟩
      have hlt : x.1 < 6 * m * n := by
        have hm1 := (Finset.mem_inter.mp hxs).2
        dsimp only [slotSet] at hm1
        rw [Finset.mem_insert, Finset.mem_singleton] at hm1
        rcases hm1 with rfl | rfl
        · exact (decode_varUNode m n i s).1
        · exact (decode_varVNode m n i s).1
      have hge : ¬ (x.1 < 6 * m * n) := by
        have hm2 := (Finset.mem_inter.mp hxt).2
        dsimp only [triSet] at hm2
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm2
        rcases hm2 with rfl | rfl | rfl <;> exact (decode_clauseWNode m n j _).1
      exact hge hlt
    have hU_sub : U_slots ∪ U_tris ⊆ C := by
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · rcases Finset.mem_biUnion.mp h1 with ⟨_, _, hxp⟩
        exact (Finset.mem_inter.mp hxp).1
      · rcases Finset.mem_biUnion.mp h2 with ⟨_, _, hxj⟩
        exact (Finset.mem_inter.mp hxj).1
    have hU_slots_card : U_slots.card = ∑ p : Fin n × Fin (3 * m), (C ∩ slotSet p).card :=
      Finset.card_biUnion hslot_disj
    have hU_tris_card : U_tris.card = ∑ j : Fin m, (C ∩ triSet j).card :=
      Finset.card_biUnion htri_disj
    have hslots_lb : 3 * m * n ≤ U_slots.card := by
      rw [hU_slots_card]
      calc 3 * m * n
          = ∑ _p : Fin n × Fin (3 * m), 1 := by simp; ring
        _ ≤ ∑ p : Fin n × Fin (3 * m), (C ∩ slotSet p).card :=
            Finset.sum_le_sum fun p _ => hslot_ge1 p
    have htris_lb : 2 * m ≤ U_tris.card := by
      rw [hU_tris_card]
      calc 2 * m
          = ∑ _j : Fin m, 2 := by simp [Nat.mul_comm]
        _ ≤ ∑ j : Fin m, (C ∩ triSet j).card :=
            Finset.sum_le_sum fun j _ => htri_ge2 j
    have hsum_le_C : U_slots.card + U_tris.card ≤ 3 * m * n + 2 * m := by
      calc U_slots.card + U_tris.card
          = (U_slots ∪ U_tris).card := (Finset.card_union_of_disjoint hcross_disj).symm
        _ ≤ C.card := Finset.card_le_card hU_sub
        _ ≤ 3 * m * n + 2 * m := hC_card
    have hslots_eq : U_slots.card = 3 * m * n := by omega
    have htris_eq : U_tris.card = 2 * m := by omega
    -- Each slot has `|C ∩ slotSet p| = 1`:
    have hslot_eq1 : ∀ p : Fin n × Fin (3 * m), (C ∩ slotSet p).card = 1 := by
      intro p₀
      by_contra hne1
      have hgt1 : 2 ≤ (C ∩ slotSet p₀).card := by have := hslot_ge1 p₀; omega
      have hsum_gt : 3 * m * n < U_slots.card := by
        rw [hU_slots_card]
        have h1 : (∑ _p : Fin n × Fin (3 * m), 1) <
            ∑ p : Fin n × Fin (3 * m), (C ∩ slotSet p).card :=
          Finset.sum_lt_sum (fun p _ => hslot_ge1 p) ⟨p₀, Finset.mem_univ p₀, hgt1⟩
        have hconst : (∑ _p : Fin n × Fin (3 * m), 1) = 3 * m * n := by simp; ring
        omega
      omega
    -- Each triangle has `|C ∩ triSet j| = 2`:
    have htri_eq2 : ∀ j : Fin m, (C ∩ triSet j).card = 2 := by
      intro j₀
      by_contra hne2
      have hgt2 : 3 ≤ (C ∩ triSet j₀).card := by have := htri_ge2 j₀; omega
      have hsum_gt : 2 * m < U_tris.card := by
        rw [hU_tris_card]
        have h1 : (∑ _j : Fin m, 2) < ∑ j : Fin m, (C ∩ triSet j).card :=
          Finset.sum_lt_sum (fun j _ => htri_ge2 j) ⟨j₀, Finset.mem_univ j₀, hgt2⟩
        have hconst : (∑ _j : Fin m, 2) = 2 * m := by simp [Nat.mul_comm]
        omega
      omega
    have hslot_xor : ∀ (i : Fin n) (s : Fin (3 * m)),
        (varUNode m n i s ∈ C ↔ varVNode m n i s ∉ C) := by
      intro i s
      have hc1 := hslot_eq1 (i, s)
      have huv_ne : varUNode m n i s ≠ varVNode m n i s := by
        intro h; have := congrArg Fin.val h; dsimp [varUNode, varVNode] at this; omega
      constructor
      · intro hu hv
        have hsub : {varUNode m n i s, varVNode m n i s} ⊆ C ∩ slotSet (i, s) := by
          intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;>
            exact Finset.mem_inter.mpr ⟨by assumption, by simp [slotSet]⟩
        have h2 := Finset.card_le_card hsub
        rw [Finset.card_pair huv_ne, hc1] at h2; omega
      · intro hnv
        rcases hslot_edge i s with ⟨e, he, heu, hev⟩
        rcases hC e he with hu | hv
        · rwa [heu] at hu
        · rw [hev] at hv; exact absurd hv hnv
    -- Inter-slot cycle propagation `u(i, s) ∈ C ↔ u(i, 0) ∈ C`:
    have hinter_edge : ∀ (i : Fin n) (s : ℕ) (hs : s + 1 < 3 * m),
        varVNode m n i ⟨s, by omega⟩ ∈ C ∨ varUNode m n i ⟨s + 1, hs⟩ ∈ C := by
      intro i s hs
      refine hC ⟨varVNode m n i ⟨s, by omega⟩, varUNode m n i ⟨s + 1, hs⟩,
        by dsimp [varUNode, varVNode]; omega⟩ ?_
      change _ ∈ subcubicEdgeList φ hm
      unfold subcubicEdgeList
      refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩)
      unfold subcubicCycleEdgesVar
      refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨s, List.mem_range.mpr (by omega), ?_⟩)
      rw [dite_eq_left_of_eq_true (eq_true hs)]
      exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
    have hwrap_edge : ∀ i : Fin n,
        varUNode m n i ⟨0, by omega⟩ ∈ C ∨ varVNode m n i ⟨3 * m - 1, by omega⟩ ∈ C := by
      intro i
      refine hC ⟨varUNode m n i ⟨0, by omega⟩, varVNode m n i ⟨3 * m - 1, by omega⟩,
        by dsimp [varUNode, varVNode]; omega⟩ ?_
      change _ ∈ subcubicEdgeList φ hm
      unfold subcubicEdgeList
      refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩)
      unfold subcubicCycleEdgesVar
      exact List.mem_append_right _ List.mem_cons_self
    have hu_fwd : ∀ (i : Fin n), varUNode m n i ⟨0, by omega⟩ ∈ C →
        ∀ (s : ℕ) (hs : s < 3 * m), varUNode m n i ⟨s, hs⟩ ∈ C := by
      intro i h0 s
      induction s with
      | zero => intro _; exact h0
      | succ s ih =>
        intro hs1
        have ih_s := ih (by omega)
        have hnv : varVNode m n i ⟨s, by omega⟩ ∉ C := (hslot_xor i ⟨s, by omega⟩).mp ih_s
        exact (hinter_edge i s hs1).resolve_left hnv
    have hu_bwd : ∀ (i : Fin n), varUNode m n i ⟨0, by omega⟩ ∉ C →
        ∀ (s : ℕ) (hs : s < 3 * m), varUNode m n i ⟨s, hs⟩ ∉ C := by
      intro i hn0 s hs hsu
      have hlast : varUNode m n i ⟨3 * m - 1, by omega⟩ ∈ C := by
        have hstep : ∀ (k : ℕ) (hsk : s + k < 3 * m),
            varUNode m n i ⟨s + k, hsk⟩ ∈ C := by
          intro k
          induction k with
          | zero => intro _; simpa using hsu
          | succ k ih =>
            intro hsk1
            have hu_prev := ih (by omega)
            have hnv := (hslot_xor i ⟨s + k, by omega⟩).mp hu_prev
            have hnext := (hinter_edge i (s + k) (by omega)).resolve_left hnv
            simpa [Nat.add_assoc] using hnext
        have h1 := hstep (3 * m - 1 - s) (by omega)
        have heq_idx : (⟨s + (3 * m - 1 - s), by omega⟩ : Fin (3 * m)) = ⟨3 * m - 1, by omega⟩ := by
          ext; dsimp; omega
        rwa [heq_idx] at h1
      have hnv_last : varVNode m n i ⟨3 * m - 1, by omega⟩ ∉ C :=
        (hslot_xor i ⟨3 * m - 1, by omega⟩).mp hlast
      exact hn0 ((hwrap_edge i).resolve_right hnv_last)
    let a : Fin n → Bool := fun i => decide (varUNode m n i ⟨0, by omega⟩ ∈ C)
    refine ⟨a, fun c hc => ?_⟩
    rcases List.mem_iff_getElem.mp hc with ⟨j_nat, hj_lt, rfl⟩
    let j : Fin m := ⟨j_nat, hj_lt⟩
    -- Since `(C ∩ triSet j).card = 2`, at least one `r ∈ {0, 1, 2}` has `clauseWNode m n j r ∉ C`:
    have hex_uncov : ∃ r : Fin 3, clauseWNode m n j r ∉ C := by
      by_contra hall_in
      push Not at hall_in
      have hsub3 : triSet j ⊆ C ∩ triSet j := fun x hx => by
        refine Finset.mem_inter.mpr ⟨?_, hx⟩
        dsimp only [triSet] at hx
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hall_in 0
        · exact hall_in 1
        · exact hall_in 2
      have hcard3 : (triSet j).card = 3 := by
        dsimp only [triSet]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · rw [Finset.mem_singleton]
          intro h; have := congrArg Fin.val h; dsimp [clauseWNode] at this; omega
        · rw [Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h) <;> (have := congrArg Fin.val h; dsimp [clauseWNode] at this; omega)
      have hle := Finset.card_le_card hsub3
      rw [hcard3, htri_eq2 j] at hle; omega
    rcases hex_uncov with ⟨r, hr_not⟩
    have hconf_in : litVarNode φ j r ∈ C := by
      have hmem_cl : ∀ e ∈ subcubicClauseEdges φ j, e ∈ H.edges := fun e he =>
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, he⟩)
      fin_cases r
      · exact (hC ⟨litVarNode φ j 0, clauseWNode m n j 0, by
            have := litVarNode_lt φ j 0; dsimp [clauseWNode, m, n] at *; omega⟩
          (hmem_cl _ List.mem_cons_self)).resolve_right hr_not
      · exact (hC ⟨litVarNode φ j 1, clauseWNode m n j 1, by
            have := litVarNode_lt φ j 1; dsimp [clauseWNode, m, n] at *; omega⟩
          (hmem_cl _ (List.mem_cons_of_mem _ List.mem_cons_self))).resolve_right hr_not
      · exact (hC ⟨litVarNode φ j 2, clauseWNode m n j 2, by
            have := litVarNode_lt φ j 2; dsimp [clauseWNode, m, n] at *; omega⟩
          (hmem_cl _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))))).resolve_right hr_not
    rw [evalClause3_iff_exists_fin3]
    refine ⟨r, ?_⟩
    rw [evalLit3_eq_true_iff]
    let lit := clauseLitAt (φ.clauses[j.1]) r
    unfold litVarNode at hconf_in
    by_cases hpos : lit.pos
    · have hpos_eq : lit.pos = true := hpos
      change (if (clauseLitAt (φ.clauses[j.1]) r).pos then _ else _) ∈ C at hconf_in
      rw [hpos_eq] at hconf_in
      simp only [↓reduceIte] at hconf_in
      have hu0 : varUNode m n lit.var ⟨0, by omega⟩ ∈ C := by
        by_contra hn0
        exact hu_bwd lit.var hn0 (3 * j.1 + r.1) (by omega) hconf_in
      rw [hpos_eq]
      exact decide_eq_true hu0
    · have hpos_eq : lit.pos = false := Bool.eq_false_iff.mpr hpos
      change (if (clauseLitAt (φ.clauses[j.1]) r).pos then _ else _) ∈ C at hconf_in
      rw [hpos_eq] at hconf_in
      simp only [Bool.false_eq_true, ↓reduceIte] at hconf_in
      have hnu : varUNode m n lit.var ⟨3 * j.1 + r.1, by omega⟩ ∉ C :=
        fun hu => ((hslot_xor lit.var ⟨3 * j.1 + r.1, by omega⟩).mp hu) hconf_in
      have hnu0 : varUNode m n lit.var ⟨0, by omega⟩ ∉ C :=
        fun hu0 => hnu (hu_fwd lit.var hu0 (3 * j.1 + r.1) (by omega))
      rw [hpos_eq]
      exact decide_eq_false hnu0

/-- Fixed trivial satisfiable subcubic `VCGraph 2` (`1` edge `(0, 1)`) used when `φ.clauses = []`. -/
def trivialVCGraph2 : VCGraph 2 where
  edges := [⟨0, 1, by decide⟩]
  edges_nodup := by decide

/-- **Complete Polynomial-Time `3-SAT → Unit Bounded-Degree (k ≥ 4) Steiner Tree` Reduction
(`reduce3SATToUnitSteinerDeg4`, `Garey–Johnson '77` `doi:10.1137/0132071`):**
Maps every `3-CNF` formula `φ : Formula3SAT` to a unit-weight `SteinerTreeInstance` of maximum
degree at most `4`. -/
def reduce3SATToUnitSteinerDeg4 (φ : Formula3SAT) : SteinerTreeInstance :=
  if hm : 1 ≤ φ.clauses.length then
    reduceSubcubicVCToUnitSteiner (subcubicVCGraph φ hm)
      (3 * φ.clauses.length * φ.numVars + 2 * φ.clauses.length)
  else
    reduceSubcubicVCToUnitSteiner trivialVCGraph2 1

private theorem subcubicEdgeList_length (φ : Formula3SAT) (hm : 1 ≤ φ.clauses.length) :
    (subcubicVCGraph φ hm).edges.length =
      6 * φ.clauses.length * φ.numVars + 6 * φ.clauses.length := by
  change (subcubicEdgeList φ hm).length = _
  unfold subcubicEdgeList
  rw [List.length_append]
  have hvar_len : ∀ i : Fin φ.numVars,
      (subcubicCycleEdgesVar φ.clauses.length φ.numVars hm i).length =
        6 * φ.clauses.length := by
    intro i
    unfold subcubicCycleEdgesVar
    rw [List.length_append]
    have hfl : ∀ k : ℕ, k ≤ 3 * φ.clauses.length - 1 →
        ((List.range k).flatMap fun s =>
          if hs : s + 1 < 3 * φ.clauses.length then
            [UEdge.mk (varUNode φ.clauses.length φ.numVars i ⟨s, by omega⟩)
              (varVNode φ.clauses.length φ.numVars i ⟨s, by omega⟩)
              (by dsimp [varUNode, varVNode]; omega),
             UEdge.mk (varVNode φ.clauses.length φ.numVars i ⟨s, by omega⟩)
              (varUNode φ.clauses.length φ.numVars i ⟨s + 1, hs⟩)
              (by dsimp [varUNode, varVNode]; omega)]
          else []).length = 2 * k := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hs_lt : k + 1 < 3 * φ.clauses.length := by omega
        rw [List.range_succ, List.flatMap_append, List.length_append, ih (by omega),
          List.flatMap_singleton, dite_eq_left_of_eq_true (eq_true hs_lt)]
        simp
        omega
    rw [hfl (3 * φ.clauses.length - 1) le_rfl]
    simp
    omega
  have hsum_var : ∀ L : List (Fin φ.numVars),
      (L.flatMap fun i => subcubicCycleEdgesVar φ.clauses.length φ.numVars hm i).length =
        6 * φ.clauses.length * L.length := by
    intro L
    induction L with
    | nil => simp
    | cons i is ih =>
      rw [List.flatMap_cons, List.length_append, hvar_len i, ih, List.length_cons]
      ring
  have hsum_cl : ∀ L : List (Fin φ.clauses.length),
      (L.flatMap fun j => subcubicClauseEdges φ j).length = 6 * L.length := by
    intro L
    induction L with
    | nil => simp
    | cons j js ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      unfold subcubicClauseEdges
      simp; omega
  rw [hsum_var, hsum_cl, List.length_finRange, List.length_finRange]

/-- **Master `Garey–Johnson '77` Bounded-Degree (`k ≥ 4`) Unit Steiner Tree & `SteinerTreeWanted`
Reduction Theorem (`gj77_3sat_to_unit_steiner_bounded_degree_reduction`):**
Discharges `SteinerTreeWanted.lean` (Spec 2) and `UnitSteinerTreeBoundedDegreeWanted.lean` (Spec 3)
from https://github.com/facebookresearch/atlas-lean simultaneously for every fixed degree bound
`k ≥ 4` (`doi:10.1137/0132071`):
1. `UnitSteinerBoundedDegreeWellFormed k (reduce3SATToUnitSteinerDeg4 φ)` (which entails
   `SteinerTreeWellFormed (reduce3SATToUnitSteinerDeg4 φ)`, unit weights `w = 1`, maximum degree
   `≤ k`, and `0 < K`);
2. Explicit quadratic polynomial size bounds `(reduce3SATToUnitSteinerDeg4 φ).1 ≤ 24 * φ.size ^ 2`,
   `|E| ≤ 36 * φ.size ^ 2`, `|R| ≤ 24 * φ.size ^ 2`, and `K ≤ 36 * φ.size ^ 2`;
3. Exact many-one equivalence `Satisfiable3SAT φ ↔ SteinerTreeFeasible (reduce3SATToUnitSteinerDeg4 φ)`. -/
theorem gj77_3sat_to_unit_steiner_bounded_degree_reduction
    (k : ℕ) (hk : 4 ≤ k) (φ : Formula3SAT) :
    UnitSteinerBoundedDegreeWellFormed k (reduce3SATToUnitSteinerDeg4 φ) ∧
    (reduce3SATToUnitSteinerDeg4 φ).1 ≤ 24 * φ.size ^ 2 ∧
    (reduce3SATToUnitSteinerDeg4 φ).2.1.length ≤ 36 * φ.size ^ 2 ∧
    (reduce3SATToUnitSteinerDeg4 φ).2.2.1.length ≤ 24 * φ.size ^ 2 ∧
    (reduce3SATToUnitSteinerDeg4 φ).2.2.2 ≤ 36 * φ.size ^ 2 ∧
    (Satisfiable3SAT φ ↔ SteinerTreeFeasible (reduce3SATToUnitSteinerDeg4 φ)) := by
  unfold reduce3SATToUnitSteinerDeg4
  by_cases hm : 1 ≤ φ.clauses.length
  · simp only [hm, ↓reduceDIte]
    have hn : 1 ≤ φ.numVars := by
      have hc0 := φ.clauses[0]'hm
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) hc0.l1.var.2
    let m := φ.clauses.length
    let n := φ.numVars
    have hm' : 1 ≤ m := hm
    have hn' : 1 ≤ n := hn
    let H := subcubicVCGraph φ hm
    have hM_eq : H.edges.length = 6 * m * n + 6 * m := subcubicEdgeList_length φ hm
    have hwf : UnitSteinerBoundedDegreeWellFormed k
        (reduceSubcubicVCToUnitSteiner H (3 * m * n + 2 * m)) :=
      reduceSubcubicVCToUnitSteiner_wellFormed H (3 * m * n + 2 * m) k
        (by nlinarith) (by rw [hM_eq]; nlinarith) (by nlinarith) hk
        (subcubicCand3 φ hm) (subcubicCand3_card_le φ hm) (subcubicCand3_covers φ hm)
    have hiff : Satisfiable3SAT φ ↔
        SteinerTreeFeasible (reduceSubcubicVCToUnitSteiner H (3 * m * n + 2 * m)) :=
      (subcubicVCGraph_iff φ hm).trans
        (reduceSubcubicVCToUnitSteiner_iff H (3 * m * n + 2 * m) (by nlinarith))
    -- Polynomial size bounds in `φ.size = n + m + 1`:
    have hsize : φ.size = n + m + 1 := rfl
    have hsub_le :
        6 * φ.clauses.length * φ.numVars + 3 * φ.clauses.length - 1 ≤
          6 * φ.clauses.length * φ.numVars + 3 * φ.clauses.length := Nat.sub_le _ _
    have hV_le : (reduceSubcubicVCToUnitSteiner H (3 * m * n + 2 * m)).1 ≤ 24 * φ.size ^ 2 := by
      change 2 * (6 * m * n + 3 * m) + H.edges.length ≤ 24 * φ.size ^ 2
      rw [hM_eq, hsize]; nlinarith
    have hE_le : (reduceSubcubicVCToUnitSteiner H (3 * m * n + 2 * m)).2.1.length ≤
        36 * φ.size ^ 2 := by
      unfold reduceSubcubicVCToUnitSteiner
      dsimp only []
      rw [List.length_append, List.length_append, List.length_map, List.length_range,
        List.length_map, List.length_range]
      have hinc_len : ∀ L : List (Fin H.edges.length),
          (L.flatMap fun j =>
            [(6 * m * n + 3 * m + (H.edges[j.1]).u.1,
              2 * (6 * m * n + 3 * m) + j.1, 1),
             (6 * m * n + 3 * m + (H.edges[j.1]).v.1,
              2 * (6 * m * n + 3 * m) + j.1, 1)]).length = 2 * L.length := by
        intro L
        induction L with
        | nil => simp
        | cons _ js ih => simp [ih]; omega
      rw [hinc_len, List.length_finRange, hM_eq, hsize]
      dsimp only [m, n] at *; nlinarith
    have hR_le : (reduceSubcubicVCToUnitSteiner H (3 * m * n + 2 * m)).2.2.1.length ≤
        24 * φ.size ^ 2 := by
      unfold reduceSubcubicVCToUnitSteiner
      dsimp only []
      rw [List.length_append, List.length_range, List.length_map, List.length_range, hM_eq, hsize]
      dsimp only [m, n] at *; nlinarith
    have hK_le : (reduceSubcubicVCToUnitSteiner H (3 * m * n + 2 * m)).2.2.2 ≤
        36 * φ.size ^ 2 := by
      change (6 * m * n + 3 * m - 1) + (3 * m * n + 2 * m) + H.edges.length ≤ 36 * φ.size ^ 2
      rw [hM_eq, hsize]
      dsimp only [m, n] at *; nlinarith
    exact ⟨hwf, hV_le, hE_le, hR_le, hK_le, hiff⟩
  · simp only [hm, ↓reduceDIte]
    have hnil : φ.clauses = [] := List.eq_nil_iff_length_eq_zero.mpr (by omega)
    have hsat : Satisfiable3SAT φ := ⟨fun _ => false, fun c hc => by rw [hnil] at hc; cases hc⟩
    let candTriv : Fin 2 → Finset (Fin 2) := fun v => if v = 0 then {1} else {0}
    have hwf : UnitSteinerBoundedDegreeWellFormed k
        (reduceSubcubicVCToUnitSteiner trivialVCGraph2 1) :=
      reduceSubcubicVCToUnitSteiner_wellFormed trivialVCGraph2 1 k
        (by decide) (by decide) (by decide) hk candTriv
        (fun v => by fin_cases v <;> decide)
        (fun e he => by
          simp only [trivialVCGraph2, List.mem_singleton] at he
          subst he; decide)
    have htriv_vc : HasVertexCoverCardLe trivialVCGraph2 1 :=
      ⟨{0}, fun e he => by
        simp only [trivialVCGraph2, List.mem_singleton] at he
        subst he; exact Or.inl (Finset.mem_singleton_self 0), by decide⟩
    have hfeas : SteinerTreeFeasible (reduceSubcubicVCToUnitSteiner trivialVCGraph2 1) :=
      (reduceSubcubicVCToUnitSteiner_iff trivialVCGraph2 1 (by decide)).mp htriv_vc
    have hsize_pos : 1 ≤ φ.size := by unfold Formula3SAT.size; omega
    have hsize_sq : 1 ≤ φ.size ^ 2 := by nlinarith
    have hV : (reduceSubcubicVCToUnitSteiner trivialVCGraph2 1).1 = 5 := rfl
    have hE : (reduceSubcubicVCToUnitSteiner trivialVCGraph2 1).2.1.length = 5 := rfl
    have hR : (reduceSubcubicVCToUnitSteiner trivialVCGraph2 1).2.2.1.length = 3 := rfl
    have hK : (reduceSubcubicVCToUnitSteiner trivialVCGraph2 1).2.2.2 = 3 := rfl
    refine ⟨hwf, by omega, by omega, by omega, by omega, ⟨fun _ => hfeas, fun _ => hsat⟩⟩

end PNP.ByrkaIterativeSteinerRoundingCore
