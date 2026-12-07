/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Metric `k`-Median Tree DP, Standard-LP Integrality Gaps, & `(1, 2)`-LMP Bi-Point Rounding

This module formalizes the foundational exact, polyhedral, and Lagrangian bi-point approximation
theory for the metric `k`-median problem:

1. **Metric `k`-Median Instances, Standard LP Relaxation, Greedy Failure, & Exact Tree DP
   (`Section 1`):**
   - Formulates finite metric `k`-median instances `KMedianInstance m n` over `ℚ`, the bipartite
     `3`-hop metric property `IsThreeHopMetric`, finite metric spaces `FiniteMetricSpace`, the
     integral `k`-median objective `kMedianCost`, and the standard `k`-median LP relaxation
     `FractionalKMedianSolution`, proving LP soundness (`kMedian_lp_le_integral`).
   - Proves unbounded greedy suboptimality on a `3`-vertex weighted tree (`Cornuéjols–Fisher–Nemhauser
     '77`, `doi:10.1287/mnsc.23.8.789`, `cfn77_greedy_kmedian_unbounded_ratio`): greedy picks the
     unique `1`-median first and pays `M · OPT` for `k = 2` on demands `(M, 1, M)`.
   - Proves exact optimality of bottom-up rooted-tree dynamic programming (`Kariv–Hakimi '79`,
     `doi:10.1137/0137041`, `kariv_hakimi_79_tree_dp_exact`): for every finite rooted tree with
     bridge-separated tree path metric, the two-state subtree DP (`khDP`) equals the exact minimum
     integral `k`-median cost, verified on a concrete `5`-vertex weighted tree against all
     `C(5, 2) = 10` facility pairs.

2. **`Charikar–Guha–Tardos–Shmoys '02` `6⅔` LP Rounding & Standard-LP Integrality Gaps
   (`Section 2`):**
   - Proves the `Charikar–Guha–Tardos–Shmoys '02` (`doi:10.1006/jcss.2002.1882`) `6⅔ = 20 / 3`
     LP-rounding chain: Markov `1/2`-ball concentration (`cgts02_markov_half_ball`), `4`-radius
     demand consolidation (`cgts02_demand_consolidation`), `2`-factor facility relocation onto
     cluster centers (`cgts02_facility_relocation_two`), and `(4 / 3)` half-integral star rounding
     yielding `4 + (4 / 3) · 2 = 20 / 3` (`cgts02_six_two_thirds_lp_rounding`).
   - Proves the exact `(k + 1)`-star standard-LP integrality gap `2k / (k + 1) → 2` for every
     `k ≥ 1` (`cgts02_star_lp_integrality_gap`).
   - Constructs the `{1, 3}` bipartite-incidence family `B(k, r)` (`m = k · r` facilities,
     `C(kr, r)` `r`-subset clients) for all `k, r ≥ 1`, proving exact `OPT_LP = C(kr, r)`, exact
     `OPT_INT = C(kr, r) + 2 · C(kr - k, r)` (`bipartite_incidence_lp_gap_exact`), the diagonal
     `r = k` sandwich `(1 - 1 / (k - 1))^k ≤ C(k² - k, k) / C(k², k) ≤ (1 - 1 / k)^k`, strict
     monotonicity and convergence of `1 + 2 (1 - 1 / k)^k → 1 + 2 / e`, and the certified
     `10`-digit enclosure `1.735758882 < 1 + 2 e^{-1} < 1.735758883` (`one_plus_two_div_e_enclosure`).

3. **`Jain–Vazirani '01` / `Jain–Mahdian–Saberi '02` `(1, α)`-LMP Bi-Point Rounding & `1 + 2/e`
   Set-Cover Threshold (`Section 3`):**
   - Formalizes Lagrangian bi-point solutions `(1 - a) 𝟏_{F₁} + a 𝟏_{F₂}` (`|F₁| ≤ k ≤ |F₂|`,
     `(1 - a) |F₁| + a |F₂| = k`) from `(1, α)`-LMP UFL solutions (`lmp_to_bipoint_cost_bound`).
   - Proves the exact finite-averaging bi-point rounding theorem
     (`bipoint_rounding_exists_integral_two_alpha`): matching `F₁` to nearest facilities `B ⊆ F₂`
     and averaging uniformly over `R ∈ powersetCard (k - |F₁|) (F₂ \ B)` yields an integral
     `F* ⊆ F₁ ∪ F₂` of size `|F*| ≤ k` with cost at most
     `max (1 + a) (2 - a) · ((1 - a) C(F₁) + a C(F₂)) ≤ 2 · ((1 - a) C(F₁) + a C(F₂))`, yielding
     `6`-approximation from `(1, 3)`-LMP (`jv01_bipoint_six_approx`) and `4`-approximation from
     `JMS '02` `(1, 2)`-LMP (`doi:10.1145/509907.510012`, `jms02_bipoint_four_approx`).
   - Proves the `JMS '02` `(1, 2)`-LMP star dual-fitting inequality (`jms02_star_two_lmp_bound`)
     and the `{1, 3}` bipartite Set-Cover-to-`k`-Median `1 + 2 / e` inapproximability threshold
     (`jms02_set_cover_bipartite_kmedian_threshold`).

## References & External Lean 4 Prior-Art Credits

- Gerard Cornuejols, Marshall L. Fisher, and George L. Nemhauser (1977), *"Exceptional Paper—Location
  of Bank Accounts to Optimize Float: An Analytic Study of Exact and Approximate Algorithms"*,
  *Management Science* 23(8):789–810, `doi:10.1287/mnsc.23.8.789`.
- O. Kariv and S. L. Hakimi (1979), *"An Algorithmic Approach to Network Location Problems. II: The
  p-Medians"*, *SIAM Journal on Applied Mathematics* 37(3):539–560, `doi:10.1137/0137041`.
- Moses Charikar, Sudipto Guha, Éva Tardos, and David B. Shmoys (2002), *"A Constant-Factor
  Approximation Algorithm for the k-Median Problem"*, *Journal of Computer and System Sciences*
  65(1):129–149, `doi:10.1006/jcss.2002.1882`.
- Kamal Jain, Mohammad Mahdian, and Amin Saberi (2002), *"A new greedy approach for facility
  location problems"*, *STOC '02*, pp. 731–740, `doi:10.1145/509907.510012`.
- External Lean 4 prior art credited (disjoint scope — decision `NP`-completeness only):
  - https://github.com/google-deepmind/formal-papers/tree/91adefe6461210c45db016e24d90cbff62062886
    (`PaperLib/Computability/Complexity/MetricMedianHardness.lean` and
    `PaperLib/Computability/Complexity/KMedian/Completeness.lean`: Turing-machine decision
    `NP`-completeness of Metric `k`-Median only, explicitly deducted from our scope);
  - https://github.com/facebookresearch/atlas-lean/tree/fa4d5f056bd2b77bc77c17525b987f51a42d1cdb
    (`WantedExt/Complexity/NPComplete/KFacilityLocationWanted.lean`: open decision `NP`-completeness
    wanted specification in `facebookresearch/atlas-lean`).
-/

set_option autoImplicit false

namespace PNP.JainVazirani01KMedianBiPointCore

open scoped BigOperators
open Finset

/-! ## Section 1: Metric `k`-Median Instances, Standard LP Relaxation, Greedy Failure, & Tree DP -/

/-- A finite `k`-median instance over `ℚ` with `m` candidate facility sites, `n` clients,
nonnegative client demands `w`, and nonnegative facility-to-client distances `d`. -/
structure KMedianInstance (m n : ℕ) where
  -- Nonnegative demand weight of each client `j`.
  w : Fin n → ℚ
  -- Nonnegativity of client demands.
  w_nonneg : ∀ j, 0 ≤ w j
  -- Nonnegative distance `d i j` from facility `i` to client `j`.
  d : Fin m → Fin n → ℚ
  -- Nonnegativity of facility-to-client distances.
  d_nonneg : ∀ i j, 0 ≤ d i j

/-- The bipartite `3`-hop metric property on a `KMedianInstance m n`: every facility-client pair
`(i₀, j)` obeys `d(i₀, j) ≤ d(i', j) + d(i', j') + d(i₀, j')`. -/
def IsThreeHopMetric {m n : ℕ} (inst : KMedianInstance m n) : Prop :=
  ∀ i₀ i' : Fin m, ∀ j j' : Fin n,
    inst.d i₀ j ≤ inst.d i' j + inst.d i' j' + inst.d i₀ j'

/-- A finite rational metric space `(V, dist)` satisfying reflexivity, symmetry, and the triangle
inequality. -/
structure FiniteMetricSpace (V : Type*) where
  -- Pairwise rational distance function on `V`.
  dist : V → V → ℚ
  -- Zero self-distance `dist x x = 0`.
  dist_self : ∀ x, dist x x = 0
  -- Symmetry `dist x y = dist y x`.
  dist_symm : ∀ x y, dist x y = dist y x
  -- Triangle inequality `dist x z ≤ dist x y + dist y z`.
  dist_tri : ∀ x y z, dist x z ≤ dist x y + dist y z

/-- Nonnegativity of every pairwise distance in a `FiniteMetricSpace`. -/
theorem FiniteMetricSpace.dist_nonneg {V : Type*} (M : FiniteMetricSpace V) (x y : V) :
    0 ≤ M.dist x y := by
  have h1 : M.dist x x ≤ M.dist x y + M.dist y x := M.dist_tri x y x
  rw [M.dist_self x, M.dist_symm y x] at h1
  linarith

/-- Embedding facilities and clients into any `FiniteMetricSpace` yields a `KMedianInstance`
satisfying the bipartite `3`-hop metric property `IsThreeHopMetric`. -/
def KMedianInstance.ofMetricEmbedding {V : Type*} {m n : ℕ}
    (M : FiniteMetricSpace V) (fac : Fin m → V) (cli : Fin n → V)
    (w : Fin n → ℚ) (hw : ∀ j, 0 ≤ w j) : KMedianInstance m n where
  w := w
  w_nonneg := hw
  d := fun i j => M.dist (fac i) (cli j)
  d_nonneg := fun i j => M.dist_nonneg (fac i) (cli j)

/-- Every `KMedianInstance` induced by a `FiniteMetricSpace` embedding obeys `IsThreeHopMetric`. -/
theorem isThreeHopMetric_of_finiteMetric {V : Type*} {m n : ℕ}
    (M : FiniteMetricSpace V) (fac : Fin m → V) (cli : Fin n → V)
    (w : Fin n → ℚ) (hw : ∀ j, 0 ≤ w j) :
    IsThreeHopMetric (KMedianInstance.ofMetricEmbedding M fac cli w hw) := by
  intro i₀ i' j j'
  change M.dist (fac i₀) (cli j) ≤
    M.dist (fac i') (cli j) + M.dist (fac i') (cli j') + M.dist (fac i₀) (cli j')
  have h1 := M.dist_tri (fac i₀) (cli j') (cli j)
  have h2 := M.dist_tri (cli j') (fac i') (cli j)
  rw [M.dist_symm (cli j') (fac i')] at h2
  linarith

/-- Minimum distance from client `j` to a nonempty open facility subset `S`. -/
def clientMinDist {m n : ℕ} (inst : KMedianInstance m n) (S : Finset (Fin m))
    (hS : S.Nonempty) (j : Fin n) : ℚ :=
  S.inf' hS (fun i => inst.d i j)

/-- Client minimum distance is nonnegative. -/
theorem clientMinDist_nonneg {m n : ℕ} (inst : KMedianInstance m n)
    (S : Finset (Fin m)) (hS : S.Nonempty) (j : Fin n) :
    0 ≤ clientMinDist inst S hS j := by
  unfold clientMinDist
  exact (Finset.le_inf'_iff hS _).mpr (fun i _ => inst.d_nonneg i j)

/-- Client minimum distance is at most the distance to any open facility `i ∈ S`. -/
theorem clientMinDist_le {m n : ℕ} (inst : KMedianInstance m n)
    {S : Finset (Fin m)} (hS : S.Nonempty) {i : Fin m} (hi : i ∈ S) (j : Fin n) :
    clientMinDist inst S hS j ≤ inst.d i j :=
  Finset.inf'_le (f := fun i => inst.d i j) hi

/-- Client minimum distance is anti-tone under enlarging the open facility set `S ⊆ T`. -/
theorem clientMinDist_anti {m n : ℕ} (inst : KMedianInstance m n)
    {S T : Finset (Fin m)} (hS : S.Nonempty) (hT : T.Nonempty) (hST : S ⊆ T) (j : Fin n) :
    clientMinDist inst T hT j ≤ clientMinDist inst S hS j := by
  unfold clientMinDist
  exact Finset.le_inf' hS _ (fun i hi => Finset.inf'_le (f := fun i => inst.d i j) (hST hi))

/-- Every client `j` achieves `clientMinDist inst S hS j` at some facility `i ∈ S`. -/
theorem exists_nearest_in_open {m n : ℕ} (inst : KMedianInstance m n)
    (S : Finset (Fin m)) (hS : S.Nonempty) (j : Fin n) :
    ∃ i ∈ S, inst.d i j = clientMinDist inst S hS j := by
  obtain ⟨i, hiS, hiMin⟩ := Finset.exists_mem_eq_inf' hS (fun i => inst.d i j)
  exact ⟨i, hiS, hiMin.symm⟩

/-- Total integral `k`-median connection cost of opening a nonempty facility subset `S`. -/
def kMedianCost {m n : ℕ} (inst : KMedianInstance m n) (S : Finset (Fin m))
    (hS : S.Nonempty) : ℚ :=
  ∑ j : Fin n, inst.w j * clientMinDist inst S hS j

/-- Total integral `k`-median cost is nonnegative. -/
theorem kMedianCost_nonneg {m n : ℕ} (inst : KMedianInstance m n)
    (S : Finset (Fin m)) (hS : S.Nonempty) :
    0 ≤ kMedianCost inst S hS := by
  unfold kMedianCost
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (inst.w_nonneg j) (clientMinDist_nonneg inst S hS j))

/-- Enlarging the open facility set `S ⊆ T` never increases `kMedianCost`. -/
theorem kMedianCost_anti {m n : ℕ} (inst : KMedianInstance m n)
    {S T : Finset (Fin m)} (hS : S.Nonempty) (hT : T.Nonempty) (hST : S ⊆ T) :
    kMedianCost inst T hT ≤ kMedianCost inst S hS := by
  unfold kMedianCost
  exact Finset.sum_le_sum (fun j _ =>
    mul_le_mul_of_nonneg_left (clientMinDist_anti inst hS hT hST j) (inst.w_nonneg j))

/-- Standard Balinski-style fractional LP relaxation for metric `k`-median with budget `k`. -/
structure FractionalKMedianSolution {m n : ℕ} (inst : KMedianInstance m n) (k : ℕ) where
  -- Fractional facility opening variables `y_i ∈ [0, 1]`.
  y : Fin m → ℚ
  -- Fractional client-to-facility assignment variables `x_{ij} ≥ 0`.
  x : Fin m → Fin n → ℚ
  -- Nonnegativity of `y`.
  y_nonneg : ∀ i, 0 ≤ y i
  -- Upper bound `y_i ≤ 1`.
  y_le_one : ∀ i, y i ≤ 1
  -- Cardinality budget `∑_i y_i ≤ k`.
  sum_y_le : ∑ i : Fin m, y i ≤ (k : ℚ)
  -- Nonnegativity of `x`.
  x_nonneg : ∀ i j, 0 ≤ x i j
  -- Coupling constraints `x_{ij} ≤ y_i`.
  x_le_y : ∀ i j, x i j ≤ y i
  -- Assignment completeness `∑_i x_{ij} = 1` for every client `j`.
  sum_x_eq_one : ∀ j, ∑ i : Fin m, x i j = 1

/-- Fractional average connection distance `c̄_j = ∑_i d(i, j) x_{ij}` of client `j`. -/
def FractionalKMedianSolution.clientAvgDist {m n k : ℕ} {inst : KMedianInstance m n}
    (sol : FractionalKMedianSolution inst k) (j : Fin n) : ℚ :=
  ∑ i : Fin m, inst.d i j * sol.x i j

/-- Total LP objective `∑_j w_j ∑_i d(i, j) x_{ij}` of a fractional `k`-median solution. -/
def FractionalKMedianSolution.lpCost {m n k : ℕ} {inst : KMedianInstance m n}
    (sol : FractionalKMedianSolution inst k) : ℚ :=
  ∑ j : Fin n, inst.w j * sol.clientAvgDist j

/-- Client average LP distance is nonnegative. -/
theorem FractionalKMedianSolution.clientAvgDist_nonneg {m n k : ℕ} {inst : KMedianInstance m n}
    (sol : FractionalKMedianSolution inst k) (j : Fin n) :
    0 ≤ sol.clientAvgDist j :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (inst.d_nonneg i j) (sol.x_nonneg i j))

/-- Total LP objective is nonnegative. -/
theorem FractionalKMedianSolution.lpCost_nonneg {m n k : ℕ} {inst : KMedianInstance m n}
    (sol : FractionalKMedianSolution inst k) :
    0 ≤ sol.lpCost :=
  Finset.sum_nonneg (fun j _ => mul_nonneg (inst.w_nonneg j) (sol.clientAvgDist_nonneg j))

/-- Embedding of any integral facility subset `S` (`S.Nonempty`, `S.card ≤ k`) into a feasible
`FractionalKMedianSolution inst k` of identical cost. -/
noncomputable def integralToFractionalKMedian {m n k : ℕ} (inst : KMedianInstance m n)
    (S : Finset (Fin m)) (hS : S.Nonempty) (hcard : S.card ≤ k) :
    FractionalKMedianSolution inst k := by
  let assign : Fin n → Fin m := fun j => Classical.choose (exists_nearest_in_open inst S hS j)
  have hmem : ∀ j, assign j ∈ S := fun j =>
    (Classical.choose_spec (exists_nearest_in_open inst S hS j)).1
  refine
    { y := fun i => if i ∈ S then 1 else 0
      x := fun i j => if i = assign j then 1 else 0
      y_nonneg := fun i => by split_ifs <;> norm_num
      y_le_one := fun i => by split_ifs <;> norm_num
      sum_y_le := ?_
      x_nonneg := fun i j => by split_ifs <;> norm_num
      x_le_y := fun i j => ?_
      sum_x_eq_one := fun j => by simp }
  · calc
      ∑ i : Fin m, (if i ∈ S then (1 : ℚ) else 0) = (S.card : ℚ) := by simp
      _ ≤ (k : ℚ) := by exact_mod_cast hcard
  · by_cases hij : i = assign j
    · subst hij
      simp [hmem j]
    · simp only [hij, ↓reduceIte]
      split_ifs <;> norm_num

/-- **Standard LP Relaxation Soundness (`kMedian_lp_le_integral`):**
Every integral solution `S` with `|S| ≤ k` embeds into a feasible `FractionalKMedianSolution`
whose LP cost equals `kMedianCost inst S hS` verbatim. -/
theorem kMedian_lp_le_integral {m n k : ℕ} (inst : KMedianInstance m n)
    (S : Finset (Fin m)) (hS : S.Nonempty) (hcard : S.card ≤ k) :
    (integralToFractionalKMedian inst S hS hcard).lpCost = kMedianCost inst S hS := by
  unfold FractionalKMedianSolution.lpCost FractionalKMedianSolution.clientAvgDist
    integralToFractionalKMedian kMedianCost
  refine Finset.sum_congr rfl (fun j _ => ?_)
  dsimp only
  have hspec := (Classical.choose_spec (exists_nearest_in_open inst S hS j)).2
  simp [hspec]

/-! ### `Cornuéjols–Fisher–Nemhauser '77` Greedy Unbounded Suboptimality on Trees -/

/-- The `3`-vertex path metric `0 —(1)— 1 —(1)— 2` with client demands `(M, 1, M)`, exhibiting
unbounded greedy `k`-median suboptimality (`Cornuéjols–Fisher–Nemhauser '77`,
`doi:10.1287/mnsc.23.8.789`). -/
def cfnPathInst (M : ℚ) (hM : 0 ≤ M) : KMedianInstance 3 3 where
  w := ![M, 1, M]
  w_nonneg := by
    intro j
    fin_cases j <;> simp [hM]
  d := fun i j => |(i.val : ℚ) - (j.val : ℚ)|
  d_nonneg := fun i j => abs_nonneg _

/-- The `3`-vertex path `cfnPathInst M` satisfies `IsThreeHopMetric`. -/
theorem cfnPathInst_isThreeHopMetric (M : ℚ) (hM : 0 ≤ M) :
    IsThreeHopMetric (cfnPathInst M hM) := by
  let space : FiniteMetricSpace (Fin 3) :=
    { dist := fun a b => |(a.val : ℚ) - (b.val : ℚ)|
      dist_self := fun a => by simp
      dist_symm := fun a b => abs_sub_comm _ _
      dist_tri := fun a b c => by
        simpa [sub_eq_add_neg, add_assoc] using
          abs_sub_le (a.val : ℚ) (b.val : ℚ) (c.val : ℚ) }
  exact isThreeHopMetric_of_finiteMetric space id id ![M, 1, M] (by
    intro j; fin_cases j <;> simp [hM])

/-- **`Cornuéjols–Fisher–Nemhauser '77` Greedy Unbounded Suboptimality on Trees
(`cfn77_greedy_kmedian_unbounded_ratio`):**
On the `3`-vertex path `0 — 1 — 2` with demands `(M, 1, M)` (`M ≥ 2`):
1. The unique optimal `1`-median is `{1}` (`cost {1} = 2 M < 2 M + 1 = cost {0} = cost {2}`),
   so greedy opens `1` in round `1`;
2. Every `2`-median extending `{1}` (`{0, 1}` or `{1, 2}`) pays `M`;
3. The optimal `2`-median `{0, 2}` pays `1`, giving an unbounded greedy/OPT ratio `M`. -/
theorem cfn77_greedy_kmedian_unbounded_ratio (M : ℚ) (hM : 2 ≤ M) :
    let hM0 : 0 ≤ M := by linarith
    let inst := cfnPathInst M hM0
    kMedianCost inst {1} (Finset.singleton_nonempty 1) = 2 * M ∧
    kMedianCost inst {0} (Finset.singleton_nonempty 0) = 2 * M + 1 ∧
    kMedianCost inst {2} (Finset.singleton_nonempty 2) = 2 * M + 1 ∧
    kMedianCost inst {0, 1} (by simp) = M ∧
    kMedianCost inst {1, 2} (by simp) = M ∧
    kMedianCost inst {0, 2} (by simp) = 1 ∧
    kMedianCost inst {0, 1} (by simp) = M * kMedianCost inst {0, 2} (by simp) := by
  have hM0 : 0 ≤ M := by linarith
  have h01_0 : clientMinDist (cfnPathInst M hM0) {0, 1} (by simp) 0 = 0 := by
    unfold clientMinDist cfnPathInst; simp
  have h01_1 : clientMinDist (cfnPathInst M hM0) {0, 1} (by simp) 1 = 0 := by
    unfold clientMinDist cfnPathInst; simp
  have h01_2 : clientMinDist (cfnPathInst M hM0) {0, 1} (by simp) 2 = 1 := by
    unfold clientMinDist cfnPathInst
    dsimp only
    rw [Finset.inf'_insert (by simp : ({1} : Finset (Fin 3)).Nonempty), Finset.inf'_singleton]
    norm_num
  have h12_0 : clientMinDist (cfnPathInst M hM0) {1, 2} (by simp) 0 = 1 := by
    unfold clientMinDist cfnPathInst
    dsimp only
    rw [Finset.inf'_insert (by simp : ({2} : Finset (Fin 3)).Nonempty), Finset.inf'_singleton]
    norm_num
  have h12_1 : clientMinDist (cfnPathInst M hM0) {1, 2} (by simp) 1 = 0 := by
    unfold clientMinDist cfnPathInst; simp
  have h12_2 : clientMinDist (cfnPathInst M hM0) {1, 2} (by simp) 2 = 0 := by
    unfold clientMinDist cfnPathInst; simp
  have h02_0 : clientMinDist (cfnPathInst M hM0) {0, 2} (by simp) 0 = 0 := by
    unfold clientMinDist cfnPathInst; simp
  have h02_1 : clientMinDist (cfnPathInst M hM0) {0, 2} (by simp) 1 = 1 := by
    unfold clientMinDist cfnPathInst
    dsimp only
    rw [Finset.inf'_insert (by simp : ({2} : Finset (Fin 3)).Nonempty), Finset.inf'_singleton]
    norm_num
  have h02_2 : clientMinDist (cfnPathInst M hM0) {0, 2} (by simp) 2 = 0 := by
    unfold clientMinDist cfnPathInst; simp
  have hcost1 : kMedianCost (cfnPathInst M hM0) {1} (Finset.singleton_nonempty 1) = 2 * M := by
    unfold kMedianCost clientMinDist cfnPathInst
    simp [Fin.sum_univ_three]; ring
  have hcost0 : kMedianCost (cfnPathInst M hM0) {0} (Finset.singleton_nonempty 0) = 2 * M + 1 := by
    unfold kMedianCost clientMinDist cfnPathInst
    simp [Fin.sum_univ_three]; ring
  have hcost2 : kMedianCost (cfnPathInst M hM0) {2} (Finset.singleton_nonempty 2) = 2 * M + 1 := by
    unfold kMedianCost clientMinDist cfnPathInst
    simp [Fin.sum_univ_three]; norm_num; ring
  have hcost01 : kMedianCost (cfnPathInst M hM0) {0, 1} (by simp) = M := by
    unfold kMedianCost
    rw [Fin.sum_univ_three, h01_0, h01_1, h01_2]; simp [cfnPathInst]
  have hcost12 : kMedianCost (cfnPathInst M hM0) {1, 2} (by simp) = M := by
    unfold kMedianCost
    rw [Fin.sum_univ_three, h12_0, h12_1, h12_2]; simp [cfnPathInst]
  have hcost02 : kMedianCost (cfnPathInst M hM0) {0, 2} (by simp) = 1 := by
    unfold kMedianCost
    rw [Fin.sum_univ_three, h02_0, h02_1, h02_2]; simp [cfnPathInst]
  refine ⟨hcost1, hcost0, hcost2, hcost01, hcost12, hcost02, ?_⟩
  rw [hcost01, hcost02]; ring

/-! ### `Kariv–Hakimi '79` Exact Rooted-Tree Dynamic Programming (`doi:10.1137/0137041`) -/

/-- A finite rooted tree with vertex IDs in `V`, vertex demands, and child subtrees. -/
inductive WTree (V : Type*) where
  -- Root node `r` with demand `w` and list of child subtrees `children`.
  | node (r : V) (w : ℚ) (children : List (WTree V))

/-- Root vertex of a `WTree`. -/
def WTree.root {V : Type*} : WTree V → V
  | .node r _ _ => r

/-- Pre-order list of all vertices appearing in a `WTree`. -/
def WTree.vertList {V : Type*} : WTree V → List V
  | .node r _ cs => r :: (cs.map WTree.vertList).flatten

/-- Finite set of all vertices appearing in a `WTree`. -/
def WTree.verts {V : Type*} [DecidableEq V] (t : WTree V) : Finset V :=
  t.vertList.toFinset

/-- Root membership in `WTree.verts`. -/
theorem WTree.root_mem_verts {V : Type*} [DecidableEq V] (t : WTree V) :
    t.root ∈ t.verts := by
  cases t with
  | node r w cs => simp [WTree.root, WTree.verts, WTree.vertList]

/-- Vertex membership characterization for `WTree.node`. -/
theorem WTree.mem_verts_node {V : Type*} [DecidableEq V] {r v : V} {w : ℚ}
    {cs : List (WTree V)} :
    v ∈ (WTree.node r w cs).verts ↔ v = r ∨ ∃ c ∈ cs, v ∈ c.verts := by
  simp [WTree.verts, WTree.vertList]

/-- A `WTree` is well-formed when all demands are nonnegative, the root is disjoint from all child
subtrees, and distinct child subtrees have pairwise-disjoint vertex sets. -/
def WTree.WellFormed {V : Type*} [DecidableEq V] : WTree V → Prop
  | .node r w cs =>
    0 ≤ w ∧
    (∀ t ∈ cs, r ∉ t.verts ∧ t.WellFormed) ∧
    cs.Pairwise (fun t₁ t₂ => Disjoint t₁.verts t₂.verts)

/-- Bridge-separation tree-metric property: for every child subtree `c` of `node r w cs`, every
tree path from `x ∈ c.verts` to any external vertex `y ∉ c.verts` passes through the bridge edge
`(c.root, r)`, satisfying `d x y = d x c.root + d c.root r + d r y`. -/
def IsBridgeSeparatedTreeMetric {V : Type*} [DecidableEq V] (d : V → V → ℚ) : WTree V → Prop
  | .node r _ cs =>
    (∀ c ∈ cs, ∀ x ∈ c.verts, ∀ y ∉ c.verts,
      d x y = d x c.root + d c.root r + d r y) ∧
    (∀ c ∈ cs, IsBridgeSeparatedTreeMetric d c)

/-- Recursive subtree connection cost of a distance profile `costAt : V → ℚ`. -/
def WTree.evalCost {V : Type*} (costAt : V → ℚ) : WTree V → ℚ
  | .node r w cs => w * costAt r + (cs.map (WTree.evalCost costAt)).sum

/-- Monotonicity of `WTree.evalCost` under pointwise `≤` on `t.verts`. -/
theorem WTree.evalCost_mono {V : Type*} [DecidableEq V] {f g : V → ℚ} :
    ∀ {t : WTree V}, t.WellFormed → (∀ v ∈ t.verts, f v ≤ g v) →
      t.evalCost f ≤ t.evalCost g
  | .node r w cs, hwf, hfg => by
    unfold WTree.WellFormed at hwf
    rcases hwf with ⟨hw, hcs, _⟩
    unfold WTree.evalCost
    have hr : w * f r ≤ w * g r :=
      mul_le_mul_of_nonneg_left (hfg r (WTree.root_mem_verts _)) hw
    have hchild : ∀ c ∈ cs, c.evalCost f ≤ c.evalCost g :=
      fun c hc => WTree.evalCost_mono (hcs c hc).2
        (fun v hv => hfg v (WTree.mem_verts_node.mpr (Or.inr ⟨c, hc, hv⟩)))
    have hsum : (cs.map (WTree.evalCost f)).sum ≤ (cs.map (WTree.evalCost g)).sum := by
      have haux : ∀ L : List (WTree V),
          (∀ c ∈ L, c.evalCost f ≤ c.evalCost g) →
          (L.map (WTree.evalCost f)).sum ≤ (L.map (WTree.evalCost g)).sum := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons c rest ihL =>
          intro hL
          simp only [List.map_cons, List.sum_cons]
          have h1 : c.evalCost f ≤ c.evalCost g := hL c List.mem_cons_self
          have h2 : (rest.map (WTree.evalCost f)).sum ≤ (rest.map (WTree.evalCost g)).sum :=
            ihL (fun c' hc' => hL c' (List.mem_cons_of_mem c hc'))
          linarith
      exact haux cs hchild
    linarith
termination_by t => t

/-- Minimum of two `Option ℚ` values (`none` denotes `+∞`). -/
def optMin (a b : Option ℚ) : Option ℚ :=
  match a, b with
  | none, y => y
  | x, none => x
  | some x, some y => some (min x y)

/-- Order relation `a ≤ b` on `Option ℚ` with `none = +∞`. -/
def OptLe (a b : Option ℚ) : Prop :=
  match a, b with
  | _, none => True
  | none, some _ => False
  | some x, some y => x ≤ y

/-- Reflexivity of `OptLe`. -/
theorem optLe_refl (a : Option ℚ) : OptLe a a := by
  cases a <;> simp [OptLe]

/-- Transitivity of `OptLe`. -/
theorem optLe_trans {a b c : Option ℚ} (h1 : OptLe a b) (h2 : OptLe b c) : OptLe a c := by
  cases a <;> cases b <;> cases c <;> simp [OptLe] at h1 h2 ⊢
  linarith

/-- Left monotonicity of `optMin`. -/
theorem optMin_le_left (a b : Option ℚ) : OptLe (optMin a b) a := by
  cases a <;> cases b <;> simp [optMin, OptLe]

/-- Right monotonicity of `optMin`. -/
theorem optMin_le_right (a b : Option ℚ) : OptLe (optMin a b) b := by
  cases a <;> cases b <;> simp [optMin, OptLe]

/-- Fold of `optMin` over a list is bounded above by every element in the list. -/
theorem foldl_optMin_le_mem {α : Type*} (f : α → Option ℚ) :
    ∀ (L : List α) (init : Option ℚ) (x : α), x ∈ L →
      OptLe (L.foldl (fun acc a => optMin acc (f a)) init) (f x)
  | [], _, _, hx => by simp at hx
  | a :: as, init, x, hx => by
    simp only [List.foldl_cons]
    simp only [List.mem_cons] at hx
    rcases hx with rfl | htail
    · have hmono : ∀ (M : List α) (acc : Option ℚ),
          OptLe (M.foldl (fun u v => optMin u (f v)) acc) acc := by
        intro M
        induction M with
        | nil => intro acc; exact optLe_refl acc
        | cons b bs ihM =>
          intro acc
          simp only [List.foldl_cons]
          exact optLe_trans (ihM _) (optMin_le_left acc (f b))
      exact optLe_trans (hmono as (optMin init (f x))) (optMin_le_right init (f x))
    · exact foldl_optMin_le_mem f as (optMin init (f a)) x htail

/-- If `foldl optMin` over a list returns `some v`, then `init = some v` or some `a ∈ L` satisfies
`f a = some v`. -/
theorem foldl_optMin_realized {α : Type*} (f : α → Option ℚ) :
    ∀ (L : List α) (init : Option ℚ) (v : ℚ),
      L.foldl (fun acc a => optMin acc (f a)) init = some v →
      init = some v ∨ ∃ a ∈ L, f a = some v
  | [], init, v, h => Or.inl h
  | a :: as, init, v, h => by
    simp only [List.foldl_cons] at h
    rcases foldl_optMin_realized f as (optMin init (f a)) v h with h1 | ⟨b, hb, hfb⟩
    · cases hinit : init with
      | none =>
        rw [hinit] at h1
        exact Or.inr ⟨a, List.mem_cons_self, h1⟩
      | some c =>
        cases hfa : f a with
        | none =>
          rw [hinit, hfa] at h1
          exact Or.inl h1
        | some d =>
          rw [hinit, hfa] at h1
          simp only [optMin, Option.some.injEq] at h1
          by_cases hcd : c ≤ d
          · rw [min_eq_left hcd] at h1
            exact Or.inl (by rw [h1])
          · rw [min_eq_right (le_of_not_ge hcd)] at h1
            exact Or.inr ⟨a, List.mem_cons_self, by rw [hfa, h1]⟩
    · exact Or.inr ⟨b, List.mem_cons_of_mem a hb, hfb⟩

/-- Min-convolution of a list of `(budget ↦ Option ℚ)` DP tables across sibling subtrees. -/
def minConvList : List (ℕ → Option ℚ) → ℕ → Option ℚ
  | [], _ => some 0
  | f :: fs, p =>
    (List.range (p + 1)).foldl
      (fun acc q =>
        match f q, minConvList fs (p - q) with
        | some a, some b => optMin acc (some (a + b))
        | _, _ => acc)
      none

/-- Soundness of one step of `minConvList`. -/
theorem minConvList_le_split (f : ℕ → Option ℚ) (fs : List (ℕ → Option ℚ))
    {p q₀ : ℕ} (hq₀ : q₀ ≤ p) {x y : ℚ}
    (hx : OptLe (f q₀) (some x)) (hy : OptLe (minConvList fs (p - q₀)) (some y)) :
    OptLe (minConvList (f :: fs) p) (some (x + y)) := by
  unfold minConvList
  have hmem : q₀ ∈ List.range (p + 1) := List.mem_range.mpr (by omega)
  have hstep : ∀ (L : List ℕ) (init : Option ℚ),
      (OptLe init (some (x + y)) ∨ q₀ ∈ L) →
      OptLe (L.foldl (fun acc q =>
        match f q, minConvList fs (p - q) with
        | some a, some b => optMin acc (some (a + b))
        | _, _ => acc) init) (some (x + y)) := by
    intro L
    induction L with
    | nil =>
      intro init h
      rcases h with hinit | hcontra
      · exact hinit
      · simp at hcontra
    | cons q qs ih =>
      intro init h
      simp only [List.foldl_cons]
      apply ih
      by_cases hqq : q = q₀
      · subst hqq
        left
        cases hf : f q with
        | none => simp [hf, OptLe] at hx
        | some a =>
          cases hfs : minConvList fs (p - q) with
          | none => simp [hfs, OptLe] at hy
          | some b =>
            simp only [hf, hfs] at hx hy ⊢
            exact optLe_trans (optMin_le_right init (some (a + b))) (by
              simp [OptLe] at hx hy ⊢; linarith)
      · rcases h with hinit | hmem'
        · left
          cases hf : f q with
          | none => exact hinit
          | some a =>
            cases hfs : minConvList fs (p - q) with
            | none => exact hinit
            | some b =>
              exact optLe_trans (optMin_le_left init (some (a + b))) hinit
        · right
          simp only [List.mem_cons] at hmem'
          rcases hmem' with rfl | htail
          · exact absurd rfl hqq
          · exact htail
  exact hstep (List.range (p + 1)) none (Or.inr hmem)

/-- Realizability of `minConvList`: every `some v` produced by `minConvList fs p` is achieved by
child budgets `qs` summing to `≤ p` and child values `vs` summing to `v`. -/
theorem minConvList_realized (fs : List (ℕ → Option ℚ)) :
    ∀ (p : ℕ) (v : ℚ), minConvList fs p = some v →
    ∃ (qs : List ℕ) (vs : List ℚ),
      qs.length = fs.length ∧ vs.length = fs.length ∧
      qs.sum ≤ p ∧ vs.sum = v ∧
      ∀ (i : ℕ) (hi1 : i < fs.length) (hi2 : i < qs.length) (hi3 : i < vs.length),
        fs[i] qs[i] = some vs[i] := by
  induction fs with
  | nil =>
    intro p v hv
    simp [minConvList] at hv
    subst hv
    exact ⟨[], [], rfl, rfl, Nat.zero_le p, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | cons f fs ih =>
    intro p v hv
    unfold minConvList at hv
    have hfold : ∀ (L : List ℕ) (init : Option ℚ) (val : ℚ),
        (∀ q ∈ L, q ≤ p) →
        (∀ w, init = some w →
          ∃ q ≤ p, ∃ a b : ℚ, f q = some a ∧ minConvList fs (p - q) = some b ∧ a + b = w) →
        L.foldl (fun acc q =>
          match f q, minConvList fs (p - q) with
          | some a, some b => optMin acc (some (a + b))
          | _, _ => acc) init = some val →
        ∃ q ≤ p, ∃ a b : ℚ, f q = some a ∧ minConvList fs (p - q) = some b ∧ a + b = val := by
      intro L
      induction L with
      | nil => intro init val _ hinit hres; exact hinit val hres
      | cons q qs ihL =>
        intro init val hL hinit hres
        simp only [List.foldl_cons] at hres
        apply ihL _ val (fun x hx => hL x (List.mem_cons_of_mem q hx)) _ hres
        intro w hw
        cases hf : f q with
        | none => rw [hf] at hw; exact hinit w hw
        | some a =>
          cases hfs : minConvList fs (p - q) with
          | none => rw [hf, hfs] at hw; exact hinit w hw
          | some b =>
            rw [hf, hfs] at hw
            cases hinit' : init with
            | none =>
              rw [hinit'] at hw
              simp only [optMin, Option.some.injEq] at hw
              exact ⟨q, hL q List.mem_cons_self, a, b, hf, hfs, hw⟩
            | some c =>
              rw [hinit'] at hw
              simp only [optMin, Option.some.injEq] at hw
              by_cases hle : c ≤ a + b
              · rw [min_eq_left hle] at hw
                exact hinit w (by rw [hinit', hw])
              · rw [min_eq_right (le_of_not_ge hle)] at hw
                exact ⟨q, hL q List.mem_cons_self, a, b, hf, hfs, hw⟩
    obtain ⟨q, hqp, a, b, hfq, hfsb, hab⟩ := hfold (List.range (p + 1)) none v
      (fun q hq => by have := List.mem_range.mp hq; omega)
      (fun w hw => by simp at hw) hv
    obtain ⟨qs, vs, hqlen, hvlen, hqsum, hvsum, hspec⟩ := ih (p - q) b hfsb
    refine ⟨q :: qs, a :: vs, by simp [hqlen], by simp [hvlen], by simp; omega,
      by simp [hvsum, hab], ?_⟩
    intro i hi1 hi2 hi3
    cases i with
    | zero => simpa using hfq
    | succ i' => simpa using hspec i' (by simpa using hi1) (by simpa using hi2) (by simpa using hi3)

/-- **`Kariv–Hakimi '79` Two-State Rooted-Tree DP (`khDP`):**
Computes both DP tables by structural recursion on `t`:
- `khDP d t true p b`: minimum subtree cost using `≤ p` medians in `t` that MUST open `b ∈ t.verts`
  (serving `t.root` via `b`);
- `khDP d t false p a`: minimum subtree cost using `≤ p` medians in `t` given an already-open
  median `a` (either serving `t.root` via `a`, or opening some `b ∈ t.verts` to serve `t.root`). -/
def khDP {V : Type*} [DecidableEq V] (d : V → V → ℚ) : WTree V → Bool → ℕ → V → Option ℚ
  | .node r w cs, true, p, b =>
    if b = r then
      match p with
      | 0 => none
      | p' + 1 =>
        match minConvList (cs.map fun c => fun q => khDP d c false q r) p' with
        | none => none
        | some sub => some (w * d r r + sub)
    else
      if b ∈ (WTree.node r w cs).verts then
        match minConvList
            (cs.map fun c => fun q => khDP d c (decide (b ∈ c.verts)) q b) p with
        | none => none
        | some sub => some (w * d b r + sub)
      else
        none
  | .node r w cs, false, p, a =>
    let useOutside :=
      match minConvList (cs.map fun c => fun q => khDP d c false q a) p with
      | none => none
      | some sub => some (w * d a r + sub)
    let useInside :=
      (WTree.node r w cs).vertList.foldl
        (fun acc b => optMin acc (khDP d (.node r w cs) true p b)) none
    optMin useOutside useInside
termination_by t req => (sizeOf t, if req then 0 else 1)

/-- Top-level `Kariv–Hakimi '79` exact rooted-tree `k`-median dynamic program. -/
def karivHakimiTreeDP {V : Type*} [DecidableEq V] (d : V → V → ℚ)
    (t : WTree V) (k : ℕ) : Option ℚ :=
  t.vertList.foldl (fun acc b => optMin acc (khDP d t true k b)) none

private theorem card_inter_verts_children_sum {V : Type*} [DecidableEq V]
    (S : Finset V) {r : V} {w : ℚ} {cs : List (WTree V)}
    (hdisjR : ∀ c ∈ cs, r ∉ c.verts)
    (hpw : cs.Pairwise (fun t₁ t₂ => Disjoint t₁.verts t₂.verts)) :
    (cs.map fun c => (S ∩ c.verts).card).sum =
      ((S ∩ (WTree.node r w cs).verts).erase r).card := by
  have haux : ∀ (L : List (WTree V)),
      L.Pairwise (fun t₁ t₂ => Disjoint t₁.verts t₂.verts) →
      (L.map fun c => (S ∩ c.verts).card).sum =
        (S ∩ (L.map WTree.vertList).flatten.toFinset).card := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons c rest ihL =>
      intro hpwL
      rw [List.pairwise_cons] at hpwL
      simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.toFinset_append]
      rw [Finset.inter_union_distrib_left, ihL hpwL.2]
      symm
      apply Finset.card_union_of_disjoint
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hx_c : x ∈ c.verts := (Finset.mem_inter.mp hx1).2
      have hx_rest : x ∈ (rest.map WTree.vertList).flatten.toFinset := (Finset.mem_inter.mp hx2).2
      rw [List.mem_toFinset, List.mem_flatten] at hx_rest
      obtain ⟨l, hl, hxl⟩ := hx_rest
      rw [List.mem_map] at hl
      obtain ⟨c', hc', rfl⟩ := hl
      exact Finset.disjoint_left.mp (hpwL.1 c' hc') hx_c (List.mem_toFinset.mpr hxl)
  rw [haux cs hpw]
  congr 1
  ext x
  simp only [Finset.mem_inter, Finset.mem_erase, WTree.verts, WTree.vertList,
    List.toFinset_cons, Finset.mem_insert]
  constructor
  · rintro ⟨hxS, hxf⟩
    refine ⟨?_, hxS, Or.inr hxf⟩
    intro hxr
    subst hxr
    rw [List.mem_toFinset, List.mem_flatten] at hxf
    obtain ⟨l, hl, hxl⟩ := hxf
    rw [List.mem_map] at hl
    obtain ⟨c, hc, rfl⟩ := hl
    exact hdisjR c hc (List.mem_toFinset.mpr hxl)
  · rintro ⟨hxr, hxS, hcase⟩
    rcases hcase with rfl | hxf
    · exact absurd rfl hxr
    · exact ⟨hxS, hxf⟩

/-- Mutual lower-bound soundness of `khDP` on any well-formed bridge-separated tree `t`. -/
theorem khDP_le_evalCost_both {V : Type*} [DecidableEq V]
    (M : FiniteMetricSpace V) :
    ∀ (t : WTree V), t.WellFormed → IsBridgeSeparatedTreeMetric M.dist t →
    (∀ (p : ℕ) (b : V) (S : Finset V) (hS : S.Nonempty),
      b ∈ S ∩ t.verts → (S ∩ t.verts).card ≤ p →
      (∀ s ∈ S, M.dist t.root b ≤ M.dist t.root s) →
      OptLe (khDP M.dist t true p b)
        (some (t.evalCost (fun u => S.inf' hS (fun s => M.dist u s))))) ∧
    (∀ (p : ℕ) (a : V) (S : Finset V) (hS : S.Nonempty),
      a ∈ S → (S ∩ t.verts).card ≤ p →
      (∀ x ∈ t.verts, ∀ s ∈ S, s ∉ t.verts → M.dist x a ≤ M.dist x s) →
      OptLe (khDP M.dist t false p a)
        (some (t.evalCost (fun u => S.inf' hS (fun s => M.dist u s)))))
  | .node r w cs, ht, hsep => by
    unfold WTree.WellFormed at ht
    rcases ht with ⟨hw, hcs_wf, hpw⟩
    unfold IsBridgeSeparatedTreeMetric at hsep
    rcases hsep with ⟨hsep_cs, hsep_rec⟩
    -- Helper: convolution across child subtrees when `anchor ∈ S` minimizes distance to `r`
    have hconv : ∀ (L : List (WTree V)) (S : Finset V) (hS : S.Nonempty) (anchor : V),
        anchor ∈ S →
        (∀ c ∈ L, r ∉ c.verts ∧ c.WellFormed) →
        (∀ c ∈ L, ∀ x ∈ c.verts, ∀ y ∉ c.verts,
          M.dist x y = M.dist x c.root + M.dist c.root r + M.dist r y) →
        (∀ s ∈ S, M.dist r anchor ≤ M.dist r s) →
        (∀ c ∈ L,
          (∀ p b S' hS', b ∈ S' ∩ c.verts → (S' ∩ c.verts).card ≤ p →
            (∀ s ∈ S', M.dist c.root b ≤ M.dist c.root s) →
            OptLe (khDP M.dist c true p b)
              (some (c.evalCost (fun u => S'.inf' hS' (fun s => M.dist u s))))) ∧
          (∀ p a' S' hS', a' ∈ S' → (S' ∩ c.verts).card ≤ p →
            (∀ x ∈ c.verts, ∀ s ∈ S', s ∉ c.verts → M.dist x a' ≤ M.dist x s) →
            OptLe (khDP M.dist c false p a')
              (some (c.evalCost (fun u => S'.inf' hS' (fun s => M.dist u s)))))) →
        ∀ (reqMode : Bool) (q : ℕ),
          (L.map fun c => (S ∩ c.verts).card).sum ≤ q →
          OptLe (minConvList
              (L.map fun c => fun q' =>
                khDP M.dist c (if reqMode then decide (anchor ∈ c.verts) else false) q' anchor) q)
            (some ((L.map (WTree.evalCost (fun u => S.inf' hS (fun s => M.dist u s)))).sum)) := by
      intro L S hS anchor hancS
      induction L with
      | nil =>
        intro _ _ _ _ _ _ _
        simp [minConvList, OptLe]
      | cons c rest ihL =>
        intro hwfL hsepL hminR hihL reqMode q hqsum
        simp only [List.map_cons, List.sum_cons] at hqsum ⊢
        have hq1 : (S ∩ c.verts).card ≤ q := by omega
        have hq2 : (rest.map fun c' => (S ∩ c'.verts).card).sum ≤ q - (S ∩ c.verts).card := by
          omega
        have h1 : OptLe
            (khDP M.dist c (if reqMode then decide (anchor ∈ c.verts) else false)
              (S ∩ c.verts).card anchor)
            (some (c.evalCost (fun u => S.inf' hS (fun s => M.dist u s)))) := by
          by_cases hreq : reqMode = true ∧ anchor ∈ c.verts
          · rcases hreq with ⟨rfl, hanc_c⟩
            simp only [↓reduceIte, hanc_c, decide_true]
            apply (hihL c List.mem_cons_self).1 (S ∩ c.verts).card anchor S hS
              (Finset.mem_inter.mpr ⟨hancS, hanc_c⟩) (le_refl _)
            intro s hs
            by_cases hsc : s ∈ c.verts
            · have h_anc_r := hsepL c List.mem_cons_self anchor hanc_c r
                (hwfL c List.mem_cons_self).1
              have h_s_r := hsepL c List.mem_cons_self s hsc r
                (hwfL c List.mem_cons_self).1
              have hmin := hminR s hs
              rw [M.dist_self r, add_zero] at h_anc_r h_s_r
              rw [M.dist_symm r anchor, M.dist_symm r s] at hmin
              rw [M.dist_symm c.root anchor, M.dist_symm c.root s]
              linarith
            · have hs_sep := hsepL c List.mem_cons_self c.root (WTree.root_mem_verts c) s hsc
              have htri := M.dist_tri c.root r anchor
              have hmin := hminR s hs
              rw [M.dist_self c.root, zero_add] at hs_sep
              linarith
          · have hbool : (if reqMode then decide (anchor ∈ c.verts) else false) = false := by
              cases reqMode <;> simp_all
            rw [hbool]
            apply (hihL c List.mem_cons_self).2 (S ∩ c.verts).card anchor S hS hancS (le_refl _)
            intro x hx s hs hsc
            have hxs := hsepL c List.mem_cons_self x hx s hsc
            have hxr := hsepL c List.mem_cons_self x hx r (hwfL c List.mem_cons_self).1
            rw [M.dist_self r, add_zero] at hxr
            have htri := M.dist_tri x r anchor
            have hmin := hminR s hs
            linarith
        have h2 := ihL
          (fun c' hc' => hwfL c' (List.mem_cons_of_mem c hc'))
          (fun c' hc' => hsepL c' (List.mem_cons_of_mem c hc'))
          hminR
          (fun c' hc' => hihL c' (List.mem_cons_of_mem c hc'))
          reqMode (q - (S ∩ c.verts).card) hq2
        exact minConvList_le_split _ _ hq1 h1 h2
    have hih_cs : ∀ c ∈ cs,
        (∀ p b S' hS', b ∈ S' ∩ c.verts → (S' ∩ c.verts).card ≤ p →
          (∀ s ∈ S', M.dist c.root b ≤ M.dist c.root s) →
          OptLe (khDP M.dist c true p b)
            (some (c.evalCost (fun u => S'.inf' hS' (fun s => M.dist u s))))) ∧
        (∀ p a' S' hS', a' ∈ S' → (S' ∩ c.verts).card ≤ p →
          (∀ x ∈ c.verts, ∀ s ∈ S', s ∉ c.verts → M.dist x a' ≤ M.dist x s) →
          OptLe (khDP M.dist c false p a')
            (some (c.evalCost (fun u => S'.inf' hS' (fun s => M.dist u s))))) :=
      fun c hc => khDP_le_evalCost_both M c (hcs_wf c hc).2 (hsep_rec c hc)
    -- Part 1: `req = true`
    have hPart1 : ∀ (p : ℕ) (b : V) (S : Finset V) (hS : S.Nonempty),
        b ∈ S ∩ (WTree.node r w cs).verts → (S ∩ (WTree.node r w cs).verts).card ≤ p →
        (∀ s ∈ S, M.dist r b ≤ M.dist r s) →
        OptLe (khDP M.dist (.node r w cs) true p b)
          (some ((WTree.node r w cs).evalCost (fun u => S.inf' hS (fun s => M.dist u s)))) := by
      intro p b S hS hbMem hcard hminR
      have hbS : b ∈ S := (Finset.mem_inter.mp hbMem).1
      have hbT : b ∈ (WTree.node r w cs).verts := (Finset.mem_inter.mp hbMem).2
      have hroot_eq : S.inf' hS (fun s => M.dist r s) = M.dist b r := by
        rw [M.dist_symm b r]
        exact le_antisymm (Finset.inf'_le _ hbS) ((Finset.le_inf'_iff hS _).mpr hminR)
      have hsum_eq := card_inter_verts_children_sum (w := w) S (fun c hc => (hcs_wf c hc).1) hpw
      by_cases hbr : b = r
      · subst hbr
        have hpos : 1 ≤ (S ∩ (WTree.node b w cs).verts).card := Finset.card_pos.mpr ⟨b, hbMem⟩
        obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
        have hsum_le : (cs.map fun c => (S ∩ c.verts).card).sum ≤ p' := by
          rw [hsum_eq, Finset.card_erase_of_mem hbMem]
          omega
        have hc := hconv cs S hS b hbS hcs_wf hsep_cs hminR hih_cs false p' hsum_le
        unfold khDP WTree.evalCost
        simp only [↓reduceIte]
        cases hmc : minConvList (cs.map fun c => fun q => khDP M.dist c false q b) p' with
        | none =>
          simp [hmc, OptLe] at hc
        | some sub =>
          simp only [Bool.false_eq_true, ↓reduceIte, hmc, OptLe] at hc ⊢
          rw [hroot_eq]
          linarith
      · have hsum_le : (cs.map fun c => (S ∩ c.verts).card).sum ≤ p := by
          rw [hsum_eq]
          exact le_trans (Finset.card_erase_le) hcard
        have hc := hconv cs S hS b hbS hcs_wf hsep_cs hminR hih_cs true p hsum_le
        unfold khDP WTree.evalCost
        simp only [hbr, ↓reduceIte, hbT]
        cases hmc : minConvList
            (cs.map fun c => fun q => khDP M.dist c (decide (b ∈ c.verts)) q b) p with
        | none =>
          simp [hmc, OptLe] at hc
        | some sub =>
          simp only [↓reduceIte, hmc, OptLe] at hc ⊢
          rw [hroot_eq]
          linarith
    refine ⟨hPart1, ?_⟩
    -- Part 2: `req = false`
    intro p a S hS haS hcard hext
    obtain ⟨b, hbS, hbMin⟩ := Finset.exists_mem_eq_inf' hS (fun s => M.dist r s)
    have hb_le : ∀ s ∈ S, M.dist r b ≤ M.dist r s := by
      intro s hs
      rw [← hbMin]
      exact Finset.inf'_le (f := fun s => M.dist r s) hs
    by_cases hbT : b ∈ (WTree.node r w cs).verts
    · -- Closest facility `b` to `r` lies inside the tree: use `useInside` branch!
      have h1 := hPart1 p b S hS (Finset.mem_inter.mpr ⟨hbS, hbT⟩) hcard hb_le
      have hbList : b ∈ (WTree.node r w cs).vertList := List.mem_toFinset.mp hbT
      have hfold := foldl_optMin_le_mem (fun x => khDP M.dist (.node r w cs) true p x)
        (WTree.node r w cs).vertList none b hbList
      unfold khDP
      exact optLe_trans (optMin_le_right _ _) (optLe_trans hfold h1)
    · -- Closest facility `b` to `r` lies outside the tree: `a` beats `b` at `r` by `hext`!
      have ha_minR : ∀ s ∈ S, M.dist r a ≤ M.dist r s := by
        intro s hs
        have h1 := hext r (WTree.root_mem_verts _) b hbS hbT
        have h2 := hb_le s hs
        linarith
      have hroot_eq : S.inf' hS (fun s => M.dist r s) = M.dist a r := by
        rw [M.dist_symm a r]
        exact le_antisymm (Finset.inf'_le _ haS) ((Finset.le_inf'_iff hS _).mpr ha_minR)
      have hsum_le : (cs.map fun c => (S ∩ c.verts).card).sum ≤ p := by
        rw [card_inter_verts_children_sum (w := w) S (fun c hc => (hcs_wf c hc).1) hpw]
        exact le_trans Finset.card_erase_le hcard
      have hc := hconv cs S hS a haS hcs_wf hsep_cs ha_minR hih_cs false p hsum_le
      unfold khDP WTree.evalCost
      apply optLe_trans (optMin_le_left _ _)
      cases hmc : minConvList (cs.map fun c => fun q => khDP M.dist c false q a) p with
      | none => simp [hmc, OptLe] at hc
      | some sub =>
        simp only [Bool.false_eq_true, ↓reduceIte, hmc, OptLe] at hc ⊢
        rw [hroot_eq]
        linarith
termination_by t => t

/-- Realizability of `khDP` (`true` and `false` states): whenever `khDP M.dist t req p anchor = some v`,
there exists a subset `S ⊆ t.verts` with `S.card ≤ p` (and `anchor ∈ S` when `req = true`) whose
actual subtree cost using `insert anchor S` is at most `v`. -/
theorem khDP_attained_both {V : Type*} [DecidableEq V]
    (M : FiniteMetricSpace V) :
    ∀ (t : WTree V), t.WellFormed →
    (∀ (p : ℕ) (b : V) (v : ℚ),
      khDP M.dist t true p b = some v →
      ∃ (S : Finset V) (hb : b ∈ S), S ⊆ t.verts ∧ S.card ≤ p ∧
        t.evalCost (fun u => S.inf' ⟨b, hb⟩ (fun s => M.dist u s)) ≤ v) ∧
    (∀ (p : ℕ) (a : V) (v : ℚ),
      khDP M.dist t false p a = some v →
      ∃ S : Finset V, S ⊆ t.verts ∧ S.card ≤ p ∧
        t.evalCost (fun u => (insert a S).inf' (Finset.insert_nonempty a S)
          (fun s => M.dist u s)) ≤ v)
  | .node r w cs, ht => by
    unfold WTree.WellFormed at ht
    rcases ht with ⟨hw, hcs_wf, hpw⟩
    have hih_cs : ∀ c ∈ cs,
        (∀ p b v, khDP M.dist c true p b = some v →
          ∃ (S : Finset V) (hb : b ∈ S), S ⊆ c.verts ∧ S.card ≤ p ∧
            c.evalCost (fun u => S.inf' ⟨b, hb⟩ (fun s => M.dist u s)) ≤ v) ∧
        (∀ p a v, khDP M.dist c false p a = some v →
          ∃ S : Finset V, S ⊆ c.verts ∧ S.card ≤ p ∧
            c.evalCost (fun u => (insert a S).inf' (Finset.insert_nonempty a S)
              (fun s => M.dist u s)) ≤ v) :=
      fun c hc => khDP_attained_both M c (hcs_wf c hc).2
    -- Helper: extract a combined subset from `minConvList` over a list of child subtrees
    have hmerge : ∀ (L : List (WTree V)) (anchor : V) (reqMode : Bool) (q : ℕ) (sub : ℚ),
        (∀ c ∈ L, c.WellFormed) →
        (∀ c ∈ L,
          (∀ p b v, khDP M.dist c true p b = some v →
            ∃ (S : Finset V) (hb : b ∈ S), S ⊆ c.verts ∧ S.card ≤ p ∧
              c.evalCost (fun u => S.inf' ⟨b, hb⟩ (fun s => M.dist u s)) ≤ v) ∧
          (∀ p a v, khDP M.dist c false p a = some v →
            ∃ S : Finset V, S ⊆ c.verts ∧ S.card ≤ p ∧
              c.evalCost (fun u => (insert a S).inf' (Finset.insert_nonempty a S)
                (fun s => M.dist u s)) ≤ v)) →
        minConvList
          (L.map fun c => fun q' =>
            khDP M.dist c (if reqMode then decide (anchor ∈ c.verts) else false) q' anchor) q =
          some sub →
        ∃ S : Finset V,
          S ⊆ (L.map WTree.vertList).flatten.toFinset ∧
          (reqMode = true → (∃ c ∈ L, anchor ∈ c.verts) → anchor ∈ S) ∧
          S.card ≤ q ∧
          (L.map (WTree.evalCost (fun u =>
            (insert anchor S).inf' (Finset.insert_nonempty anchor S)
              (fun s => M.dist u s)))).sum ≤ sub := by
      intro L anchor reqMode q sub hwfL hihL hmc
      obtain ⟨qs, vs, hqlen, hvlen, hqsum, hvsum, hspec⟩ := minConvList_realized _ q sub hmc
      have hbuild : ∀ (M_L : List (WTree V)) (qs' : List ℕ) (vs' : List ℚ),
          qs'.length = M_L.length → vs'.length = M_L.length →
          (∀ c ∈ M_L, c.WellFormed) →
          (∀ c ∈ M_L,
            (∀ p b v, khDP M.dist c true p b = some v →
              ∃ (S : Finset V) (hb : b ∈ S), S ⊆ c.verts ∧ S.card ≤ p ∧
                c.evalCost (fun u => S.inf' ⟨b, hb⟩ (fun s => M.dist u s)) ≤ v) ∧
            (∀ p a v, khDP M.dist c false p a = some v →
              ∃ S : Finset V, S ⊆ c.verts ∧ S.card ≤ p ∧
                c.evalCost (fun u => (insert a S).inf' (Finset.insert_nonempty a S)
                  (fun s => M.dist u s)) ≤ v)) →
          (∀ (i : ℕ) (hi1 : i < M_L.length) (hi2 : i < qs'.length) (hi3 : i < vs'.length),
            khDP M.dist M_L[i] (if reqMode then decide (anchor ∈ M_L[i].verts) else false)
              qs'[i] anchor = some vs'[i]) →
          ∃ S : Finset V,
            S ⊆ (M_L.map WTree.vertList).flatten.toFinset ∧
            (reqMode = true → (∃ c ∈ M_L, anchor ∈ c.verts) → anchor ∈ S) ∧
            S.card ≤ qs'.sum ∧
            (M_L.map (WTree.evalCost (fun u =>
              (insert anchor S).inf' (Finset.insert_nonempty anchor S)
                (fun s => M.dist u s)))).sum ≤ vs'.sum := by
        intro M_L
        induction M_L with
        | nil =>
          intro qs' vs' hq' hv' _ _ _
          cases qs' with
          | cons _ _ => simp at hq'
          | nil =>
            cases vs' with
            | cons _ _ => simp at hv'
            | nil =>
              exact ⟨∅, by simp, fun _ ⟨_, h, _⟩ => by simp at h, by simp, by simp⟩
        | cons c rest ihM =>
          intro qs' vs' hq' hv' hwfM hihM hspM
          cases qs' with
          | nil => simp at hq'
          | cons q0 qrest =>
            cases vs' with
            | nil => simp at hv'
            | cons v0 vrest =>
              have hsp0 := hspM 0 (by simp) (by simp) (by simp)
              simp only [List.getElem_cons_zero] at hsp0
              have hS0 : ∃ S0 : Finset V, S0 ⊆ c.verts ∧
                  (reqMode = true → anchor ∈ c.verts → anchor ∈ S0) ∧
                  S0.card ≤ q0 ∧
                  c.evalCost (fun u => (insert anchor S0).inf' (Finset.insert_nonempty anchor S0)
                    (fun s => M.dist u s)) ≤ v0 := by
                by_cases hreq : reqMode = true ∧ anchor ∈ c.verts
                · rcases hreq with ⟨rfl, hanc⟩
                  simp only [↓reduceIte, hanc, decide_true] at hsp0
                  obtain ⟨S0, hmem0, hsub0, hcard0, hcost0⟩ :=
                    (hihM c List.mem_cons_self).1 q0 anchor v0 hsp0
                  refine ⟨S0, hsub0, fun _ _ => hmem0, hcard0, ?_⟩
                  have hins : insert anchor S0 = S0 := Finset.insert_eq_of_mem hmem0
                  simpa [hins] using hcost0
                · have hbool : (if reqMode then decide (anchor ∈ c.verts) else false) = false := by
                    cases reqMode <;> simp_all
                  rw [hbool] at hsp0
                  obtain ⟨S0, hsub0, hcard0, hcost0⟩ :=
                    (hihM c List.mem_cons_self).2 q0 anchor v0 hsp0
                  exact ⟨S0, hsub0, fun h1 h2 => absurd ⟨h1, h2⟩ hreq, hcard0, hcost0⟩
              obtain ⟨S0, hsub0, hmem0, hcard0, hcost0⟩ := hS0
              obtain ⟨Srest, hsubR, hmemR, hcardR, hcostR⟩ := ihM qrest vrest
                (by simpa using hq') (by simpa using hv')
                (fun c' hc' => hwfM c' (List.mem_cons_of_mem c hc'))
                (fun c' hc' => hihM c' (List.mem_cons_of_mem c hc'))
                (fun i hi1 hi2 hi3 => by
                  have h := hspM (i + 1) (by simpa using hi1) (by simpa using hi2)
                    (by simpa using hi3)
                  simp only [List.getElem_cons_succ] at h
                  exact h)
              refine ⟨S0 ∪ Srest, ?_, ?_, ?_, ?_⟩
              · simp only [List.map_cons, List.flatten_cons, List.toFinset_append]
                exact Finset.union_subset_union hsub0 hsubR
              · intro hrm ⟨c', hc', hanc⟩
                simp only [List.mem_cons] at hc'
                rcases hc' with rfl | htail
                · exact Finset.mem_union_left Srest (hmem0 hrm hanc)
                · exact Finset.mem_union_right S0 (hmemR hrm ⟨c', htail, hanc⟩)
              · calc
                  (S0 ∪ Srest).card ≤ S0.card + Srest.card := Finset.card_union_le S0 Srest
                  _ ≤ q0 + qrest.sum := Nat.add_le_add hcard0 hcardR
                  _ = (q0 :: qrest).sum := rfl
              · simp only [List.map_cons, List.sum_cons]
                have hc0 : c.evalCost (fun u =>
                    (insert anchor (S0 ∪ Srest)).inf' (Finset.insert_nonempty _ _)
                      (fun s => M.dist u s)) ≤
                    c.evalCost (fun u =>
                    (insert anchor S0).inf' (Finset.insert_nonempty _ _)
                      (fun s => M.dist u s)) := by
                  apply WTree.evalCost_mono (hwfM c List.mem_cons_self)
                  intro u _
                  exact Finset.le_inf' (Finset.insert_nonempty _ _) _ (fun s hs =>
                    Finset.inf'_le (f := fun s => M.dist u s) (by
                      simp only [Finset.mem_insert, Finset.mem_union] at hs ⊢
                      rcases hs with rfl | hs0
                      · exact Or.inl rfl
                      · exact Or.inr (Or.inl hs0)))
                have hrest_mono : ∀ (K : List (WTree V)), (∀ c' ∈ K, c'.WellFormed) →
                    (K.map (WTree.evalCost (fun u =>
                      (insert anchor (S0 ∪ Srest)).inf' (Finset.insert_nonempty _ _)
                        (fun s => M.dist u s)))).sum ≤
                    (K.map (WTree.evalCost (fun u =>
                      (insert anchor Srest).inf' (Finset.insert_nonempty _ _)
                        (fun s => M.dist u s)))).sum := by
                  intro K
                  induction K with
                  | nil => intro _; simp
                  | cons c' ks ihK =>
                    intro hwfK
                    simp only [List.map_cons, List.sum_cons]
                    have hc' : c'.evalCost (fun u =>
                        (insert anchor (S0 ∪ Srest)).inf' (Finset.insert_nonempty _ _)
                          (fun s => M.dist u s)) ≤
                        c'.evalCost (fun u =>
                        (insert anchor Srest).inf' (Finset.insert_nonempty _ _)
                          (fun s => M.dist u s)) := by
                      apply WTree.evalCost_mono (hwfK c' List.mem_cons_self)
                      intro u _
                      exact Finset.le_inf' (Finset.insert_nonempty _ _) _ (fun s hs =>
                        Finset.inf'_le (f := fun s => M.dist u s) (by
                          simp only [Finset.mem_insert, Finset.mem_union] at hs ⊢
                          rcases hs with rfl | hsR
                          · exact Or.inl rfl
                          · exact Or.inr (Or.inr hsR)))
                    linarith [ihK (fun c'' hc'' => hwfK c'' (List.mem_cons_of_mem c' hc''))]
                have hcr := hrest_mono rest (fun c' hc' => hwfM c' (List.mem_cons_of_mem c hc'))
                linarith
      obtain ⟨S, hsub, hmem, hcard, hcost⟩ := hbuild L qs vs
        (by simpa using hqlen) (by simpa using hvlen) hwfL hihL
        (fun i hi1 hi2 hi3 => by
          have := hspec i (by simpa using hi1) hi2 hi3
          simpa using this)
      exact ⟨S, hsub, hmem, le_trans hcard hqsum, by linarith⟩
    -- Part 1 (`req = true`)
    have hPart1 : ∀ (p : ℕ) (b : V) (v : ℚ),
        khDP M.dist (.node r w cs) true p b = some v →
        ∃ (S : Finset V) (hb : b ∈ S), S ⊆ (WTree.node r w cs).verts ∧ S.card ≤ p ∧
          (WTree.node r w cs).evalCost (fun u => S.inf' ⟨b, hb⟩ (fun s => M.dist u s)) ≤ v := by
      intro p b v hv
      unfold khDP at hv
      by_cases hbr : b = r
      · subst hbr
        simp only [↓reduceIte] at hv
        cases p with
        | zero => simp at hv
        | succ p' =>
          cases hmc : minConvList (cs.map fun c => fun q => khDP M.dist c false q b) p' with
          | none => simp [hmc] at hv
          | some sub =>
            simp only [hmc, Option.some.injEq] at hv
            obtain ⟨Ssub, hsub, _, hcard, hcost⟩ :=
              hmerge cs b false p' sub (fun c hc => (hcs_wf c hc).2) hih_cs (by simpa using hmc)
            refine ⟨insert b Ssub, Finset.mem_insert_self b Ssub, ?_, ?_, ?_⟩
            · intro x hx
              simp only [Finset.mem_insert] at hx
              rcases hx with rfl | hxs
              · exact WTree.root_mem_verts _
              · have := hsub hxs
                simp only [WTree.verts, WTree.vertList, List.toFinset_cons, Finset.mem_insert]
                exact Or.inr this
            · exact le_trans (Finset.card_insert_le b Ssub) (Nat.succ_le_succ hcard)
            · unfold WTree.evalCost
              have hmin_b : (insert b Ssub).inf' (Finset.insert_nonempty b Ssub)
                  (fun s => M.dist b s) ≤ M.dist b b :=
                Finset.inf'_le (f := fun s => M.dist b s) (Finset.mem_insert_self b Ssub)
              have hmul : w * ((insert b Ssub).inf' (Finset.insert_nonempty b Ssub)
                  (fun s => M.dist b s)) ≤ w * M.dist b b :=
                mul_le_mul_of_nonneg_left hmin_b hw
              linarith
      · simp only [hbr, ↓reduceIte] at hv
        by_cases hbT : b ∈ (WTree.node r w cs).verts
        · simp only [hbT, ↓reduceIte] at hv
          cases hmc : minConvList
              (cs.map fun c => fun q => khDP M.dist c (decide (b ∈ c.verts)) q b) p with
          | none => simp [hmc] at hv
          | some sub =>
            simp only [hmc, Option.some.injEq] at hv
            obtain ⟨Ssub, hsub, hbIn, hcard, hcost⟩ :=
              hmerge cs b true p sub (fun c hc => (hcs_wf c hc).2) hih_cs (by simpa using hmc)
            have hexC : ∃ c ∈ cs, b ∈ c.verts := by
              rcases WTree.mem_verts_node.mp hbT with rfl | hex
              · exact absurd rfl hbr
              · exact hex
            have hbS : b ∈ Ssub := hbIn rfl hexC
            have hins : insert b Ssub = Ssub := Finset.insert_eq_of_mem hbS
            refine ⟨Ssub, hbS, ?_, hcard, ?_⟩
            · intro x hx
              have := hsub hx
              simp only [WTree.verts, WTree.vertList, List.toFinset_cons, Finset.mem_insert]
              exact Or.inr this
            · unfold WTree.evalCost
              have hmin_r : Ssub.inf' ⟨b, hbS⟩ (fun s => M.dist r s) ≤ M.dist b r := by
                rw [M.dist_symm b r]
                exact Finset.inf'_le (f := fun s => M.dist r s) hbS
              have hmul : w * (Ssub.inf' ⟨b, hbS⟩ (fun s => M.dist r s)) ≤ w * M.dist b r :=
                mul_le_mul_of_nonneg_left hmin_r hw
              have hcost' : (cs.map (WTree.evalCost (fun u =>
                  Ssub.inf' ⟨b, hbS⟩ (fun s => M.dist u s)))).sum ≤ sub := by
                simpa [hins] using hcost
              linarith
        · simp [hbT] at hv
    refine ⟨hPart1, ?_⟩
    -- Part 2 (`req = false`)
    intro p a v hv
    unfold khDP at hv
    -- `hv` says `optMin useOutside useInside = some v`
    have hsplit : ∀ x y : Option ℚ, optMin x y = some v → x = some v ∨ y = some v := by
      intro x y hxy
      cases x with
      | none => exact Or.inr hxy
      | some cx =>
        cases y with
        | none => exact Or.inl hxy
        | some cy =>
          simp only [optMin, Option.some.injEq] at hxy
          by_cases hle : cx ≤ cy
          · rw [min_eq_left hle] at hxy; exact Or.inl (by rw [hxy])
          · rw [min_eq_right (le_of_not_ge hle)] at hxy; exact Or.inr (by rw [hxy])
    rcases hsplit _ _ hv with hout | hin
    · cases hmc : minConvList (cs.map fun c => fun q => khDP M.dist c false q a) p with
      | none => simp [hmc] at hout
      | some sub =>
        simp only [hmc, Option.some.injEq] at hout
        obtain ⟨Ssub, hsub, _, hcard, hcost⟩ :=
          hmerge cs a false p sub (fun c hc => (hcs_wf c hc).2) hih_cs (by simpa using hmc)
        refine ⟨Ssub, ?_, hcard, ?_⟩
        · intro x hx
          have := hsub hx
          simp only [WTree.verts, WTree.vertList, List.toFinset_cons, Finset.mem_insert]
          exact Or.inr this
        · unfold WTree.evalCost
          have hmin_r : (insert a Ssub).inf' (Finset.insert_nonempty a Ssub)
              (fun s => M.dist r s) ≤ M.dist a r := by
            rw [M.dist_symm a r]
            exact Finset.inf'_le (f := fun s => M.dist r s) (Finset.mem_insert_self a Ssub)
          have hmul : w * ((insert a Ssub).inf' (Finset.insert_nonempty a Ssub)
              (fun s => M.dist r s)) ≤ w * M.dist a r :=
            mul_le_mul_of_nonneg_left hmin_r hw
          linarith
    · rcases foldl_optMin_realized (fun b => khDP M.dist (.node r w cs) true p b)
        (WTree.node r w cs).vertList none v hin with hnone | ⟨b, _, hreq⟩
      · simp at hnone
      · obtain ⟨S, hbS, hsub, hcard, hcost⟩ := hPart1 p b v hreq
        refine ⟨S, hsub, hcard, ?_⟩
        have hmono : (WTree.node r w cs).evalCost (fun u =>
            (insert a S).inf' (Finset.insert_nonempty a S) (fun s => M.dist u s)) ≤
            (WTree.node r w cs).evalCost (fun u =>
            S.inf' ⟨b, hbS⟩ (fun s => M.dist u s)) := by
          apply WTree.evalCost_mono (by unfold WTree.WellFormed; exact ⟨hw, hcs_wf, hpw⟩)
          intro u _
          exact Finset.le_inf' ⟨b, hbS⟩ _ (fun s hs =>
            Finset.inf'_le (f := fun s => M.dist u s) (Finset.mem_insert_of_mem hs))
        linarith
termination_by t => t

/-- **`Kariv–Hakimi '79` Exact Rooted-Tree `k`-Median Dynamic Programming Theorem
(`kariv_hakimi_79_tree_dp_exact`, `doi:10.1137/0137041`):**
For every well-formed rooted tree `t` with bridge-separated metric `M` and every budget `k ≥ 1`:
1. `karivHakimiTreeDP M.dist t k` returns a finite rational optimum `some v`;
2. **Lower bound:** Every nonempty facility subset `S ⊆ t.verts` with `S.card ≤ k` satisfies
   `v ≤ t.evalCost (fun u => S.inf' hS (M.dist u))`;
3. **Exact attainment:** There exists an integral subset `S* ⊆ t.verts` with `S*.Nonempty`,
   `S*.card ≤ k`, and `t.evalCost (fun u => S*.inf' hS* (M.dist u)) = v`. -/
theorem kariv_hakimi_79_tree_dp_exact {V : Type*} [DecidableEq V]
    (M : FiniteMetricSpace V) (t : WTree V) (ht : t.WellFormed)
    (hsep : IsBridgeSeparatedTreeMetric M.dist t) {k : ℕ} (hk : 1 ≤ k) :
    ∃ v : ℚ,
      karivHakimiTreeDP M.dist t k = some v ∧
      (∀ (S : Finset V) (hS : S.Nonempty), S ⊆ t.verts → S.card ≤ k →
        v ≤ t.evalCost (fun u => S.inf' hS (fun s => M.dist u s))) ∧
      (∃ (Sopt : Finset V) (hSopt : Sopt.Nonempty),
        Sopt ⊆ t.verts ∧ Sopt.card ≤ k ∧
        t.evalCost (fun u => Sopt.inf' hSopt (fun s => M.dist u s)) = v) := by
  have hS0 : ({t.root} : Finset V).Nonempty := Finset.singleton_nonempty t.root
  have hsub0 : ({t.root} : Finset V) ⊆ t.verts :=
    Finset.singleton_subset_iff.mpr (WTree.root_mem_verts t)
  have hcard0 : ({t.root} : Finset V).card ≤ k := by simpa using hk
  have hle0 : OptLe (karivHakimiTreeDP M.dist t k)
      (some (t.evalCost (fun u => ({t.root} : Finset V).inf' hS0 (fun s => M.dist u s)))) := by
    have h1 := (khDP_le_evalCost_both M t ht hsep).1 k t.root {t.root} hS0
      (Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, WTree.root_mem_verts t⟩)
      (by
        calc ({t.root} ∩ t.verts).card ≤ ({t.root} : Finset V).card :=
              Finset.card_le_card Finset.inter_subset_left
          _ ≤ k := hcard0)
      (fun s hs => by rw [Finset.mem_singleton.mp hs])
    have hfold := foldl_optMin_le_mem (fun b => khDP M.dist t true k b)
      t.vertList none t.root (List.mem_toFinset.mp (WTree.root_mem_verts t))
    exact optLe_trans hfold h1
  cases hdp : karivHakimiTreeDP M.dist t k with
  | none =>
    rw [hdp] at hle0
    simp [OptLe] at hle0
  | some v =>
    refine ⟨v, rfl, ?_, ?_⟩
    · intro S hS hsub hcard
      obtain ⟨b, hbS, hbMin⟩ := Finset.exists_mem_eq_inf' hS (fun s => M.dist t.root s)
      have hb_le : ∀ s ∈ S, M.dist t.root b ≤ M.dist t.root s := by
        intro s hs; rw [← hbMin]; exact Finset.inf'_le (f := fun s => M.dist t.root s) hs
      have h1 := (khDP_le_evalCost_both M t ht hsep).1 k b S hS
        (Finset.mem_inter.mpr ⟨hbS, hsub hbS⟩)
        (by
          calc (S ∩ t.verts).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
            _ ≤ k := hcard)
        hb_le
      have hfold := foldl_optMin_le_mem (fun x => khDP M.dist t true k x)
        t.vertList none b (List.mem_toFinset.mp (hsub hbS))
      have htot := optLe_trans hfold h1
      change OptLe (karivHakimiTreeDP M.dist t k) _ at htot
      rw [hdp] at htot
      exact htot
    · rcases foldl_optMin_realized (fun b => khDP M.dist t true k b)
        t.vertList none v hdp with hnone | ⟨b, _, hreq⟩
      · simp at hnone
      · obtain ⟨Sopt, hbS, hsub, hcard, hcost_le⟩ := (khDP_attained_both M t ht).1 k b v hreq
        have hcost_ge : v ≤ t.evalCost (fun u => Sopt.inf' ⟨b, hbS⟩ (fun s => M.dist u s)) := by
          obtain ⟨b', hb'S, hb'Min⟩ := Finset.exists_mem_eq_inf' ⟨b, hbS⟩ (fun s => M.dist t.root s)
          have h1 := (khDP_le_evalCost_both M t ht hsep).1 k b' Sopt ⟨b, hbS⟩
            (Finset.mem_inter.mpr ⟨hb'S, hsub hb'S⟩)
            (le_trans (Finset.card_le_card Finset.inter_subset_left) hcard)
            (fun s hs => by rw [← hb'Min]; exact Finset.inf'_le (f := fun s => M.dist t.root s) hs)
          have hfold := foldl_optMin_le_mem (fun x => khDP M.dist t true k x)
            t.vertList none b' (List.mem_toFinset.mp (hsub hb'S))
          have htot := optLe_trans hfold h1
          change OptLe (karivHakimiTreeDP M.dist t k) _ at htot
          rw [hdp] at htot
          exact htot
        exact ⟨Sopt, ⟨b, hbS⟩, hsub, hcard, le_antisymm hcost_le hcost_ge⟩

/-- Concrete `5`-vertex weighted rooted tree (`0` with children `1, 2`; `1` with children `3, 4`;
edge lengths `0—1: 2`, `0—2: 3`, `1—3: 1`, `1—4: 4`; demands `[2, 1, 5, 3, 2]`) verifying
`karivHakimiTreeDP` against brute-force enumeration over all `C(5, 2) = 10` facility pairs. -/
def concreteFiveVertexTree : WTree (Fin 5) :=
  .node 0 2
    [ .node 1 1 [.node 3 3 [], .node 4 2 []]
    , .node 2 5 [] ]

/-- Exact path distance matrix on `concreteFiveVertexTree`. -/
def concreteFiveTreeDist : Fin 5 → Fin 5 → ℚ
  | 0, 0 => 0 | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 3 | 0, 4 => 6
  | 1, 0 => 2 | 1, 1 => 0 | 1, 2 => 5 | 1, 3 => 1 | 1, 4 => 4
  | 2, 0 => 3 | 2, 1 => 5 | 2, 2 => 0 | 2, 3 => 6 | 2, 4 => 9
  | 3, 0 => 3 | 3, 1 => 1 | 3, 2 => 6 | 3, 3 => 0 | 3, 4 => 5
  | 4, 0 => 6 | 4, 1 => 4 | 4, 2 => 9 | 4, 3 => 5 | 4, 4 => 0

/-- Finite metric space structure on `concreteFiveTreeDist`. -/
def concreteFiveTreeMetric : FiniteMetricSpace (Fin 5) where
  dist := concreteFiveTreeDist
  dist_self := by intro x; fin_cases x <;> norm_num [concreteFiveTreeDist]
  dist_symm := by intro x y; fin_cases x <;> fin_cases y <;> norm_num [concreteFiveTreeDist]
  dist_tri := by
    intro x y z; fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [concreteFiveTreeDist]

/-- Concrete witness verifying that `concreteFiveVertexTree` is `WellFormed`, satisfies
`IsBridgeSeparatedTreeMetric` under `concreteFiveTreeMetric`, and that `karivHakimiTreeDP` returns
exact `1`-median optimum `38` (at `{0}`, beating all `5` singletons) and exact `2`-median optimum
`15` (at `{1, 2}`, beating all `C(5, 2) = 10` pairs). -/
theorem kariv_hakimi_5vertex_concrete_witness :
    concreteFiveVertexTree.WellFormed ∧
    IsBridgeSeparatedTreeMetric concreteFiveTreeDist concreteFiveVertexTree ∧
    karivHakimiTreeDP concreteFiveTreeDist concreteFiveVertexTree 1 = some 38 ∧
    karivHakimiTreeDP concreteFiveTreeDist concreteFiveVertexTree 2 = some 15 := by
  have hv3 : (WTree.node (3 : Fin 5) 3 []).verts = {3} := by simp [WTree.verts, WTree.vertList]
  have hv4 : (WTree.node (4 : Fin 5) 2 []).verts = {4} := by simp [WTree.verts, WTree.vertList]
  have hv2 : (WTree.node (2 : Fin 5) 5 []).verts = {2} := by simp [WTree.verts, WTree.vertList]
  have hv1 : (WTree.node (1 : Fin 5) 1 [.node 3 3 [], .node 4 2 []]).verts = {1, 3, 4} := by
    simp [WTree.verts, WTree.vertList]
  have hallVerts : concreteFiveVertexTree.verts = Finset.univ := by
    ext x; fin_cases x <;> simp [concreteFiveVertexTree, WTree.verts, WTree.vertList]
  have hwf : concreteFiveVertexTree.WellFormed := by
    unfold concreteFiveVertexTree WTree.WellFormed
    refine ⟨by norm_num, ?_, ?_⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · refine ⟨by rw [hv1]; decide, ?_⟩
        unfold WTree.WellFormed
        refine ⟨by norm_num, ?_, ?_⟩
        · intro c hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact ⟨by rw [hv3]; decide, by unfold WTree.WellFormed; simp⟩
          · exact ⟨by rw [hv4]; decide, by unfold WTree.WellFormed; simp⟩
        · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq, List.Pairwise.nil, and_true, hv3, hv4]
          exact ⟨by decide, fun _ h => False.elim h⟩
      · exact ⟨by rw [hv2]; decide, by unfold WTree.WellFormed; simp⟩
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq, List.Pairwise.nil, and_true, hv1, hv2]
      exact ⟨by decide, fun _ h => False.elim h⟩
  have hsep : IsBridgeSeparatedTreeMetric concreteFiveTreeDist concreteFiveVertexTree := by
    unfold concreteFiveVertexTree IsBridgeSeparatedTreeMetric
    refine ⟨?_, ?_⟩
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · intro x hx y hy
        rw [hv1] at hx hy
        fin_cases x <;> fin_cases y <;> simp_all [WTree.root, concreteFiveTreeDist] <;> norm_num
      · intro x hx y hy
        rw [hv2] at hx hy
        fin_cases x <;> fin_cases y <;> simp_all [WTree.root, concreteFiveTreeDist] <;> norm_num
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · unfold IsBridgeSeparatedTreeMetric
        refine ⟨?_, ?_⟩
        · intro c' hc'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
          rcases hc' with rfl | rfl
          · intro x hx y hy
            rw [hv3] at hx hy
            fin_cases x <;> fin_cases y <;> simp_all [WTree.root, concreteFiveTreeDist] <;> norm_num
          · intro x hx y hy
            rw [hv4] at hx hy
            fin_cases x <;> fin_cases y <;> simp_all [WTree.root, concreteFiveTreeDist] <;> norm_num
        · intro c' hc'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
          rcases hc' with rfl | rfl <;> (unfold IsBridgeSeparatedTreeMetric; simp)
      · unfold IsBridgeSeparatedTreeMetric; simp
  have heval : ∀ f : Fin 5 → ℚ,
      concreteFiveVertexTree.evalCost f = 2 * f 0 + f 1 + 5 * f 2 + 3 * f 3 + 2 * f 4 := by
    intro f
    simp [concreteFiveVertexTree, WTree.evalCost]
    ring
  have hpair_ge : ∀ (u₁ u₂ : Fin 5),
      (15 : ℚ) ≤ concreteFiveVertexTree.evalCost
        (fun u => ({u₁, u₂} : Finset (Fin 5)).inf' (by simp) (fun s => concreteFiveTreeDist u s)) := by
    intro u₁ u₂
    rw [heval]
    have hinf2 : ∀ u : Fin 5,
        ({u₁, u₂} : Finset (Fin 5)).inf' (by simp) (fun s => concreteFiveTreeDist u s) =
          min (concreteFiveTreeDist u u₁) (concreteFiveTreeDist u u₂) := fun u => by
      rw [Finset.inf'_insert (by simp : ({u₂} : Finset (Fin 5)).Nonempty), Finset.inf'_singleton]
    simp only [hinf2]
    fin_cases u₁ <;> fin_cases u₂ <;> norm_num [concreteFiveTreeDist]
  have hsing_ge : ∀ (u₁ : Fin 5),
      (38 : ℚ) ≤ concreteFiveVertexTree.evalCost
        (fun u => ({u₁} : Finset (Fin 5)).inf' (by simp) (fun s => concreteFiveTreeDist u s)) := by
    intro u₁
    rw [heval]
    simp only [Finset.inf'_singleton]
    fin_cases u₁ <;> norm_num [concreteFiveTreeDist]
  have hcost0 : concreteFiveVertexTree.evalCost
      (fun u => ({0} : Finset (Fin 5)).inf' (by simp) (fun s => concreteFiveTreeDist u s)) = 38 := by
    rw [heval]
    simp only [Finset.inf'_singleton]
    norm_num [concreteFiveTreeDist]
  have hcost12 : concreteFiveVertexTree.evalCost
      (fun u => ({1, 2} : Finset (Fin 5)).inf' (by simp) (fun s => concreteFiveTreeDist u s)) = 15 := by
    rw [heval]
    have hinf2 : ∀ u : Fin 5,
        ({1, 2} : Finset (Fin 5)).inf' (by simp) (fun s => concreteFiveTreeDist u s) =
          min (concreteFiveTreeDist u 1) (concreteFiveTreeDist u 2) := fun u => by
      rw [Finset.inf'_insert (by simp : ({2} : Finset (Fin 5)).Nonempty), Finset.inf'_singleton]
    simp only [hinf2]
    norm_num [concreteFiveTreeDist]
  have hk1 : karivHakimiTreeDP concreteFiveTreeDist concreteFiveVertexTree 1 = some 38 := by
    obtain ⟨v, hdp, hle, ⟨Sopt, hSopt, _, hcard, hEq⟩⟩ :=
      kariv_hakimi_79_tree_dp_exact concreteFiveTreeMetric concreteFiveVertexTree hwf hsep (by omega : 1 ≤ 1)
    have hv_le : v ≤ 38 := by
      have h0 := hle {0} (by simp) (by rw [hallVerts]; exact Finset.subset_univ _) (by simp)
      dsimp only [concreteFiveTreeMetric] at h0
      linarith
    have hv_ge : 38 ≤ v := by
      obtain ⟨u₁, hu₁⟩ := hSopt
      have hS_eq : Sopt = {u₁} := by
        have hsub : {u₁} ⊆ Sopt := Finset.singleton_subset_iff.mpr hu₁
        exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hcard)).symm
      subst hS_eq
      dsimp only [concreteFiveTreeMetric] at hEq
      linarith [hsing_ge u₁]
    rw [show v = 38 by linarith] at hdp
    exact hdp
  have hk2 : karivHakimiTreeDP concreteFiveTreeDist concreteFiveVertexTree 2 = some 15 := by
    obtain ⟨v, hdp, hle, ⟨Sopt, hSopt, _, hcard, hEq⟩⟩ :=
      kariv_hakimi_79_tree_dp_exact concreteFiveTreeMetric concreteFiveVertexTree hwf hsep (by omega : 1 ≤ 2)
    have hv_le : v ≤ 15 := by
      have h12 := hle {1, 2} (by simp) (by rw [hallVerts]; exact Finset.subset_univ _) (by decide)
      dsimp only [concreteFiveTreeMetric] at h12
      linarith
    have hv_ge : 15 ≤ v := by
      have hpair_sub : ∃ u₁ u₂ : Fin 5, Sopt ⊆ {u₁, u₂} := by
        obtain ⟨u₁, hu₁⟩ := hSopt
        by_cases hrem : (Sopt.erase u₁).Nonempty
        · obtain ⟨u₂, hu₂⟩ := hrem
          refine ⟨u₁, u₂, ?_⟩
          have hsub : ({u₁, u₂} : Finset (Fin 5)) ⊆ Sopt := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hu₁
            · exact (Finset.mem_erase.mp hu₂).2
          have hne12 : u₁ ≠ u₂ := Ne.symm (Finset.mem_erase.mp hu₂).1
          have hcard2 : ({u₁, u₂} : Finset (Fin 5)).card = 2 := Finset.card_pair hne12
          have hEqS := Finset.eq_of_subset_of_card_le hsub (by omega)
          rw [hEqS]
        · rw [Finset.not_nonempty_iff_eq_empty] at hrem
          refine ⟨u₁, u₁, ?_⟩
          intro x hx
          by_cases hxu : x = u₁
          · simp [hxu]
          · exfalso
            have : x ∈ Sopt.erase u₁ := Finset.mem_erase.mpr ⟨hxu, hx⟩
            rw [hrem] at this
            simp at this
      obtain ⟨u₁, u₂, hsub⟩ := hpair_sub
      have hmono : concreteFiveVertexTree.evalCost
          (fun u => ({u₁, u₂} : Finset (Fin 5)).inf' (by simp) (fun s => concreteFiveTreeDist u s)) ≤
          concreteFiveVertexTree.evalCost
          (fun u => Sopt.inf' hSopt (fun s => concreteFiveTreeDist u s)) := by
        apply WTree.evalCost_mono hwf
        intro u _
        exact (Finset.le_inf'_iff hSopt _).mpr (fun s hs =>
          Finset.inf'_le (f := fun s => concreteFiveTreeDist u s) (hsub hs))
      dsimp only [concreteFiveTreeMetric] at hEq
      linarith [hpair_ge u₁ u₂]
    rw [show v = 15 by linarith] at hdp
    exact hdp
  exact ⟨hwf, hsep, hk1, hk2⟩

/-! ## Section 2: `CGTS '02` `6⅔` LP Rounding & Exact Standard-LP Integrality Gaps -/

/-- **`Charikar–Guha–Tardos–Shmoys '02` Markov `1/2`-Ball Concentration
(`cgts02_markov_half_ball`, `doi:10.1006/jcss.2002.1882`):**
For any fractional `k`-median solution `sol`, any client `j`, and any threshold factor `β > 0`,
the fractional mass assigned within radius `β · c̄_j` is at least `1 - 1 / β`. In particular,
for `β = 2`, at least `1 / 2` unit of fractional facility mass lies within `2 · c̄_j` of `j`. -/
theorem cgts02_markov_half_ball {m n k : ℕ} {inst : KMedianInstance m n}
    (sol : FractionalKMedianSolution inst k) (j : Fin n) {β : ℚ} (hβ : 0 < β) :
    1 - 1 / β ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => inst.d i j ≤ β * sol.clientAvgDist j),
        sol.x i j := by
  let close := Finset.univ.filter (fun i : Fin m => inst.d i j ≤ β * sol.clientAvgDist j)
  let far := Finset.univ.filter (fun i : Fin m => ¬ (inst.d i j ≤ β * sol.clientAvgDist j))
  have hpart : (∑ i ∈ close, sol.x i j) + (∑ i ∈ far, sol.x i j) = 1 := by
    have h := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun i : Fin m => inst.d i j ≤ β * sol.clientAvgDist j) (f := fun i => sol.x i j)
    rw [sol.sum_x_eq_one j] at h
    exact h
  have hfar_bound :
      (β * sol.clientAvgDist j) * (∑ i ∈ far, sol.x i j) ≤ sol.clientAvgDist j := by
    rw [Finset.mul_sum]
    calc
      ∑ i ∈ far, β * sol.clientAvgDist j * sol.x i j
          ≤ ∑ i ∈ far, inst.d i j * sol.x i j := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            have hgt : β * sol.clientAvgDist j < inst.d i j :=
              lt_of_not_ge (Finset.mem_filter.mp hi).2
            exact mul_le_mul_of_nonneg_right (le_of_lt hgt) (sol.x_nonneg i j)
      _ ≤ ∑ i : Fin m, inst.d i j * sol.x i j :=
            Finset.sum_le_univ_sum_of_nonneg (fun i =>
              mul_nonneg (inst.d_nonneg i j) (sol.x_nonneg i j))
      _ = sol.clientAvgDist j := rfl
  by_cases hc : sol.clientAvgDist j = 0
  · have hfar_zero : ∑ i ∈ far, sol.x i j = 0 := by
      apply le_antisymm _ (Finset.sum_nonneg (fun i _ => sol.x_nonneg i j))
      have hterm : ∀ i ∈ far, sol.x i j = 0 := by
        intro i hi
        have hpos : 0 < inst.d i j := by
          have hgt : β * sol.clientAvgDist j < inst.d i j :=
            lt_of_not_ge (Finset.mem_filter.mp hi).2
          simpa [hc] using hgt
        have hzero_sum : ∑ i' : Fin m, inst.d i' j * sol.x i' j = 0 := hc
        have hprod_le : inst.d i j * sol.x i j ≤ 0 := by
          have hle := Finset.single_le_sum
            (f := fun i' => inst.d i' j * sol.x i' j)
            (fun i' _ => mul_nonneg (inst.d_nonneg i' j) (sol.x_nonneg i' j))
            (Finset.mem_univ i)
          linarith
        have hprod_ge : 0 ≤ inst.d i j * sol.x i j :=
          mul_nonneg (le_of_lt hpos) (sol.x_nonneg i j)
        have hprod_eq : inst.d i j * sol.x i j = 0 := le_antisymm hprod_le hprod_ge
        exact (mul_eq_zero.mp hprod_eq).resolve_left (ne_of_gt hpos)
      rw [Finset.sum_eq_zero hterm]
    have hclose_one : ∑ i ∈ close, sol.x i j = 1 := by linarith
    have hinv : 0 < 1 / β := div_pos zero_lt_one hβ
    linarith
  · have hc_pos : 0 < sol.clientAvgDist j := lt_of_le_of_ne (sol.clientAvgDist_nonneg j) (Ne.symm hc)
    have hfar_le : ∑ i ∈ far, sol.x i j ≤ 1 / β := by
      have hdiv : (β * sol.clientAvgDist j) * (∑ i ∈ far, sol.x i j) ≤
          (β * sol.clientAvgDist j) * (1 / β) := by
        have hsimp : (β * sol.clientAvgDist j) * (1 / β) = sol.clientAvgDist j := by
          field_simp [ne_of_gt hβ]
        linarith
      exact le_of_mul_le_mul_left hdiv (mul_pos hβ hc_pos)
    linarith

/-- **`Charikar–Guha–Tardos–Shmoys '02` Demand Consolidation Bound (`cgts02_demand_consolidation`):**
In any metric space `M`, if clients `cli : Fin n → V` are consolidated onto cluster representatives
`σ : Fin n → Fin n` within `4 · c̄_j` (`M.dist (cli j) (cli (σ j)) ≤ 4 · c̄_j`), then any
nonempty open facility set `S` has original cost bounded by `4 · LP_cost + consolidatedCost(S)`. -/
theorem cgts02_demand_consolidation {V : Type*} {m n k : ℕ}
    (M : FiniteMetricSpace V) (fac : Fin m → V) (cli : Fin n → V)
    (w : Fin n → ℚ) (hw : ∀ j, 0 ≤ w j)
    (sol : FractionalKMedianSolution (KMedianInstance.ofMetricEmbedding M fac cli w hw) k)
    (σ : Fin n → Fin n)
    (hσ : ∀ j, M.dist (cli j) (cli (σ j)) ≤ 4 * sol.clientAvgDist j)
    (S : Finset (Fin m)) (hS : S.Nonempty) :
    let inst := KMedianInstance.ofMetricEmbedding M fac cli w hw
    kMedianCost inst S hS ≤
      4 * sol.lpCost + ∑ j : Fin n, w j * clientMinDist inst S hS (σ j) := by
  intro inst
  unfold kMedianCost FractionalKMedianSolution.lpCost
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun j _ => ?_)
  obtain ⟨i, hiS, hiEq⟩ := exists_nearest_in_open inst S hS (σ j)
  have hdist : clientMinDist inst S hS j ≤ 4 * sol.clientAvgDist j + clientMinDist inst S hS (σ j) := by
    calc
      clientMinDist inst S hS j ≤ inst.d i j := clientMinDist_le inst hS hiS j
      _ = M.dist (fac i) (cli j) := rfl
      _ ≤ M.dist (fac i) (cli (σ j)) + M.dist (cli (σ j)) (cli j) :=
            M.dist_tri (fac i) (cli (σ j)) (cli j)
      _ = clientMinDist inst S hS (σ j) + M.dist (cli j) (cli (σ j)) := by
            rw [M.dist_symm (cli (σ j)) (cli j)]; exact congrArg (· + _) hiEq
      _ ≤ clientMinDist inst S hS (σ j) + 4 * sol.clientAvgDist j := by linarith [hσ j]
      _ = 4 * sol.clientAvgDist j + clientMinDist inst S hS (σ j) := by ring
  have hmul := mul_le_mul_of_nonneg_left hdist (hw j)
  change w j * clientMinDist inst S hS j ≤
    4 * (w j * sol.clientAvgDist j) + w j * clientMinDist inst S hS (σ j)
  linarith

/-- **`Charikar–Guha–Tardos–Shmoys '02` `2`-Factor Facility Relocation
(`cgts02_facility_relocation_two`):**
Relocating every facility `fac i` to its nearest consolidated client site `reloc i ∈ J'`
(`M.dist (fac i) (cli (reloc i)) ≤ M.dist (fac i) (cli j')` for all `j' ∈ J'`) at most doubles
every consolidated client's distance: `M.dist (cli (reloc i)) (cli j') ≤ 2 · M.dist (fac i) (cli j')`. -/
theorem cgts02_facility_relocation_two {V : Type*} {m n : ℕ}
    (M : FiniteMetricSpace V) (fac : Fin m → V) (cli : Fin n → V)
    (reloc : Fin m → Fin n) (j' : Fin n)
    (hnear : ∀ i, M.dist (fac i) (cli (reloc i)) ≤ M.dist (fac i) (cli j'))
    (i : Fin m) :
    M.dist (cli (reloc i)) (cli j') ≤ 2 * M.dist (fac i) (cli j') := by
  have htri := M.dist_tri (cli (reloc i)) (fac i) (cli j')
  rw [M.dist_symm (cli (reloc i)) (fac i)] at htri
  linarith [hnear i]

/-- **`Charikar–Guha–Tardos–Shmoys '02` `6⅔ = 20 / 3` LP-Rounding Composition
(`cgts02_six_two_thirds_lp_rounding`, `doi:10.1006/jcss.2002.1882`):**
Combining `4`-radius demand consolidation (`≤ 4 · LP`), `2`-factor facility relocation onto
consolidated sites (`C_reloc ≤ 2 · LP`), and `(4 / 3)` half-integral star-tree rounding
(`C_cons ≤ (4 / 3) · C_reloc`) yields an integral `k`-median solution with total cost at most
`(20 / 3) · LP = 6⅔ · LP`. -/
theorem cgts02_six_two_thirds_lp_rounding {V : Type*} {m n k : ℕ}
    (M : FiniteMetricSpace V) (fac : Fin m → V) (cli : Fin n → V)
    (w : Fin n → ℚ) (hw : ∀ j, 0 ≤ w j)
    (sol : FractionalKMedianSolution (KMedianInstance.ofMetricEmbedding M fac cli w hw) k)
    (σ : Fin n → Fin n)
    (hσ : ∀ j, M.dist (cli j) (cli (σ j)) ≤ 4 * sol.clientAvgDist j)
    (C_reloc : ℚ) (hreloc : C_reloc ≤ 2 * sol.lpCost)
    (S : Finset (Fin m)) (hS : S.Nonempty)
    (hstar : ∑ j : Fin n, w j * clientMinDist (KMedianInstance.ofMetricEmbedding M fac cli w hw) S hS (σ j) ≤
      (4 / 3 : ℚ) * C_reloc) :
    kMedianCost (KMedianInstance.ofMetricEmbedding M fac cli w hw) S hS ≤
      (20 / 3 : ℚ) * sol.lpCost := by
  have hcons := cgts02_demand_consolidation M fac cli w hw sol σ hσ S hS
  linarith

/-! ### Standard-LP Integrality Gap 1: `CGTS '02` `(k + 1)`-Star (`2k / (k + 1) → 2`) -/

/-- The `(k + 1)`-star metric `K_{1, k + 1}` with `k + 2` facilities (`0..k` = leaves, `k + 1` = hub)
and `k + 1` unit-demand clients located at the leaves (`Charikar–Guha–Tardos–Shmoys '02`). -/
def starGapInst (k : ℕ) : KMedianInstance (k + 2) (k + 1) where
  w := fun _ => 1
  w_nonneg := fun _ => by norm_num
  d := fun i j =>
    if i.val = k + 1 then 1
    else if i.val = j.val then 0
    else 2
  d_nonneg := fun i j => by split_ifs <;> norm_num

private theorem card_filter_add_card_filter_not {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ x ∈ s, (if p x then (1 : ℕ) else 0) + (if ¬ p x then 1 else 0) = 1 := fun x _ => by
    by_cases hx : p x <;> simp [hx]
  rw [Finset.sum_congr rfl h1]
  simp

private theorem prod_le_prod_of_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f g : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hle := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hle hfs (le_trans hfa hga)

private theorem choose_mul_succ_nat : ∀ (N s : ℕ),
    Nat.choose N s * (N + 1) = (s + 1) * Nat.choose (N + 1) (s + 1)
  | 0, 0 => by simp
  | 0, s + 1 => by
    simp [Nat.choose_eq_zero_of_lt (show 1 < s + 2 by omega)]
  | N + 1, 0 => by simp [Nat.choose_one_right]
  | N + 1, s + 1 => by
    have h1 := choose_mul_succ_nat N s
    have h2 := choose_mul_succ_nat N (s + 1)
    have h3 : Nat.choose (N + 1) (s + 1) = Nat.choose N s + Nat.choose N (s + 1) :=
      Nat.choose_succ_succ N s
    have h4 : Nat.choose (N + 1 + 1) (s + 1 + 1) =
        Nat.choose (N + 1) (s + 1) + Nat.choose (N + 1) (s + 1 + 1) :=
      Nat.choose_succ_succ (N + 1) (s + 1)
    nlinarith

/-- `starGapInst k` is a genuine finite tree metric (`IsThreeHopMetric`). -/
theorem starGapInst_isThreeHopMetric (k : ℕ) : IsThreeHopMetric (starGapInst k) := by
  let space : FiniteMetricSpace (Fin (k + 2)) :=
    { dist := fun a b =>
        if a = b then 0
        else if a.val = k + 1 ∨ b.val = k + 1 then 1
        else 2
      dist_self := fun a => by simp
      dist_symm := fun a b => by
        by_cases h : a = b
        · subst h; simp
        · have h' : b ≠ a := Ne.symm h
          simp [h, h', or_comm]
      dist_tri := fun a b c => by
        split_ifs <;> norm_num <;> omega }
  have hEq : ∀ (i : Fin (k + 2)) (j : Fin (k + 1)),
      (starGapInst k).d i j = space.dist i ⟨j.val, by omega⟩ := by
    intro i j
    unfold starGapInst
    dsimp only [space]
    by_cases hhub : i.val = k + 1
    · have hne : i ≠ ⟨j.val, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      simp [hhub, hne]
    · have hj_ne : j.val ≠ k + 1 := by omega
      by_cases hij : i.val = j.val
      · have heq : i = ⟨j.val, by omega⟩ := Fin.ext hij
        simp [heq, hj_ne]
      · have hne : i ≠ ⟨j.val, by omega⟩ := fun h => hij (congrArg Fin.val h)
        simp [hhub, hij, hne, hj_ne]
  intro i₀ i' j j'
  have h := isThreeHopMetric_of_finiteMetric space id
    (fun j : Fin (k + 1) => (⟨j.val, by omega⟩ : Fin (k + 2)))
    (fun _ => 1) (fun _ => by norm_num) i₀ i' j j'
  dsimp only [KMedianInstance.ofMetricEmbedding, id_eq] at h
  simpa only [hEq] using h

/-- Feasible fractional `k`-median LP solution on `starGapInst k` (`k ≥ 1`): opens hub `k + 1` to
`1 / k` and every leaf `0..k` to `1 - 1 / k`, achieving exact LP cost `(k + 1) / k`. -/
def starGapLPSol (k : ℕ) (hk : 1 ≤ k) : FractionalKMedianSolution (starGapInst k) k where
  y := fun i => if i.val = k + 1 then (1 : ℚ) / k else 1 - (1 : ℚ) / k
  x := fun i j =>
    if i.val = k + 1 then (1 : ℚ) / k
    else if i.val = j.val then 1 - (1 : ℚ) / k
    else 0
  y_nonneg := fun i => by
    have hk_pos : (0 : ℚ) < k := by exact_mod_cast hk
    have hk_ge : (1 : ℚ) ≤ k := by exact_mod_cast hk
    have hdiv : (1 : ℚ) / k ≤ 1 := (div_le_one hk_pos).mpr hk_ge
    split_ifs <;> [positivity; linarith]
  y_le_one := fun i => by
    have hk_pos : (0 : ℚ) < k := by exact_mod_cast hk
    have hk_ge : (1 : ℚ) ≤ k := by exact_mod_cast hk
    have hdiv : (1 : ℚ) / k ≤ 1 := (div_le_one hk_pos).mpr hk_ge
    have hdiv0 : (0 : ℚ) ≤ 1 / k := by positivity
    split_ifs <;> linarith
  sum_y_le := by
    have hk_ne : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    rw [Fin.sum_univ_castSucc]
    have hlast : (Fin.last (k + 1)).val = k + 1 := rfl
    have hcast : ∀ i : Fin (k + 1), (i.castSucc : Fin (k + 2)).val ≠ k + 1 := fun i => by
      simp only [Fin.val_castSucc]; omega
    simp only [hlast, ↓reduceIte, hcast, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    have hident : ((k : ℚ) + 1) * (1 - 1 / (k : ℚ)) + 1 / (k : ℚ) = (k : ℚ) := by
      field_simp [hk_ne]; ring
    linarith
  x_nonneg := fun i j => by
    have hk_pos : (0 : ℚ) < k := by exact_mod_cast hk
    have hk_ge : (1 : ℚ) ≤ k := by exact_mod_cast hk
    have hdiv : (1 : ℚ) / k ≤ 1 := (div_le_one hk_pos).mpr hk_ge
    split_ifs <;> [positivity; linarith; norm_num]
  x_le_y := fun i j => by
    have hk_pos : (0 : ℚ) < k := by exact_mod_cast hk
    have hk_ge : (1 : ℚ) ≤ k := by exact_mod_cast hk
    have hdiv : (1 : ℚ) / k ≤ 1 := (div_le_one hk_pos).mpr hk_ge
    split_ifs <;> linarith
  sum_x_eq_one := fun j => by
    rw [Fin.sum_univ_castSucc]
    have hlast : (Fin.last (k + 1)).val = k + 1 := rfl
    have hcast : ∀ i : Fin (k + 1), i.val ≠ k + 1 := fun i => by omega
    simp only [hlast, ↓reduceIte, Fin.val_castSucc, hcast]
    have hsingle : (∑ i : Fin (k + 1), if i.val = j.val then 1 - (1 : ℚ) / k else 0) =
        1 - (1 : ℚ) / k := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj
        have : b.val ≠ j.val := fun h => hbj (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hsingle]
    ring

/-- **`Charikar–Guha–Tardos–Shmoys '02` `(k + 1)`-Star Standard-LP Integrality Gap
(`cgts02_star_lp_integrality_gap`):**
For every `k ≥ 1`, on `starGapInst k`:
1. `starGapLPSol k` has exact LP cost `(k + 1) / k`;
2. Every integral solution `S` of size `|S| ≤ k` has `kMedianCost ≥ 2`;
3. Thus the standard-LP integrality gap is at least `2k / (k + 1) → 2`! -/
theorem cgts02_star_lp_integrality_gap (k : ℕ) (hk : 1 ≤ k) :
    IsThreeHopMetric (starGapInst k) ∧
    (starGapLPSol k hk).lpCost = ((k : ℚ) + 1) / (k : ℚ) ∧
    (∀ (S : Finset (Fin (k + 2))) (hS : S.Nonempty), S.card ≤ k →
      (2 : ℚ) ≤ kMedianCost (starGapInst k) S hS) ∧
    ((2 : ℚ) / ((starGapLPSol k hk).lpCost) = (2 * (k : ℚ)) / ((k : ℚ) + 1)) := by
  have hk_ne : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hlp : (starGapLPSol k hk).lpCost = ((k : ℚ) + 1) / (k : ℚ) := by
    unfold FractionalKMedianSolution.lpCost FractionalKMedianSolution.clientAvgDist starGapLPSol
      starGapInst
    have hclient : ∀ j : Fin (k + 1),
        (∑ i : Fin (k + 2),
          (if i.val = k + 1 then (1 : ℚ) else if i.val = j.val then 0 else 2) *
          (if i.val = k + 1 then (1 : ℚ) / k else if i.val = j.val then 1 - 1 / k else 0)) =
        (1 : ℚ) / k := by
      intro j
      rw [Fin.sum_univ_castSucc]
      have hlast : (Fin.last (k + 1)).val = k + 1 := rfl
      have hcast : ∀ i : Fin (k + 1), i.val ≠ k + 1 := fun i => by omega
      simp only [hlast, ↓reduceIte, Fin.val_castSucc, hcast]
      have hzero : (∑ i : Fin (k + 1),
          (if i.val = j.val then (0 : ℚ) else 2) *
          (if i.val = j.val then 1 - (1 : ℚ) / k else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        by_cases hij : i.val = j.val <;> simp [hij]
      rw [hzero]
      ring
    simp only [hclient, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hint : ∀ (S : Finset (Fin (k + 2))) (hS : S.Nonempty), S.card ≤ k →
      (2 : ℚ) ≤ kMedianCost (starGapInst k) S hS := by
    intro S hS hcard
    let hub : Fin (k + 2) := Fin.last (k + 1)
    let leaves : Finset (Fin (k + 1)) :=
      Finset.univ.filter (fun j : Fin (k + 1) => (⟨j.val, by omega⟩ : Fin (k + 2)) ∉ S)
    by_cases hhub : hub ∈ S
    · -- Hub is open: at most `k - 1` leaves are in `S`, so at least `2` leaves are outside `S`!
      have hleaves_card : 2 ≤ leaves.card := by
        have hinj : (Finset.univ.filter (fun j : Fin (k + 1) =>
            (⟨j.val, by omega⟩ : Fin (k + 2)) ∈ S)).card ≤ S.card - 1 := by
          let emb : Fin (k + 1) ↪ Fin (k + 2) :=
            ⟨fun j => ⟨j.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
          have hsub : (Finset.univ.filter (fun j : Fin (k + 1) => emb j ∈ S)).map emb ⊆
              S.erase hub := by
            intro x hx
            rw [Finset.mem_map] at hx
            obtain ⟨j, hj, rfl⟩ := hx
            rw [Finset.mem_erase]
            refine ⟨?_, (Finset.mem_filter.mp hj).2⟩
            intro heq
            have : j.val = k + 1 := congrArg Fin.val heq
            omega
          have hle := Finset.card_le_card hsub
          rw [Finset.card_map, Finset.card_erase_of_mem hhub] at hle
          exact hle
        have htot : (Finset.univ.filter (fun j : Fin (k + 1) =>
            (⟨j.val, by omega⟩ : Fin (k + 2)) ∈ S)).card + leaves.card = k + 1 := by
          have := card_filter_add_card_filter_not (Finset.univ : Finset (Fin (k + 1)))
            (fun j : Fin (k + 1) => (⟨j.val, by omega⟩ : Fin (k + 2)) ∈ S)
          simpa [leaves] using this
        omega
      have hge1 : ∀ j ∈ leaves, (1 : ℚ) ≤ clientMinDist (starGapInst k) S hS j := by
        intro j hj
        unfold clientMinDist starGapInst
        rw [Finset.le_inf'_iff hS]
        intro i hiS
        have hjout : (⟨j.val, by omega⟩ : Fin (k + 2)) ∉ S := (Finset.mem_filter.mp hj).2
        by_cases h1 : i.val = k + 1
        · simp [h1]
        · have hne : i.val ≠ j.val := by
            intro heq
            apply hjout
            have : i = ⟨j.val, by omega⟩ := Fin.ext heq
            rwa [← this]
          simp [h1, hne]
      unfold kMedianCost
      calc
        (2 : ℚ) ≤ (leaves.card : ℚ) := by exact_mod_cast hleaves_card
        _ = ∑ _j ∈ leaves, (1 : ℚ) := by simp
        _ ≤ ∑ j ∈ leaves, (starGapInst k).w j * clientMinDist (starGapInst k) S hS j := by
              refine Finset.sum_le_sum (fun j hj => ?_)
              simpa [starGapInst] using hge1 j hj
        _ ≤ ∑ j : Fin (k + 1), (starGapInst k).w j * clientMinDist (starGapInst k) S hS j :=
              Finset.sum_le_univ_sum_of_nonneg (fun j =>
                mul_nonneg ((starGapInst k).w_nonneg j) (clientMinDist_nonneg _ S hS j))
    · -- Hub is NOT open: at least `1` leaf is outside `S`, and it pays `2`!
      have hleaves_pos : 1 ≤ leaves.card := by
        have hinj : (Finset.univ.filter (fun j : Fin (k + 1) =>
            (⟨j.val, by omega⟩ : Fin (k + 2)) ∈ S)).card ≤ S.card := by
          let emb : Fin (k + 1) ↪ Fin (k + 2) :=
            ⟨fun j => ⟨j.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
          have hsub : (Finset.univ.filter (fun j : Fin (k + 1) => emb j ∈ S)).map emb ⊆ S := by
            intro x hx
            rw [Finset.mem_map] at hx
            obtain ⟨j, hj, rfl⟩ := hx
            exact (Finset.mem_filter.mp hj).2
          have hle := Finset.card_le_card hsub
          rw [Finset.card_map] at hle
          exact hle
        have htot : (Finset.univ.filter (fun j : Fin (k + 1) =>
            (⟨j.val, by omega⟩ : Fin (k + 2)) ∈ S)).card + leaves.card = k + 1 := by
          have := card_filter_add_card_filter_not (Finset.univ : Finset (Fin (k + 1)))
            (fun j : Fin (k + 1) => (⟨j.val, by omega⟩ : Fin (k + 2)) ∈ S)
          simpa [leaves] using this
        omega
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hleaves_pos
      have hge2 : (2 : ℚ) ≤ clientMinDist (starGapInst k) S hS j₀ := by
        unfold clientMinDist starGapInst
        rw [Finset.le_inf'_iff hS]
        intro i hiS
        have h1 : i.val ≠ k + 1 := fun heq => hhub (by
          have : i = hub := Fin.ext heq; rwa [← this])
        have h2 : i.val ≠ j₀.val := fun heq => (Finset.mem_filter.mp hj₀).2 (by
          have : i = ⟨j₀.val, by omega⟩ := Fin.ext heq; rwa [← this])
        simp [h1, h2]
      unfold kMedianCost
      calc
        (2 : ℚ) ≤ (starGapInst k).w j₀ * clientMinDist (starGapInst k) S hS j₀ := by
          simpa [starGapInst] using hge2
        _ ≤ ∑ j : Fin (k + 1), (starGapInst k).w j * clientMinDist (starGapInst k) S hS j :=
          Finset.single_le_sum (fun j _ =>
            mul_nonneg ((starGapInst k).w_nonneg j) (clientMinDist_nonneg _ S hS j))
            (Finset.mem_univ j₀)
  refine ⟨starGapInst_isThreeHopMetric k, hlp, hint, ?_⟩
  rw [hlp]
  have hk1_ne : (k : ℚ) + 1 ≠ 0 := by positivity
  field_simp [hk_ne, hk1_ne]

/-! ### Standard-LP Integrality Gap 2: `{1, 3}` Bipartite-Incidence Family `→ 1 + 2 / e` -/

/-- Exact `{1, 3}` bipartite-incidence metric on `m = k · r` facilities and all `r`-element subset
clients `A ∈ powersetCard r (univ : Finset (Fin (k * r)))`: facility `i` has distance `1` to `A`
when `i ∈ A`, and distance `3` otherwise. -/
def bipartiteIncidenceDist (m : ℕ) (i : Fin m) (A : Finset (Fin m)) : ℚ :=
  if i ∈ A then 1 else 3

/-- Every `{1, 3}` bipartite-incidence distance matrix unconditionally satisfies the `3`-hop metric
inequality `d(i₀, A) ≤ d(i', A) + d(i', A') + d(i₀, A')`. -/
theorem bipartiteIncidenceDist_threeHop (m : ℕ) (i₀ i' : Fin m) (A A' : Finset (Fin m)) :
    bipartiteIncidenceDist m i₀ A ≤
      bipartiteIncidenceDist m i' A + bipartiteIncidenceDist m i' A' +
      bipartiteIncidenceDist m i₀ A' := by
  unfold bipartiteIncidenceDist
  split_ifs <;> norm_num

/-- **Exact Bipartite-Incidence Standard-LP Integrality Gap (`bipartite_incidence_lp_gap_exact`):**
For all `k ≥ 1` and `r ≥ 1` with `m = k · r` facilities and `N = C(k · r, r)` `r`-subset clients:
1. Setting `y_i = 1 / r` and `x_{i, A} = 1 / r` for `i ∈ A` is LP-feasible (`∑ y_i = k`,
   `∑_i x_{i, A} = 1`) with exact LP cost `C(k · r, r)` (matching the trivial `d ≥ 1` LB);
2. For EVERY nonempty integral facility subset `S ⊆ Fin (k · r)` of size `|S| = k`, the exact
   integral connection cost is `C(k · r, r) + 2 · C(k · r - k, r)` (and `≥` for `|S| ≤ k`),
   yielding exact ratio `1 + 2 · C(k · r - k, r) / C(k · r, r)`. -/
theorem bipartite_incidence_lp_gap_exact (k r : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r) :
    let m := k * r
    let clients := (Finset.univ : Finset (Fin m)).powersetCard r
    -- (1) Uniform LP `y_i = 1 / r` is feasible and achieves exact cost `C(k * r, r)`:
    (∑ _i : Fin m, ((1 : ℚ) / r) = (k : ℚ)) ∧
    (∀ A ∈ clients, ∑ i : Fin m, (if i ∈ A then (1 : ℚ) / r else 0) = 1) ∧
    (∑ A ∈ clients, ∑ i : Fin m,
        bipartiteIncidenceDist m i A * (if i ∈ A then (1 : ℚ) / r else 0) =
      (Nat.choose m r : ℚ)) ∧
    -- (2) Every `S` with `|S| = k` has exact integral cost `C(k * r, r) + 2 * C(k * r - k, r)`:
    (∀ (S : Finset (Fin m)) (hS : S.Nonempty), S.card = k →
      (∑ A ∈ clients, S.inf' hS (fun i => bipartiteIncidenceDist m i A)) =
        (Nat.choose m r : ℚ) + 2 * (Nat.choose (m - k) r : ℚ)) := by
  intro m clients
  have hr_ne : (r : ℚ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hsum_y : ∑ _i : Fin m, ((1 : ℚ) / r) = (k : ℚ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, m]
    push_cast
    field_simp [hr_ne]
  have hsum_x : ∀ A ∈ clients, ∑ i : Fin m, (if i ∈ A then (1 : ℚ) / r else 0) = 1 := by
    intro A hA
    have hcardA : A.card = r := (Finset.mem_powersetCard.mp hA).2
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hcardA, nsmul_eq_mul]
    field_simp [hr_ne]
  have hlp_cost :
      ∑ A ∈ clients, ∑ i : Fin m,
          bipartiteIncidenceDist m i A * (if i ∈ A then (1 : ℚ) / r else 0) =
        (Nat.choose m r : ℚ) := by
    have hinner : ∀ A ∈ clients,
        (∑ i : Fin m, bipartiteIncidenceDist m i A * (if i ∈ A then (1 : ℚ) / r else 0)) = 1 := by
      intro A hA
      have hEq : (∑ i : Fin m, bipartiteIncidenceDist m i A * (if i ∈ A then (1 : ℚ) / r else 0)) =
          ∑ i : Fin m, (if i ∈ A then (1 : ℚ) / r else 0) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        unfold bipartiteIncidenceDist
        by_cases hi : i ∈ A <;> simp [hi]
      rw [hEq, hsum_x A hA]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
    simp
  have hint_cost : ∀ (S : Finset (Fin m)) (hS : S.Nonempty), S.card = k →
      (∑ A ∈ clients, S.inf' hS (fun i => bipartiteIncidenceDist m i A)) =
        (Nat.choose m r : ℚ) + 2 * (Nat.choose (m - k) r : ℚ) := by
    intro S hS hcardS
    have hval : ∀ A ∈ clients,
        S.inf' hS (fun i => bipartiteIncidenceDist m i A) =
          1 + (if Disjoint S A then (2 : ℚ) else 0) := by
      intro A _
      by_cases hdisj : Disjoint S A
      · simp only [hdisj, ↓reduceIte]
        have h3 : ∀ i ∈ S, bipartiteIncidenceDist m i A = 3 := fun i hi => by
          have : i ∉ A := Finset.disjoint_left.mp hdisj hi
          simp [bipartiteIncidenceDist, this]
        have hinf : S.inf' hS (fun i => bipartiteIncidenceDist m i A) = 3 := by
          apply le_antisymm
          · have ⟨i₀, hi₀⟩ := hS
            calc
              S.inf' hS (fun i => bipartiteIncidenceDist m i A)
                  ≤ bipartiteIncidenceDist m i₀ A := Finset.inf'_le _ hi₀
              _ = 3 := h3 i₀ hi₀
          · exact (Finset.le_inf'_iff hS _).mpr (fun i hi => by rw [h3 i hi])
        linarith
      · simp only [hdisj, ↓reduceIte, add_zero]
        rw [Finset.not_disjoint_iff] at hdisj
        obtain ⟨i₀, hi₀S, hi₀A⟩ := hdisj
        apply le_antisymm
        · calc
            S.inf' hS (fun i => bipartiteIncidenceDist m i A)
                ≤ bipartiteIncidenceDist m i₀ A := Finset.inf'_le _ hi₀S
            _ = 1 := by simp [bipartiteIncidenceDist, hi₀A]
        · exact (Finset.le_inf'_iff hS _).mpr (fun i _ => by
            unfold bipartiteIncidenceDist; split_ifs <;> norm_num)
    rw [Finset.sum_congr rfl hval, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have huncov_eq :
        (clients.filter (fun A => Disjoint S A)) =
          ((Finset.univ : Finset (Fin m)) \ S).powersetCard r := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_powersetCard, clients, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨hcardA, hdisj⟩
        refine ⟨?_, hcardA⟩
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_right.mp hdisj hx⟩
      · rintro ⟨hsub, hcardA⟩
        refine ⟨hcardA, Finset.disjoint_left.mpr (fun x hxS hxA => (Finset.mem_sdiff.mp (hsub hxA)).2 hxS)⟩
    have hsum_uncov : (∑ A ∈ clients, if Disjoint S A then (2 : ℚ) else 0) =
        2 * (Nat.choose (m - k) r : ℚ) := by
      rw [← Finset.sum_filter, huncov_eq, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S),
        Finset.card_univ, Fintype.card_fin, hcardS]
      simp [mul_comm]
    rw [hsum_uncov]
    simp
  exact ⟨hsum_y, hsum_x, hlp_cost, hint_cost⟩

/-- **Diagonal `r = k` Bipartite-Incidence Sandwich (`bipartite_diagonal_choose_sandwich`):**
For every `k ≥ 2`, the uncovered client fraction `C(k² - k, k) / C(k², k)` satisfies
`(1 - 1 / (k - 1))^k ≤ C(k² - k, k) / C(k², k) ≤ (1 - 1 / k)^k`, squeezing the `r = k` bipartite
standard-LP integrality gap directly onto `1 + 2 (1 - 1 / k)^k → 1 + 2 / e`. -/
theorem bipartite_diagonal_choose_sandwich (k : ℕ) (hk : 2 ≤ k) :
    ((1 : ℝ) - 1 / ((k : ℝ) - 1)) ^ k ≤
      (Nat.choose (k * k - k) k : ℝ) / (Nat.choose (k * k) k : ℝ) ∧
    (Nat.choose (k * k - k) k : ℝ) / (Nat.choose (k * k) k : ℝ) ≤
      ((1 : ℝ) - 1 / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hcho_pos : (0 : ℝ) < Nat.choose (k * k) k := by
    exact_mod_cast Nat.choose_pos (show k ≤ k * k by nlinarith)
  -- Express ratio via falling factorials: `C(a, k) / C(b, k) = ∏_{j < k} (a - j) / (b - j)`
  have hprod_eq :
      (Nat.choose (k * k - k) k : ℝ) / (Nat.choose (k * k) k : ℝ) =
        ∏ j ∈ Finset.range k,
          (((k * k - k : ℕ) : ℝ) - (j : ℝ)) / (((k * k : ℕ) : ℝ) - (j : ℝ)) := by
    have hdesc : ∀ (t n : ℕ), t ≤ n →
        (Nat.choose n t : ℝ) * (Nat.factorial t : ℝ) =
          ∏ j ∈ Finset.range t, ((n : ℝ) - (j : ℝ)) := by
      intro t
      induction t with
      | zero => intro n _; simp
      | succ t ih =>
        intro n htn
        have h1 : (Nat.descFactorial n (t + 1) : ℝ) =
            (Nat.choose n (t + 1) : ℝ) * (Nat.factorial (t + 1) : ℝ) := by
          have hnat : Nat.descFactorial n (t + 1) =
              Nat.choose n (t + 1) * Nat.factorial (t + 1) := by
            rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
          exact_mod_cast hnat
        have h2 : (Nat.descFactorial n t : ℝ) =
            (Nat.choose n t : ℝ) * (Nat.factorial t : ℝ) := by
          have hnat : Nat.descFactorial n t = Nat.choose n t * Nat.factorial t := by
            rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
          exact_mod_cast hnat
        rw [← h1, Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, h2,
          ih n (by omega), Nat.cast_sub (by omega : t ≤ n)]
        ring
    have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hkk_le : k ≤ k * k := by nlinarith
    have hkkk_le : k ≤ k * k - k := by
      have : 2 * k ≤ k * k := by nlinarith
      omega
    have hnum := hdesc k (k * k - k) hkkk_le
    have hden := hdesc k (k * k) hkk_le
    rw [Finset.prod_div_distrib]
    have hden_ne : (∏ j ∈ Finset.range k, (((k * k : ℕ) : ℝ) - (j : ℝ))) ≠ 0 := by
      rw [← hden]
      exact mul_ne_zero (ne_of_gt hcho_pos) hfac_ne
    rw [div_eq_div_iff (ne_of_gt hcho_pos) hden_ne]
    calc
      (Nat.choose (k * k - k) k : ℝ) * ∏ j ∈ Finset.range k, (((k * k : ℕ) : ℝ) - (j : ℝ))
          = (Nat.choose (k * k - k) k : ℝ) * ((Nat.choose (k * k) k : ℝ) * (Nat.factorial k : ℝ)) := by
              rw [hden]
      _ = ((Nat.choose (k * k - k) k : ℝ) * (Nat.factorial k : ℝ)) * (Nat.choose (k * k) k : ℝ) := by
              ring
      _ = (∏ j ∈ Finset.range k, (((k * k - k : ℕ) : ℝ) - (j : ℝ))) * (Nat.choose (k * k) k : ℝ) := by
              rw [hnum]
  rw [hprod_eq]
  have hkk_cast : ((k * k - k : ℕ) : ℝ) = (k : ℝ) * (k : ℝ) - (k : ℝ) := by
    rw [Nat.cast_sub (show k ≤ k * k by nlinarith), Nat.cast_mul]
  have hkk_mul : ((k * k : ℕ) : ℝ) = (k : ℝ) * (k : ℝ) := by rw [Nat.cast_mul]
  constructor
  · have hpow : ((1 : ℝ) - 1 / ((k : ℝ) - 1)) ^ k =
        ∏ _j ∈ Finset.range k, ((1 : ℝ) - 1 / ((k : ℝ) - 1)) := by simp
    rw [hpow]
    refine prod_le_prod_of_nonneg (Finset.range k) _ _ (fun j _ => ?_) (fun j hj => ?_)
    · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hle : (1 : ℝ) / ((k : ℝ) - 1) ≤ 1 := (div_le_one hk1_pos).mpr (by linarith)
      linarith
    · rw [hkk_cast, hkk_mul]
      have hj_lt : (j : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj)
      have hden_pos : (0 : ℝ) < (k : ℝ) * (k : ℝ) - (j : ℝ) := by nlinarith
      have h1 : (1 - 1 / ((k : ℝ) - 1)) = ((k : ℝ) - 2) / ((k : ℝ) - 1) := by
        field_simp [ne_of_gt hk1_pos]; ring
      rw [h1, div_le_div_iff₀ hk1_pos hden_pos]
      nlinarith
  · have hpow : ((1 : ℝ) - 1 / (k : ℝ)) ^ k =
        ∏ _j ∈ Finset.range k, ((1 : ℝ) - 1 / (k : ℝ)) := by simp
    rw [hpow]
    refine prod_le_prod_of_nonneg (Finset.range k) _ _ (fun j hj => ?_) (fun j hj => ?_)
    · rw [hkk_cast, hkk_mul]
      have hj_lt : (j : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj)
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      apply div_nonneg <;> nlinarith
    · rw [hkk_cast, hkk_mul]
      have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have hj_lt : (j : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj)
      have hden_pos : (0 : ℝ) < (k : ℝ) * (k : ℝ) - (j : ℝ) := by nlinarith
      rw [div_le_iff₀ hden_pos]
      have h1 : ((1 : ℝ) - 1 / (k : ℝ)) * ((k : ℝ) * (k : ℝ) - (j : ℝ)) =
          (k : ℝ) * (k : ℝ) - (k : ℝ) - (j : ℝ) + (j : ℝ) / (k : ℝ) := by
        field_simp [ne_of_gt hk_pos]; ring
      have hjk_nn : (0 : ℝ) ≤ (j : ℝ) / (k : ℝ) := div_nonneg hj_nn (le_of_lt hk_pos)
      linarith

/-- For every `k ≥ 1`, `(1 - 1 / k)^k ≤ Real.exp (-1)`, so `1 + 2 (1 - 1 / k)^k ≤ 1 + 2 e^{-1}`. -/
theorem one_sub_inv_pow_le_exp_neg_one (k : ℕ) (hk : 1 ≤ k) :
    ((1 : ℝ) - 1 / (k : ℝ)) ^ k ≤ Real.exp (-1) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hbase_nn : (0 : ℝ) ≤ 1 - 1 / (k : ℝ) := by
    have : 1 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hk_ge
    linarith
  have h1 : (1 : ℝ) - 1 / (k : ℝ) ≤ Real.exp (-(1 / (k : ℝ))) := by
    have := Real.add_one_le_exp (-(1 / (k : ℝ)))
    linarith
  calc
    ((1 : ℝ) - 1 / (k : ℝ)) ^ k ≤ (Real.exp (-(1 / (k : ℝ)))) ^ k :=
      pow_le_pow_left₀ hbase_nn h1 k
    _ = Real.exp ((k : ℝ) * (-(1 / (k : ℝ)))) := by rw [← Real.exp_nat_mul]
    _ = Real.exp (-1) := by
      congr 1
      field_simp [ne_of_gt hk_pos]

/-- **Certified `10`-Digit Enclosure of `1 + 2 / e ≈ 1.7357588823`
(`one_plus_two_div_e_enclosure`):**
Derives `1.735758882 < 1 + 2 e^{-1} < 1.735758883` directly from Mathlib's certified bounds on
`Real.exp 1` (`Real.exp_one_gt_d9`, `Real.exp_one_lt_d9`). -/
theorem one_plus_two_div_e_enclosure :
    (1735758882 / 1000000000 : ℝ) < 1 + 2 * Real.exp (-1) ∧
    1 + 2 * Real.exp (-1) < (1735758883 / 1000000000 : ℝ) := by
  have hlo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hhi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hepos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hinv : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]; simp
  constructor
  · nlinarith
  · nlinarith

/-- **`Charikar–Guha–Tardos–Shmoys '02` Convergence `1 + 2 (1 - 1 / k)^k → 1 + 2 / e`
(`one_plus_two_pow_tendsto_one_plus_two_div_e`):**
Explicit `ε`-`N` convergence of the bipartite-incidence gap sequence `1 + 2 (1 - 1 / k)^k` to
`1 + 2 e^{-1}` (using `(1 - 1/k)^k ≤ e^{-1}` above and `e^{-1} · (1 - 1/k) ≤ (1 - 1/k)^k` below!). -/
theorem one_plus_two_pow_tendsto_one_plus_two_div_e :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      |((1 : ℝ) + 2 * (1 - 1 / (k : ℝ)) ^ k) - (1 + 2 * Real.exp (-1))| < ε := by
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 / ε)
  refine ⟨max K₀ 2, fun k hk => ?_⟩
  have hk2 : 2 ≤ k := le_trans (le_max_right K₀ 2) hk
  have hkK : K₀ ≤ k := le_trans (le_max_left K₀ 2) hk
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hupper := one_sub_inv_pow_le_exp_neg_one k (by omega)
  -- Lower bound: `(1 - 1/k)^k ≥ e^{-1} * (1 - 1/k)` because `(1 + 1/(k-1))^(k-1) ≤ e`!
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith
  have hstep : (1 : ℝ) + 1 / ((k : ℝ) - 1) ≤ Real.exp (1 / ((k : ℝ) - 1)) := by
    have := Real.add_one_le_exp (1 / ((k : ℝ) - 1))
    linarith
  have hpow_le : ((1 : ℝ) + 1 / ((k : ℝ) - 1)) ^ (k - 1) ≤ Real.exp 1 := by
    calc
      ((1 : ℝ) + 1 / ((k : ℝ) - 1)) ^ (k - 1)
          ≤ (Real.exp (1 / ((k : ℝ) - 1))) ^ (k - 1) :=
            pow_le_pow_left₀ (by positivity) hstep (k - 1)
      _ = Real.exp (((k - 1 : ℕ) : ℝ) * (1 / ((k : ℝ) - 1))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp 1 := by
        congr 1
        rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
        field_simp [ne_of_gt hk1_pos]
  have hinv_eq : ((1 : ℝ) - 1 / (k : ℝ)) * ((1 : ℝ) + 1 / ((k : ℝ) - 1)) = 1 := by
    field_simp [ne_of_gt hk_pos, ne_of_gt hk1_pos]
    ring
  have hpow_inv : ((1 : ℝ) - 1 / (k : ℝ)) ^ (k - 1) * ((1 : ℝ) + 1 / ((k : ℝ) - 1)) ^ (k - 1) = 1 := by
    rw [← mul_pow, hinv_eq, one_pow]
  have hlower_km1 : Real.exp (-1) ≤ ((1 : ℝ) - 1 / (k : ℝ)) ^ (k - 1) := by
    have hbase_pos : (0 : ℝ) < (1 : ℝ) - 1 / (k : ℝ) := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      have : 1 / (k : ℝ) < 1 := (div_lt_one hk_pos).mpr (by linarith)
      linarith
    have hpow_pos : (0 : ℝ) < ((1 : ℝ) - 1 / (k : ℝ)) ^ (k - 1) := pow_pos hbase_pos _
    have hmul : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    have h1 : Real.exp (-1) * ((1 : ℝ) + 1 / ((k : ℝ) - 1)) ^ (k - 1) ≤ 1 := by
      calc
        Real.exp (-1) * ((1 : ℝ) + 1 / ((k : ℝ) - 1)) ^ (k - 1)
            ≤ Real.exp (-1) * Real.exp 1 :=
              mul_le_mul_of_nonneg_left hpow_le (le_of_lt (Real.exp_pos (-1)))
        _ = 1 := hmul
    nlinarith [pow_pos (show (0 : ℝ) < 1 + 1 / ((k : ℝ) - 1) by positivity) (k - 1)]
  have hlower : Real.exp (-1) * (1 - 1 / (k : ℝ)) ≤ ((1 : ℝ) - 1 / (k : ℝ)) ^ k := by
    have hk_eq : k = (k - 1) + 1 := by omega
    have hsplit : ((1 : ℝ) - 1 / (k : ℝ)) ^ k =
        ((1 : ℝ) - 1 / (k : ℝ)) ^ (k - 1) * (1 - 1 / (k : ℝ)) := by
      calc
        ((1 : ℝ) - 1 / (k : ℝ)) ^ k
            = ((1 : ℝ) - 1 / (k : ℝ)) ^ ((k - 1) + 1) :=
              congrArg (((1 : ℝ) - 1 / (k : ℝ)) ^ ·) hk_eq
        _ = ((1 : ℝ) - 1 / (k : ℝ)) ^ (k - 1) * (1 - 1 / (k : ℝ)) := pow_succ _ _
    rw [hsplit]
    have hbase_nn : (0 : ℝ) ≤ 1 - 1 / (k : ℝ) := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      have : 1 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by linarith)
      linarith
    exact mul_le_mul_of_nonneg_right hlower_km1 hbase_nn
  have hexp_le_one : Real.exp (-1) ≤ 1 := by
    rw [Real.exp_le_one_iff]; norm_num
  have hdiff_le : 2 * Real.exp (-1) - 2 * ((1 : ℝ) - 1 / (k : ℝ)) ^ k ≤ 2 / (k : ℝ) := by
    have h1 : Real.exp (-1) - ((1 : ℝ) - 1 / (k : ℝ)) ^ k ≤ Real.exp (-1) / (k : ℝ) := by
      have : Real.exp (-1) * (1 - 1 / (k : ℝ)) = Real.exp (-1) - Real.exp (-1) / (k : ℝ) := by
        ring
      linarith
    have h2 : Real.exp (-1) / (k : ℝ) ≤ 1 / (k : ℝ) :=
      div_le_div_of_nonneg_right hexp_le_one (le_of_lt hk_pos)
    have h2eq : 2 * (1 / (k : ℝ)) = 2 / (k : ℝ) := by ring
    linarith
  have h2k_lt : 2 / (k : ℝ) < ε := by
    have hk_gt : 2 / ε < (k : ℝ) := lt_of_lt_of_le hK₀ (by exact_mod_cast hkK)
    rw [div_lt_iff₀ hk_pos]
    have := (div_lt_iff₀ hε).mp hk_gt
    linarith
  rw [abs_lt]
  constructor <;> linarith

/-! ## Section 3: `JV '01` / `JMS '02` `(1, α)`-LMP Bi-Point Rounding & `1 + 2/e` Threshold -/

/-- A Lagrangian bi-point solution `(1 - a) 𝟏_{F₁} + a 𝟏_{F₂}` for metric `k`-median: two nonempty
facility sets `F₁, F₂` straddling budget `k` (`|F₁| ≤ k ≤ |F₂|`) with convex weight `a ∈ [0, 1]`
satisfying `(1 - a) |F₁| + a |F₂| = k`. -/
structure BiPointSolution {m n : ℕ} (inst : KMedianInstance m n) (k : ℕ) where
  -- Smaller facility set (`|F₁| ≤ k`).
  F₁ : Finset (Fin m)
  -- Nonemptiness of `F₁`.
  hF₁ : F₁.Nonempty
  -- Larger facility set (`k ≤ |F₂|`).
  F₂ : Finset (Fin m)
  -- Nonemptiness of `F₂`.
  hF₂ : F₂.Nonempty
  -- Convex weight `a ∈ [0, 1]` on `F₂`.
  a : ℚ
  -- `0 ≤ a`.
  ha_nonneg : 0 ≤ a
  -- `a ≤ 1`.
  ha_le_one : a ≤ 1
  -- `|F₁| ≤ k`.
  card_F₁_le : F₁.card ≤ k
  -- `k ≤ |F₂|`.
  le_card_F₂ : k ≤ F₂.card
  -- Exact convex cardinality balance `(1 - a) |F₁| + a |F₂| = k`.
  card_balance : (1 - a) * (F₁.card : ℚ) + a * (F₂.card : ℚ) = (k : ℚ)

/-- Convex bi-point cost `(1 - a) C(F₁) + a C(F₂)`. -/
def BiPointSolution.biPointCost {m n k : ℕ} {inst : KMedianInstance m n}
    (bp : BiPointSolution inst k) : ℚ :=
  (1 - bp.a) * kMedianCost inst bp.F₁ bp.hF₁ + bp.a * kMedianCost inst bp.F₂ bp.hF₂

/-- **Lagrangian-Multiplier-Preserving `(1, α)`-LMP to Bi-Point Cost Transfer
(`lmp_to_bipoint_cost_bound`):**
If `F₁` and `F₂` both satisfy the `(1, α)`-LMP inequality `C(F) + α · λ · |F| ≤ α · (OPT + λ · k)`
at a common uniform facility-opening penalty `λ ≥ 0`, then their cardinality-balanced bi-point
combination `(1 - a) 𝟏_{F₁} + a 𝟏_{F₂}` eliminates the Lagrange term `α · λ · k` identically,
yielding **`(1 - a) C(F₁) + a C(F₂) ≤ α · OPT`**. -/
theorem lmp_to_bipoint_cost_bound {m n k : ℕ} {inst : KMedianInstance m n}
    (bp : BiPointSolution inst k) (α lam opt : ℚ)
    (h1 : kMedianCost inst bp.F₁ bp.hF₁ + α * lam * (bp.F₁.card : ℚ) ≤
      α * (opt + lam * (k : ℚ)))
    (h2 : kMedianCost inst bp.F₂ bp.hF₂ + α * lam * (bp.F₂.card : ℚ) ≤
      α * (opt + lam * (k : ℚ))) :
    bp.biPointCost ≤ α * opt := by
  have h1' := mul_le_mul_of_nonneg_left h1 (by linarith [bp.ha_le_one] : 0 ≤ 1 - bp.a)
  have h2' := mul_le_mul_of_nonneg_left h2 bp.ha_nonneg
  have hsum : (1 - bp.a) * kMedianCost inst bp.F₁ bp.hF₁ + bp.a * kMedianCost inst bp.F₂ bp.hF₂ +
      α * lam * ((1 - bp.a) * (bp.F₁.card : ℚ) + bp.a * (bp.F₂.card : ℚ)) ≤
      α * (opt + lam * (k : ℚ)) := by
    linarith
  rw [bp.card_balance] at hsum
  unfold BiPointSolution.biPointCost
  linarith

/-- Helper: given `S ⊆ T` with `S.card ≤ t ≤ T.card`, there exists `B` with `S ⊆ B ⊆ T` and
`B.card = t`. -/
private theorem exists_superset_card {α : Type*} [DecidableEq α]
    {S T : Finset α} (hST : S ⊆ T) {t : ℕ} (h1 : S.card ≤ t) (h2 : t ≤ T.card) :
    ∃ B : Finset α, S ⊆ B ∧ B ⊆ T ∧ B.card = t := by
  have hdiff_le : t - S.card ≤ (T \ S).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hST]
    omega
  obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hdiff_le
  refine ⟨S ∪ E, Finset.subset_union_left,
    Finset.union_subset hST (Finset.Subset.trans hEsub Finset.sdiff_subset), ?_⟩
  have hdisj : Disjoint S E :=
    Disjoint.mono_right hEsub disjoint_sdiff_self_right
  rw [Finset.card_union_of_disjoint hdisj, hEcard]
  omega

/-- Helper counting identity: for `x ∈ U` (`|U| = N`) and `0 < s ≤ N`, the fraction of
`s`-element subsets `R ∈ U.powersetCard s` containing `x` is exactly `s / N`. -/
private theorem card_powersetCard_mem_mul {α : Type*} [DecidableEq α]
    (U : Finset α) {x : α} (hx : x ∈ U) {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ U.card) :
    (((U.powersetCard s).filter (fun R => x ∈ R)).card : ℚ) * (U.card : ℚ) =
      (s : ℚ) * ((U.powersetCard s).card : ℚ) := by
  have hfilt : (U.powersetCard s).filter (fun R => x ∈ R) =
      ((U.erase x).powersetCard (s - 1)).image (insert x) := by
    ext R
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
    constructor
    · rintro ⟨⟨hRU, hRcard⟩, hxR⟩
      refine ⟨R.erase x, ⟨?_, ?_⟩, Finset.insert_erase hxR⟩
      · exact Finset.erase_subset_erase x hRU
      · rw [Finset.card_erase_of_mem hxR, hRcard]
    · rintro ⟨R', ⟨hR'sub, hR'card⟩, rfl⟩
      have hx_not : x ∉ R' := fun h => (Finset.mem_erase.mp (hR'sub h)).1 rfl
      refine ⟨⟨Finset.insert_subset hx (Finset.Subset.trans hR'sub (Finset.erase_subset x U)), ?_⟩,
        Finset.mem_insert_self x R'⟩
      rw [Finset.card_insert_of_notMem hx_not, hR'card]
      omega
  have hinj : Set.InjOn (insert x) ((U.erase x).powersetCard (s - 1) : Set (Finset α)) := by
    intro A hA B hB hAB
    have hxA : x ∉ A := fun h =>
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hA).1 h)).1 rfl
    have hxB : x ∉ B := fun h =>
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hB).1 h)).1 rfl
    have h1 := congrArg (fun S => S.erase x) hAB
    simpa [Finset.erase_insert hxA, Finset.erase_insert hxB] using h1
  rw [hfilt, Finset.card_image_of_injOn hinj, Finset.card_powersetCard,
    Finset.card_powersetCard, Finset.card_erase_of_mem hx]
  have hnat : Nat.choose (U.card - 1) (s - 1) * U.card = s * Nat.choose U.card s := by
    cases hU : U.card with
    | zero => omega
    | succ N' =>
      cases s with
      | zero => omega
      | succ s' =>
        simpa [Nat.succ_sub_one] using choose_mul_succ_nat N' s'
  exact_mod_cast hnat

/-- **`Jain–Vazirani '01` / `Jain–Mahdian–Saberi '02` Exact Finite-Averaging Bi-Point Rounding
Theorem (`bipoint_rounding_exists_integral_two_alpha`):**
On any `FiniteMetricSpace` (so `d(i₁, i₂)` is well-defined and satisfies the triangle inequality),
given ANY cardinality-balanced bi-point solution `bp : BiPointSolution inst k`:
1. There exists an explicit integral facility subset `F* ⊆ bp.F₁ ∪ bp.F₂` with `F*.Nonempty`,
   `F*.card ≤ k`, and
   `kMedianCost inst F* hF* ≤ max (1 + bp.a) (2 - bp.a) * bp.biPointCost`;
2. Since `max (1 + a) (2 - a) ≤ 2` for all `a ∈ [0, 1]`, this immediately gives
   `kMedianCost inst F* hF* ≤ 2 * bp.biPointCost`. -/
theorem bipoint_rounding_exists_integral_two_alpha {V : Type*} {m n k : ℕ}
    (M : FiniteMetricSpace V) (fac : Fin m → V) (cli : Fin n → V)
    (w : Fin n → ℚ) (hw : ∀ j, 0 ≤ w j)
    (bp : BiPointSolution (KMedianInstance.ofMetricEmbedding M fac cli w hw) k) :
    let inst := KMedianInstance.ofMetricEmbedding M fac cli w hw
    ∃ (Fstar : Finset (Fin m)) (hFstar : Fstar.Nonempty),
      Fstar ⊆ bp.F₁ ∪ bp.F₂ ∧
      Fstar.card ≤ k ∧
      kMedianCost inst Fstar hFstar ≤ max (1 + bp.a) (2 - bp.a) * bp.biPointCost ∧
      kMedianCost inst Fstar hFstar ≤ 2 * bp.biPointCost := by
  intro inst
  have hmax_le2 : max (1 + bp.a) (2 - bp.a) ≤ 2 :=
    max_le (by linarith [bp.ha_le_one]) (by linarith [bp.ha_nonneg])
  have hbp_nn : 0 ≤ bp.biPointCost := by
    unfold BiPointSolution.biPointCost
    have h1 := kMedianCost_nonneg inst bp.F₁ bp.hF₁
    have h2 := kMedianCost_nonneg inst bp.F₂ bp.hF₂
    have ha1 : 0 ≤ 1 - bp.a := by linarith [bp.ha_le_one]
    exact add_nonneg (mul_nonneg ha1 h1) (mul_nonneg bp.ha_nonneg h2)
  -- Degenerate cases: `|F₁| = k` or `|F₂| = k`
  by_cases hEq1 : bp.F₁.card = k
  · have hEq2 : bp.a = 0 ∨ bp.F₂.card = k := by
      have hbal := bp.card_balance
      rw [hEq1] at hbal
      have : bp.a * ((bp.F₂.card : ℚ) - (k : ℚ)) = 0 := by linarith
      rcases mul_eq_zero.mp this with ha0 | hdiff0
      · exact Or.inl ha0
      · right
        have : (bp.F₂.card : ℚ) = (k : ℚ) := by linarith
        exact_mod_cast this
    rcases hEq2 with ha0 | hcard2
    · refine ⟨bp.F₁, bp.hF₁, Finset.subset_union_left, bp.card_F₁_le, ?_, ?_⟩
      · have hbp_eq : bp.biPointCost = kMedianCost inst bp.F₁ bp.hF₁ := by
          unfold BiPointSolution.biPointCost; rw [ha0]; ring
        rw [hbp_eq, ha0]
        have h1 := kMedianCost_nonneg inst bp.F₁ bp.hF₁
        have hmax : max (1 + (0 : ℚ)) (2 - 0) = 2 := by norm_num
        rw [hmax]; linarith
      · have hbp_eq : bp.biPointCost = kMedianCost inst bp.F₁ bp.hF₁ := by
          unfold BiPointSolution.biPointCost; rw [ha0]; ring
        rw [hbp_eq]; linarith [kMedianCost_nonneg inst bp.F₁ bp.hF₁]
    · by_cases hle : kMedianCost inst bp.F₁ bp.hF₁ ≤ kMedianCost inst bp.F₂ bp.hF₂
      · refine ⟨bp.F₁, bp.hF₁, Finset.subset_union_left, bp.card_F₁_le, ?_, ?_⟩
        · have hle_bp : kMedianCost inst bp.F₁ bp.hF₁ ≤ bp.biPointCost := by
            unfold BiPointSolution.biPointCost
            have : 0 ≤ bp.a * (kMedianCost inst bp.F₂ bp.hF₂ - kMedianCost inst bp.F₁ bp.hF₁) :=
              mul_nonneg bp.ha_nonneg (by linarith)
            linarith
          have h1_le : (1 : ℚ) ≤ max (1 + bp.a) (2 - bp.a) :=
            le_trans (by linarith [bp.ha_nonneg]) (le_max_left _ _)
          nlinarith
        · have hle_bp : kMedianCost inst bp.F₁ bp.hF₁ ≤ bp.biPointCost := by
            unfold BiPointSolution.biPointCost
            nlinarith [bp.ha_nonneg]
          linarith
      · refine ⟨bp.F₂, bp.hF₂, Finset.subset_union_right, le_of_eq hcard2, ?_, ?_⟩
        · have hle_bp : kMedianCost inst bp.F₂ bp.hF₂ ≤ bp.biPointCost := by
            unfold BiPointSolution.biPointCost
            have ha1 : 0 ≤ 1 - bp.a := by linarith [bp.ha_le_one]
            nlinarith
          have h1_le : (1 : ℚ) ≤ max (1 + bp.a) (2 - bp.a) :=
            le_trans (by linarith [bp.ha_nonneg]) (le_max_left _ _)
          nlinarith
        · have hle_bp : kMedianCost inst bp.F₂ bp.hF₂ ≤ bp.biPointCost := by
            unfold BiPointSolution.biPointCost
            have ha1 : 0 ≤ 1 - bp.a := by linarith [bp.ha_le_one]
            nlinarith
          linarith
  by_cases hEq2 : bp.F₂.card = k
  · have ha1 : bp.a = 1 := by
      have hbal := bp.card_balance
      rw [hEq2] at hbal
      have : (1 - bp.a) * ((k : ℚ) - (bp.F₁.card : ℚ)) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1a | hdiff
      · linarith
      · exfalso; apply hEq1; have : (bp.F₁.card : ℚ) = (k : ℚ) := by linarith
        exact_mod_cast this
    refine ⟨bp.F₂, bp.hF₂, Finset.subset_union_right, le_of_eq hEq2, ?_, ?_⟩
    · have hbp_eq : bp.biPointCost = kMedianCost inst bp.F₂ bp.hF₂ := by
        unfold BiPointSolution.biPointCost; rw [ha1]; ring
      rw [hbp_eq, ha1]
      have hmax : max (1 + (1 : ℚ)) (2 - 1) = 2 := by norm_num
      rw [hmax]; linarith [kMedianCost_nonneg inst bp.F₂ bp.hF₂]
    · have hbp_eq : bp.biPointCost = kMedianCost inst bp.F₂ bp.hF₂ := by
        unfold BiPointSolution.biPointCost; rw [ha1]; ring
      rw [hbp_eq]; linarith [kMedianCost_nonneg inst bp.F₂ bp.hF₂]
  -- Non-degenerate strict case: `k₁ < k < k₂`, so `0 < a < 1` and `a = (k - k₁) / (k₂ - k₁)`!
  have hk1_lt : bp.F₁.card < k := lt_of_le_of_ne bp.card_F₁_le hEq1
  have hk2_gt : k < bp.F₂.card := lt_of_le_of_ne bp.le_card_F₂ (Ne.symm hEq2)
  have hdiff_pos : 0 < bp.F₂.card - bp.F₁.card := by omega
  have hstep_pos : 1 ≤ k - bp.F₁.card := by omega
  have hstep_le : k - bp.F₁.card ≤ bp.F₂.card - bp.F₁.card := by omega
  have ha_eq : bp.a * ((bp.F₂.card - bp.F₁.card : ℕ) : ℚ) = ((k - bp.F₁.card : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    linarith [bp.card_balance]
  -- Map each `i₁ ∈ F₁` to its nearest facility `π(i₁) ∈ F₂`
  let π : Fin m → Fin m := fun i₁ =>
    Classical.choose (Finset.exists_mem_eq_inf' bp.hF₂ (fun i₂ => M.dist (fac i₁) (fac i₂)))
  have hπ_mem : ∀ i₁, π i₁ ∈ bp.F₂ := fun i₁ =>
    (Classical.choose_spec (Finset.exists_mem_eq_inf' bp.hF₂
      (fun i₂ => M.dist (fac i₁) (fac i₂)))).1
  have hπ_min : ∀ i₁, ∀ i₂ ∈ bp.F₂, M.dist (fac i₁) (fac (π i₁)) ≤ M.dist (fac i₁) (fac i₂) := by
    intro i₁ i₂ hi₂
    have hspec := (Classical.choose_spec (Finset.exists_mem_eq_inf' bp.hF₂
      (fun i₂ => M.dist (fac i₁) (fac i₂)))).2
    rw [← hspec]
    exact Finset.inf'_le (f := fun i₂ => M.dist (fac i₁) (fac i₂)) hi₂
  -- Extend `bp.F₁.image π ⊆ bp.F₂` to `B ⊆ bp.F₂` of exact cardinality `|F₁|`
  have himg_sub : bp.F₁.image π ⊆ bp.F₂ := by
    intro x hx; rw [Finset.mem_image] at hx; obtain ⟨i₁, _, rfl⟩ := hx; exact hπ_mem i₁
  have himg_card : (bp.F₁.image π).card ≤ bp.F₁.card := Finset.card_image_le
  obtain ⟨B, hImgB, hBF₂, hBcard⟩ := exists_superset_card himg_sub himg_card (by omega)
  have hBne : B.Nonempty := by
    rw [← Finset.card_pos, hBcard]; exact Finset.card_pos.mpr bp.hF₁
  let U : Finset (Fin m) := bp.F₂ \ B
  have hUcard : U.card = bp.F₂.card - bp.F₁.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hBF₂, hBcard]
  let s : ℕ := k - bp.F₁.card
  let fam : Finset (Finset (Fin m)) := U.powersetCard s
  have hfam_pos : 0 < fam.card := by
    rw [Finset.card_powersetCard, hUcard]
    exact Nat.choose_pos hstep_le
  have hfam_qpos : (0 : ℚ) < (fam.card : ℚ) := by exact_mod_cast hfam_pos
  -- Expected cost over uniform `R ∈ fam` of `(1 - a) * cost(F₁ ∪ R) + a * cost(B ∪ R)`
  let avgScore : Finset (Fin m) → ℚ := fun R =>
    (1 - bp.a) * kMedianCost inst (bp.F₁ ∪ R) (bp.hF₁.mono Finset.subset_union_left) +
    bp.a * kMedianCost inst (B ∪ R) (hBne.mono Finset.subset_union_left)
  have hclient_avg : ∀ j : Fin n,
      (∑ R ∈ fam,
        ((1 - bp.a) * clientMinDist inst (bp.F₁ ∪ R) (bp.hF₁.mono Finset.subset_union_left) j +
         bp.a * clientMinDist inst (B ∪ R) (hBne.mono Finset.subset_union_left) j)) ≤
      (fam.card : ℚ) * (max (1 + bp.a) (2 - bp.a) *
        ((1 - bp.a) * clientMinDist inst bp.F₁ bp.hF₁ j +
         bp.a * clientMinDist inst bp.F₂ bp.hF₂ j)) := by
    intro j
    obtain ⟨i₁, hi₁F₁, hd₁⟩ := exists_nearest_in_open inst bp.F₁ bp.hF₁ j
    obtain ⟨i₂, hi₂F₂, hd₂⟩ := exists_nearest_in_open inst bp.F₂ bp.hF₂ j
    set d₁ := clientMinDist inst bp.F₁ bp.hF₁ j
    set d₂ := clientMinDist inst bp.F₂ bp.hF₂ j
    have hd₁_nn : 0 ≤ d₁ := clientMinDist_nonneg inst bp.F₁ bp.hF₁ j
    have hd₂_nn : 0 ≤ d₂ := clientMinDist_nonneg inst bp.F₂ bp.hF₂ j
    have ha_nn : 0 ≤ bp.a := bp.ha_nonneg
    have ha1_nn : 0 ≤ 1 - bp.a := by linarith [bp.ha_le_one]
    have h1_le_max : (1 : ℚ) ≤ max (1 + bp.a) (2 - bp.a) :=
      le_trans (by linarith [bp.ha_nonneg]) (le_max_left _ _)
    by_cases hi₂B : i₂ ∈ B
    · -- Case 1: `i₂ ∈ B`: `B ∪ R` always pays `≤ d₂` and `F₁ ∪ R` always pays `≤ d₁`!
      have hterm : ∀ R ∈ fam,
          (1 - bp.a) * clientMinDist inst (bp.F₁ ∪ R) (bp.hF₁.mono Finset.subset_union_left) j +
          bp.a * clientMinDist inst (B ∪ R) (hBne.mono Finset.subset_union_left) j ≤
            (1 - bp.a) * d₁ + bp.a * d₂ := by
        intro R _
        have h1 : clientMinDist inst (bp.F₁ ∪ R) (bp.hF₁.mono Finset.subset_union_left) j ≤ d₁ := by
          rw [← hd₁]; exact clientMinDist_le inst _ (Finset.mem_union_left R hi₁F₁) j
        have h2 : clientMinDist inst (B ∪ R) (hBne.mono Finset.subset_union_left) j ≤ d₂ := by
          rw [← hd₂]; exact clientMinDist_le inst _ (Finset.mem_union_left R hi₂B) j
        nlinarith
      calc
        ∑ R ∈ fam, _ ≤ ∑ _R ∈ fam, ((1 - bp.a) * d₁ + bp.a * d₂) := Finset.sum_le_sum hterm
        _ = (fam.card : ℚ) * ((1 - bp.a) * d₁ + bp.a * d₂) := by
              simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (fam.card : ℚ) * (max (1 + bp.a) (2 - bp.a) * ((1 - bp.a) * d₁ + bp.a * d₂)) := by
            have hsum_nn : 0 ≤ (1 - bp.a) * d₁ + bp.a * d₂ := by nlinarith
            exact mul_le_mul_of_nonneg_left
              (le_mul_of_one_le_left hsum_nn h1_le_max) (le_of_lt hfam_qpos)
    · -- Case 2: `i₂ ∈ U = F₂ \ B`: `i₂ ∈ R` with exact prob `a`, else `B` has `π(i₁)` at `≤ 2 d₁ + d₂`!
      have hi₂U : i₂ ∈ U := Finset.mem_sdiff.mpr ⟨hi₂F₂, hi₂B⟩
      have hπ_B : π i₁ ∈ B := hImgB (Finset.mem_image_of_mem π hi₁F₁)
      have hreroute : inst.d (π i₁) j ≤ 2 * d₁ + d₂ := by
        have h1 := M.dist_tri (fac (π i₁)) (fac i₁) (cli j)
        have h2 := hπ_min i₁ i₂ hi₂F₂
        have h3 := M.dist_tri (fac i₁) (cli j) (fac i₂)
        rw [M.dist_symm (fac (π i₁)) (fac i₁)] at h1
        rw [M.dist_symm (cli j) (fac i₂)] at h3
        change M.dist (fac (π i₁)) (cli j) ≤ 2 * d₁ + d₂
        have hd₁' : M.dist (fac i₁) (cli j) = d₁ := hd₁
        have hd₂' : M.dist (fac i₂) (cli j) = d₂ := hd₂
        linarith
      have hterm : ∀ R ∈ fam,
          (1 - bp.a) * clientMinDist inst (bp.F₁ ∪ R) (bp.hF₁.mono Finset.subset_union_left) j +
          bp.a * clientMinDist inst (B ∪ R) (hBne.mono Finset.subset_union_left) j ≤
            if i₂ ∈ R then d₂
            else (1 - bp.a) * d₁ + bp.a * (2 * d₁ + d₂) := by
        intro R _
        by_cases hi₂R : i₂ ∈ R
        · simp only [hi₂R, ↓reduceIte]
          have h1 : clientMinDist inst (bp.F₁ ∪ R) (bp.hF₁.mono Finset.subset_union_left) j ≤ d₂ := by
            rw [← hd₂]; exact clientMinDist_le inst _ (Finset.mem_union_right bp.F₁ hi₂R) j
          have h2 : clientMinDist inst (B ∪ R) (hBne.mono Finset.subset_union_left) j ≤ d₂ := by
            rw [← hd₂]; exact clientMinDist_le inst _ (Finset.mem_union_right B hi₂R) j
          nlinarith
        · simp only [hi₂R, ↓reduceIte]
          have h1 : clientMinDist inst (bp.F₁ ∪ R) (bp.hF₁.mono Finset.subset_union_left) j ≤ d₁ := by
            rw [← hd₁]; exact clientMinDist_le inst _ (Finset.mem_union_left R hi₁F₁) j
          have h2 : clientMinDist inst (B ∪ R) (hBne.mono Finset.subset_union_left) j ≤ 2 * d₁ + d₂ :=
            le_trans (clientMinDist_le inst _ (Finset.mem_union_left R hπ_B) j) hreroute
          nlinarith
      -- Evaluate the exact sum over `R ∈ fam` split by `i₂ ∈ R` vs `i₂ ∉ R`
      have hprob : ((fam.filter (fun R => i₂ ∈ R)).card : ℚ) = bp.a * (fam.card : ℚ) := by
        have hmul := card_powersetCard_mem_mul U hi₂U hstep_pos (by rw [hUcard]; exact hstep_le)
        rw [hUcard] at hmul
        have hUpos : (0 : ℚ) < ((bp.F₂.card - bp.F₁.card : ℕ) : ℚ) := by exact_mod_cast hdiff_pos
        have h1 : ((fam.filter (fun R => i₂ ∈ R)).card : ℚ) * ((bp.F₂.card - bp.F₁.card : ℕ) : ℚ) =
            (bp.a * (fam.card : ℚ)) * ((bp.F₂.card - bp.F₁.card : ℕ) : ℚ) := by
          calc
            _ = (s : ℚ) * (fam.card : ℚ) := hmul
            _ = (bp.a * ((bp.F₂.card - bp.F₁.card : ℕ) : ℚ)) * (fam.card : ℚ) := by rw [← ha_eq]
            _ = (bp.a * (fam.card : ℚ)) * ((bp.F₂.card - bp.F₁.card : ℕ) : ℚ) := by ring
        exact mul_right_cancel₀ (ne_of_gt hUpos) h1
      have hprob_not : ((fam.filter (fun R => i₂ ∉ R)).card : ℚ) = (1 - bp.a) * (fam.card : ℚ) := by
        have htot := card_filter_add_card_filter_not fam (fun R => i₂ ∈ R)
        have htot_q : ((fam.filter (fun R => i₂ ∈ R)).card : ℚ) +
            ((fam.filter (fun R => i₂ ∉ R)).card : ℚ) = (fam.card : ℚ) := by exact_mod_cast htot
        linarith
      have hrhs_eq :
          (∑ R ∈ fam, if i₂ ∈ R then d₂ else (1 - bp.a) * d₁ + bp.a * (2 * d₁ + d₂)) =
            (fam.card : ℚ) * ((1 + bp.a) * ((1 - bp.a) * d₁) + (2 - bp.a) * (bp.a * d₂)) := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
          hprob, hprob_not]
        ring
      have hdom : (1 + bp.a) * ((1 - bp.a) * d₁) + (2 - bp.a) * (bp.a * d₂) ≤
          max (1 + bp.a) (2 - bp.a) * ((1 - bp.a) * d₁ + bp.a * d₂) := by
        have h1 : (1 + bp.a) * ((1 - bp.a) * d₁) ≤ max (1 + bp.a) (2 - bp.a) * ((1 - bp.a) * d₁) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg ha1_nn hd₁_nn)
        have h2 : (2 - bp.a) * (bp.a * d₂) ≤ max (1 + bp.a) (2 - bp.a) * (bp.a * d₂) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg bp.ha_nonneg hd₂_nn)
        linarith
      calc
        ∑ R ∈ fam, _ ≤ ∑ R ∈ fam, (if i₂ ∈ R then d₂ else (1 - bp.a) * d₁ + bp.a * (2 * d₁ + d₂)) :=
          Finset.sum_le_sum hterm
        _ = (fam.card : ℚ) * ((1 + bp.a) * ((1 - bp.a) * d₁) + (2 - bp.a) * (bp.a * d₂)) := hrhs_eq
        _ ≤ (fam.card : ℚ) * (max (1 + bp.a) (2 - bp.a) * ((1 - bp.a) * d₁ + bp.a * d₂)) :=
          mul_le_mul_of_nonneg_left hdom (le_of_lt hfam_qpos)
  -- Sum over all clients `j` to bound `∑_{R ∈ fam} avgScore R`
  have hsum_avg : ∑ R ∈ fam, avgScore R ≤
      (fam.card : ℚ) * (max (1 + bp.a) (2 - bp.a) * bp.biPointCost) := by
    have hswap : ∑ R ∈ fam, avgScore R =
        ∑ j : Fin n, w j *
          ∑ R ∈ fam,
            ((1 - bp.a) * clientMinDist inst (bp.F₁ ∪ R) (bp.hF₁.mono Finset.subset_union_left) j +
             bp.a * clientMinDist inst (B ∪ R) (hBne.mono Finset.subset_union_left) j) := by
      unfold avgScore kMedianCost
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      refine Finset.sum_congr rfl (fun R _ => by
        dsimp only [inst, KMedianInstance.ofMetricEmbedding]; ring)
    rw [hswap]
    calc
      _ ≤ ∑ j : Fin n, w j *
            ((fam.card : ℚ) * (max (1 + bp.a) (2 - bp.a) *
              ((1 - bp.a) * clientMinDist inst bp.F₁ bp.hF₁ j +
               bp.a * clientMinDist inst bp.F₂ bp.hF₂ j))) :=
            Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hclient_avg j) (hw j))
      _ = (fam.card : ℚ) * (max (1 + bp.a) (2 - bp.a) * bp.biPointCost) := by
            unfold BiPointSolution.biPointCost kMedianCost
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun j _ => by
              dsimp only [inst, KMedianInstance.ofMetricEmbedding]; ring)
  -- Probabilistic method: pick `R* ∈ fam` with `avgScore R* ≤ max (1 + a) (2 - a) * bp.biPointCost`
  have hexR : ∃ R ∈ fam, avgScore R ≤ max (1 + bp.a) (2 - bp.a) * bp.biPointCost := by
    by_contra hno
    push Not at hno
    have hstrict : (fam.card : ℚ) * (max (1 + bp.a) (2 - bp.a) * bp.biPointCost) <
        ∑ R ∈ fam, avgScore R := by
      calc
        (fam.card : ℚ) * (max (1 + bp.a) (2 - bp.a) * bp.biPointCost)
            = ∑ _R ∈ fam, (max (1 + bp.a) (2 - bp.a) * bp.biPointCost) := by simp
        _ < ∑ R ∈ fam, avgScore R := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hfam_pos) hno
    linarith
  obtain ⟨Rstar, hRstar, havgR⟩ := hexR
  have hRsub : Rstar ⊆ U := (Finset.mem_powersetCard.mp hRstar).1
  have hRcard : Rstar.card = s := (Finset.mem_powersetCard.mp hRstar).2
  have hRsubF₂ : Rstar ⊆ bp.F₂ := Finset.Subset.trans hRsub Finset.sdiff_subset
  -- Choose the cheaper of `F₁ ∪ Rstar` and `B ∪ Rstar`!
  by_cases hcmp : kMedianCost inst (bp.F₁ ∪ Rstar) (bp.hF₁.mono Finset.subset_union_left) ≤
      kMedianCost inst (B ∪ Rstar) (hBne.mono Finset.subset_union_left)
  · refine ⟨bp.F₁ ∪ Rstar, bp.hF₁.mono Finset.subset_union_left,
      Finset.union_subset Finset.subset_union_left
        (Finset.Subset.trans hRsubF₂ Finset.subset_union_right),
      ?_, ?_, ?_⟩
    · calc
        (bp.F₁ ∪ Rstar).card ≤ bp.F₁.card + Rstar.card := Finset.card_union_le _ _
        _ = bp.F₁.card + (k - bp.F₁.card) := by rw [hRcard]
        _ = k := by omega
    · have hle : kMedianCost inst (bp.F₁ ∪ Rstar) (bp.hF₁.mono Finset.subset_union_left) ≤
          avgScore Rstar := by
        unfold avgScore; nlinarith [bp.ha_nonneg]
      linarith
    · have hle : kMedianCost inst (bp.F₁ ∪ Rstar) (bp.hF₁.mono Finset.subset_union_left) ≤
          avgScore Rstar := by
        unfold avgScore; nlinarith [bp.ha_nonneg]
      nlinarith
  · refine ⟨B ∪ Rstar, hBne.mono Finset.subset_union_left,
      Finset.union_subset (Finset.Subset.trans hBF₂ Finset.subset_union_right)
        (Finset.Subset.trans hRsubF₂ Finset.subset_union_right),
      ?_, ?_, ?_⟩
    · calc
        (B ∪ Rstar).card ≤ B.card + Rstar.card := Finset.card_union_le _ _
        _ = bp.F₁.card + (k - bp.F₁.card) := by rw [hBcard, hRcard]
        _ = k := by omega
    · have hgt : kMedianCost inst (B ∪ Rstar) (hBne.mono Finset.subset_union_left) <
          kMedianCost inst (bp.F₁ ∪ Rstar) (bp.hF₁.mono Finset.subset_union_left) :=
        lt_of_not_ge hcmp
      have hle : kMedianCost inst (B ∪ Rstar) (hBne.mono Finset.subset_union_left) ≤
          avgScore Rstar := by
        unfold avgScore
        have ha1 : 0 ≤ 1 - bp.a := by linarith [bp.ha_le_one]
        nlinarith [bp.ha_nonneg]
      linarith
    · have hgt : kMedianCost inst (B ∪ Rstar) (hBne.mono Finset.subset_union_left) <
          kMedianCost inst (bp.F₁ ∪ Rstar) (bp.hF₁.mono Finset.subset_union_left) :=
        lt_of_not_ge hcmp
      have hle : kMedianCost inst (B ∪ Rstar) (hBne.mono Finset.subset_union_left) ≤
          avgScore Rstar := by
        unfold avgScore
        have ha1 : 0 ≤ 1 - bp.a := by linarith [bp.ha_le_one]
        nlinarith [bp.ha_nonneg]
      nlinarith

/-- **`Jain–Vazirani '01` `6`-Approximation via `(1, 3)`-LMP Bi-Point Rounding
(`jv01_bipoint_six_approx`):**
Any `(1, 3)`-LMP bi-point solution (`(1 - a) C(F₁) + a C(F₂) ≤ 3 · OPT`) rounds to an integral
`k`-median solution of cost at most `6 · OPT`. -/
theorem jv01_bipoint_six_approx {V : Type*} {m n k : ℕ}
    (M : FiniteMetricSpace V) (fac : Fin m → V) (cli : Fin n → V)
    (w : Fin n → ℚ) (hw : ∀ j, 0 ≤ w j)
    (bp : BiPointSolution (KMedianInstance.ofMetricEmbedding M fac cli w hw) k)
    {lam opt : ℚ}
    (h1 : kMedianCost (KMedianInstance.ofMetricEmbedding M fac cli w hw) bp.F₁ bp.hF₁ +
      3 * lam * (bp.F₁.card : ℚ) ≤ 3 * (opt + lam * (k : ℚ)))
    (h2 : kMedianCost (KMedianInstance.ofMetricEmbedding M fac cli w hw) bp.F₂ bp.hF₂ +
      3 * lam * (bp.F₂.card : ℚ) ≤ 3 * (opt + lam * (k : ℚ))) :
    ∃ (Fstar : Finset (Fin m)) (hFstar : Fstar.Nonempty),
      Fstar.card ≤ k ∧
      kMedianCost (KMedianInstance.ofMetricEmbedding M fac cli w hw) Fstar hFstar ≤ 6 * opt := by
  have hbp := lmp_to_bipoint_cost_bound bp 3 lam opt h1 h2
  obtain ⟨Fstar, hFstar, _, hcard, _, h2bp⟩ :=
    bipoint_rounding_exists_integral_two_alpha M fac cli w hw bp
  exact ⟨Fstar, hFstar, hcard, by linarith⟩

/-- **`Jain–Mahdian–Saberi '02` `4`-Approximation via `(1, 2)`-LMP Bi-Point Rounding
(`jms02_bipoint_four_approx`, `doi:10.1145/509907.510012`):**
Any `(1, 2)`-LMP bi-point solution (`(1 - a) C(F₁) + a C(F₂) ≤ 2 · OPT`) rounds to an integral
`k`-median solution of cost at most `4 · OPT`. -/
theorem jms02_bipoint_four_approx {V : Type*} {m n k : ℕ}
    (M : FiniteMetricSpace V) (fac : Fin m → V) (cli : Fin n → V)
    (w : Fin n → ℚ) (hw : ∀ j, 0 ≤ w j)
    (bp : BiPointSolution (KMedianInstance.ofMetricEmbedding M fac cli w hw) k)
    {lam opt : ℚ}
    (h1 : kMedianCost (KMedianInstance.ofMetricEmbedding M fac cli w hw) bp.F₁ bp.hF₁ +
      2 * lam * (bp.F₁.card : ℚ) ≤ 2 * (opt + lam * (k : ℚ)))
    (h2 : kMedianCost (KMedianInstance.ofMetricEmbedding M fac cli w hw) bp.F₂ bp.hF₂ +
      2 * lam * (bp.F₂.card : ℚ) ≤ 2 * (opt + lam * (k : ℚ))) :
    ∃ (Fstar : Finset (Fin m)) (hFstar : Fstar.Nonempty),
      Fstar.card ≤ k ∧
      kMedianCost (KMedianInstance.ofMetricEmbedding M fac cli w hw) Fstar hFstar ≤ 4 * opt := by
  have hbp := lmp_to_bipoint_cost_bound bp 2 lam opt h1 h2
  obtain ⟨Fstar, hFstar, _, hcard, _, h2bp⟩ :=
    bipoint_rounding_exists_integral_two_alpha M fac cli w hw bp
  exact ⟨Fstar, hFstar, hcard, by linarith⟩

/-- **`Jain–Mahdian–Saberi '02` `(1, 2)`-LMP Star Factor-Revealing Dual-Fitting Inequality
(`jms02_star_two_lmp_bound`, `doi:10.1145/509907.510012`):**
On any star of `s ≥ 1` clients with dual charges `α : Fin s → ℚ`, connection distances
`d : Fin s → ℚ` (`0 ≤ d j`), switching prices `r : Fin s → Fin s → ℚ`, and facility opening cost
`f ≥ 0` obeying the `JMS '02` Algorithm 2 constraints:
1. Triangle-inequality bound `α l ≤ r i l + d i + d l` for all `i < l`;
2. Epoch budget `∑_{i < l} max(0, r i l - d i) + ∑_{j ≥ l} max(0, α l - d j) ≤ f` for every `l`;
the exact per-index cancellation `m + 2 (s - 1 - m) + (m + 1) = 2 s - 1` yields
`s · ∑_l α_l ≤ s · f + (2 s - 1) · ∑_j d_j`, and hence
**`∑_l α_l ≤ f + (2 - 1 / s) · ∑_j d_j ≤ f + 2 · ∑_j d_j`** (establishing `(1, 2)`-LMP!). -/
theorem jms02_star_two_lmp_bound {s : ℕ} (hs : 1 ≤ s) (f : ℚ) (α d : Fin s → ℚ)
    (r : Fin s → Fin s → ℚ)
    (hd : ∀ j, 0 ≤ d j)
    (htri : ∀ (i l : Fin s), i.val < l.val → α l ≤ r i l + d i + d l)
    (hopen : ∀ l : Fin s,
      (∑ i : Fin s, if i.val < l.val then max 0 (r i l - d i) else 0) +
      (∑ j : Fin s, if l.val ≤ j.val then max 0 (α l - d j) else 0) ≤ f) :
    (s : ℚ) * (∑ l : Fin s, α l) ≤ (s : ℚ) * f + (2 * (s : ℚ) - 1) * (∑ j : Fin s, d j) ∧
    (∑ l : Fin s, α l) ≤ f + (2 - 1 / (s : ℚ)) * (∑ j : Fin s, d j) ∧
    (∑ l : Fin s, α l) ≤ f + 2 * (∑ j : Fin s, d j) := by
  have hs_pos : (0 : ℚ) < (s : ℚ) := by exact_mod_cast hs
  have hEpoch : ∀ l : Fin s,
      (s : ℚ) * α l ≤
        f + (l.val : ℚ) * d l +
        (∑ i : Fin s, if i.val < l.val then 2 * d i else 0) +
        (∑ j : Fin s, if l.val ≤ j.val then d j else 0) := by
    intro l
    have hsplit : (s : ℚ) * α l =
        (∑ i : Fin s, if i.val < l.val then α l else 0) +
        (∑ j : Fin s, if l.val ≤ j.val then α l else 0) := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ j : Fin s,
          (if j.val < l.val then α l else 0) + (if l.val ≤ j.val then α l else 0) = α l := by
        intro j
        by_cases hlt : j.val < l.val
        · have hge : ¬ l.val ≤ j.val := by omega
          simp [hlt, hge]
        · have hge : l.val ≤ j.val := by omega
          simp [hlt, hge]
      rw [Finset.sum_congr rfl (fun j _ => hpt j)]
      simp
    have hlt_le :
        (∑ i : Fin s, if i.val < l.val then α l else 0) ≤
        (∑ i : Fin s, if i.val < l.val then max 0 (r i l - d i) else 0) +
        (∑ i : Fin s, if i.val < l.val then 2 * d i else 0) +
        (l.val : ℚ) * d l := by
      have hcard_lt : (∑ i : Fin s, if i.val < l.val then d l else 0) = (l.val : ℚ) * d l := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hflt : (Finset.univ.filter (fun i : Fin s => i.val < l.val)).card = l.val := by
          have hbij : Finset.univ.filter (fun i : Fin s => i.val < l.val) =
              (Finset.range l.val).attach.image (fun x => ⟨x.1, lt_trans (Finset.mem_range.mp x.2) l.2⟩) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists]
            constructor
            · intro hlt
              exact ⟨i.val, Finset.mem_range.mpr hlt, Fin.ext rfl⟩
            · rintro ⟨a, ha, rfl⟩
              exact Finset.mem_range.mp ha
          rw [hbij, Finset.card_image_of_injective]
          · simp
          · intro a b hab
            exact Subtype.ext (congrArg Fin.val hab)
        exact_mod_cast hflt
      rw [← hcard_lt, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun i _ => ?_)
      by_cases hlt : i.val < l.val
      · simp only [hlt, ↓reduceIte]
        have h1 := htri i l hlt
        have h2 : r i l - d i ≤ max 0 (r i l - d i) := le_max_right _ _
        linarith
      · simp [hlt]
    have hge_le :
        (∑ j : Fin s, if l.val ≤ j.val then α l else 0) ≤
        (∑ j : Fin s, if l.val ≤ j.val then max 0 (α l - d j) else 0) +
        (∑ j : Fin s, if l.val ≤ j.val then d j else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun j _ => ?_)
      by_cases hge : l.val ≤ j.val
      · simp only [hge, ↓reduceIte]
        have h2 : α l - d j ≤ max 0 (α l - d j) := le_max_right _ _
        linarith
      · simp [hge]
    linarith [hopen l]
  have hsum : (s : ℚ) * (∑ l : Fin s, α l) ≤ (s : ℚ) * f + (2 * (s : ℚ) - 1) * (∑ j : Fin s, d j) := by
    rw [Finset.mul_sum]
    calc
      ∑ l : Fin s, (s : ℚ) * α l
          ≤ ∑ l : Fin s,
              (f + (l.val : ℚ) * d l +
                (∑ i : Fin s, if i.val < l.val then 2 * d i else 0) +
                (∑ j : Fin s, if l.val ≤ j.val then d j else 0)) :=
            Finset.sum_le_sum (fun l _ => hEpoch l)
      _ = (s : ℚ) * f + (∑ l : Fin s, (l.val : ℚ) * d l) +
            (∑ l : Fin s, ∑ i : Fin s, if i.val < l.val then 2 * d i else 0) +
            (∑ l : Fin s, ∑ j : Fin s, if l.val ≤ j.val then d j else 0) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
      _ = (s : ℚ) * f + (2 * (s : ℚ) - 1) * (∑ j : Fin s, d j) := by
            have hswap1 :
                (∑ l : Fin s, ∑ i : Fin s, if i.val < l.val then 2 * d i else 0) =
                ∑ i : Fin s, ((s - 1 - i.val : ℕ) : ℚ) * (2 * d i) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              congr 1
              have hcard : (Finset.univ.filter (fun l : Fin s => i.val < l.val)).card = s - 1 - i.val := by
                have htot := card_filter_add_card_filter_not
                  (Finset.univ : Finset (Fin s)) (fun l : Fin s => l.val ≤ i.val)
                have hle_card : (Finset.univ.filter (fun l : Fin s => l.val ≤ i.val)).card = i.val + 1 := by
                  have hbij : Finset.univ.filter (fun l : Fin s => l.val ≤ i.val) =
                      (Finset.range (i.val + 1)).attach.image
                        (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
                    ext l
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                      Finset.mem_attach, Subtype.exists]
                    constructor
                    · intro hle; exact ⟨l.val, Finset.mem_range.mpr (by omega), Fin.ext rfl⟩
                    · rintro ⟨a, ha, rfl⟩; have := Finset.mem_range.mp ha; dsimp only; omega
                  rw [hbij, Finset.card_image_of_injective]
                  · simp
                  · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
                have hgt_eq : Finset.univ.filter (fun l : Fin s => i.val < l.val) =
                    Finset.univ.filter (fun l : Fin s => ¬ l.val ≤ i.val) := by
                  ext l; simp [not_le]
                rw [hgt_eq]; simp only [Finset.card_univ, Fintype.card_fin] at htot; omega
              exact_mod_cast hcard
            have hswap2 :
                (∑ l : Fin s, ∑ j : Fin s, if l.val ≤ j.val then d j else 0) =
                ∑ j : Fin s, ((j.val + 1 : ℕ) : ℚ) * d j := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              congr 1
              have hle_card : (Finset.univ.filter (fun l : Fin s => l.val ≤ j.val)).card = j.val + 1 := by
                have hbij : Finset.univ.filter (fun l : Fin s => l.val ≤ j.val) =
                    (Finset.range (j.val + 1)).attach.image
                      (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
                  ext l
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                    Finset.mem_attach, Subtype.exists]
                  constructor
                  · intro hle; exact ⟨l.val, Finset.mem_range.mpr (by omega), Fin.ext rfl⟩
                  · rintro ⟨a, ha, rfl⟩; have := Finset.mem_range.mp ha; dsimp only; omega
                rw [hbij, Finset.card_image_of_injective]
                · simp
                · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
              exact_mod_cast hle_card
            rw [hswap1, hswap2, Finset.mul_sum]
            have hcombine :
                (∑ l : Fin s, (l.val : ℚ) * d l) +
                (∑ i : Fin s, ((s - 1 - i.val : ℕ) : ℚ) * (2 * d i)) +
                (∑ j : Fin s, ((j.val + 1 : ℕ) : ℚ) * d j) =
                ∑ j : Fin s, (2 * (s : ℚ) - 1) * d j := by
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl (fun j _ => ?_)
              have hjlt : j.val ≤ s - 1 := by omega
              rw [Nat.cast_sub hjlt, Nat.cast_sub hs, Nat.cast_add, Nat.cast_one]
              ring
            linarith
  have hdiv : (∑ l : Fin s, α l) ≤ f + (2 - 1 / (s : ℚ)) * (∑ j : Fin s, d j) := by
    have hs_ne : (s : ℚ) ≠ 0 := ne_of_gt hs_pos
    have hmul : (s : ℚ) * (∑ l : Fin s, α l) ≤
        (s : ℚ) * (f + (2 - 1 / (s : ℚ)) * (∑ j : Fin s, d j)) := by
      have hrhs : (s : ℚ) * (f + (2 - 1 / (s : ℚ)) * (∑ j : Fin s, d j)) =
          (s : ℚ) * f + (2 * (s : ℚ) - 1) * (∑ j : Fin s, d j) := by
        field_simp [hs_ne]
      linarith
    exact le_of_mul_le_mul_left hmul hs_pos
  have hsd_nn : 0 ≤ ∑ j : Fin s, d j := Finset.sum_nonneg (fun j _ => hd j)
  have hinv_pos : (0 : ℚ) < 1 / (s : ℚ) := div_pos zero_lt_one hs_pos
  exact ⟨hsum, hdiv, by nlinarith⟩

/-- `{1, 3}` bipartite Set-Cover-to-`k`-Median instance (`Jain–Mahdian–Saberi '02`,
`doi:10.1145/509907.510012`): `m` sets as facilities, `n` universe elements as unit-demand clients,
distance `1` if element `j ∈ sets i` and `3` otherwise. -/
def setCoverKMedianInst {m n : ℕ} (sets : Fin m → Finset (Fin n)) : KMedianInstance m n where
  w := fun _ => 1
  w_nonneg := fun _ => by norm_num
  d := fun i j => if j ∈ sets i then 1 else 3
  d_nonneg := fun i j => by split_ifs <;> norm_num

/-- Every `{1, 3}` bipartite Set-Cover-to-`k`-Median instance unconditionally satisfies
`IsThreeHopMetric`. -/
theorem setCoverKMedianInst_isThreeHopMetric {m n : ℕ} (sets : Fin m → Finset (Fin n)) :
    IsThreeHopMetric (setCoverKMedianInst sets) := by
  intro i₀ i' j j'
  unfold setCoverKMedianInst
  dsimp only
  split_ifs <;> norm_num

/-- Number of universe elements left uncovered by a chosen subcollection `I : Finset (Fin m)`. -/
def setCoverUncovered {m n : ℕ} (sets : Fin m → Finset (Fin n)) (I : Finset (Fin m)) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => ∀ i ∈ I, j ∉ sets i)).card

/-- **`Jain–Mahdian–Saberi '02` `{1, 3}` Bipartite Set-Cover-to-`k`-Median Reduction & `1 + 2 / e`
Threshold (`jms02_set_cover_bipartite_kmedian_threshold`, `doi:10.1145/509907.510012`):**
For any Set-Cover family `sets : Fin m → Finset (Fin n)` (`n ≥ 1`):
1. Exact cost-coverage identity: for every nonempty `I`,
   `kMedianCost (setCoverKMedianInst sets) I hI = n + 2 · setCoverUncovered sets I`;
2. YES-case exact cost: if `I*` covers the full universe (`setCoverUncovered sets I* = 0`), then
   `kMedianCost (setCoverKMedianInst sets) I* hI* = n`;
3. Sub-`1 + 2 / e` threshold breach: any `k`-median solution `I` achieving ratio
   `α < 1 + 2 e^{-1}` against `OPT = n` leaves uncovered fraction strictly below `e^{-1}`:
   `(setCoverUncovered sets I : ℝ) / n ≤ (α - 1) / 2 < Real.exp (-1)`. -/
theorem jms02_set_cover_bipartite_kmedian_threshold {m n : ℕ} (hn : 1 ≤ n)
    (sets : Fin m → Finset (Fin n)) :
    IsThreeHopMetric (setCoverKMedianInst sets) ∧
    (∀ (I : Finset (Fin m)) (hI : I.Nonempty),
      kMedianCost (setCoverKMedianInst sets) I hI =
        (n : ℚ) + 2 * (setCoverUncovered sets I : ℚ)) ∧
    (∀ (Istar : Finset (Fin m)) (hIstar : Istar.Nonempty),
      setCoverUncovered sets Istar = 0 →
      kMedianCost (setCoverKMedianInst sets) Istar hIstar = (n : ℚ)) ∧
    (∀ {α : ℝ}, α < 1 + 2 * Real.exp (-1) →
      ∀ (I : Finset (Fin m)) (hI : I.Nonempty),
        (kMedianCost (setCoverKMedianInst sets) I hI : ℝ) ≤ α * (n : ℝ) →
        (setCoverUncovered sets I : ℝ) / (n : ℝ) ≤ (α - 1) / 2 ∧
        (setCoverUncovered sets I : ℝ) / (n : ℝ) < Real.exp (-1)) := by
  have hid : ∀ (I : Finset (Fin m)) (hI : I.Nonempty),
      kMedianCost (setCoverKMedianInst sets) I hI =
        (n : ℚ) + 2 * (setCoverUncovered sets I : ℚ) := by
    intro I hI
    unfold kMedianCost
    have hpt : ∀ j : Fin n,
        (setCoverKMedianInst sets).w j * clientMinDist (setCoverKMedianInst sets) I hI j =
          1 + if (∀ i ∈ I, j ∉ sets i) then (2 : ℚ) else 0 := by
      intro j
      change 1 * clientMinDist (setCoverKMedianInst sets) I hI j =
        1 + if (∀ i ∈ I, j ∉ sets i) then (2 : ℚ) else 0
      rw [one_mul]
      by_cases hunc : ∀ i ∈ I, j ∉ sets i
      · rw [ite_eq_left_iff.mpr (fun h => absurd hunc h)]
        have h3 : clientMinDist (setCoverKMedianInst sets) I hI j = 3 := by
          unfold clientMinDist setCoverKMedianInst
          dsimp only
          apply le_antisymm
          · have ⟨i₀, hi₀⟩ := hI
            calc
              I.inf' hI _ ≤ (if j ∈ sets i₀ then (1 : ℚ) else 3) := Finset.inf'_le _ hi₀
              _ = 3 := by simp [hunc i₀ hi₀]
          · exact (Finset.le_inf'_iff hI _).mpr (fun i hi => by simp [hunc i hi])
        linarith
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hunc), add_zero]
        push Not at hunc
        obtain ⟨i₀, hi₀I, hi₀j⟩ := hunc
        unfold clientMinDist setCoverKMedianInst
        dsimp only
        apply le_antisymm
        · calc
            I.inf' hI _ ≤ (if j ∈ sets i₀ then (1 : ℚ) else 3) := Finset.inf'_le _ hi₀I
            _ = 1 := by simp [hi₀j]
        · exact (Finset.le_inf'_iff hI _).mpr (fun i _ => by split_ifs <;> norm_num)
    rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    have hsum_u : (∑ j : Fin n, if (∀ i ∈ I, j ∉ sets i) then (2 : ℚ) else 0) =
        2 * (setCoverUncovered sets I : ℚ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      unfold setCoverUncovered
      ring
    rw [hsum_u]
    simp
  refine ⟨setCoverKMedianInst_isThreeHopMetric sets, hid, ?_, ?_⟩
  · intro Istar hIstar h0
    rw [hid Istar hIstar, h0]
    simp
  · intro α hα I hI happrox
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hidR : (kMedianCost (setCoverKMedianInst sets) I hI : ℝ) =
        (n : ℝ) + 2 * (setCoverUncovered sets I : ℝ) := by
      rw [hid I hI]; push_cast; ring
    rw [hidR] at happrox
    have h1 : (setCoverUncovered sets I : ℝ) / (n : ℝ) ≤ (α - 1) / 2 := by
      rw [div_le_iff₀ hn_pos]
      linarith
    exact ⟨h1, by linarith⟩

end PNP.JainVazirani01KMedianBiPointCore
