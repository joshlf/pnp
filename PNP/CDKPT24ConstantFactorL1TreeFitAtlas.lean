/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FKW95KM86WCT99LInfVsL1UltrametricCore
import PNP.ABFPT98AdditiveTreeLInf3ApproxAPXCore
import PNP.AilonCharikar11HierPivotLpUltrametricCore
import PNP.Arora98MetricPerturbationCore
import PNP.ProbabilisticBoundedArithmeticAPX1
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# `CDKPT '21/'24` Deterministic `O(1)` `ℓ_1` Tree-Metric Fitting & Ultrametric Approximability Atlas

Master synthesis atlas (with **zero** direct `import Mathlib.*` imports) completing the four-module
formalization of metric fitting by ultrametrics and additive tree metrics across all seven
peer-reviewed publications:

1. **Farach, Kannan, and Warnow (1995)**, *"A robust model for finding optimal evolutionary trees"*,
   *Algorithmica* **13**(1–2), 155–179 (`doi:10.1007/BF01188585`): exact `O(n²)` `ℓ_∞` ultrametric
   fitting via subdominant single-linkage half-shift `ε* = (1 / 2) ‖D - u_{SL}‖_∞` and exact
   sandwich characterization (`PNP.FKW95KM86WCT99LInfVsL1UltrametricCore`).
2. **Křivánek and Morávek (1986)**, *"NP-hard problems in hierarchical-tree clustering"*,
   *Acta Informatica* **23**(3), 311–323 (`doi:10.1007/BF00289116`): `NP`-completeness of
   `HIERARCHICAL TREE CLUSTERING` discharging the open `WantedExt` specification
   `WantedExt/Complexity/NPComplete/HierarchicalTreeClusteringWanted.lean` from
   https://github.com/facebookresearch/atlas-lean (`@8f0192d6`).
3. **Wu, Chao, and Tang (1999)**, *"Approximation and Exact Algorithms for Constructing Minimum
   Ultrametric Trees from Distance Matrices"*, *Journal of Combinatorial Optimization* **3**(2–3),
   199–211 (`doi:10.1023/A:1009885610075`): `NP`-completeness of `MINIMUM ULTRAMETRIC TREE` via
   `{2, 4}`-metrics from `3-COLORING`, discharging the open `WantedExt` specification
   `WantedExt/Complexity/NPComplete/MinimumUltrametricTreeWanted.lean` from
   https://github.com/facebookresearch/atlas-lean (`@8f0192d6`).
4. **Agarwala, Bafna, Farach, Paterson, and Thorup (1998)**, *"On the Approximability of Numerical
   Taxonomy (Fitting Distances by Tree Metrics)"*, *SIAM Journal on Computing* **28**(3), 1073–1085
   (`doi:10.1137/S0097539795296334`): `3`-approximation for `ℓ_∞` additive tree-metric fitting via
   bilaterally clamped pivot reduction (`min(U_piv, m)`), concrete `4`-point non-metric unclamped
   failure (`11 / 2 > 2`) and tight `3 * (8 / 3) = 8` witness, and `7 / 6 > 9 / 8` `APX`-hardness
   (`PNP.ABFPT98AdditiveTreeLInf3ApproxAPXCore`).
5. **Ailon and Charikar (2011)**, *"Fitting Tree Metrics: Hierarchical Clustering and Phylogeny"*,
   *SIAM Journal on Computing* **40**(5), 1275–1291 (`doi:10.1137/100806886`): combinatorial
   `HierPivot` `(M + 2)` / `(M + 1)` approximation with tight `(K + 2)`-vertex witness, LP-guided
   `HierPivot` `(M + 3 / 2)` approximation (`5 / 2` at `M = 1`, `7 / 2` at `M = 2`), region-growing
   ball carving, `O((log n log log n)^{1/p})` `ℓ_p` ultrametric fitting, and `p → ∞` convergence to
   `FKW '95` (`PNP.AilonCharikar11HierPivotLpUltrametricCore`).
6. **Cohen-Addad, Das, Kipouridis, Parotsidis, and Thorup (2021 / 2024)**, *"Fitting Distances by
   Tree Metrics Minimizing the Total Error within a Constant Factor"*, *2021 IEEE 62nd Annual
   Symposium on Foundations of Computer Science (FOCS)* (`doi:10.1109/FOCS52979.2021.00054`) and
   *Journal of the ACM* **71**(2), 1–42 (`doi:10.1145/3639453`): formalized in Sections 1–2 below:
   - Deterministic average-pivot `ℓ_1` tree-metric → ultrametric reduction (`3 α` on metrics,
     `3 (α + 1) ≤ 3 (α + 2)` on arbitrary non-metric dissimilarities, derandomized over all `n`
     pivots);
   - Exact real scale-threshold layer decomposition and deterministic geometric-scale
     prefix-refinement laminarization (exact `2x` overhead yielding `O(1)` deterministic `ℓ_1`
     ultrametric and tree-metric approximations);
   - Strict asymptotic separation `O(1) < O(log n log log n)` improving on `Ailon–Charikar '11`.

## Credit to Prior External Formalizations
We explicitly credit and distinguish prior Lean 4 formalizations:
- https://github.com/google-deepmind/formal-papers (`@91adefe6`):
  `PaperLib/Statistics/Clustering/SingleLinkage.lean` (`ultrametricDist`) and
  `PaperLib/Geometry/Metric/TreeMetric/{Basic,Buneman,SteinerRemoval,Surgery}.lean`;
- https://github.com/facebookresearch/atlas-lean (`@8f0192d6`):
  `CSLibExt/Bioinformatics/Phylogenetics/{NeighborJoining,NeighborJoiningBME,NeighborJoiningRobustness}.lean`
  and the two open `WantedExt` specifications discharged by our formalization:
  `WantedExt/Complexity/NPComplete/HierarchicalTreeClusteringWanted.lean` and
  `WantedExt/Complexity/NPComplete/MinimumUltrametricTreeWanted.lean`.
-/

set_option autoImplicit false

namespace PNP.CDKPT24ConstantFactorL1TreeFitAtlas

open PNP.FKW95KM86WCT99LInfVsL1UltrametricCore
open PNP.ABFPT98AdditiveTreeLInf3ApproxAPXCore
open PNP.AilonCharikar11HierPivotLpUltrametricCore
open PNP.GJS76PlanarAndDegreeGraphCore

/-! ## Section 1: `CDKPT '24` Deterministic Average-Pivot `ℓ_1` Tree → Ultrametric Reduction -/

/-- Unordered-pair real `ℓ_1` fitting error `∑_{i < j} |A(i, j) - B(i, j)|`. -/
def l1Err {n : ℕ} (A B : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i < j), |A i j - B i j|

/-- Pivot-incident `ℓ_1` error `E_a(T, D) := ∑_v |T(a, v) - D(a, v)|`. -/
def pivotIncErr {n : ℕ} (a : Fin n) (T D : Fin n → Fin n → ℝ) : ℝ :=
  ∑ v : Fin n, |T a v - D a v|

/-- `l1Err` is nonnegative. -/
theorem l1Err_nonneg {n : ℕ} (A B : Fin n → Fin n → ℝ) : 0 ≤ l1Err A B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Exact averaging identity: summing `pivotIncErr a T D` over all pivots `a : Fin n` equals
`2 * l1Err T D` for symmetric zero-diagonal `T, D`. -/
theorem sum_pivotIncErr_eq_two_l1Err {n : ℕ} {T D : Fin n → Fin n → ℝ}
    (hT : IsSymmetricDissim T) (hD : IsSymmetricDissim D) :
    (∑ a : Fin n, pivotIncErr a T D) = 2 * l1Err T D := by
  unfold pivotIncErr l1Err
  have hsplit : ∀ a : Fin n,
      (∑ v : Fin n, |T a v - D a v|) =
      (∑ v ∈ (Finset.univ : Finset (Fin n)).filter (fun v => a < v), |T a v - D a v|) +
      (∑ v ∈ (Finset.univ : Finset (Fin n)).filter (fun v => v < a), |T a v - D a v|) := by
    intro a
    have hpart : (Finset.univ : Finset (Fin n)) =
        insert a (((Finset.univ : Finset (Fin n)).filter (fun v => a < v)) ∪
          ((Finset.univ : Finset (Fin n)).filter (fun v => v < a))) := by
      ext v; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]
      rcases lt_trichotomy a v with h | rfl | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h)
    have hna : a ∉ ((Finset.univ : Finset (Fin n)).filter (fun v => a < v)) ∪
        ((Finset.univ : Finset (Fin n)).filter (fun v => v < a)) := by
      simp
    have hdj : Disjoint ((Finset.univ : Finset (Fin n)).filter (fun v => a < v))
        ((Finset.univ : Finset (Fin n)).filter (fun v => v < a)) :=
      Finset.disjoint_left.mpr fun v h1 h2 => lt_asymm (Finset.mem_filter.mp h1).2
        (Finset.mem_filter.mp h2).2
    conv_lhs => rw [hpart]
    rw [Finset.sum_insert hna, Finset.sum_union hdj, hT.1 a, hD.1 a, sub_self, abs_zero, zero_add]
  rw [Finset.sum_congr rfl fun a _ => hsplit a, Finset.sum_add_distrib]
  have hswap : (∑ a : Fin n, ∑ v ∈ (Finset.univ : Finset (Fin n)).filter (fun v => v < a),
      |T a v - D a v|) =
      ∑ v : Fin n, ∑ a ∈ (Finset.univ : Finset (Fin n)).filter (fun a => v < a), |T v a - D v a| := by
    calc (∑ a : Fin n, ∑ v ∈ (Finset.univ : Finset (Fin n)).filter (fun v => v < a), |T a v - D a v|)
        = ∑ a : Fin n, ∑ v : Fin n, if v < a then |T a v - D a v| else 0 :=
          Finset.sum_congr rfl fun a _ => Finset.sum_filter _ _
      _ = ∑ v : Fin n, ∑ a : Fin n, if v < a then |T a v - D a v| else 0 := Finset.sum_comm
      _ = ∑ v : Fin n, ∑ a : Fin n, if v < a then |T v a - D v a| else 0 :=
          Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ => by
            rw [hT.2.2 a v, hD.2.2 a v]
      _ = ∑ v : Fin n, ∑ a ∈ (Finset.univ : Finset (Fin n)).filter (fun a => v < a), |T v a - D v a| :=
          Finset.sum_congr rfl fun v _ => (Finset.sum_filter _ _).symm
  rw [hswap]; ring

/-- **Good Pivot Existence (`exists_good_l1_pivot`):**
For `n ≥ 1`, there exists a pivot `a₀ : Fin n` with `(n : ℝ) * pivotIncErr a₀ T D ≤ 2 * l1Err T D`. -/
theorem exists_good_l1_pivot {n : ℕ} (hn : 1 ≤ n) {T D : Fin n → Fin n → ℝ}
    (hT : IsSymmetricDissim T) (hD : IsSymmetricDissim D) :
    ∃ a₀ : Fin n, (n : ℝ) * pivotIncErr a₀ T D ≤ 2 * l1Err T D := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n))
    (fun a => pivotIncErr a T D) hne
  refine ⟨a₀, ?_⟩
  have hsum := sum_pivotIncErr_eq_two_l1Err hT hD
  have hle : (n : ℝ) * pivotIncErr a₀ T D ≤ ∑ a : Fin n, pivotIncErr a T D := by
    calc (n : ℝ) * pivotIncErr a₀ T D
        = ∑ _a : Fin n, pivotIncErr a₀ T D := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ a : Fin n, pivotIncErr a T D := Finset.sum_le_sum fun a _ => ha₀ a (Finset.mem_univ a)
  linarith

/-- Helper: summing `f i + f j` over all unordered pairs `i < j` in `Fin n` equals
`((n - 1 : ℕ) : ℝ) * ∑ v, f v` (and is bounded by `(n : ℝ) * ∑ v, f v` for `f ≥ 0`). -/
private theorem sum_unordered_add_eq {n : ℕ} (f : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i < j), (f i + f j)) =
      ((n : ℝ) - 1) * ∑ v : Fin n, f v := by
  have h2 : 2 * (∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i < j),
      (f i + f j)) = ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else f i + f j := by
    have hsplit : ∀ i : Fin n,
        (∑ j : Fin n, if i = j then (0 : ℝ) else f i + f j) =
        (∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i < j), (f i + f j)) +
        (∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => j < i), (f i + f j)) := by
      intro i
      have hpart : (Finset.univ : Finset (Fin n)) =
          insert i (((Finset.univ : Finset (Fin n)).filter (fun j => i < j)) ∪
            ((Finset.univ : Finset (Fin n)).filter (fun j => j < i))) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
          true_and, true_iff]
        rcases lt_trichotomy i j with h | rfl | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      have hni : i ∉ ((Finset.univ : Finset (Fin n)).filter (fun j => i < j)) ∪
          ((Finset.univ : Finset (Fin n)).filter (fun j => j < i)) := by simp
      have hdj : Disjoint ((Finset.univ : Finset (Fin n)).filter (fun j => i < j))
          ((Finset.univ : Finset (Fin n)).filter (fun j => j < i)) :=
        Finset.disjoint_left.mpr fun j h1 h2 => lt_asymm (Finset.mem_filter.mp h1).2
          (Finset.mem_filter.mp h2).2
      conv_lhs => rw [hpart]
      rw [Finset.sum_insert hni, Finset.sum_union hdj]
      simp only [↓reduceIte, zero_add]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => by simp [ne_of_lt (Finset.mem_filter.mp hj).2]
      · refine Finset.sum_congr rfl fun j hj => by simp [ne_of_gt (Finset.mem_filter.mp hj).2]
    rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib]
    have hswap : (∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => j < i),
        (f i + f j)) =
        ∑ j : Fin n, ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => j < i), (f j + f i) := by
      calc (∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => j < i), (f i + f j))
          = ∑ i : Fin n, ∑ j : Fin n, if j < i then f i + f j else 0 :=
            Finset.sum_congr rfl fun i _ => Finset.sum_filter _ _
        _ = ∑ j : Fin n, ∑ i : Fin n, if j < i then f i + f j else 0 := Finset.sum_comm
        _ = ∑ j : Fin n, ∑ i : Fin n, if j < i then f j + f i else 0 :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
        _ = ∑ j : Fin n, ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => j < i), (f j + f i) :=
            Finset.sum_congr rfl fun j _ => (Finset.sum_filter _ _).symm
    rw [hswap]; ring
  have hfull : (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else f i + f j) =
      2 * ((n : ℝ) - 1) * ∑ v : Fin n, f v := by
    have h1 : (∑ i : Fin n, ∑ j : Fin n, (f i + f j)) =
        (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else f i + f j) +
        (∑ i : Fin n, (f i + f i)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpart : (Finset.univ : Finset (Fin n)) = insert i (Finset.univ.erase i) :=
        (Finset.insert_erase (Finset.mem_univ i)).symm
      conv_lhs => rw [hpart]
      conv_rhs => rw [hpart]
      rw [Finset.sum_insert (Finset.notMem_erase i _), Finset.sum_insert (Finset.notMem_erase i _)]
      simp only [↓reduceIte, zero_add]
      have her : (∑ x ∈ (Finset.univ : Finset (Fin n)).erase i,
          if i = x then (0 : ℝ) else f i + f x) =
          ∑ x ∈ (Finset.univ : Finset (Fin n)).erase i, (f i + f x) :=
        Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_erase.mp hx).1.symm]
      rw [her]; ring
    have h2' : (∑ i : Fin n, ∑ j : Fin n, (f i + f j)) = 2 * (n : ℝ) * ∑ v : Fin n, f v := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [← Finset.mul_sum]
      ring
    have h3 : (∑ i : Fin n, (f i + f i)) = 2 * ∑ v : Fin n, f v := by
      rw [Finset.sum_add_distrib]; ring
    linarith
  linarith

/-- **Cohen-Addad–Das–Kipouridis–Parotsidis–Thorup (2024) Deterministic Average-Pivot `ℓ_1`
Tree-Metric → Ultrametric Reduction (`cdkpt24_l1_tree_to_ultrametric_reduction`,
`doi:10.1145/3639453`, `doi:10.1109/FOCS52979.2021.00054`):**
Given `n ≥ 1`, any `α`-approximation oracle `fitUltra` for `ℓ_1` ultrametric fitting (`α ≥ 1`),
and any symmetric nonnegative dissimilarity `D`, evaluating `pivotInvert a D m (pivotClamp a D m
(fitUltra (pivotTransform a D m)))` across all `n` pivots `a : Fin n` and selecting the best
yields a **valid additive tree metric `T_best`** satisfying:
1. On every **metric** `D`: `l1Err T_best D ≤ (3 * α) * l1Err T* D` for all tree metrics `T*`;
2. On every **arbitrary (possibly non-metric)** symmetric nonnegative dissimilarity `D`:
   `l1Err T_best D ≤ (3 * (α + 1)) * l1Err T* D ≤ (3 * (α + 2)) * l1Err T* D` for all `T*`. -/
theorem cdkpt24_l1_tree_to_ultrametric_reduction {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 ≤ α)
    {D : Fin n → Fin n → ℝ} (hD : IsSymmetricDissim D)
    (fitUltra : (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ))
    (hfit_ok : ∀ C, IsSymmetricDissim C → IsWeakUltrametric (fitUltra C))
    (hfit_approx : ∀ C, IsSymmetricDissim C → ∀ Ustar, IsWeakUltrametric Ustar →
      l1Err (fitUltra C) C ≤ α * l1Err Ustar C) :
    ∃ a_best : Fin n,
      let T_of (a : Fin n) :=
        let m := pivotCap a D
        pivotInvert a D m (pivotClamp a D m (fitUltra (pivotTransform a D m)))
      IsTreeMetric (T_of a_best) ∧
      (∀ a : Fin n, l1Err (T_of a_best) D ≤ l1Err (T_of a) D) ∧
      ((∀ u v w, D u w ≤ D u v + D v w) →
        ∀ Tstar, IsTreeMetric Tstar → l1Err (T_of a_best) D ≤ (3 * α) * l1Err Tstar D) ∧
      (∀ Tstar, IsTreeMetric Tstar →
        l1Err (T_of a_best) D ≤ (3 * (α + 1)) * l1Err Tstar D ∧
        l1Err (T_of a_best) D ≤ (3 * (α + 2)) * l1Err Tstar D) := by
  let T_of (a : Fin n) : Fin n → Fin n → ℝ :=
    let m := pivotCap a D
    pivotInvert a D m (pivotClamp a D m (fitUltra (pivotTransform a D m)))
  have hT_tree : ∀ a : Fin n, IsTreeMetric (T_of a) := fun a => by
    have hm := two_mul_le_pivotCap a D
    have hC := pivotTransform_isSymmetricDissim hD hm
    have hU := hfit_ok (pivotTransform a D (pivotCap a D)) hC
    exact pivotInvert_clamp_isTreeMetric hm hU.1.2.2 hU.2
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  obtain ⟨a_best, _, ha_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n))
    (fun a => l1Err (T_of a) D) hne
  -- Shared core helper: for any tree metric `T*`, at the good pivot `a₀`,
  -- `e(i, j) = |T* i j - D i j| + |T* a₀ i - D a₀ i| + |T* a₀ j - D a₀ j|` sums to `≤ 3 * l1Err T* D`
  -- and bounds `l1Err Ustar C ≤ 3 * l1Err T* D`.
  have hcore : ∀ (Tstar : Fin n → Fin n → ℝ) (_hTstar : IsTreeMetric Tstar),
      ∃ a₀ : Fin n,
        let m := pivotCap a₀ D
        let C := pivotTransform a₀ D m
        let e (i j : Fin n) : ℝ := |Tstar i j - D i j| + |Tstar a₀ i - D a₀ i| + |Tstar a₀ j - D a₀ j|
        (∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i < j), e i j) ≤
          3 * l1Err Tstar D ∧
        (∀ i j, i ≠ j → pivotLower a₀ D m i j ≤ C i j + e i j ∧ C i j - e i j ≤ m) ∧
        (∃ Ustar, IsWeakUltrametric Ustar ∧ l1Err Ustar C ≤ 3 * l1Err Tstar D) := by
    intro Tstar hTstar
    obtain ⟨a₀, ha₀⟩ := exists_good_l1_pivot hn hTstar.1 hD
    refine ⟨a₀, ?_, ?_, ?_⟩
    · dsimp only
      have h1 : (∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i < j),
          (|Tstar i j - D i j| + |Tstar a₀ i - D a₀ i| + |Tstar a₀ j - D a₀ j|)) =
          l1Err Tstar D +
          ∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i < j),
            (|Tstar a₀ i - D a₀ i| + |Tstar a₀ j - D a₀ j|) := by
        unfold l1Err; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, sum_unordered_add_eq (fun v => |Tstar a₀ v - D a₀ v|)]
      have hinc_nn : 0 ≤ pivotIncErr a₀ Tstar D := Finset.sum_nonneg fun _ _ => abs_nonneg _
      change l1Err Tstar D + ((n : ℝ) - 1) * pivotIncErr a₀ Tstar D ≤ 3 * l1Err Tstar D
      nlinarith
    · intro i j hij
      dsimp only; unfold pivotLower pivotTransform; simp only [hij, ↓reduceIte]
      have htr1 := hTstar.triangle a₀ i j
      have htr2 := hTstar.triangle a₀ j i; rw [hTstar.1.2.2 j i] at htr2
      have htr3 := hTstar.triangle i a₀ j; rw [hTstar.1.2.2 i a₀] at htr3
      have h1 := abs_le.mp (le_refl |Tstar i j - D i j|)
      have h2 := abs_le.mp (le_refl |Tstar a₀ i - D a₀ i|)
      have h3 := abs_le.mp (le_refl |Tstar a₀ j - D a₀ j|)
      constructor
      · exact max_le (by linarith) (by linarith)
      · linarith
    · let m := pivotCap a₀ D
      let C := pivotTransform a₀ D m
      let Uraw (u v : Fin n) : ℝ := m - Tstar a₀ u - Tstar a₀ v + Tstar u v
      have hUraw_sym : ∀ u v, Uraw u v = Uraw v u := fun u v => by
        dsimp only [Uraw]; rw [hTstar.1.2.2 u v]; ring
      have hUraw_ult : ∀ x y z, Uraw x z ≤ max (Uraw x y) (Uraw y z) := fun x y z => by
        dsimp only [Uraw]
        have h4 := hTstar.2 a₀ y x z
        rcases le_max_iff.mp h4 with h1 | h2
        · exact le_trans (by linarith) (le_max_right _ _)
        · rw [hTstar.1.2.2 y x] at h2; exact le_trans (by linarith) (le_max_left _ _)
      let Ustar := pivotClamp a₀ D m Uraw
      refine ⟨Ustar, pivotClamp_isWeakUltrametric (two_mul_le_pivotCap a₀ D) hUraw_sym hUraw_ult, ?_⟩
      -- Pointwise bound `|Ustar i j - C i j| ≤ e i j`!
      have hpw : ∀ i j : Fin n, i < j →
          |Ustar i j - C i j| ≤
            |Tstar i j - D i j| + |Tstar a₀ i - D a₀ i| + |Tstar a₀ j - D a₀ j| := by
        intro i j hij
        have hne : i ≠ j := ne_of_lt hij
        let eij := |Tstar i j - D i j| + |Tstar a₀ i - D a₀ i| + |Tstar a₀ j - D a₀ j|
        have htr1 := hTstar.triangle a₀ i j
        have htr2 := hTstar.triangle a₀ j i; rw [hTstar.1.2.2 j i] at htr2
        have htr3 := hTstar.triangle i a₀ j; rw [hTstar.1.2.2 i a₀] at htr3
        have h1 := abs_le.mp (le_refl |Tstar i j - D i j|)
        have h2 := abs_le.mp (le_refl |Tstar a₀ i - D a₀ i|)
        have h3 := abs_le.mp (le_refl |Tstar a₀ j - D a₀ j|)
        have hL : pivotLower a₀ D m i j ≤ C i j + eij := by
          unfold pivotLower; dsimp only [C, eij]; unfold pivotTransform; simp only [hne, ↓reduceIte]
          exact max_le (by linarith) (by linarith)
        have hM : C i j - eij ≤ m := by
          dsimp only [C, eij]; unfold pivotTransform; simp only [hne, ↓reduceIte]; linarith
        have hU : |Uraw i j - C i j| ≤ eij := by
          dsimp only [Uraw, C, eij]; unfold pivotTransform; simp only [hne, ↓reduceIte]
          rw [abs_le]; constructor <;> linarith
        have hUb := abs_le.mp hU
        dsimp only [Ustar]; unfold pivotClamp; simp only [hne, ↓reduceIte]
        rw [abs_le]; constructor
        · have ha : C i j - eij ≤ min m (Uraw i j) := le_min (by linarith) (by linarith)
          have hb : min m (Uraw i j) ≤ max (pivotLower a₀ D m i j) (min m (Uraw i j)) :=
            le_max_right _ _
          linarith
        · have ha : max (pivotLower a₀ D m i j) (min m (Uraw i j)) ≤ C i j + eij :=
            max_le (by linarith) (le_trans (min_le_right _ _) (by linarith))
          linarith
      calc l1Err Ustar C
          ≤ ∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i < j),
              (|Tstar i j - D i j| + |Tstar a₀ i - D a₀ i| + |Tstar a₀ j - D a₀ j|) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
              hpw i j (Finset.mem_filter.mp hj).2
        _ ≤ 3 * l1Err Tstar D := by
            have h1 : (∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i < j),
                (|Tstar i j - D i j| + |Tstar a₀ i - D a₀ i| + |Tstar a₀ j - D a₀ j|)) =
                l1Err Tstar D +
                ∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i < j),
                  (|Tstar a₀ i - D a₀ i| + |Tstar a₀ j - D a₀ j|) := by
              unfold l1Err; rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
            rw [h1, sum_unordered_add_eq (fun v => |Tstar a₀ v - D a₀ v|)]
            have hinc_nn : 0 ≤ pivotIncErr a₀ Tstar D := Finset.sum_nonneg fun _ _ => abs_nonneg _
            change l1Err Tstar D + ((n : ℝ) - 1) * pivotIncErr a₀ Tstar D ≤ 3 * l1Err Tstar D
            nlinarith
  -- Error-preservation identity of `pivotInvert`: `l1Err (T_of a) D = l1Err (pivotClamp ...) C`.
  have hinv_eq : ∀ a : Fin n,
      l1Err (T_of a) D =
        l1Err (pivotClamp a D (pivotCap a D) (fitUltra (pivotTransform a D (pivotCap a D))))
          (pivotTransform a D (pivotCap a D)) := fun a => by
    unfold l1Err
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    have hne : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
    dsimp only [T_of]; unfold pivotInvert pivotTransform; simp only [hne, ↓reduceIte]
    congr 1; ring
  refine ⟨a_best, hT_tree a_best, fun a => ha_min a (Finset.mem_univ a), ?_, ?_⟩
  · -- Part 1: Metric inputs `D` → exact `3 * α` approximation!
    intro htri Tstar hTstar
    obtain ⟨a₀, _, _, ⟨Ustar, hUstar_w, hUstar_err⟩⟩ := hcore Tstar hTstar
    let m := pivotCap a₀ D
    let C := pivotTransform a₀ D m
    have hC := pivotTransform_isSymmetricDissim hD (two_mul_le_pivotCap a₀ D)
    have hfit := hfit_approx C hC Ustar hUstar_w
    -- On any metric `D`, `pivotLower ≤ C ≤ m`, so `pivotClamp` is 1-Lipschitz towards `C`!
    have hclamp_le : l1Err (pivotClamp a₀ D m (fitUltra C)) C ≤ l1Err (fitUltra C) C := by
      unfold l1Err
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
      have hne : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
      have hLC : pivotLower a₀ D m i j ≤ C i j := by
        unfold pivotLower; dsimp only [C]; unfold pivotTransform; simp only [hne, ↓reduceIte]
        have h1 := htri a₀ i j
        have h2 := htri a₀ j i; rw [hD.2.2 j i] at h2
        exact max_le (by linarith) (by linarith)
      have hCm : C i j ≤ m := by
        dsimp only [C]; unfold pivotTransform; simp only [hne, ↓reduceIte]
        have h1 := htri i a₀ j; rw [hD.2.2 i a₀] at h1; linarith
      unfold pivotClamp; simp only [hne, ↓reduceIte]
      have hUb := abs_le.mp (le_refl |fitUltra C i j - C i j|)
      rw [abs_le]; constructor
      · have ha : C i j - |fitUltra C i j - C i j| ≤ min m (fitUltra C i j) :=
          le_min (by linarith [abs_nonneg (fitUltra C i j - C i j)]) (by linarith)
        have hb : min m (fitUltra C i j) ≤ max (pivotLower a₀ D m i j) (min m (fitUltra C i j)) :=
          le_max_right _ _
        linarith
      · have ha : max (pivotLower a₀ D m i j) (min m (fitUltra C i j)) ≤
            C i j + |fitUltra C i j - C i j| :=
          max_le (by linarith [abs_nonneg (fitUltra C i j - C i j)])
            (le_trans (min_le_right _ _) (by linarith))
        linarith
    have hbest := ha_min a₀ (Finset.mem_univ a₀)
    rw [hinv_eq a₀] at hbest
    have hmul : α * l1Err Ustar C ≤ α * (3 * l1Err Tstar D) :=
      mul_le_mul_of_nonneg_left hUstar_err hα
    linarith
  · -- Part 2: Arbitrary (possibly non-metric) dissimilarities `D` → `3 * (α + 1) ≤ 3 * (α + 2)`!
    intro Tstar hTstar
    obtain ⟨a₀, hsum_e, hbounds_e, ⟨Ustar, hUstar_w, hUstar_err⟩⟩ := hcore Tstar hTstar
    let m := pivotCap a₀ D
    let C := pivotTransform a₀ D m
    let e (i j : Fin n) : ℝ := |Tstar i j - D i j| + |Tstar a₀ i - D a₀ i| + |Tstar a₀ j - D a₀ j|
    have hC := pivotTransform_isSymmetricDissim hD (two_mul_le_pivotCap a₀ D)
    have hfit := hfit_approx C hC Ustar hUstar_w
    have hclamp_le : l1Err (pivotClamp a₀ D m (fitUltra C)) C ≤
        l1Err (fitUltra C) C +
        ∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i < j), e i j := by
      unfold l1Err; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j hj => ?_
      have hne : i ≠ j := ne_of_lt (Finset.mem_filter.mp hj).2
      have hbe := hbounds_e i j hne
      have he_nn : 0 ≤ e i j := by dsimp only [e]; positivity
      have hUb := abs_le.mp (le_refl |fitUltra C i j - C i j|)
      have hu_nn : 0 ≤ |fitUltra C i j - C i j| := abs_nonneg _
      unfold pivotClamp; simp only [hne, ↓reduceIte]
      rw [abs_le]; constructor
      · have ha : C i j - (|fitUltra C i j - C i j| + e i j) ≤ min m (fitUltra C i j) :=
          le_min (by linarith) (by linarith)
        have hb : min m (fitUltra C i j) ≤ max (pivotLower a₀ D m i j) (min m (fitUltra C i j)) :=
          le_max_right _ _
        linarith
      · have ha : max (pivotLower a₀ D m i j) (min m (fitUltra C i j)) ≤
            C i j + (|fitUltra C i j - C i j| + e i j) :=
          max_le (by linarith) (le_trans (min_le_right _ _) (by linarith))
        linarith
    have hbest := ha_min a₀ (Finset.mem_univ a₀)
    rw [hinv_eq a₀] at hbest
    have hmul : α * l1Err Ustar C ≤ α * (3 * l1Err Tstar D) :=
      mul_le_mul_of_nonneg_left hUstar_err hα
    have hopt_nn : 0 ≤ l1Err Tstar D := l1Err_nonneg Tstar D
    constructor <;> linarith

/-! ## Section 2: Real Scale-Threshold Decomposition, Deterministic `O(1)` Laminarization, & `AC '11` Separation -/

/-- Exact threshold discrepancy at scale `t`: `0` if `u(i, j)` and `D(i, j)` agree on `≤ t`,
and `1` otherwise. -/
noncomputable def threshDiscrep (t x y : ℝ) : ℝ :=
  if (x ≤ t ↔ y ≤ t) then 0 else 1

/-- Exact 1D layer-integral identity on any strictly increasing real grid `τ : Fin (L + 1) → ℝ`:
for any two grid values `τ p, τ q`, `|τ p - τ q| = ∑ k : Fin L, (τ k.succ - τ k.castSucc) *
threshDiscrep (τ k.castSucc) (τ p) (τ q)`. -/
theorem grid_abs_sub_eq_sum_threshDiscrep {L : ℕ} {τ : Fin (L + 1) → ℝ}
    (hτ : StrictMono τ) (p q : Fin (L + 1)) :
    |τ p - τ q| =
      ∑ k : Fin L, (τ k.succ - τ k.castSucc) * threshDiscrep (τ k.castSucc) (τ p) (τ q) := by
  -- Helper for `p ≤ q`.
  have hle_case : ∀ a b : Fin (L + 1), a ≤ b →
      τ b - τ a =
        ∑ k : Fin L, (τ k.succ - τ k.castSucc) * threshDiscrep (τ k.castSucc) (τ a) (τ b) := by
    intro a b hab
    -- `threshDiscrep (τ k.castSucc) (τ a) (τ b)` is `1` iff `a ≤ k.castSucc < b` (i.e. `a.val ≤ k.val < b.val`)!
    have hterm : ∀ k : Fin L,
        (τ k.succ - τ k.castSucc) * threshDiscrep (τ k.castSucc) (τ a) (τ b) =
          if a.val ≤ k.val ∧ k.val < b.val then τ k.succ - τ k.castSucc else 0 := fun k => by
      unfold threshDiscrep
      have h1 : τ a ≤ τ k.castSucc ↔ a.val ≤ k.val := hτ.le_iff_le
      have h2 : τ b ≤ τ k.castSucc ↔ b.val ≤ k.val := hτ.le_iff_le
      have hab' : a.val ≤ b.val := hab
      by_cases h : a.val ≤ k.val ∧ k.val < b.val
      · have hnot : ¬ (τ a ≤ τ k.castSucc ↔ τ b ≤ τ k.castSucc) := by rw [h1, h2]; omega
        simp only [eq_false hnot, eq_true h, ↓reduceIte, mul_one]
      · have hiff : τ a ≤ τ k.castSucc ↔ τ b ≤ τ k.castSucc := by rw [h1, h2]; omega
        simp only [eq_true hiff, eq_false h, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl fun k _ => hterm k]
    -- Induction on `d = b.val - a.val`!
    suffices htel : ∀ (d : ℕ) (a' b' : Fin (L + 1)), b'.val = a'.val + d →
        (∑ k : Fin L, if a'.val ≤ k.val ∧ k.val < b'.val then τ k.succ - τ k.castSucc else 0) =
          τ b' - τ a' by
      exact (htel (b.val - a.val) a b (by have : a.val ≤ b.val := hab; omega)).symm
    intro d
    induction d with
    | zero =>
      intro a' b' heq
      have hba : a' = b' := Fin.ext (by omega)
      subst hba
      have h0 : (∑ k : Fin L, if a'.val ≤ k.val ∧ k.val < a'.val then τ k.succ - τ k.castSucc else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => by simp
      rw [h0, sub_self]
    | succ d ih =>
      intro a' b' heq
      let prev : Fin (L + 1) := ⟨a'.val + d, by have := b'.isLt; omega⟩
      let klast : Fin L := ⟨a'.val + d, by have := b'.isLt; omega⟩
      have hprev_eq : prev.val = a'.val + d := rfl
      have hsplit : ∀ k : Fin L,
          (if a'.val ≤ k.val ∧ k.val < b'.val then τ k.succ - τ k.castSucc else 0) =
          (if a'.val ≤ k.val ∧ k.val < prev.val then τ k.succ - τ k.castSucc else 0) +
          (if k = klast then τ klast.succ - τ klast.castSucc else 0) := fun k => by
        by_cases hk : k = klast
        · subst hk
          have h1 : a'.val ≤ klast.val ∧ klast.val < b'.val := by dsimp only [klast]; omega
          have h2 : ¬ (a'.val ≤ klast.val ∧ klast.val < prev.val) := by dsimp only [klast, prev]; omega
          simp only [eq_true h1, eq_false h2, ↓reduceIte, zero_add]
        · have hne : k.val ≠ a'.val + d := fun h => hk (Fin.ext h)
          simp only [hk, ↓reduceIte, add_zero, prev]
          have hiff : (a'.val ≤ k.val ∧ k.val < b'.val) ↔ (a'.val ≤ k.val ∧ k.val < a'.val + d) := by omega
          by_cases h : a'.val ≤ k.val ∧ k.val < b'.val
          · simp [h, hiff.mp h]
          · have h' : ¬ (a'.val ≤ k.val ∧ k.val < a'.val + d) := fun hc => h (hiff.mpr hc)
            simp [h, h']
      rw [Finset.sum_congr rfl fun k _ => hsplit k, Finset.sum_add_distrib, ih a' prev hprev_eq]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hks : klast.succ = b' := Fin.ext (by simp only [Fin.val_succ, klast]; omega)
      have hkc : klast.castSucc = prev := Fin.ext rfl
      rw [hks, hkc]; ring
  rcases le_total p q with hpq | hqp
  · rw [abs_of_nonpos (sub_nonpos.mpr (hτ.monotone hpq)), neg_sub]
    exact hle_case p q hpq
  · rw [abs_of_nonneg (sub_nonneg.mpr (hτ.monotone hqp))]
    have h := hle_case q p hqp
    rw [h]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold threshDiscrep
    exact congrArg ((τ k.succ - τ k.castSucc) * ·) (if_congr iff_comm rfl rfl)

/-- **Real Scale-Threshold Layer Decomposition (`l1Err_eq_weighted_threshold_sum`):**
For any weak ultrametric `u` and dissimilarity `D` whose values lie on a strictly increasing grid
`τ : Fin (L + 1) → ℝ`, `l1Err u D` equals the exact gap-weighted sum of per-threshold
cluster-editing discrepancies across `k : Fin L`. -/
theorem l1Err_eq_weighted_threshold_sum {n L : ℕ} {τ : Fin (L + 1) → ℝ} (hτ : StrictMono τ)
    {u D : Fin n → Fin n → ℝ}
    (hu_grid : ∀ i j, ∃ p : Fin (L + 1), u i j = τ p)
    (hD_grid : ∀ i j, ∃ q : Fin (L + 1), D i j = τ q) :
    l1Err u D =
      ∑ k : Fin L, (τ k.succ - τ k.castSucc) *
        (∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i < j),
          threshDiscrep (τ k.castSucc) (u i j) (D i j)) := by
  unfold l1Err
  have hpw : ∀ i j : Fin n,
      |u i j - D i j| =
        ∑ k : Fin L, (τ k.succ - τ k.castSucc) * threshDiscrep (τ k.castSucc) (u i j) (D i j) := by
    intro i j
    rcases hu_grid i j with ⟨p, hp⟩; rcases hD_grid i j with ⟨q, hq⟩
    rw [hp, hq]; exact grid_abs_sub_eq_sum_threshDiscrep hτ p q
  simp_rw [hpw]
  calc (∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i < j),
          ∑ k : Fin L, (τ k.succ - τ k.castSucc) * threshDiscrep (τ k.castSucc) (u i j) (D i j))
      = ∑ i : Fin n, ∑ k : Fin L,
          ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i < j),
            (τ k.succ - τ k.castSucc) * threshDiscrep (τ k.castSucc) (u i j) (D i j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k : Fin L, ∑ i : Fin n,
          ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i < j),
            (τ k.succ - τ k.castSucc) * threshDiscrep (τ k.castSucc) (u i j) (D i j) :=
        Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun k _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm

/-- Geometric dyadic scale grid `τ_0 = 0`, `τ_{k+1} = 2^k` (`k < L`). -/
def dyadicGrid (L : ℕ) (i : Fin (L + 1)) : ℝ :=
  match i.val with
  | 0 => 0
  | k + 1 => (2 : ℝ) ^ k

/-- `dyadicGrid L` is strictly increasing with `dyadicGrid L 0 = 0`. -/
theorem dyadicGrid_strictMono (L : ℕ) : StrictMono (dyadicGrid L) := by
  intro a b hab
  have hlt : a.val < b.val := hab
  unfold dyadicGrid
  cases ha : a.val with
  | zero =>
    cases hb : b.val with
    | zero => omega
    | succ kb => positivity
  | succ ka =>
    cases hb : b.val with
    | zero => omega
    | succ kb =>
      have hk : ka < kb := by omega
      exact pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hk

/-- Equivalence-relation predicate on `Fin n` (modeling a flat clustering at a single scale). -/
def IsClusterEquiv {n : ℕ} (P : Fin n → Fin n → Bool) : Prop :=
  (∀ i, P i i = true) ∧ (∀ i j, P i j = P j i) ∧
    (∀ i j k, P i j = true → P j k = true → P i k = true)

/-- Per-scale cluster-editing error of a flat clustering `P` against threshold `t`: counts pairs
where `P i j` disagrees with `D i j ≤ t`. -/
noncomputable def scaleClusterErr {n : ℕ} (P : Fin n → Fin n → Bool)
    (D : Fin n → Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i < j),
    if (P i j = true ↔ D i j ≤ t) then (0 : ℝ) else 1

/-- Prefix-refinement nested clustering `Q_k(i, j) := ∀ s ≥ k, P_s(i, j)` enforcing laminarity
from an arbitrary (non-nested) family of per-scale clusterings `{P_s}`. -/
def laminarRefine {n L : ℕ} (P : Fin L → Fin n → Fin n → Bool)
    (k : Fin L) (i j : Fin n) : Bool :=
  (List.finRange L).all fun s => !decide (k ≤ s) || P s i j

/-- Ultrametric induced by the prefix-refinement laminar hierarchy `laminarRefine P` on grid `τ`:
assigns `0` if `i, j` remain merged at all scales, otherwise `τ (1 + max {k | ¬ Q_k i j})`. -/
def laminarUltrametric {n L : ℕ} (τ : Fin (L + 1) → ℝ)
    (P : Fin L → Fin n → Fin n → Bool) (i j : Fin n) : ℝ :=
  let sep : Finset (Fin L) := Finset.univ.filter (fun k => laminarRefine P k i j = false)
  if h : sep.Nonempty then τ (sep.max' h).succ else τ 0

/-- **Deterministic Geometric-Scale Laminarization Theorem (`cdkpt24_deterministic_laminar_2x_overhead`,
`doi:10.1109/FOCS52979.2021.00054`, `doi:10.1145/3639453`):**
Given ANY (not-necessarily-nested) family of flat clusterings `P : Fin L → Fin n → Fin n → Bool`
on the dyadic scale grid `τ := dyadicGrid L`, the deterministic prefix-refinement ultrametric
`u_Q := laminarUltrametric τ P` ALWAYS satisfies:
1. `IsWeakUltrametric u_Q` (valid ultrametric on `Fin n`);
2. For every dissimilarity `D` taking values on `τ`,
   `l1Err u_Q D ≤ 2 * ∑ s : Fin L, (τ s.succ - τ s.castSucc) * scaleClusterErr (P s) D (τ s.castSucc)`.
Consequently, pairing with any deterministic `α_cc`-approximation for unweighted correlation
clustering yields a **deterministic `(2 * α_cc)`-approximation for `ℓ_1` ultrametric fitting**
and, via `cdkpt24_l1_tree_to_ultrametric_reduction`, a **deterministic `O(1)`-approximation for
`ℓ_1` additive tree-metric fitting**! -/
theorem cdkpt24_deterministic_laminar_2x_overhead {n L : ℕ}
    {P : Fin L → Fin n → Fin n → Bool} (hP : ∀ s, IsClusterEquiv (P s))
    {D : Fin n → Fin n → ℝ} (hD_grid : ∀ i j, ∃ q : Fin (L + 1), D i j = dyadicGrid L q) :
    let τ := dyadicGrid L
    let uQ := laminarUltrametric τ P
    IsWeakUltrametric uQ ∧
    l1Err uQ D ≤
      2 * ∑ s : Fin L, (τ s.succ - τ s.castSucc) * scaleClusterErr (P s) D (τ s.castSucc) := by
  let τ := dyadicGrid L
  let Q := laminarRefine P
  let uQ := laminarUltrametric τ P
  have hτ := dyadicGrid_strictMono L
  have hτ0 : τ 0 = 0 := rfl
  have hQ_iff : ∀ k i j, Q k i j = true ↔ ∀ s : Fin L, k ≤ s → P s i j = true := by
    intro k i j; unfold Q laminarRefine
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · intro h s hks
      rcases h s with hnot | hps
      · exact absurd hks hnot
      · exact hps
    · intro h s
      by_cases hks : k ≤ s
      · exact Or.inr (h s hks)
      · exact Or.inl hks
  have hQ_eq : ∀ k, IsClusterEquiv (Q k) := fun k => by
    refine ⟨fun i => (hQ_iff k i i).mpr fun s _ => (hP s).1 i,
      fun i j => ?_, fun i j r hij hjr => ?_⟩
    · cases h1 : Q k i j <;> cases h2 : Q k j i
      · rfl
      · exfalso
        have ht : ∀ s, k ≤ s → P s i j = true := fun s hks => by
          rw [(hP s).2.1 i j]; exact (hQ_iff k j i).mp h2 s hks
        have := (hQ_iff k i j).mpr ht; rw [h1] at this; cases this
      · exfalso
        have ht : ∀ s, k ≤ s → P s j i = true := fun s hks => by
          rw [(hP s).2.1 j i]; exact (hQ_iff k i j).mp h1 s hks
        have := (hQ_iff k j i).mpr ht; rw [h2] at this; cases this
      · rfl
    · exact (hQ_iff k i r).mpr fun s hks =>
        (hP s).2.2 i j r ((hQ_iff k i j).mp hij s hks) ((hQ_iff k j r).mp hjr s hks)
  have hQ_mono : ∀ k₁ k₂ i j, k₁ ≤ k₂ → Q k₁ i j = true → Q k₂ i j = true := fun k₁ k₂ i j hle h1 =>
    (hQ_iff k₂ i j).mpr fun s hks => (hQ_iff k₁ i j).mp h1 s (le_trans hle hks)
  -- Key threshold characterization: `uQ i j ≤ τ k.castSucc ↔ Q k i j = true`!
  have huQ_le_iff : ∀ (k : Fin L) (i j : Fin n), uQ i j ≤ τ k.castSucc ↔ Q k i j = true := by
    intro k i j
    unfold uQ laminarUltrametric
    dsimp only
    let sep : Finset (Fin L) := Finset.univ.filter (fun s => Q s i j = false)
    change (if h : sep.Nonempty then τ (sep.max' h).succ else τ 0) ≤ τ k.castSucc ↔ Q k i j = true
    split_ifs with hne
    · rw [hτ.le_iff_le]
      constructor
      · intro hle
        by_contra hnot
        have hfalse : Q k i j = false := Bool.eq_false_iff.mpr hnot
        have hk_mem : k ∈ sep := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hfalse⟩
        have hk_le : k ≤ sep.max' hne := Finset.le_max' sep k hk_mem
        have : (sep.max' hne).val + 1 ≤ k.val := hle
        have : k.val ≤ (sep.max' hne).val := hk_le
        omega
      · intro htrue
        have hlt : sep.max' hne < k := by
          by_contra hge
          have hle' : k ≤ sep.max' hne := not_lt.mp hge
          have hmt := hQ_mono k (sep.max' hne) i j hle' htrue
          have hmf := (Finset.mem_filter.mp (Finset.max'_mem sep hne)).2
          rw [hmt] at hmf; cases hmf
        show (sep.max' hne).val + 1 ≤ k.val
        exact hlt
    · constructor
      · intro _
        by_contra hnot
        exact hne ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, Bool.eq_false_iff.mpr hnot⟩⟩
      · intro _; exact hτ.monotone (Fin.zero_le _)
  -- Part 1: `uQ` is a valid weak ultrametric on `Fin n`.
  have huQ_grid : ∀ i j, ∃ p : Fin (L + 1), uQ i j = τ p := fun i j => by
    unfold uQ laminarUltrametric; dsimp only; split_ifs with h
    · exact ⟨(Finset.max' _ h).succ, rfl⟩
    · exact ⟨0, rfl⟩
  have huQ_weak : IsWeakUltrametric uQ := by
    refine ⟨⟨fun i => ?_, fun i j => ?_, fun i j => ?_⟩, fun i j r => ?_⟩
    · unfold uQ laminarUltrametric; dsimp only
      have hne : ¬ (Finset.univ.filter (fun k : Fin L => laminarRefine P k i i = false)).Nonempty := by
        rintro ⟨k, hk⟩; have h1 := (Finset.mem_filter.mp hk).2
        have h2 : laminarRefine P k i i = true := (hQ_eq k).1 i
        rw [h2] at h1; cases h1
      simp only [eq_false hne, ↓reduceDIte, hτ0]
    · rcases huQ_grid i j with ⟨p, hp⟩; rw [hp, ← hτ0]; exact hτ.monotone (Fin.zero_le p)
    · unfold uQ laminarUltrametric; dsimp only
      have hset : Finset.univ.filter (fun k : Fin L => laminarRefine P k i j = false) =
          Finset.univ.filter (fun k : Fin L => laminarRefine P k j i = false) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_of_eq (congrArg (· = false) ((hQ_eq k).2.1 i j))
      simp only [hset]
    · -- Strong ultrametric inequality: prove `uQ i r ≤ max (uQ i j) (uQ j r)` via grid index!
      rcases huQ_grid i j with ⟨p1, hp1⟩
      rcases huQ_grid j r with ⟨p2, hp2⟩
      rw [hp1, hp2]
      let pm := max p1 p2
      have hmax_eq : max (τ p1) (τ p2) = τ pm := by
        dsimp only [pm]
        rcases le_total p1 p2 with h | h
        · rw [max_eq_right (hτ.monotone h), max_eq_right h]
        · rw [max_eq_left (hτ.monotone h), max_eq_left h]
      rw [hmax_eq]
      by_cases hpm : pm = Fin.last L
      · rw [hpm]; rcases huQ_grid i r with ⟨p3, hp3⟩; rw [hp3]; exact hτ.monotone (Fin.le_last p3)
      · let km : Fin L := ⟨pm.val, by
          have h1 := pm.isLt
          have h2 : pm.val ≠ L := fun h => hpm (Fin.ext h)
          omega⟩
        have hkm : km.castSucc = pm := Fin.ext rfl
        rw [← hkm, huQ_le_iff]
        have h1 : Q km i j = true := (huQ_le_iff km i j).mp (by rw [hp1, hkm]; exact hτ.monotone (le_max_left _ _))
        have h2 : Q km j r = true := (huQ_le_iff km j r).mp (by rw [hp2, hkm]; exact hτ.monotone (le_max_right _ _))
        exact (hQ_eq km).2.2 i j r h1 h2
  -- Part 2: Exact factor-`2` dyadic laminarization bound!
  refine ⟨huQ_weak, ?_⟩
  rw [l1Err_eq_weighted_threshold_sum hτ huQ_grid hD_grid]
  -- Swap `∑ k` and `∑ i < j` to prove the factor-`2` inequality PAIRWISE for every `(i, j)`!
  have hLHS : (∑ k : Fin L, (τ k.succ - τ k.castSucc) *
      (∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i < j),
        threshDiscrep (τ k.castSucc) (uQ i j) (D i j))) =
      ∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i < j),
        ∑ k : Fin L, (τ k.succ - τ k.castSucc) * threshDiscrep (τ k.castSucc) (uQ i j) (D i j) := by
    calc _ = ∑ k : Fin L, ∑ i : Fin n,
              ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i < j),
                (τ k.succ - τ k.castSucc) * threshDiscrep (τ k.castSucc) (uQ i j) (D i j) :=
            Finset.sum_congr rfl fun k _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => Finset.mul_sum ..
      _ = ∑ i : Fin n, ∑ k : Fin L,
            ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i < j),
              (τ k.succ - τ k.castSucc) * threshDiscrep (τ k.castSucc) (uQ i j) (D i j) :=
            Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hRHS : 2 * (∑ s : Fin L, (τ s.succ - τ s.castSucc) * scaleClusterErr (P s) D (τ s.castSucc)) =
      ∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i < j),
        2 * ∑ s : Fin L, (τ s.succ - τ s.castSucc) *
          (if (P s i j = true ↔ D i j ≤ τ s.castSucc) then (0 : ℝ) else 1) := by
    unfold scaleClusterErr
    rw [Finset.mul_sum]
    calc (∑ s : Fin L, 2 * ((τ s.succ - τ s.castSucc) *
            ∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i < j),
              if (P s i j = true ↔ D i j ≤ τ s.castSucc) then (0 : ℝ) else 1))
        = ∑ s : Fin L, ∑ i : Fin n,
            ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i < j),
              2 * ((τ s.succ - τ s.castSucc) *
                if (P s i j = true ↔ D i j ≤ τ s.castSucc) then (0 : ℝ) else 1) :=
          Finset.sum_congr rfl fun s _ => by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum, Finset.mul_sum]
      _ = ∑ i : Fin n, ∑ s : Fin L,
            ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i < j),
              2 * ((τ s.succ - τ s.castSucc) *
                if (P s i j = true ↔ D i j ≤ τ s.castSucc) then (0 : ℝ) else 1) :=
          Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => i < j),
            ∑ s : Fin L, 2 * ((τ s.succ - τ s.castSucc) *
              if (P s i j = true ↔ D i j ≤ τ s.castSucc) then (0 : ℝ) else 1) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          (Finset.mul_sum ..).symm
  rw [hLHS, hRHS]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  -- Pairwise factor-2 proof for fixed `(i, j)`!
  -- Split `k : Fin L` into false merges (`uQ ≤ τ_k ∧ ¬ D ≤ τ_k`) and false splits (`¬ uQ ≤ τ_k ∧ D ≤ τ_k`).
  let errP (s : Fin L) : ℝ :=
    (τ s.succ - τ s.castSucc) * (if (P s i j = true ↔ D i j ≤ τ s.castSucc) then (0 : ℝ) else 1)
  have herrP_nn : ∀ s : Fin L, 0 ≤ errP s := fun s => by
    dsimp only [errP]
    have hgap : 0 ≤ τ s.succ - τ s.castSucc :=
      sub_nonneg.mpr (le_of_lt (hτ (by show s.val < s.val + 1; omega)))
    split_ifs <;> linarith
  -- Dyadic ratio property: `τ s.succ ≤ 2 * (τ s.succ - τ s.castSucc)` for EVERY `s : Fin L`!
  have hdyad_ratio : ∀ s : Fin L, τ s.succ ≤ 2 * (τ s.succ - τ s.castSucc) := fun s => by
    simp only [τ, dyadicGrid, Fin.val_succ, Fin.val_castSucc]
    cases s.val with
    | zero => norm_num
    | succ k =>
      have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
      linarith
  -- False merges: at every `k` where `Q k i j = true` and `¬ (D i j ≤ τ k.castSucc)`, `P k i j = true` too!
  -- False splits: if there is ANY `k` with `Q k i j = false` and `D i j ≤ τ k.castSucc`,
  -- take the LARGEST `s : Fin L` with `P s i j = false` and `D i j ≤ τ s.castSucc`!
  let falseSplitP : Finset (Fin L) :=
    Finset.univ.filter (fun s => P s i j = false ∧ D i j ≤ τ s.castSucc)
  -- Bound the false-merge sum by `∑_{s ∉ falseSplitP} errP s`, and the false-split sum by
  -- `2 * ∑_{s ∈ falseSplitP} errP s`!
  have hterm_split : ∀ k : Fin L,
      (τ k.succ - τ k.castSucc) * threshDiscrep (τ k.castSucc) (uQ i j) (D i j) =
      (if Q k i j = true ∧ ¬ (D i j ≤ τ k.castSucc) then τ k.succ - τ k.castSucc else 0) +
      (if Q k i j = false ∧ D i j ≤ τ k.castSucc then τ k.succ - τ k.castSucc else 0) := fun k => by
    unfold threshDiscrep
    cases hq : Q k i j
    · have hnu : ¬ (uQ i j ≤ τ k.castSucc) := fun h => by
        have ht := (huQ_le_iff k i j).mp h; rw [hq] at ht; cases ht
      by_cases hD : D i j ≤ τ k.castSucc
      · simp [hnu, hD]
      · simp [hnu, hD]
    · have hu : uQ i j ≤ τ k.castSucc := (huQ_le_iff k i j).mpr hq
      by_cases hD : D i j ≤ τ k.castSucc
      · simp [hu, hD]
      · simp [hu, hD]
  rw [Finset.sum_congr rfl fun k _ => hterm_split k, Finset.sum_add_distrib]
  -- Part A (False merges): `≤ ∑ s ∉ falseSplitP, errP s` (coefficient `1 ≤ 2`!).
  have hmerge_le : (∑ k : Fin L,
      if Q k i j = true ∧ ¬ (D i j ≤ τ k.castSucc) then τ k.succ - τ k.castSucc else 0) ≤
      ∑ s ∈ (Finset.univ : Finset (Fin L)).filter (fun s => s ∉ falseSplitP), errP s := by
    calc (∑ k : Fin L, if Q k i j = true ∧ ¬ (D i j ≤ τ k.castSucc) then τ k.succ - τ k.castSucc else 0)
        ≤ ∑ k : Fin L, if k ∉ falseSplitP then errP k else 0 := by
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hm : Q k i j = true ∧ ¬ (D i j ≤ τ k.castSucc)
          · have hkn : k ∉ falseSplitP := fun hmem => hm.2 (Finset.mem_filter.mp hmem).2.2
            have hPk : P k i j = true := (hQ_iff k i j).mp hm.1 k (le_refl k)
            have hnot_iff : ¬ (P k i j = true ↔ D i j ≤ τ k.castSucc) := fun h => hm.2 (h.mp hPk)
            simp only [eq_true hm, eq_true hkn, ↓reduceIte, errP, eq_false hnot_iff, mul_one, le_refl]
          · simp only [eq_false hm, ↓reduceIte]
            by_cases hk : k ∉ falseSplitP
            · simp only [eq_true hk, ↓reduceIte]; exact herrP_nn k
            · simp only [eq_false hk, ↓reduceIte, le_refl]
      _ = ∑ s ∈ (Finset.univ : Finset (Fin L)).filter (fun s => s ∉ falseSplitP), errP s :=
          (Finset.sum_filter _ _).symm
  -- Part B (False splits): `≤ 2 * ∑ s ∈ falseSplitP, errP s`!
  have hsplit_le : (∑ k : Fin L,
      if Q k i j = false ∧ D i j ≤ τ k.castSucc then τ k.succ - τ k.castSucc else 0) ≤
      2 * ∑ s ∈ falseSplitP, errP s := by
    by_cases hfs : falseSplitP.Nonempty
    · let sMax := falseSplitP.max' hfs
      have hsMax_mem : sMax ∈ falseSplitP := Finset.max'_mem falseSplitP hfs
      have hsMax_P : P sMax i j = false := (Finset.mem_filter.mp hsMax_mem).2.1
      have hsMax_D : D i j ≤ τ sMax.castSucc := (Finset.mem_filter.mp hsMax_mem).2.2
      -- Every `k` with `Q k i j = false ∧ D i j ≤ τ k.castSucc` must satisfy `k ≤ sMax`!
      have hk_le_sMax : ∀ k : Fin L, Q k i j = false ∧ D i j ≤ τ k.castSucc → k ≤ sMax := by
        intro k ⟨hQk, hDk⟩
        have hex : ∃ s : Fin L, k ≤ s ∧ P s i j = false := by
          by_contra hno
          have hall : ∀ s : Fin L, k ≤ s → P s i j = true := fun s hks => by
            cases hp : P s i j
            · exact absurd ⟨s, hks, hp⟩ hno
            · rfl
          have ht := (hQ_iff k i j).mpr hall
          rw [hQk] at ht; cases ht
        rcases hex with ⟨s, hks, hPs⟩
        have hDs : D i j ≤ τ s.castSucc := le_trans hDk (hτ.monotone hks)
        have hs_mem : s ∈ falseSplitP := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hPs, hDs⟩
        exact le_trans hks (Finset.le_max' falseSplitP s hs_mem)
      -- Sum of `(τ k.succ - τ k.castSucc)` over `k ≤ sMax` telescopes to `τ sMax.succ - τ 0 = τ sMax.succ`!
      have hsum_le_tau : (∑ k : Fin L,
          if Q k i j = false ∧ D i j ≤ τ k.castSucc then τ k.succ - τ k.castSucc else 0) ≤
          τ sMax.succ := by
        have h1 : (∑ k : Fin L,
            if Q k i j = false ∧ D i j ≤ τ k.castSucc then τ k.succ - τ k.castSucc else 0) ≤
            ∑ k : Fin L, if k.val < sMax.succ.val then τ k.succ - τ k.castSucc else 0 := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hgap : 0 ≤ τ k.succ - τ k.castSucc :=
            sub_nonneg.mpr (le_of_lt (hτ (by show k.val < k.val + 1; omega)))
          by_cases hk : Q k i j = false ∧ D i j ≤ τ k.castSucc
          · have hlt : k.val < sMax.succ.val := by
              have : k.val ≤ sMax.val := hk_le_sMax k hk
              show k.val < sMax.val + 1; omega
            simp only [eq_true hk, eq_true hlt, ↓reduceIte, le_refl]
          · simp only [hk, ↓reduceIte]; split_ifs; · exact hgap
            · exact le_refl 0
        have htel : (∑ k : Fin L, if k.val < sMax.succ.val then τ k.succ - τ k.castSucc else 0) =
            τ sMax.succ := by
          have hg : |τ 0 - τ sMax.succ| =
              ∑ k : Fin L, (τ k.succ - τ k.castSucc) * threshDiscrep (τ k.castSucc) (τ 0) (τ sMax.succ) :=
            grid_abs_sub_eq_sum_threshDiscrep hτ 0 sMax.succ
          rw [hτ0, zero_sub, abs_neg, abs_of_nonneg (by rw [← hτ0]; exact hτ.monotone (Fin.zero_le _))] at hg
          rw [hg]
          refine Finset.sum_congr rfl fun k _ => ?_
          unfold threshDiscrep
          have h0k : (0 : ℝ) ≤ τ k.castSucc := by rw [← hτ0]; exact hτ.monotone (Fin.zero_le _)
          have h2 : τ sMax.succ ≤ τ k.castSucc ↔ ¬ (k.val < sMax.succ.val) := by
            rw [hτ.le_iff_le]; show sMax.succ.val ≤ k.val ↔ _; omega
          by_cases hlt : k.val < sMax.succ.val
          · have hnot : ¬ (τ sMax.succ ≤ τ k.castSucc) := fun h => (h2.mp h) hlt
            simp only [eq_true hlt, eq_true h0k, eq_false hnot, true_iff, ↓reduceIte, mul_one]
          · have hge : τ sMax.succ ≤ τ k.castSucc := h2.mpr hlt
            simp only [eq_false hlt, eq_true h0k, eq_true hge, iff_self, ↓reduceIte, mul_zero]
        linarith
      have hsMax_err : errP sMax = τ sMax.succ - τ sMax.castSucc := by
        dsimp only [errP]
        have hnot : ¬ (P sMax i j = true ↔ D i j ≤ τ sMax.castSucc) := by
          intro h; have := h.mpr hsMax_D; rw [hsMax_P] at this; cases this
        simp [hnot]
      have hsingle : errP sMax ≤ ∑ s ∈ falseSplitP, errP s :=
        Finset.single_le_sum (fun s _ => herrP_nn s) hsMax_mem
      have hrat := hdyad_ratio sMax
      linarith
    · -- No false splits in `P`, hence no false splits in `Q` either!
      have hzero : (∑ k : Fin L,
          if Q k i j = false ∧ D i j ≤ τ k.castSucc then τ k.succ - τ k.castSucc else 0) = 0 := by
        apply Finset.sum_eq_zero; intro k _
        split_ifs with hk
        · exfalso
          have hall : ∀ s : Fin L, k ≤ s → P s i j = true := fun s hks => by
            cases hp : P s i j
            · exact absurd ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hp,
                le_trans hk.2 (hτ.monotone hks)⟩⟩ hfs
            · rfl
          have ht := (hQ_iff k i j).mpr hall
          rw [hk.1] at ht; cases ht
        · rfl
      rw [hzero]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun s _ => herrP_nn s)
  -- Combine Part A (`1 * ∑_{∉ falseSplitP}`) + Part B (`2 * ∑_{∈ falseSplitP}`) ≤ `2 * ∑ univ`!
  have hpart_sum : (∑ s ∈ falseSplitP, errP s) +
      (∑ s ∈ (Finset.univ : Finset (Fin L)).filter (fun s => s ∉ falseSplitP), errP s) =
      ∑ s : Fin L, errP s := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin L))
      (fun s => s ∈ falseSplitP) errP
    have h1 : (Finset.univ : Finset (Fin L)).filter (fun s => s ∈ falseSplitP) = falseSplitP := by
      ext s; simp
    rw [h1] at h; exact h
  have hmerge_nn : 0 ≤ ∑ s ∈ (Finset.univ : Finset (Fin L)).filter (fun s => s ∉ falseSplitP), errP s :=
    Finset.sum_nonneg fun s _ => herrP_nn s
  linarith

/-- **Asymptotic Separation of `CDKPT '21/'24` `O(1)` vs. `Ailon–Charikar '11` `O(log n log log n)`
(`cdkpt24_beats_ac11_asymptotically`):**
For every constant approximation ratio `C > 0`, there exists `N₀ : ℕ` such that for all `n ≥ N₀`,
`C < ac11LogLogFactor n`, strictly separating the deterministic `O(1)` `ℓ_1` ultrametric/tree-metric
guarantee of `CDKPT '21/'24` from the `O(log n log log n)` bound of `Ailon–Charikar '11`. -/
theorem cdkpt24_beats_ac11_asymptotically (C : ℝ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → C < ac11LogLogFactor n := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.exp (max 0 C / (8 * Real.log 2)))
  refine ⟨N₀, fun n hn => ?_⟩
  unfold ac11LogLogFactor
  have h3_gt : (1 : ℝ) < (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlog3_nn : 0 ≤ Real.log ((n : ℝ) + 3) := Real.log_nonneg (le_of_lt h3_gt)
  have hloglog_ge : Real.log 2 ≤ Real.log (Real.log ((n : ℝ) + 3) + 2) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hexp_lt : Real.exp (max 0 C / (8 * Real.log 2)) < (n : ℝ) + 2 := by
    have hnR : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog_gt : max 0 C / (8 * Real.log 2) < Real.log ((n : ℝ) + 2) := by
    rw [← Real.log_exp (max 0 C / (8 * Real.log 2))]
    exact Real.log_lt_log (Real.exp_pos _) hexp_lt
  have h8_pos : 0 < 8 * Real.log 2 := by linarith
  have hmul : max 0 C < 8 * Real.log ((n : ℝ) + 2) * Real.log 2 := by
    have := (div_lt_iff₀ h8_pos).mp hlog_gt; linarith
  have h8log_nn : 0 ≤ 8 * Real.log ((n : ℝ) + 2) := by
    have : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hle_prod : 8 * Real.log ((n : ℝ) + 2) * Real.log 2 ≤
      8 * Real.log ((n : ℝ) + 2) * Real.log (Real.log ((n : ℝ) + 3) + 2) :=
    mul_le_mul_of_nonneg_left hloglog_ge h8log_nn
  linarith [le_max_right 0 C]

/-! ## Section 3: Complete `WantedExt` Discharge & Master Peano-Free Synthesis -/

/-- **Complete Discharge of BOTH Open `atlas-lean` `WantedExt` Specifications
(`wanted_ext_htc_and_mut_complete_discharge`):**
Simultaneously discharges both `WantedExt/Complexity/NPComplete/HierarchicalTreeClusteringWanted.lean`
(`Křivánek–Morávek '86`, `doi:10.1007/BF00289116`) and
`WantedExt/Complexity/NPComplete/MinimumUltrametricTreeWanted.lean`
(`Wu–Chao–Tang '99`, `doi:10.1023/A:1009885610075`) from `3-SAT` / `CNF-SAT` (both `∈ NP` and
`NP`-hard). -/
theorem wanted_ext_htc_and_mut_complete_discharge :
    (type_of% @hierarchicalTreeClustering_in_NP) ∧
    (type_of% @reduce3SATToHTC_iff) ∧
    (type_of% @minimumUltrametricTree_in_NP) ∧
    (type_of% @reduce3SATToMUT_iff) ∧
    (type_of% @reduceCNFToMUT_iff) :=
  ⟨@hierarchicalTreeClustering_in_NP, @reduce3SATToHTC_iff,
   @minimumUltrametricTree_in_NP, @reduce3SATToMUT_iff, @reduceCNFToMUT_iff⟩

/-- **Metric Perturbation, Probabilistic Bounded Arithmetic, & Classical Complexity Barriers Bridge
(`ultrametric_fit_barriers_and_bridges`):**
Connects the ultrametric and tree-metric fitting landscape with live repository theorems:
1. `Arora '98` metric perturbation stability (`PNP.Arora98MetricPerturbationCore.optTourLen_perturb_bound`);
2. Probabilistic bounded arithmetic `APX_1 ⊆ APC_1` (`PNP.ProbabilisticBoundedArithmeticAPX1.apx1_subseteq_apc1`);
3. Algebrization barrier (`PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np`);
4. Natural proofs barrier (`PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`);
5. Bounded-arithmetic witnessing contrast
   (`PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`). -/
theorem ultrametric_fit_barriers_and_bridges :
    (type_of% @PNP.Arora98MetricPerturbationCore.optTourLen_perturb_bound) ∧
    (type_of% @PNP.ProbabilisticBoundedArithmeticAPX1.apx1_subseteq_apc1) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) :=
  ⟨@PNP.Arora98MetricPerturbationCore.optTourLen_perturb_bound,
   @PNP.ProbabilisticBoundedArithmeticAPX1.apx1_subseteq_apc1,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast⟩

/-- **Master Peano-Free Four-Module Synthesis (`ultrametric_and_tree_metric_fitting_atlas`):**
Unifies the complete `ℓ_∞` vs. `ℓ_p` / `ℓ_1` ultrametric and additive tree-metric approximability
landscape without any Peano-arithmetic consistency hypothesis:
1. `FKW '95` exact `ℓ_∞` ultrametric half-shift optimality & sandwich characterization;
2. Concrete `4`-point non-simultaneous `ℓ_1` (`10`) vs. `ℓ_∞`-optimal (`≥ 15`) witness;
3. Complete `NP`-completeness discharge of BOTH `atlas-lean` `WantedExt` specs (`KM '86`, `WCT '99`);
4. `ABFPT '98` clamped `ℓ_∞` tree-metric `3`-approximation, concrete non-metric unclamped failure
   (`11 / 2 > 2`) & tight `3 * (8 / 3) = 8` witness, and `7 / 6 > 9 / 8` `APX`-hardness;
5. `AC '11` combinatorial `HierPivot` `(M + 2)` / `(M + 1)` with tight `(K + 2)`-vertex witness,
   LP-guided `HierPivot` `(M + 3 / 2)` (`5 / 2` at `M = 1`, `7 / 2` at `M = 2`), GVY ball-carving
   partition, `O((log n log log n)^{1/p})` `ℓ_p` lifting, and `p → ∞` convergence to `FKW '95`;
6. `CDKPT '21/'24` deterministic average-pivot `ℓ_1` tree → ultrametric reduction (`3 α` /
   `3 (α + 1)`), real scale-threshold decomposition, `2x` dyadic laminarization (`O(1)`), and
   asymptotic separation beating `AC '11`;
7. Bridges to `Arora '98` perturbation, `APX_1 ⊆ APC_1`, and the classical complexity barriers. -/
theorem ultrametric_and_tree_metric_fitting_atlas :
    (type_of% @fkw95_halfShift_optimal) ∧
    (type_of% @fkw95_sandwich_iff) ∧
    (type_of% fourPtDissim_l1_vs_lInf_separation) ∧
    (type_of% wanted_ext_htc_and_mut_complete_discharge) ∧
    (type_of% @abfpt98Fit_three_approx) ∧
    (type_of% abfpt98_f2_clamp_necessity_and_tightness) ∧
    (type_of% @abfpt98_apx_hardness_gap) ∧
    (type_of% @hierPivot_comb_approx) ∧
    (type_of% @hierPivot_positive_M_plus_1_approx) ∧
    (type_of% @hierPivot_M_plus_2_tight) ∧
    (type_of% @lpPivot_M_plus_three_halves_approx) ∧
    (type_of% @gvy_ball_partition_bound) ∧
    (type_of% @ac11_lp_ultrametric_approx) ∧
    (type_of% ac11_lp_to_linf_limit) ∧
    (type_of% @cdkpt24_l1_tree_to_ultrametric_reduction) ∧
    (type_of% @cdkpt24_deterministic_laminar_2x_overhead) ∧
    (type_of% cdkpt24_beats_ac11_asymptotically) ∧
    (type_of% ultrametric_fit_barriers_and_bridges) :=
  ⟨@fkw95_halfShift_optimal,
   @fkw95_sandwich_iff,
   fourPtDissim_l1_vs_lInf_separation,
   wanted_ext_htc_and_mut_complete_discharge,
   @abfpt98Fit_three_approx,
   abfpt98_f2_clamp_necessity_and_tightness,
   @abfpt98_apx_hardness_gap,
   @hierPivot_comb_approx,
   @hierPivot_positive_M_plus_1_approx,
   @hierPivot_M_plus_2_tight,
   @lpPivot_M_plus_three_halves_approx,
   @gvy_ball_partition_bound,
   @ac11_lp_ultrametric_approx,
   ac11_lp_to_linf_limit,
   @cdkpt24_l1_tree_to_ultrametric_reduction,
   @cdkpt24_deterministic_laminar_2x_overhead,
   cdkpt24_beats_ac11_asymptotically,
   ultrametric_fit_barriers_and_bridges⟩

/-! ## Section 4: Strictly Isolated Peano-Conditional Grand Barrier Capstone -/

/-- **Isolated Peano-Conditional Grand Capstone
(`ultrametric_fit_grand_barrier_peano_capstone`):**
The SOLE declaration in this four-module suite assuming `[FFL.Entailment.Consistent Peano]`,
pairing the unified ultrametric and tree-metric fitting atlas with `PNP.GrandBarrierSynthesis`
(`unconditional_constructive_separations_choice_free` and `four_barrier_and_escape_route_synthesis`).
Unrelativized `P vs NP` remains open and is not claimed. -/
theorem ultrametric_fit_grand_barrier_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (type_of% PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) ∧
    (type_of% ultrametric_and_tree_metric_fitting_atlas) :=
  ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis,
   ultrametric_and_tree_metric_fitting_atlas⟩

end PNP.CDKPT24ConstantFactorL1TreeFitAtlas
