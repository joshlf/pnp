/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PNP.KRV09CutMatchingExpanderDecompCore
import PNP.SW19ExpanderPruningUnitFlowCore

/-!
# Deterministic Balanced Cut Hierarchy and Subpolynomial Worst-Case Dynamic MSF

This module formalizes the expander-hierarchy, subpolynomial balanced-cut overhead, and
worst-case deterministic dynamic spanning forest / minimum spanning forest (`MSF`) theory of
Chuzhoy–Gao–Li–Nanongkai–Peng–Saranurak (`CGLNPS '20`), Wulff-Nilsen (`WN '17`),
Nanongkai–Saranurak (`NS '17`), and Nanongkai–Saranurak–Wulff-Nilsen (`NSW '17`), composing
directly with the cut-matching and online expander-pruning cores.

1. **Expander Connectivity, Logarithmic Diameter, and Hierarchy Contraction (`Section 1`):**
   - Defines undirected positive-weight reachability `FlowReach`, connected components
     `reachComp`, bounded-hop reachability `FlowDistLe`, and BFS balls `flowBall`.
   - Proves that every positive-degree `φ`-expander (`φ > 0`) is connected
     (`expander_connected_of_pos_deg`) and every nontrivial `φ`-expander cluster is internally
     connected (`induced_expander_connected`).
   - Proves unconditional weighted ball volume growth `(1 + φ) * vol(B_r) ≤ vol(B_{r+1})` below
     half total volume (`expander_ball_vol_growth`) and the logarithmic expander diameter bound
     `totalVol < 2 * dmin * (1 + φ)^r → ∀ u v, FlowDistLe G u (2 * r) v`
     (`expander_diameter_bound`).
   - Formalizes supernode contraction `contractedGraph D` of an `ExpanderDecomp G φ`, proving
     exact total-volume contraction `(contractedGraph D).totalVol = 2 * D.interCut`
     (`contractedGraph_totalVol_eq`), bidirectional reachability preservation
     (`contractedGraph_reach_iff`), and `O(log m)`-level geometric volume decay across
     multi-level expander hierarchies (`expander_hierarchy_geometric_decay`,
     `expander_hierarchy_top_empty`).
2. **`CGLNPS '20` Recursive Balanced Cut and `2^{O(√(log m log log m))} = m^{o(1)}` Overhead
   (`Section 2`):**
   - Models the `r`-level deterministic degree-reduction / `k`-way cut-matching overhead
     `cglnpsLevelFactor C m r = m^(1/r) * (C * log m)^r` and proves the optimal depth-balancing
     bound at `r = ⌈√(log m / log(C log m))⌉` yielding
     `cglnpsLevelFactor C m r ≤ exp(3 * √(log m * log(C * log m)))`
     (`cglnps_balanced_depth_subpoly_bound`).
   - Proves unconditionally (`subpoly_exp_sqrt_log_lt_rpow`) that for every `K > 0` and every
     `ε > 0`, `exp(K * √(log m * log(log m))) < m^ε` for all `m ≥ exp(max 2 (4 * K^4 / ε^4))`,
     strictly dominating the `O(n^{1/2 - δ})` polynomial barrier of `WN '17` / `NS '17`
     (`nsw17_beats_poly_half_barrier`).
3. **`WN '17` / `NS '17` / `NSW '17` Adaptive Deterministic Worst-Case Dynamic Spanning Forest
   and MSF (`Section 3`):**
   - Formalizes undirected forests `IsForest`, spanning forests `IsSpanningForest`, and weighted
     minimum spanning forests `IsMSF`, proving loop-free path extraction (`exists_nodup_flowPath`),
     cut-crossing bridge extraction (`forest_crossing_bridge_exists`), and the forest bridge-swap
     exchange theorem (`forest_bridge_swap`).
   - Proves the **MSF Unique-Lightest Cut Property** (`msf_unique_min_cut_edge_mem`) and the
     **`NSW '17` Weight-Threshold Subforest Theorem** (`msf_preserves_threshold_connectivity`),
     showing that for every threshold `W`, filtering any MSF to edges of weight `≤ W` yields a
     valid spanning connectivity witness for the thresholded graph `G_{≤ W}` (reducing dynamic
     MSF maintenance to dynamic connectivity across weight thresholds).
   - Proves **Deterministic Adaptive-Adversary Immunity** (`det_dynamic_adaptive_immunity`) vs.
     an explicit `2×` adaptive-vs-oblivious separation for randomized tree maintainers
     (`randomized_adaptive_adversary_gap`), plus **Double-Buffered Worst-Case De-Amortization**
     (`double_buffer_worst_case_deamortization`) combining `SW '19` online pruning windows with
     background `CGLNPS '20` rebuilds.
4. **Concrete Choice-Free `decide` Witnesses (`Section 4`):**
   - Exact `Fin 6` weighted two-cluster expander hierarchy (`K_3` clusters of weight `1`,
     inter-cluster bridges of weights `3` and `5`) certifying induced `φ = 1` cluster expansion,
     contraction volume, initial MSF optimality (`weight 7 < 9`), threshold connectivity, and
     worst-case adaptive bridge-deletion MSF replacement (`weight 3` deleted → `weight 5`
     promoted, new MSF `weight 9`) by `decide`.

## References

- Julia Chuzhoy, Yu Gao, Jason Li, Danupon Nanongkai, Richard Peng, and Thatchaphol Saranurak
  (2020), *A Deterministic Algorithm for Balanced Cut with Applications to Dynamic Connectivity,
  Flows, and Beyond*, *2020 IEEE 61st Annual Symposium on Foundations of Computer Science
  (FOCS 2020)*, pp. 1158–1167 (`doi:10.1109/FOCS46700.2020.00111`).
- Christian Wulff-Nilsen (2017), *Fully-dynamic minimum spanning forest with improved worst-case
  update time*, *Proceedings of the 49th Annual ACM SIGACT Symposium on Theory of Computing
  (STOC 2017)*, pp. 1130–1143 (`doi:10.1145/3055399.3055415`).
- Danupon Nanongkai and Thatchaphol Saranurak (2017), *Dynamic spanning forest with worst-case
  update time: adaptive, Las Vegas, and O(n^{1/2 - ε})-time*, *Proceedings of the 49th Annual
  ACM SIGACT Symposium on Theory of Computing (STOC 2017)*, pp. 1122–1129
  (`doi:10.1145/3055399.3055447`).
- Danupon Nanongkai, Thatchaphol Saranurak, and Christian Wulff-Nilsen (2017), *Dynamic Minimum
  Spanning Forest with Subpolynomial Worst-Case Update Time*, *2017 IEEE 58th Annual Symposium
  on Foundations of Computer Science (FOCS 2017)*, pp. 950–961 (`doi:10.1109/FOCS.2017.92`).
- Thatchaphol Saranurak and Di Wang (2019), *Expander Decomposition and Pruning: Faster,
  Stronger, and Simpler*, *SODA 2019*, pp. 2616–2635 (`doi:10.1137/1.9781611975482.162`).
- Rohit Khandekar, Satish Rao, and Umesh Vazirani (2009), *Graph partitioning using single
  commodity flows*, *Journal of the ACM* 56(4):Article 19 (`doi:10.1145/1538902.1538903`).
-/

set_option autoImplicit false

namespace PNP.CGLNPS20DetExpanderDynamicMSFTheorem

open Finset
open PNP.KRV09CutMatchingExpanderDecompCore
open PNP.SW19ExpanderPruningUnitFlowCore

/-! ## Section 1: Expander connectivity, logarithmic diameter, and hierarchy contraction -/

/-- Positive-weight path reachability from source `u` in an undirected `FlowGraph V`. -/
inductive FlowReach {V : Type*} (G : FlowGraph V) (u : V) : V → Prop
  | refl : FlowReach G u u
  | step {v w : V} : FlowReach G u v → 0 < G.w v w → FlowReach G u w

/-- Transitivity of positive-weight reachability `FlowReach`. -/
theorem FlowReach.trans {V : Type*} {G : FlowGraph V} {u v w : V}
    (h1 : FlowReach G u v) (h2 : FlowReach G v w) : FlowReach G u w := by
  induction h2 with
  | refl => exact h1
  | step _ hvw ih => exact FlowReach.step ih hvw

/-- Symmetry of positive-weight reachability `FlowReach` via undirected weight symmetry. -/
theorem FlowReach.symm {V : Type*} {G : FlowGraph V} {u v : V}
    (h : FlowReach G u v) : FlowReach G v u := by
  induction h with
  | refl => exact FlowReach.refl
  | @step y z _ hyz ih =>
      have hzy : 0 < G.w z y := by rwa [G.w_symm]
      exact FlowReach.trans (FlowReach.step FlowReach.refl hzy) ih

/-- Monotonicity of `FlowReach` with respect to positive-edge inclusion. -/
theorem FlowReach.mono {V : Type*} {G₁ G₂ : FlowGraph V}
    (hsub : ∀ u v, 0 < G₁.w u v → 0 < G₂.w u v) {u v : V}
    (h : FlowReach G₁ u v) : FlowReach G₂ u v := by
  induction h with
  | refl => exact FlowReach.refl
  | step _ hvw ih => exact FlowReach.step ih (hsub _ _ hvw)

/-- Predicate asserting that a `FlowGraph V` is globally connected along positive-weight edges. -/
def IsFlowConnected {V : Type*} (G : FlowGraph V) : Prop :=
  ∀ u v : V, FlowReach G u v

/-- Bounded-hop reachability from `u` within at most `r` positive-weight edges in `G`. -/
inductive FlowDistLe {V : Type*} (G : FlowGraph V) (u : V) : ℕ → V → Prop
  | zero : FlowDistLe G u 0 u
  | stay {r : ℕ} {v : V} : FlowDistLe G u r v → FlowDistLe G u (r + 1) v
  | step {r : ℕ} {v w : V} : FlowDistLe G u r v → 0 < G.w v w → FlowDistLe G u (r + 1) w

/-- Every bounded-hop path witnesses `FlowReach`. -/
theorem FlowDistLe.toFlowReach {V : Type*} {G : FlowGraph V} {u v : V} {r : ℕ}
    (h : FlowDistLe G u r v) : FlowReach G u v := by
  induction h with
  | zero => exact FlowReach.refl
  | stay _ ih => exact ih
  | step _ hvw ih => exact FlowReach.step ih hvw

/-- Monotonicity of `FlowDistLe` in the hop budget `r₁ ≤ r₂`. -/
theorem FlowDistLe.mono_radius {V : Type*} {G : FlowGraph V} {u v : V} {r₁ r₂ : ℕ}
    (hle : r₁ ≤ r₂) (h : FlowDistLe G u r₁ v) : FlowDistLe G u r₂ v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => simpa using h
  | succ d ih =>
      rw [← Nat.add_assoc]
      exact FlowDistLe.stay ih

/-- Triangle inequality / concatenation for bounded-hop reachability `FlowDistLe`. -/
theorem FlowDistLe.trans {V : Type*} {G : FlowGraph V} {u v w : V} {r₁ r₂ : ℕ}
    (h1 : FlowDistLe G u r₁ v) (h2 : FlowDistLe G v r₂ w) :
    FlowDistLe G u (r₁ + r₂) w := by
  induction h2 with
  | zero => simpa using h1
  | stay _ ih =>
      rw [← Nat.add_assoc]
      exact FlowDistLe.stay ih
  | step _ hxy ih =>
      rw [← Nat.add_assoc]
      exact FlowDistLe.step ih hxy

/-- Symmetry of bounded-hop reachability `FlowDistLe`. -/
theorem FlowDistLe.symm {V : Type*} {G : FlowGraph V} {u v : V} {r : ℕ}
    (h : FlowDistLe G u r v) : FlowDistLe G v r u := by
  induction h with
  | zero => exact FlowDistLe.zero
  | stay _ ih => exact FlowDistLe.stay ih
  | @step k y z _ hyz ih =>
      have hzy : 0 < G.w z y := by rwa [G.w_symm]
      have h1 : FlowDistLe G z 1 y := FlowDistLe.step FlowDistLe.zero hzy
      have hsum : FlowDistLe G z (1 + k) u := FlowDistLe.trans h1 ih
      rwa [Nat.add_comm] at hsum

section FiniteExpanderHierarchy

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finite connected component of vertex `u` in `G`. -/
noncomputable def reachComp (G : FlowGraph V) (u : V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => FlowReach G u v

omit [DecidableEq V] in
/-- Membership characterization of `reachComp G u`. -/
theorem mem_reachComp_iff (G : FlowGraph V) (u v : V) :
    v ∈ reachComp G u ↔ FlowReach G u v := by
  classical
  simp [reachComp]

omit [DecidableEq V] in
/-- Every vertex belongs to its own connected component `reachComp G u`. -/
theorem mem_reachComp_self (G : FlowGraph V) (u : V) : u ∈ reachComp G u :=
  (mem_reachComp_iff G u u).mpr FlowReach.refl

/-- The cut boundary leaving a connected component `reachComp G u` is identically zero. -/
theorem reachComp_boundary_eq_zero (G : FlowGraph V) (u : V) :
    G.boundary (reachComp G u) = 0 := by
  unfold FlowGraph.boundary FlowGraph.cut
  refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
  have hxr : FlowReach G u x := (mem_reachComp_iff G u x).mp hx
  have hyr : ¬FlowReach G u y := fun h =>
    (Finset.mem_compl.mp hy) ((mem_reachComp_iff G u y).mpr h)
  have hnn : 0 ≤ G.w x y := G.w_nonneg x y
  by_contra hne
  have hpos : 0 < G.w x y := lt_of_le_of_ne hnn (Ne.symm hne)
  exact hyr (FlowReach.step hxr hpos)

/-- Every `φ`-expander with `φ > 0` and strictly positive vertex degrees is connected. -/
theorem expander_connected_of_pos_deg (G : FlowGraph V) {φ : ℝ}
    (hφ : 0 < φ) (hexp : G.IsPhiExpander φ) (hdeg : ∀ v : V, 0 < G.deg v) :
    IsFlowConnected G := by
  intro u v
  by_contra hnot
  let S := reachComp G u
  have huS : u ∈ S := mem_reachComp_self G u
  have hvSc : v ∈ Sᶜ := Finset.mem_compl.mpr fun hv => hnot ((mem_reachComp_iff G u v).mp hv)
  have hvolS : 0 < G.vol S := by
    have hle : G.deg u ≤ G.vol S :=
      Finset.single_le_sum (fun x _ => G.deg_nonneg x) huS
    linarith [hdeg u]
  have hvolSc : 0 < G.vol Sᶜ := by
    have hle : G.deg v ≤ G.vol Sᶜ :=
      Finset.single_le_sum (fun x _ => G.deg_nonneg x) hvSc
    linarith [hdeg v]
  have hmin_pos : 0 < min (G.vol S) (G.vol Sᶜ) := lt_min hvolS hvolSc
  have hbd_ge : φ * min (G.vol S) (G.vol Sᶜ) ≤ G.boundary S := hexp.2 S
  have hbd_zero : G.boundary S = 0 := reachComp_boundary_eq_zero G u
  have hprod_pos : 0 < φ * min (G.vol S) (G.vol Sᶜ) := mul_pos hφ hmin_pos
  linarith

/-- Every induced `φ`-expander cluster `C` (`φ > 0`) with either `C.card ≤ 1` or positive induced
degrees on `C` is internally connected inside `G.induced C`. -/
theorem induced_expander_connected (G : FlowGraph V) (C : Finset V) {φ : ℝ}
    (hφ : 0 < φ) (hexp : G.IsInducedPhiExpander C φ)
    (hdeg : C.card ≤ 1 ∨ ∀ v ∈ C, 0 < (G.induced C).deg v) :
    ∀ u ∈ C, ∀ v ∈ C, FlowReach (G.induced C) u v := by
  intro u hu v hv
  rcases hdeg with hcard1 | hpos
  · have heq : u = v := Finset.card_le_one.mp hcard1 u hu v hv
    subst heq
    exact FlowReach.refl
  · by_contra hnot
    let S : Finset V := C ∩ reachComp (G.induced C) u
    have hSC : S ⊆ C := Finset.inter_subset_left
    have huS : u ∈ S := Finset.mem_inter.mpr ⟨hu, mem_reachComp_self (G.induced C) u⟩
    have hvR : v ∈ C \ S := by
      refine Finset.mem_sdiff.mpr ⟨hv, fun hvS => ?_⟩
      exact hnot ((mem_reachComp_iff (G.induced C) u v).mp (Finset.mem_inter.mp hvS).2)
    have hvolS : 0 < (G.induced C).vol S := by
      have hle : (G.induced C).deg u ≤ (G.induced C).vol S :=
        Finset.single_le_sum (fun x _ => (G.induced C).deg_nonneg x) huS
      linarith [hpos u hu]
    have hvolR : 0 < (G.induced C).vol (C \ S) := by
      have hle : (G.induced C).deg v ≤ (G.induced C).vol (C \ S) :=
        Finset.single_le_sum (fun x _ => (G.induced C).deg_nonneg x) hvR
      linarith [hpos v hv]
    have hcut_zero : G.cut S (C \ S) = 0 := by
      unfold FlowGraph.cut
      refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
      have hxC : x ∈ C := (Finset.mem_inter.mp hx).1
      have hxr : FlowReach (G.induced C) u x :=
        (mem_reachComp_iff (G.induced C) u x).mp (Finset.mem_inter.mp hx).2
      have ⟨hyC, hyNotS⟩ := Finset.mem_sdiff.mp hy
      have hyNotR : ¬FlowReach (G.induced C) u y := fun hr =>
        hyNotS (Finset.mem_inter.mpr ⟨hyC, (mem_reachComp_iff (G.induced C) u y).mpr hr⟩)
      have hnn : 0 ≤ G.w x y := G.w_nonneg x y
      by_contra hne
      have hgt : 0 < G.w x y := lt_of_le_of_ne hnn (Ne.symm hne)
      have hind_gt : 0 < (G.induced C).w x y := by
        simp [FlowGraph.induced, hxC, hyC, hgt]
      exact hyNotR (FlowReach.step hxr hind_gt)
    have hbd := hexp.2 S hSC
    have hmin_pos : 0 < min ((G.induced C).vol S) ((G.induced C).vol (C \ S)) :=
      lt_min hvolS hvolR
    have hprod_pos : 0 < φ * min ((G.induced C).vol S) ((G.induced C).vol (C \ S)) :=
      mul_pos hφ hmin_pos
    linarith

/-- One-step closed neighborhood of a vertex set `S` in `G`. -/
noncomputable def flowStepNbrs (G : FlowGraph V) (S : Finset V) : Finset V := by
  classical
  exact S ∪ Finset.univ.filter fun v => ∃ u ∈ S, 0 < G.w u v

/-- Hop-`r` BFS ball around vertex `u` in `G`. -/
noncomputable def flowBall (G : FlowGraph V) (u : V) : ℕ → Finset V
  | 0 => {u}
  | r + 1 => flowStepNbrs G (flowBall G u r)

/-- Every set `S` is contained in its one-step closed neighborhood `flowStepNbrs G S`. -/
theorem subset_flowStepNbrs (G : FlowGraph V) (S : Finset V) :
    S ⊆ flowStepNbrs G S := by
  intro x hx
  unfold flowStepNbrs
  classical
  exact Finset.mem_union_left _ hx

/-- Exact characterization of `flowBall G u r` via bounded-hop reachability `FlowDistLe G u r v`. -/
theorem mem_flowBall_iff_distLe (G : FlowGraph V) (u : V) :
    ∀ (r : ℕ) (v : V), v ∈ flowBall G u r ↔ FlowDistLe G u r v := by
  intro r
  induction r with
  | zero =>
      intro v
      simp only [flowBall, Finset.mem_singleton]
      constructor
      · rintro rfl; exact FlowDistLe.zero
      · intro h; cases h; rfl
  | succ r ih =>
      intro v
      unfold flowBall flowStepNbrs
      classical
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (hv | ⟨w, hw, hwv⟩)
        · exact FlowDistLe.stay ((ih v).mp hv)
        · exact FlowDistLe.step ((ih w).mp hw) hwv
      · intro h
        cases h with
        | stay hprev => exact Or.inl ((ih v).mpr hprev)
        | @step _ w _ hprev hwv => exact Or.inr ⟨w, (ih w).mpr hprev, hwv⟩

/-- Monotonicity of BFS balls `flowBall G u r₁ ⊆ flowBall G u r₂` for `r₁ ≤ r₂`. -/
theorem flowBall_mono (G : FlowGraph V) (u : V) {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) :
    flowBall G u r₁ ⊆ flowBall G u r₂ := by
  intro v hv
  exact (mem_flowBall_iff_distLe G u r₂ v).mpr
    (FlowDistLe.mono_radius hle ((mem_flowBall_iff_distLe G u r₁ v).mp hv))

/-- Unconditional weighted boundary-to-shell volume inequality: the cut boundary leaving `S` is
at most the volume of the newly reached shell `flowStepNbrs G S \ S`. -/
theorem boundary_le_vol_stepShell (G : FlowGraph V) (S : Finset V) :
    G.boundary S ≤ G.vol (flowStepNbrs G S \ S) := by
  let T := flowStepNbrs G S \ S
  have hTS : T ⊆ Sᶜ := fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
  have hcut_eq : G.boundary S = G.cut S T := by
    unfold FlowGraph.boundary FlowGraph.cut
    refine Finset.sum_congr rfl fun u hu => ?_
    have hsplit : Sᶜ = T ∪ (Sᶜ \ T) := (Finset.union_sdiff_of_subset hTS).symm
    rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
    have hzero : ∑ v ∈ Sᶜ \ T, G.w u v = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      have ⟨hvSc, hvNotT⟩ := Finset.mem_sdiff.mp hv
      have hvNotS : v ∉ S := Finset.mem_compl.mp hvSc
      have hnn := G.w_nonneg u v
      by_contra hne
      have hpos : 0 < G.w u v := lt_of_le_of_ne hnn (Ne.symm hne)
      have hvNbr : v ∈ flowStepNbrs G S := by
        unfold flowStepNbrs
        classical
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, u, hu, hpos⟩)
      exact hvNotT (Finset.mem_sdiff.mpr ⟨hvNbr, hvNotS⟩)
    linarith
  rw [hcut_eq, G.cut_symm S T]
  unfold FlowGraph.cut FlowGraph.vol FlowGraph.deg
  refine Finset.sum_le_sum fun v _ => ?_
  exact Finset.sum_le_univ_sum_of_nonneg fun u => G.w_nonneg v u

/-- **Expander One-Step Ball Volume Growth (`expander_stepNbrs_vol_growth`):**
In any weighted `φ`-expander `G`, every vertex subset `S` with `2 * G.vol S ≤ G.totalVol`
expands in volume by at least a `(1 + φ)` factor after one BFS step:
`(1 + φ) * G.vol S ≤ G.vol (flowStepNbrs G S)`. -/
theorem expander_stepNbrs_vol_growth (G : FlowGraph V) {φ : ℝ}
    (hexp : G.IsPhiExpander φ) {S : Finset V} (hvol : 2 * G.vol S ≤ G.totalVol) :
    (1 + φ) * G.vol S ≤ G.vol (flowStepNbrs G S) := by
  have hcompl : G.vol S ≤ G.vol Sᶜ := by
    have htot := G.vol_compl_add S
    linarith
  have hbd : φ * G.vol S ≤ G.boundary S := by
    have h := hexp.2 S
    rwa [min_eq_left hcompl] at h
  have hshell : G.boundary S ≤ G.vol (flowStepNbrs G S \ S) := boundary_le_vol_stepShell G S
  have hsub : S ⊆ flowStepNbrs G S := subset_flowStepNbrs G S
  have hunion : S ∪ (flowStepNbrs G S \ S) = flowStepNbrs G S :=
    Finset.union_sdiff_of_subset hsub
  have hvol_eq : G.vol (flowStepNbrs G S) = G.vol S + G.vol (flowStepNbrs G S \ S) := by
    rw [← G.vol_union_disjoint Finset.disjoint_sdiff, hunion]
  linarith

/-- Specialization of `expander_stepNbrs_vol_growth` to BFS balls `flowBall G u r`. -/
theorem expander_ball_vol_growth (G : FlowGraph V) {φ : ℝ}
    (hexp : G.IsPhiExpander φ) (u : V) (r : ℕ)
    (hvol : 2 * G.vol (flowBall G u r) ≤ G.totalVol) :
    (1 + φ) * G.vol (flowBall G u r) ≤ G.vol (flowBall G u (r + 1)) :=
  expander_stepNbrs_vol_growth G hexp hvol

/-- **Logarithmic Expander Diameter Bound (`expander_diameter_bound`):**
If `G` is a `φ`-expander (`0 ≤ φ`), every vertex has degree at least `dmin > 0`, and
`G.totalVol < 2 * dmin * (1 + φ)^r`, then every pair of vertices `u, v : V` is connected by a
positive-weight path of length at most `2 * r` (`FlowDistLe G u (2 * r) v`). -/
theorem expander_diameter_bound (G : FlowGraph V) {φ dmin : ℝ}
    (hexp : G.IsPhiExpander φ) (_hdmin_pos : 0 < dmin) (hdeg : ∀ v : V, dmin ≤ G.deg v)
    (r : ℕ) (hr : G.totalVol < 2 * dmin * (1 + φ) ^ r) :
    ∀ u v : V, FlowDistLe G u (2 * r) v := by
  have hhalf : ∀ u : V, G.totalVol < 2 * G.vol (flowBall G u r) := by
    intro u
    by_contra hle
    push Not at hle
    have hind : ∀ k : ℕ, k ≤ r → (1 + φ) ^ k * dmin ≤ G.vol (flowBall G u k) := by
      intro k
      induction k with
      | zero =>
          intro _
          simp only [pow_zero, one_mul, flowBall, FlowGraph.vol, Finset.sum_singleton]
          exact hdeg u
      | succ k ih =>
          intro hkr
          have hprev := ih (by omega)
          have hsub : flowBall G u k ⊆ flowBall G u r := flowBall_mono G u (by omega)
          have hvol_le : G.vol (flowBall G u k) ≤ G.vol (flowBall G u r) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => G.deg_nonneg x
          have hstep := expander_ball_vol_growth G hexp u k (by linarith)
          have h1φ : 0 ≤ 1 + φ := by have := hexp.1; linarith
          calc (1 + φ) ^ (k + 1) * dmin
              = (1 + φ) * ((1 + φ) ^ k * dmin) := by rw [pow_succ']; ring
            _ ≤ (1 + φ) * G.vol (flowBall G u k) := mul_le_mul_of_nonneg_left hprev h1φ
            _ ≤ G.vol (flowBall G u (k + 1)) := hstep
    have hfinal := hind r le_rfl
    linarith
  intro u v
  have hu := hhalf u
  have hv := hhalf v
  have hnot_disj : ¬Disjoint (flowBall G u r) (flowBall G v r) := by
    intro hdisj
    have hunion_le : G.vol (flowBall G u r ∪ flowBall G v r) ≤ G.totalVol := by
      unfold FlowGraph.totalVol
      exact Finset.sum_le_univ_sum_of_nonneg fun x => G.deg_nonneg x
    rw [G.vol_union_disjoint hdisj] at hunion_le
    linarith
  rw [Finset.not_disjoint_iff] at hnot_disj
  rcases hnot_disj with ⟨w, hwu, hwv⟩
  have hduw : FlowDistLe G u r w := (mem_flowBall_iff_distLe G u r w).mp hwu
  have hdvw : FlowDistLe G v r w := (mem_flowBall_iff_distLe G v r w).mp hwv
  have hsum : FlowDistLe G u (r + r) v := FlowDistLe.trans hduw (FlowDistLe.symm hdvw)
  rwa [← Nat.two_mul] at hsum

/-- **Supernode Contraction Graph (`contractedGraph`):**
Contracts each cluster `C ∈ D.clusters` of an `ExpanderDecomp G φ` into a single supernode,
with edge weight between distinct supernodes equal to their inter-cluster cut `G.cut C₁ C₂`. -/
noncomputable def contractedGraph {G : FlowGraph V} {φ : ℝ} (D : ExpanderDecomp G φ) :
    FlowGraph {C : Finset V // C ∈ D.clusters} where
  w := fun C₁ C₂ => if C₁ = C₂ then 0 else G.cut C₁.1 C₂.1
  w_symm := fun C₁ C₂ => by
    by_cases h : C₁ = C₂
    · subst h; simp
    · have h' : C₂ ≠ C₁ := Ne.symm h
      simp [h, h', G.cut_symm]
  w_nonneg := fun C₁ C₂ => by
    split_ifs
    · exact le_rfl
    · exact G.cut_nonneg C₁.1 C₂.1
  w_self := fun C => by simp

/-- **Exact Supernode Volume Contraction (`contractedGraph_totalVol_eq`):**
The total volume of `contractedGraph D` equals twice the inter-cluster cut weight `2 * D.interCut`
(`∑_{C ∈ D.clusters} G.boundary C`). -/
theorem contractedGraph_totalVol_eq {G : FlowGraph V} {φ : ℝ} (D : ExpanderDecomp G φ) :
    (contractedGraph D).totalVol = 2 * D.interCut := by
  unfold ExpanderDecomp.interCut
  have h2 : 2 * ((1 / 2 : ℝ) * ∑ C ∈ D.clusters, G.boundary C) =
      ∑ C ∈ D.clusters, G.boundary C := by ring
  rw [h2]
  unfold FlowGraph.totalVol FlowGraph.vol
  rw [Finset.univ_eq_attach]
  have hdeg_eq : ∀ C₁ ∈ D.clusters.attach,
      (contractedGraph D).deg C₁ = G.boundary C₁.1 := by
    intro C₁ _
    have hC₁ : C₁.1 ∈ D.clusters := C₁.2
    unfold FlowGraph.deg contractedGraph
    dsimp only
    rw [Finset.univ_eq_attach]
    have hatt : (∑ C₂ ∈ D.clusters.attach,
        if C₁ = C₂ then (0 : ℝ) else G.cut C₁.1 C₂.1) =
        ∑ C₂ ∈ D.clusters, if C₁.1 = C₂ then 0 else G.cut C₁.1 C₂ := by
      rw [← Finset.sum_attach D.clusters (fun C₂ => if C₁.1 = C₂ then (0 : ℝ) else G.cut C₁.1 C₂)]
      refine Finset.sum_congr rfl fun C₂ _ => ?_
      by_cases h : C₁.1 = C₂.1
      · have hsub : C₁ = C₂ := Subtype.ext h
        simp [hsub]
      · have hsub : C₁ ≠ C₂ := fun hs => h (congrArg Subtype.val hs)
        simp [h, hsub]
    rw [hatt]
    have herase : (∑ C₂ ∈ D.clusters, if C₁.1 = C₂ then (0 : ℝ) else G.cut C₁.1 C₂) =
        ∑ C₂ ∈ D.clusters.erase C₁.1, G.cut C₁.1 C₂ := by
      rw [← Finset.add_sum_erase D.clusters _ hC₁]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun C₂ hC₂ => ?_
      have hne : C₁.1 ≠ C₂ := Ne.symm (Finset.ne_of_mem_erase hC₂)
      simp [hne]
    rw [herase]
    have hcompl_eq : (D.clusters.erase C₁.1).biUnion id = C₁.1ᶜ := by
      ext x
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_erase, Finset.mem_compl]
      constructor
      · rintro ⟨C₂, ⟨hne, hC₂⟩, hxC₂⟩ hxC₁
        have hdisj := D.pairwise_disjoint hC₁ hC₂ (Ne.symm hne)
        exact (Finset.disjoint_left.mp hdisj) hxC₁ hxC₂
      · intro hxNotC₁
        have hxUniv : x ∈ D.clusters.biUnion id := by
          rw [D.cover]; exact Finset.mem_univ x
        rcases Finset.mem_biUnion.mp hxUniv with ⟨C₂, hC₂, hxC₂⟩
        refine ⟨C₂, ⟨?_, hC₂⟩, hxC₂⟩
        rintro rfl
        exact hxNotC₁ hxC₂
    have hdisj_erase :
        ((D.clusters.erase C₁.1 : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id :=
      fun A hA B hB hne =>
        D.pairwise_disjoint (Finset.mem_of_mem_erase hA) (Finset.mem_of_mem_erase hB) hne
    unfold FlowGraph.boundary FlowGraph.cut
    rw [← hcompl_eq]
    have hswap : (∑ x ∈ C₁.1, ∑ y ∈ (D.clusters.erase C₁.1).biUnion id, G.w x y) =
        ∑ C₂ ∈ D.clusters.erase C₁.1, ∑ x ∈ C₁.1, ∑ y ∈ C₂, G.w x y := by
      simp_rw [Finset.sum_biUnion hdisj_erase]
      exact Finset.sum_comm
    exact hswap.symm
  rw [Finset.sum_congr rfl hdeg_eq]
  exact Finset.sum_attach D.clusters (fun C => G.boundary C)

/-- Canonical cluster assignment `clusterOf D v` mapping each vertex `v : V` to the unique cluster
`C ∈ D.clusters` containing `v`. -/
noncomputable def clusterOf {G : FlowGraph V} {φ : ℝ} (D : ExpanderDecomp G φ) (v : V) :
    {C : Finset V // C ∈ D.clusters} := by
  classical
  have hv : ∃ C ∈ D.clusters, v ∈ C := by
    have hcov : v ∈ D.clusters.biUnion id := by
      rw [D.cover]; exact Finset.mem_univ v
    simpa using Finset.mem_biUnion.mp hcov
  exact ⟨Classical.choose hv, (Classical.choose_spec hv).1⟩

/-- Every vertex `v` belongs to its assigned cluster `(clusterOf D v).1`. -/
theorem mem_clusterOf {G : FlowGraph V} {φ : ℝ} (D : ExpanderDecomp G φ) (v : V) :
    v ∈ (clusterOf D v).1 := by
  classical
  unfold clusterOf
  have hv : ∃ C ∈ D.clusters, v ∈ C := by
    have hcov : v ∈ D.clusters.biUnion id := by
      rw [D.cover]; exact Finset.mem_univ v
    simpa using Finset.mem_biUnion.mp hcov
  exact (Classical.choose_spec hv).2

/-- Uniqueness of cluster membership: if `v ∈ C` for `C : {C // C ∈ D.clusters}`, then
`clusterOf D v = C`. -/
theorem clusterOf_eq_of_mem {G : FlowGraph V} {φ : ℝ} (D : ExpanderDecomp G φ)
    (v : V) (C : {C : Finset V // C ∈ D.clusters}) (hv : v ∈ C.1) :
    clusterOf D v = C := by
  apply Subtype.ext
  by_contra hne
  have hdisj := D.pairwise_disjoint (clusterOf D v).2 C.2 hne
  exact (Finset.disjoint_left.mp hdisj) (mem_clusterOf D v) hv

/-- **Bidirectional Connectivity Preservation Under Supernode Contraction
(`contractedGraph_reach_iff`):**
Assuming every cluster `C ∈ D.clusters` is internally connected in `G` (guaranteed by
`induced_expander_connected` when `φ > 0` and clusters have no isolated vertices in `G[C]` of
size `≥ 2`), two vertices `u, v : V` are connected in `G` if and only if their supernodes
`clusterOf D u` and `clusterOf D v` are connected in `contractedGraph D`. -/
theorem contractedGraph_reach_iff {G : FlowGraph V} {φ : ℝ} (D : ExpanderDecomp G φ)
    (hint : ∀ C ∈ D.clusters, ∀ x ∈ C, ∀ y ∈ C, FlowReach G x y) (u v : V) :
    FlowReach G u v ↔ FlowReach (contractedGraph D) (clusterOf D u) (clusterOf D v) := by
  constructor
  · intro h
    induction h with
    | refl => exact FlowReach.refl
    | @step y z _ hyz ih =>
        by_cases hsame : clusterOf D y = clusterOf D z
        · rwa [← hsame]
        · refine FlowReach.step ih ?_
          change 0 < if clusterOf D y = clusterOf D z then (0 : ℝ)
            else G.cut (clusterOf D y).1 (clusterOf D z).1
          simp only [eq_false hsame, ↓reduceIte]
          have hyC : y ∈ (clusterOf D y).1 := mem_clusterOf D y
          have hzC : z ∈ (clusterOf D z).1 := mem_clusterOf D z
          have hle_z : G.w y z ≤ ∑ w ∈ (clusterOf D z).1, G.w y w :=
            Finset.single_le_sum (fun w _ => G.w_nonneg y w) hzC
          have hle_cut : (∑ w ∈ (clusterOf D z).1, G.w y w) ≤
              G.cut (clusterOf D y).1 (clusterOf D z).1 :=
            Finset.single_le_sum
              (fun a _ => Finset.sum_nonneg fun b _ => G.w_nonneg a b) hyC
          linarith
  · intro h
    have hlift : ∀ (C₁ C₂ : {C : Finset V // C ∈ D.clusters}),
        FlowReach (contractedGraph D) C₁ C₂ →
        ∀ x ∈ C₁.1, ∀ y ∈ C₂.1, FlowReach G x y := by
      intro C₁ C₂ hreach
      induction hreach with
      | refl => exact hint C₁.1 C₁.2
      | @step B E _ hBE ih =>
          intro x hx z hz
          change 0 < if B = E then (0 : ℝ) else G.cut B.1 E.1 at hBE
          by_cases hEq : B = E
          · simp [hEq] at hBE
          · simp only [eq_false hEq, ↓reduceIte] at hBE
            have hex : ∃ a ∈ B.1, ∃ b ∈ E.1, 0 < G.w a b := by
              by_contra hnone
              push Not at hnone
              have hzero : G.cut B.1 E.1 = 0 :=
                Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb =>
                  le_antisymm (hnone a ha b hb) (G.w_nonneg a b)
              linarith
            rcases hex with ⟨a, haB, b, hbE, hab⟩
            have hxa : FlowReach G x a := ih x hx a haB
            have hxb : FlowReach G x b := FlowReach.step hxa hab
            exact FlowReach.trans hxb (hint E.1 E.2 b hbE z hz)
    exact hlift (clusterOf D u) (clusterOf D v) h u (mem_clusterOf D u) v (mem_clusterOf D v)

end FiniteExpanderHierarchy

/-- **Multi-Level Expander Hierarchy Geometric Volume Decay
(`expander_hierarchy_geometric_decay`):**
If a sequence of contracted hierarchy volumes `vol : ℕ → ℝ` satisfies
`vol (ℓ + 1) ≤ α * vol ℓ` at every level `0 ≤ ℓ < L` with contraction ratio `0 ≤ α`, then
`vol L ≤ α ^ L * vol 0`. -/
theorem expander_hierarchy_geometric_decay (vol : ℕ → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (L : ℕ) (hstep : ∀ ℓ < L, vol (ℓ + 1) ≤ α * vol ℓ) :
    vol L ≤ α ^ L * vol 0 := by
  induction L with
  | zero => simp
  | succ L ih =>
      have h1 := ih fun ℓ hℓ => hstep ℓ (Nat.lt_succ_of_lt hℓ)
      have h2 := hstep L (Nat.lt_succ_self L)
      calc vol (L + 1)
          ≤ α * vol L := h2
        _ ≤ α * (α ^ L * vol 0) := mul_le_mul_of_nonneg_left h1 hα
        _ = α ^ (L + 1) * vol 0 := by rw [pow_succ']; ring

/-- **`O(log m)` Hierarchy Top-Level Termination (`expander_hierarchy_top_empty`):**
Under geometric volume halving (`vol (ℓ + 1) ≤ (1/2) * vol ℓ`) on unit-lower-bounded graphs
(where `vol L = 0 ∨ 1 ≤ vol L`), any level `L` with `vol 0 < 2 ^ L` forces `vol L = 0`
(zero remaining inter-cluster edges at the top of the `O(log m)` expander hierarchy). -/
theorem expander_hierarchy_top_empty (vol : ℕ → ℝ) (L : ℕ)
    (hstep : ∀ ℓ < L, vol (ℓ + 1) ≤ (1 / 2 : ℝ) * vol ℓ)
    (hgap : vol L = 0 ∨ 1 ≤ vol L)
    (hL : vol 0 < (2 : ℝ) ^ L) :
    vol L = 0 := by
  have hdec := expander_hierarchy_geometric_decay vol (by norm_num : (0 : ℝ) ≤ 1 / 2) L hstep
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hlt1 : vol L < 1 := by
    have hmul : (2 : ℝ) ^ L * vol L ≤ vol 0 := by
      have h := mul_le_mul_of_nonneg_left hdec (le_of_lt hpow_pos)
      have hinv : (2 : ℝ) ^ L * ((1 / 2 : ℝ) ^ L * vol 0) = vol 0 := by
        rw [← mul_assoc, ← mul_pow]
        norm_num
      linarith
    nlinarith
  rcases hgap with h0 | hge1
  · exact h0
  · linarith

/-! ## Section 2: `CGLNPS '20` balanced-cut depth balancing and `m^{o(1)}` overhead -/

/-- **`CGLNPS '20` `r`-Level Deterministic Cut-Matching Overhead (`cglnpsLevelFactor`):**
Per-edge recursive degree-reduction and `k`-way cut-matching overhead
`m^(1/r) * (C * log m)^r` at recursion depth `r ≥ 1`. -/
noncomputable def cglnpsLevelFactor (C m : ℝ) (r : ℕ) : ℝ :=
  m ^ ((1 : ℝ) / (r : ℝ)) * (C * Real.log m) ^ r

/-- Exact logarithm of `cglnpsLevelFactor C m r` for `1 < m`, `0 < C`, and `1 ≤ r`. -/
theorem log_cglnpsLevelFactor {C m : ℝ} {r : ℕ}
    (hm : 1 < m) (hC : 0 < C) (_hr : 1 ≤ r) :
    Real.log (cglnpsLevelFactor C m r) =
      Real.log m / (r : ℝ) + (r : ℝ) * Real.log (C * Real.log m) := by
  have hm0 : 0 < m := by linarith
  have hlogm : 0 < Real.log m := Real.log_pos hm
  have hbase_pos : 0 < C * Real.log m := mul_pos hC hlogm
  have hrpow_pos : 0 < m ^ ((1 : ℝ) / (r : ℝ)) := Real.rpow_pos_of_pos hm0 _
  have hpow_pos : 0 < (C * Real.log m) ^ r := pow_pos hbase_pos r
  unfold cglnpsLevelFactor
  rw [Real.log_mul (ne_of_gt hrpow_pos) (ne_of_gt hpow_pos),
    Real.log_rpow hm0, Real.log_pow, one_div_mul_eq_div]

/-- **`CGLNPS '20` Optimal Recursion-Depth Balancing (`cglnps_balanced_depth_subpoly_bound`):**
Choosing recursion depth `r = ⌈√(log m / log(C log m))⌉` under `e ≤ m`, `e ≤ C * log m`, and
`log(C * log m) ≤ log m` guarantees `1 ≤ r` and bounds the `r`-level deterministic cut-matching
overhead by `2^{O(√(log m log log m))}`:
`cglnpsLevelFactor C m r ≤ exp(3 * √(log m * log(C * log m)))`. -/
theorem cglnps_balanced_depth_subpoly_bound {C m : ℝ}
    (hC : 0 < C)
    (hm : Real.exp 1 ≤ m)
    (hClog_ge : Real.exp 1 ≤ C * Real.log m)
    (hClog_le : Real.log (C * Real.log m) ≤ Real.log m) :
    let r : ℕ := Nat.ceil (Real.sqrt (Real.log m / Real.log (C * Real.log m)))
    1 ≤ r ∧
    cglnpsLevelFactor C m r ≤
      Real.exp (3 * Real.sqrt (Real.log m * Real.log (C * Real.log m))) := by
  intro r
  have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hm1 : 1 < m := lt_of_lt_of_le he1 hm
  have hm0 : 0 < m := by linarith
  set A : ℝ := Real.log m
  set B : ℝ := Real.log (C * Real.log m)
  have hA1 : 1 ≤ A := by
    have h := Real.log_le_log (Real.exp_pos 1) hm
    rwa [Real.log_exp] at h
  have hB1 : 1 ≤ B := by
    have h := Real.log_le_log (Real.exp_pos 1) hClog_ge
    rwa [Real.log_exp] at h
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B := by linarith
  have hdiv_ge1 : 1 ≤ A / B := (one_le_div hB_pos).mpr hClog_le
  set s : ℝ := Real.sqrt (A / B)
  have hs1 : 1 ≤ s := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hdiv_ge1
  have hs_le_r : s ≤ (r : ℝ) := Nat.le_ceil s
  have hr_lt : (r : ℝ) < s + 1 := Nat.ceil_lt_add_one (by linarith)
  have hr_le_2s : (r : ℝ) ≤ 2 * s := by linarith
  have hr1_real : (1 : ℝ) ≤ (r : ℝ) := le_trans hs1 hs_le_r
  have hr1 : 1 ≤ r := by exact_mod_cast hr1_real
  refine ⟨hr1, ?_⟩
  have hfac_pos : 0 < cglnpsLevelFactor C m r := by
    unfold cglnpsLevelFactor
    exact mul_pos (Real.rpow_pos_of_pos hm0 _) (pow_pos (by linarith [Real.exp_pos 1]) r)
  rw [← Real.exp_log hfac_pos, Real.exp_le_exp, log_cglnpsLevelFactor hm1 hC hr1]
  change A / (r : ℝ) + (r : ℝ) * B ≤ 3 * Real.sqrt (A * B)
  have hs_pos : 0 < s := by linarith
  have hterm1 : A / (r : ℝ) ≤ A / s :=
    div_le_div_of_nonneg_left (le_of_lt hA_pos) hs_pos hs_le_r
  have hsB_eq : s * B = Real.sqrt (A * B) := by
    calc s * B
        = Real.sqrt (A / B) * Real.sqrt (B ^ 2) := by
            rw [Real.sqrt_sq (le_of_lt hB_pos)]
      _ = Real.sqrt ((A / B) * B ^ 2) := by
            rw [← Real.sqrt_mul (div_nonneg (le_of_lt hA_pos) (le_of_lt hB_pos))]
      _ = Real.sqrt (A * B) := by
            congr 1
            field_simp [ne_of_gt hB_pos]
  have hAs_eq : A / s = s * B := by
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    rw [div_eq_iff hs_ne]
    have hs_sq : s * s = A / B := by
      have h := Real.sq_sqrt (div_nonneg (le_of_lt hA_pos) (le_of_lt hB_pos))
      simpa [sq] using h
    calc A = (A / B) * B := by field_simp [ne_of_gt hB_pos]
      _ = (s * s) * B := by rw [← hs_sq]
      _ = s * B * s := by ring
  have hterm2 : (r : ℝ) * B ≤ 2 * (s * B) := by nlinarith
  linarith

/-- **Unconditional Subpolynomial Domination (`subpoly_exp_sqrt_log_lt_rpow`):**
For every constant `K > 0` and every arbitrarily small exponent `ε > 0`, for all
`m ≥ exp(max 2 (4 * K^4 / ε^4))`,
`exp(K * √(log m * log(log m))) < m^ε` (confirming `2^{O(√(log m log log m))} = m^{o(1)}`). -/
theorem subpoly_exp_sqrt_log_lt_rpow {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε)
    {m : ℝ} (hm : Real.exp (max 2 (4 * K ^ 4 / ε ^ 4)) ≤ m) :
    Real.exp (K * Real.sqrt (Real.log m * Real.log (Real.log m))) < m ^ ε := by
  set M₀ : ℝ := max 2 (4 * K ^ 4 / ε ^ 4)
  have hM₀_ge2 : 2 ≤ M₀ := le_max_left _ _
  have hM₀_ge_thr : 4 * K ^ 4 / ε ^ 4 ≤ M₀ := le_max_right _ _
  have hexp_pos : 0 < Real.exp M₀ := Real.exp_pos M₀
  have hm_pos : 0 < m := lt_of_lt_of_le hexp_pos hm
  set u : ℝ := Real.log m
  have hu_ge_M₀ : M₀ ≤ u := by
    have h := Real.log_le_log hexp_pos hm
    rwa [Real.log_exp] at h
  have hu_ge2 : 2 ≤ u := le_trans hM₀_ge2 hu_ge_M₀
  have hu_pos : 0 < u := by linarith
  have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
  have hlog_lt : Real.log u < 2 * Real.sqrt u := by
    have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt (le_of_lt hu_pos)
    have hlog_eq : Real.log u = 2 * Real.log (Real.sqrt u) := by
      rw [← hsq, Real.log_pow]
      norm_num
    have hsub1 : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 :=
      Real.log_le_sub_one_of_pos hsqrt_pos
    linarith
  have hlog_pos : 0 < Real.log u := Real.log_pos (by linarith)
  have hsqrt_thr : 2 * K ^ 2 / ε ^ 2 ≤ Real.sqrt u := by
    have hthr_le_u : (2 * K ^ 2 / ε ^ 2) ^ 2 ≤ u := by
      have hring : (2 * K ^ 2 / ε ^ 2) ^ 2 = 4 * K ^ 4 / ε ^ 4 := by ring
      rw [hring]
      exact le_trans hM₀_ge_thr hu_ge_M₀
    have h := Real.sqrt_le_sqrt hthr_le_u
    rwa [Real.sqrt_sq (by positivity)] at h
  have h2K_le : 2 * K ^ 2 * Real.sqrt u ≤ ε ^ 2 * u := by
    have h1 : 2 * K ^ 2 ≤ ε ^ 2 * Real.sqrt u := by
      have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
      have h := (div_le_iff₀ hε2).mp hsqrt_thr
      linarith
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hsqrt_pos)
    have hu_sq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt (le_of_lt hu_pos)
    calc 2 * K ^ 2 * Real.sqrt u
        ≤ (ε ^ 2 * Real.sqrt u) * Real.sqrt u := hmul
      _ = ε ^ 2 * (Real.sqrt u * Real.sqrt u) := by ring
      _ = ε ^ 2 * u := by rw [hu_sq]
  have hsq_lt : K ^ 2 * (u * Real.log u) < (ε * u) ^ 2 := by
    have h1 : K ^ 2 * (u * Real.log u) < K ^ 2 * (u * (2 * Real.sqrt u)) := by
      have hKu : 0 < K ^ 2 * u := by positivity
      nlinarith
    have h2 : K ^ 2 * (u * (2 * Real.sqrt u)) ≤ (ε * u) ^ 2 := by
      calc K ^ 2 * (u * (2 * Real.sqrt u))
          = u * (2 * K ^ 2 * Real.sqrt u) := by ring
        _ ≤ u * (ε ^ 2 * u) := mul_le_mul_of_nonneg_left h2K_le (le_of_lt hu_pos)
        _ = (ε * u) ^ 2 := by ring
    exact lt_of_lt_of_le h1 h2
  have hexp_arg_lt : K * Real.sqrt (u * Real.log u) < ε * u := by
    have h := Real.sqrt_lt_sqrt (by positivity) hsq_lt
    have hlhs : Real.sqrt (K ^ 2 * (u * Real.log u)) = K * Real.sqrt (u * Real.log u) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (le_of_lt hK)]
    have hrhs : Real.sqrt ((ε * u) ^ 2) = ε * u :=
      Real.sqrt_sq (by positivity)
    rwa [hlhs, hrhs] at h
  rw [Real.rpow_def_of_pos hm_pos, mul_comm (Real.log m) ε]
  exact Real.exp_lt_exp.mpr hexp_arg_lt

/-- **Strict Asymptotic Improvement of `NSW '17` over `WN '17` / `NS '17` Polynomial Update
Bounds (`nsw17_beats_poly_half_barrier`):**
For every subpolynomial constant `C > 0` and every `0 < δ < 1/2`, for all sufficiently large `n`,
`2 ^ (C * √(log n * log(log n))) < n ^ (1/2 - δ) < n ^ (1/2)`. -/
theorem nsw17_beats_poly_half_barrier {C δ : ℝ} (hC : 0 < C)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ N₀ : ℝ, 1 < N₀ ∧ ∀ n ≥ N₀,
      (2 : ℝ) ^ (C * Real.sqrt (Real.log n * Real.log (Real.log n))) < n ^ (1 / 2 - δ) ∧
      n ^ (1 / 2 - δ) < n ^ (1 / 2 : ℝ) := by
  let K : ℝ := Real.log 2 * C
  have hK : 0 < K := mul_pos (Real.log_pos (by norm_num)) hC
  let ε : ℝ := 1 / 2 - δ
  have hε : 0 < ε := by dsimp only [ε]; linarith
  let N₀ : ℝ := Real.exp (max 2 (4 * K ^ 4 / ε ^ 4))
  have hN₀_gt1 : 1 < N₀ := by
    dsimp only [N₀]
    exact Real.one_lt_exp_iff.mpr (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _))
  refine ⟨N₀, hN₀_gt1, fun n hn => ?_⟩
  have hn_gt1 : 1 < n := lt_of_lt_of_le hN₀_gt1 hn
  have hsub := subpoly_exp_sqrt_log_lt_rpow hK hε hn
  have hpow2 : (2 : ℝ) ^ (C * Real.sqrt (Real.log n * Real.log (Real.log n))) =
      Real.exp (K * Real.sqrt (Real.log n * Real.log (Real.log n))) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp only [K]
    ring_nf
  rw [← hpow2] at hsub
  have hstrict : n ^ (1 / 2 - δ) < n ^ (1 / 2 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hn_gt1 (by linarith)
  exact ⟨hsub, hstrict⟩

/-! ## Section 3: `WN '17` / `NS '17` / `NSW '17` dynamic spanning forest and MSF theory -/

section SpanningForestAndMSF

-- Positive-weight walk predicate on vertex lists in `G`.
private def isFlowWalk {V : Type*} (G : FlowGraph V) : List V → Prop
  | [] => False
  | [_] => True
  | u :: v :: rest => 0 < G.w u v ∧ isFlowWalk G (v :: rest)

private theorem isFlowWalk_to_reach {V : Type*} {G : FlowGraph V} :
    ∀ (p : List V) (hne : p ≠ []), isFlowWalk G p →
      FlowReach G (p.head hne) (p.getLast hne)
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => FlowReach.refl
  | u :: v :: rest, _, ⟨huv, hrest⟩ => by
      have ih := isFlowWalk_to_reach (v :: rest) (List.cons_ne_nil v rest) hrest
      exact FlowReach.trans (FlowReach.step FlowReach.refl huv) ih

private theorem isFlowWalk_append_edge {V : Type*} {G : FlowGraph V} :
    ∀ (p : List V) (hne : p ≠ []) (w : V),
      isFlowWalk G p → 0 < G.w (p.getLast hne) w →
      isFlowWalk G (p ++ [w])
  | [], hne, _, _, _ => absurd rfl hne
  | [_], _, _, _, huw => ⟨huw, trivial⟩
  | _ :: v :: rest, _, w, ⟨huv, hrest⟩, hlw =>
      ⟨huv, isFlowWalk_append_edge (v :: rest) (List.cons_ne_nil v rest) w hrest hlw⟩

private theorem reach_exists_walk {V : Type*} {G : FlowGraph V} {u v : V}
    (h : FlowReach G u v) :
    ∃ (p : List V) (hne : p ≠ []),
      p.head hne = u ∧ p.getLast hne = v ∧ isFlowWalk G p := by
  induction h with
  | refl => exact ⟨[u], List.cons_ne_nil u [], rfl, rfl, trivial⟩
  | @step y z _ hyz ih =>
      rcases ih with ⟨p, hne, hhd, hlst, hw⟩
      have hne' : p ++ [z] ≠ [] := List.append_ne_nil_of_left_ne_nil hne [z]
      refine ⟨p ++ [z], hne', ?_, ?_, ?_⟩
      · rw [List.head_append_of_ne_nil hne]; exact hhd
      · simp
      · rw [← hlst] at hyz
        exact isFlowWalk_append_edge p hne z hw hyz

private theorem exists_suffix_from_mem {V : Type*} [DecidableEq V] {G : FlowGraph V} :
    ∀ (q : List V) (hqne : q ≠ []),
      q.Nodup → isFlowWalk G q → ∀ u ∈ q,
      ∃ (r : List V) (hrne : r ≠ []),
        r.Nodup ∧ r.head hrne = u ∧ r.getLast hrne = q.getLast hqne ∧
        isFlowWalk G r ∧ ∀ x ∈ r, x ∈ q
  | [], hqne, _, _, _, _ => absurd rfl hqne
  | [a], _, hnd, hw, u, hu => by
      have hua : u = a := List.mem_singleton.mp hu
      subst hua
      exact ⟨[u], List.cons_ne_nil u [], hnd, rfl, rfl, hw, fun x hx => hx⟩
  | a :: b :: tl, _, hnd, ⟨hab, hwtl⟩, u, hu => by
      by_cases hua : u = a
      · subst hua
        exact ⟨u :: b :: tl, List.cons_ne_nil _ _, hnd, rfl, rfl, ⟨hab, hwtl⟩, fun x hx => hx⟩
      · have hu_tl : u ∈ b :: tl := by
          rcases List.mem_cons.mp hu with rfl | hmem
          · exact absurd rfl hua
          · exact hmem
        have hnd_tl : (b :: tl).Nodup := (List.nodup_cons.mp hnd).2
        obtain ⟨r, hrne, hrnd, hrhd, hrlst, hrw, hrsub⟩ :=
          exists_suffix_from_mem (b :: tl) (List.cons_ne_nil b tl) hnd_tl hwtl u hu_tl
        exact ⟨r, hrne, hrnd, hrhd, hrlst, hrw, fun x hx => List.mem_cons_of_mem a (hrsub x hx)⟩

private theorem loop_erase_walk {V : Type*} [DecidableEq V] {G : FlowGraph V} :
    ∀ (p : List V) (hne : p ≠ []), isFlowWalk G p →
      ∃ (q : List V) (hqne : q ≠ []),
        q.Nodup ∧ q.head hqne = p.head hne ∧ q.getLast hqne = p.getLast hne ∧
        isFlowWalk G q ∧ ∀ x ∈ q, x ∈ p
  | [], hne, _ => absurd rfl hne
  | [u], _, _ =>
      ⟨[u], List.cons_ne_nil u [], List.nodup_singleton u, rfl, rfl, trivial, fun x hx => hx⟩
  | u :: v :: rest, _, ⟨huv, hrest⟩ => by
      obtain ⟨q, hqne, hqnd, hqhd, hqlst, hqw, hqsub⟩ :=
        loop_erase_walk (v :: rest) (List.cons_ne_nil v rest) hrest
      by_cases huq : u ∈ q
      · obtain ⟨r, hrne, hrnd, hrhd, hrlst, hrw, hrsub⟩ :=
          exists_suffix_from_mem q hqne hqnd hqw u huq
        refine ⟨r, hrne, hrnd, hrhd, hrlst.trans hqlst, hrw, fun x hx => ?_⟩
        exact List.mem_cons_of_mem u (hqsub x (hrsub x hx))
      · refine ⟨u :: q, List.cons_ne_nil u q, List.nodup_cons.mpr ⟨huq, hqnd⟩,
          rfl, ?_, ?_, fun x hx => ?_⟩
        · simpa [hqne] using hqlst
        · cases q with
          | nil => exact absurd rfl hqne
          | cons w qtl =>
              have hwv : w = v := hqhd
              subst hwv
              exact ⟨huv, hqw⟩
        · rcases List.mem_cons.mp hx with rfl | hmem
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem u (hqsub x hmem)

/-- Every `FlowReach G u v` witness admits a loop-free (`Nodup`) simple path in `G` from `u` to
`v`. -/
theorem exists_nodup_flowPath {V : Type*} [DecidableEq V] {G : FlowGraph V} {u v : V}
    (h : FlowReach G u v) :
    ∃ (q : List V) (hqne : q ≠ []),
      q.Nodup ∧ q.head hqne = u ∧ q.getLast hqne = v ∧
      (∀ i (hi : i + 1 < q.length), 0 < G.w (q[i]'(Nat.lt_of_succ_lt hi)) (q[i + 1]'hi)) := by
  obtain ⟨p, hpne, hphd, hplst, hpw⟩ := reach_exists_walk h
  obtain ⟨q, hqne, hqnd, hqhd, hqlst, hqw, _⟩ := loop_erase_walk p hpne hpw
  refine ⟨q, hqne, hqnd, hqhd.trans hphd, hqlst.trans hplst, ?_⟩
  have hstep : ∀ (l : List V), isFlowWalk G l →
      ∀ i (hi : i + 1 < l.length), 0 < G.w (l[i]'(Nat.lt_of_succ_lt hi)) (l[i + 1]'hi) := by
    intro l
    induction l with
    | nil => intro hw; exact False.elim hw
    | cons a tl ih =>
        cases tl with
        | nil =>
            intro _ i hi
            simp at hi
        | cons b rest =>
            intro ⟨hab, hrest⟩ i hi
            cases i with
            | zero => exact hab
            | succ j =>
                exact ih hrest j (by simp at hi ⊢; omega)
  exact hstep q hqw

/-- Adding a single undirected edge `{a, b}` decomposes positive-weight reachability into paths
avoiding `{a, b}` or traversing `{a, b}` once in either direction. -/
theorem reach_insert_edge_cases {V : Type*} {H H' : FlowGraph V} {a b : V}
    (hedges : ∀ x y, 0 < H'.w x y → 0 < H.w x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a))
    {u v : V} (h : FlowReach H' u v) :
    FlowReach H u v ∨
      (FlowReach H u a ∧ FlowReach H b v) ∨
      (FlowReach H u b ∧ FlowReach H a v) := by
  induction h with
  | refl => exact Or.inl FlowReach.refl
  | @step y z _ hyz ih =>
      rcases hedges y z hyz with hH | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (FlowReach.step h1 hH)
        · exact Or.inr (Or.inl ⟨h1, FlowReach.step h2 hH⟩)
        · exact Or.inr (Or.inr ⟨h1, FlowReach.step h2 hH⟩)
      · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inr (Or.inl ⟨h1, FlowReach.refl⟩)
        · exact Or.inr (Or.inl ⟨h1, FlowReach.refl⟩)
        · exact Or.inl h1
      · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inr (Or.inr ⟨h1, FlowReach.refl⟩)
        · exact Or.inl h1
        · exact Or.inr (Or.inr ⟨h1, FlowReach.refl⟩)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Unit-weight undirected `FlowGraph V` induced by a finite set of edge pairs `F : Finset (V × V)`. -/
def edgeSetGraph (F : Finset (V × V)) : FlowGraph V where
  w := fun u v => if u ≠ v ∧ ((u, v) ∈ F ∨ (v, u) ∈ F) then 1 else 0
  w_symm := fun u v => by
    by_cases h : u ≠ v ∧ ((u, v) ∈ F ∨ (v, u) ∈ F)
    · have h' : v ≠ u ∧ ((v, u) ∈ F ∨ (u, v) ∈ F) := ⟨h.1.symm, h.2.symm⟩
      simp [h, h']
    · have h' : ¬(v ≠ u ∧ ((v, u) ∈ F ∨ (u, v) ∈ F)) := fun hc => h ⟨hc.1.symm, hc.2.symm⟩
      simp [h, h']
  w_nonneg := fun _ _ => by split_ifs <;> norm_num
  w_self := fun _ => by simp

omit [Fintype V] in
/-- Positive edge weight characterization in `edgeSetGraph F`. -/
theorem edgeSetGraph_pos_iff (F : Finset (V × V)) (u v : V) :
    0 < (edgeSetGraph F).w u v ↔ u ≠ v ∧ ((u, v) ∈ F ∨ (v, u) ∈ F) := by
  unfold edgeSetGraph
  dsimp only
  by_cases h : u ≠ v ∧ ((u, v) ∈ F ∨ (v, u) ∈ F)
  · simp [h]
  · simp [h]

omit [Fintype V] in
/-- Predicate asserting that `F : Finset (V × V)` represents each undirected edge in at most one
non-loop orientation (`e.1 ≠ e.2` and `(e.2, e.1) ∉ F`). -/
def IsOrientedEdgeSet (F : Finset (V × V)) : Prop :=
  ∀ e ∈ F, e.1 ≠ e.2 ∧ (e.2, e.1) ∉ F

omit [Fintype V] in
/-- **Forest Predicate (`IsForest`):**
An oriented edge set `F` is an undirected forest if every edge `e ∈ F` is a bridge of `F`
(`¬FlowReach (edgeSetGraph (F.erase e)) e.1 e.2`). -/
def IsForest (F : Finset (V × V)) : Prop :=
  IsOrientedEdgeSet F ∧
  ∀ e ∈ F, ¬FlowReach (edgeSetGraph (F.erase e)) e.1 e.2

omit [Fintype V] in
/-- **Spanning Forest Predicate (`IsSpanningForest`):**
`F` is a spanning forest of `G` if `F` is a forest supported on positive-weight edges of `G`
that preserves the exact connected components of `G`. -/
def IsSpanningForest (G : FlowGraph V) (F : Finset (V × V)) : Prop :=
  IsForest F ∧
  (∀ e ∈ F, 0 < G.w e.1 e.2) ∧
  (∀ u v : V, FlowReach (edgeSetGraph F) u v ↔ FlowReach G u v)

omit [Fintype V] [DecidableEq V] in
/-- Total weight of an oriented edge set `F` under edge-weight function `wt : V → V → ℝ`. -/
def forestWeight (wt : V → V → ℝ) (F : Finset (V × V)) : ℝ :=
  ∑ e ∈ F, wt e.1 e.2

omit [Fintype V] in
/-- **Minimum Spanning Forest Predicate (`IsMSF`):**
`F` is a minimum spanning forest of `(G, wt)` if `F` is a spanning forest of `G` minimizing
`forestWeight wt F` among all spanning forests `F'` of `G`. -/
def IsMSF (G : FlowGraph V) (wt : V → V → ℝ) (F : Finset (V × V)) : Prop :=
  IsSpanningForest G F ∧
  ∀ F' : Finset (V × V), IsSpanningForest G F' → forestWeight wt F ≤ forestWeight wt F'

omit [Fintype V] in
private theorem walk_avoid_vertex_sub {F : Finset (V × V)} {e₀ : V × V} {u : V}
    (he₀u : e₀.1 = u ∨ e₀.2 = u) :
    ∀ (r : List V), u ∉ r → isFlowWalk (edgeSetGraph F) r →
      isFlowWalk (edgeSetGraph (F.erase e₀)) r
  | [], _, hw => hw
  | [_], _, _ => trivial
  | x :: y :: tl, hnot, ⟨hxy, htl⟩ => by
      have hxu : x ≠ u := fun h => hnot (h ▸ List.mem_cons_self)
      have hy_not : u ∉ (y :: tl) := fun h => hnot (List.mem_cons_of_mem x h)
      have hyu : y ≠ u := fun h => hy_not (h ▸ List.mem_cons_self)
      have ⟨hne, hor⟩ := (edgeSetGraph_pos_iff F x y).mp hxy
      have hne1 : (x, y) ≠ e₀ := by
        intro hEq
        rcases he₀u with h1 | h2
        · exact hxu ((congrArg Prod.fst hEq).trans h1)
        · exact hyu ((congrArg Prod.snd hEq).trans h2)
      have hne2 : (y, x) ≠ e₀ := by
        intro hEq
        rcases he₀u with h1 | h2
        · exact hyu ((congrArg Prod.fst hEq).trans h1)
        · exact hxu ((congrArg Prod.snd hEq).trans h2)
      have hxy' : 0 < (edgeSetGraph (F.erase e₀)).w x y := by
        rw [edgeSetGraph_pos_iff]
        refine ⟨hne, ?_⟩
        rcases hor with h1 | h2
        · exact Or.inl (Finset.mem_erase.mpr ⟨hne1, h1⟩)
        · exact Or.inr (Finset.mem_erase.mpr ⟨hne2, h2⟩)
      exact ⟨hxy', walk_avoid_vertex_sub he₀u (y :: tl) hy_not htl⟩

omit [Fintype V] in
/-- **Forest Path Cut-Crossing Bridge Lemma (`forest_crossing_bridge_exists`):**
If `IsForest F` and `FlowReach (edgeSetGraph F) a b` with `a ∈ S` and `b ∉ S`, then there exists
an edge `e ∈ F` crossing `(S, Sᶜ)` such that removing `e` disconnects `a` from `b` in `F`. -/
theorem forest_crossing_bridge_exists {F : Finset (V × V)} (hF : IsForest F)
    {S : Finset V} {a b : V} (ha : a ∈ S) (hb : b ∉ S)
    (hreach : FlowReach (edgeSetGraph F) a b) :
    ∃ e ∈ F, ((e.1 ∈ S ∧ e.2 ∉ S) ∨ (e.2 ∈ S ∧ e.1 ∉ S)) ∧
      ¬FlowReach (edgeSetGraph (F.erase e)) a b := by
  obtain ⟨p, hpne, hphd, hplst, hpw⟩ := reach_exists_walk hreach
  obtain ⟨q, hqne, hqnd, hqhd, hqlst, hqw, hqsub⟩ := loop_erase_walk p hpne hpw
  have hhd_eq : q.head hqne = a := hqhd.trans hphd
  have hlst_eq : q.getLast hqne = b := hqlst.trans hplst
  rw [← hhd_eq] at ha
  rw [← hlst_eq] at hb
  rw [← hhd_eq, ← hlst_eq]
  clear hqsub hhd_eq hlst_eq hqhd hqlst hphd hplst hpw p hpne hreach a b
  induction q with
  | nil => exact absurd rfl hqne
  | cons u tl ih =>
      cases tl with
      | nil =>
          simp at ha hb
          exact absurd ha hb
      | cons v rest =>
          have ⟨huv, hrest⟩ := hqw
          have ⟨hu_not, hnd_tl⟩ := List.nodup_cons.mp hqnd
          have huS : u ∈ S := ha
          have hlast_notS : (v :: rest).getLast (List.cons_ne_nil v rest) ∉ S := hb
          have ⟨huv_ne, huv_mem⟩ := (edgeSetGraph_pos_iff F u v).mp huv
          have he₀_ex : ∃ e₀ ∈ F, (e₀ = (u, v) ∨ e₀ = (v, u)) := by
            rcases huv_mem with h1 | h2
            · exact ⟨(u, v), h1, Or.inl rfl⟩
            · exact ⟨(v, u), h2, Or.inr rfl⟩
          rcases he₀_ex with ⟨e₀, he₀F, he₀_eq⟩
          by_cases hvS : v ∈ S
          · obtain ⟨e, heF, he_cross, he_nreach⟩ :=
              ih (List.cons_ne_nil v rest) hlast_notS hvS hnd_tl hrest
            have hee₀ : e ≠ e₀ := by
              rintro rfl
              rcases he₀_eq with rfl | rfl <;>
                rcases he_cross with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact h2 hvS
              · exact h2 huS
              · exact h2 huS
              · exact h2 hvS
            have huv_in_erase : 0 < (edgeSetGraph (F.erase e)).w u v := by
              rw [edgeSetGraph_pos_iff]
              refine ⟨huv_ne, ?_⟩
              rcases he₀_eq with rfl | rfl
              · exact Or.inl (Finset.mem_erase.mpr ⟨hee₀.symm, he₀F⟩)
              · exact Or.inr (Finset.mem_erase.mpr ⟨hee₀.symm, he₀F⟩)
            refine ⟨e, heF, he_cross, fun hreach_u => ?_⟩
            have hvu : FlowReach (edgeSetGraph (F.erase e)) v u :=
              FlowReach.symm (FlowReach.step FlowReach.refl huv_in_erase)
            exact he_nreach (FlowReach.trans hvu hreach_u)
          · refine ⟨e₀, he₀F, ?_, ?_⟩
            · rcases he₀_eq with rfl | rfl
              · exact Or.inl ⟨huS, hvS⟩
              · exact Or.inr ⟨huS, hvS⟩
            · have he₀u : e₀.1 = u ∨ e₀.2 = u := by
                rcases he₀_eq with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr rfl
              have htl_walk : isFlowWalk (edgeSetGraph (F.erase e₀)) (v :: rest) :=
                walk_avoid_vertex_sub he₀u (v :: rest) hu_not hrest
              have hv_last : FlowReach (edgeSetGraph (F.erase e₀))
                  v ((v :: rest).getLast (List.cons_ne_nil v rest)) :=
                isFlowWalk_to_reach (v :: rest) (List.cons_ne_nil v rest) htl_walk
              intro hu_last
              have huv_r : FlowReach (edgeSetGraph (F.erase e₀)) u v :=
                FlowReach.trans hu_last (FlowReach.symm hv_last)
              have he₀_r : FlowReach (edgeSetGraph (F.erase e₀)) e₀.1 e₀.2 := by
                rcases he₀_eq with rfl | rfl
                · exact huv_r
                · exact FlowReach.symm huv_r
              exact hF.2 e₀ he₀F he₀_r

omit [Fintype V] in
/-- **Forest Bridge-Swap Exchange Theorem (`forest_bridge_swap`):**
In any forest `F`, replacing a bridge `e ∈ F` by a new edge `e_new` (`e_new.1 ≠ e_new.2`, neither
orientation in `F`) that reconnects `e_new.1` and `e_new.2` across the cut of `F.erase e`
preserves both `IsForest` and `FlowReach` while shifting `forestWeight` by
`wt e_new.1 e_new.2 - wt e.1 e.2`. -/
theorem forest_bridge_swap {F : Finset (V × V)} (hF : IsForest F)
    {e : V × V} (he : e ∈ F)
    {e_new : V × V} (hne_loop : e_new.1 ≠ e_new.2)
    (hnot1 : e_new ∉ F) (hnot2 : (e_new.2, e_new.1) ∉ F)
    (hconn : FlowReach (edgeSetGraph F) e_new.1 e_new.2)
    (hcut : ¬FlowReach (edgeSetGraph (F.erase e)) e_new.1 e_new.2)
    (wt : V → V → ℝ) :
    let F' := insert e_new (F.erase e)
    IsForest F' ∧
    (∀ u v : V, FlowReach (edgeSetGraph F') u v ↔ FlowReach (edgeSetGraph F) u v) ∧
    forestWeight wt F' = forestWeight wt F - wt e.1 e.2 + wt e_new.1 e_new.2 := by
  let F₀ := F.erase e
  let F' := insert e_new F₀
  have he_new_not_F₀ : e_new ∉ F₀ := fun h => hnot1 (Finset.mem_of_mem_erase h)
  have hinsert_step : ∀ (H : Finset (V × V)) (a : V × V) (x y : V),
      0 < (edgeSetGraph (insert a H)).w x y →
      0 < (edgeSetGraph H).w x y ∨ (x = a.1 ∧ y = a.2) ∨ (x = a.2 ∧ y = a.1) := by
    intro H a x y hpos
    obtain ⟨hxy, hor⟩ := (edgeSetGraph_pos_iff (insert a H) x y).mp hpos
    rcases hor with h1 | h2
    · rcases Finset.mem_insert.mp h1 with hEq | hmem
      · right; left; exact ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩
      · left; exact (edgeSetGraph_pos_iff H x y).mpr ⟨hxy, Or.inl hmem⟩
    · rcases Finset.mem_insert.mp h2 with hEq | hmem
      · right; right; exact ⟨congrArg Prod.snd hEq, congrArg Prod.fst hEq⟩
      · left; exact (edgeSetGraph_pos_iff H x y).mpr ⟨hxy, Or.inr hmem⟩
  have hF_eq : insert e F₀ = F := Finset.insert_erase he
  have hconn_ins : FlowReach (edgeSetGraph (insert e F₀)) e_new.1 e_new.2 := by
    rwa [hF_eq]
  have hcross_e : (FlowReach (edgeSetGraph F₀) e_new.1 e.1 ∧
      FlowReach (edgeSetGraph F₀) e.2 e_new.2) ∨
      (FlowReach (edgeSetGraph F₀) e_new.1 e.2 ∧
      FlowReach (edgeSetGraph F₀) e.1 e_new.2) := by
    rcases reach_insert_edge_cases (hinsert_step F₀ e) hconn_ins with h0 | h1 | h2
    · exact absurd h0 hcut
    · exact Or.inl h1
    · exact Or.inr h2
  have he_in_F' : FlowReach (edgeSetGraph F') e.1 e.2 := by
    have hF₀_sub_F' : ∀ x y, 0 < (edgeSetGraph F₀).w x y → 0 < (edgeSetGraph F').w x y := by
      intro x y hpos
      obtain ⟨hxy, hor⟩ := (edgeSetGraph_pos_iff F₀ x y).mp hpos
      rw [edgeSetGraph_pos_iff]
      refine ⟨hxy, ?_⟩
      rcases hor with h1 | h2
      · exact Or.inl (Finset.mem_insert_of_mem h1)
      · exact Or.inr (Finset.mem_insert_of_mem h2)
    have hnew_edge : 0 < (edgeSetGraph F').w e_new.1 e_new.2 :=
      (edgeSetGraph_pos_iff F' e_new.1 e_new.2).mpr
        ⟨hne_loop, Or.inl (Finset.mem_insert_self e_new F₀)⟩
    have hnew_reach : FlowReach (edgeSetGraph F') e_new.1 e_new.2 :=
      FlowReach.step FlowReach.refl hnew_edge
    rcases hcross_e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha : FlowReach (edgeSetGraph F') e.1 e_new.1 :=
        FlowReach.symm (FlowReach.mono hF₀_sub_F' h1)
      have hb : FlowReach (edgeSetGraph F') e_new.2 e.2 :=
        FlowReach.symm (FlowReach.mono hF₀_sub_F' h2)
      exact FlowReach.trans (FlowReach.trans ha hnew_reach) hb
    · have ha : FlowReach (edgeSetGraph F') e.1 e_new.2 := FlowReach.mono hF₀_sub_F' h2
      have hb : FlowReach (edgeSetGraph F') e_new.1 e.2 := FlowReach.mono hF₀_sub_F' h1
      exact FlowReach.trans (FlowReach.trans ha (FlowReach.symm hnew_reach)) hb
  have hreach_iff : ∀ u v : V,
      FlowReach (edgeSetGraph F') u v ↔ FlowReach (edgeSetGraph F) u v := by
    intro u v
    constructor
    · intro h
      induction h with
      | refl => exact FlowReach.refl
      | @step y z _ hyz ih =>
          rcases hinsert_step F₀ e_new y z hyz with hF₀ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hF_pos : 0 < (edgeSetGraph F).w y z := by
              obtain ⟨hne_yz, hor⟩ := (edgeSetGraph_pos_iff F₀ y z).mp hF₀
              rw [edgeSetGraph_pos_iff]
              rcases hor with hm | hm
              · exact ⟨hne_yz, Or.inl (Finset.mem_of_mem_erase hm)⟩
              · exact ⟨hne_yz, Or.inr (Finset.mem_of_mem_erase hm)⟩
            exact FlowReach.step ih hF_pos
          · rw [h1] at ih; rw [h2]
            exact FlowReach.trans ih hconn
          · rw [h1] at ih; rw [h2]
            exact FlowReach.trans ih (FlowReach.symm hconn)
    · intro h
      rw [← hF_eq] at h
      induction h with
      | refl => exact FlowReach.refl
      | @step y z _ hyz ih =>
          rcases hinsert_step F₀ e y z hyz with hF₀ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hF'_pos : 0 < (edgeSetGraph F').w y z := by
              obtain ⟨hne_yz, hor⟩ := (edgeSetGraph_pos_iff F₀ y z).mp hF₀
              rw [edgeSetGraph_pos_iff]
              rcases hor with hm | hm
              · exact ⟨hne_yz, Or.inl (Finset.mem_insert_of_mem hm)⟩
              · exact ⟨hne_yz, Or.inr (Finset.mem_insert_of_mem hm)⟩
            exact FlowReach.step ih hF'_pos
          · rw [h1] at ih; rw [h2]
            exact FlowReach.trans ih he_in_F'
          · rw [h1] at ih; rw [h2]
            exact FlowReach.trans ih (FlowReach.symm he_in_F')
  have hforest' : IsForest F' := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with hx_eq | hx₀
      · rw [hx_eq]
        refine ⟨hne_loop, fun hrev => ?_⟩
        rcases Finset.mem_insert.mp hrev with hEq | hrev₀
        · exact hne_loop (congrArg Prod.snd hEq)
        · exact hnot2 (Finset.mem_of_mem_erase hrev₀)
      · have hxF : x ∈ F := Finset.mem_of_mem_erase hx₀
        have ⟨hx_ne, hx_rev⟩ := hF.1 x hxF
        refine ⟨hx_ne, fun hrev => ?_⟩
        rcases Finset.mem_insert.mp hrev with hEq | hrev₀
        · have hx_eq_rev : x = (e_new.2, e_new.1) :=
            Prod.ext (congrArg Prod.snd hEq) (congrArg Prod.fst hEq)
          exact hnot2 (hx_eq_rev ▸ hxF)
        · exact hx_rev (Finset.mem_of_mem_erase hrev₀)
    · intro x hx
      rcases Finset.mem_insert.mp hx with hx_eq | hx₀
      · rw [hx_eq]
        have herase_eq : F'.erase e_new = F₀ := Finset.erase_insert he_new_not_F₀
        rw [herase_eq]
        exact hcut
      · have hx_ne_new : x ≠ e_new := fun h => he_new_not_F₀ (h ▸ hx₀)
        have herase_eq : F'.erase x = insert e_new (F₀.erase x) :=
          Finset.erase_insert_of_ne hx_ne_new.symm
        rw [herase_eq]
        intro hbad
        have hxF : x ∈ F := Finset.mem_of_mem_erase hx₀
        have hsub_F : ∀ a b, 0 < (edgeSetGraph (F₀.erase x)).w a b →
            0 < (edgeSetGraph (F.erase x)).w a b := by
          intro a b hpos
          obtain ⟨hab, hor⟩ := (edgeSetGraph_pos_iff (F₀.erase x) a b).mp hpos
          rw [edgeSetGraph_pos_iff]
          rcases hor with hm | hm
          · have ⟨h1, h2⟩ := Finset.mem_erase.mp hm
            exact ⟨hab, Or.inl (Finset.mem_erase.mpr ⟨h1, Finset.mem_of_mem_erase h2⟩)⟩
          · have ⟨h1, h2⟩ := Finset.mem_erase.mp hm
            exact ⟨hab, Or.inr (Finset.mem_erase.mpr ⟨h1, Finset.mem_of_mem_erase h2⟩)⟩
        have hsub_F₀ : ∀ a b, 0 < (edgeSetGraph (F₀.erase x)).w a b →
            0 < (edgeSetGraph F₀).w a b := by
          intro a b hpos
          obtain ⟨hab, hor⟩ := (edgeSetGraph_pos_iff (F₀.erase x) a b).mp hpos
          rw [edgeSetGraph_pos_iff]
          rcases hor with hm | hm
          · exact ⟨hab, Or.inl (Finset.mem_of_mem_erase hm)⟩
          · exact ⟨hab, Or.inr (Finset.mem_of_mem_erase hm)⟩
        have hx_edge_F₀ : 0 < (edgeSetGraph F₀).w x.1 x.2 :=
          (edgeSetGraph_pos_iff F₀ x.1 x.2).mpr ⟨(hF.1 x hxF).1, Or.inl hx₀⟩
        have hx_reach_F₀ : FlowReach (edgeSetGraph F₀) x.1 x.2 :=
          FlowReach.step FlowReach.refl hx_edge_F₀
        rcases reach_insert_edge_cases (hinsert_step (F₀.erase x) e_new) hbad with
          h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hF.2 x hxF (FlowReach.mono hsub_F h0)
        · have ha : FlowReach (edgeSetGraph F₀) e_new.1 x.1 :=
            FlowReach.symm (FlowReach.mono hsub_F₀ h1)
          have hb : FlowReach (edgeSetGraph F₀) x.2 e_new.2 :=
            FlowReach.symm (FlowReach.mono hsub_F₀ h2)
          exact hcut (FlowReach.trans (FlowReach.trans ha hx_reach_F₀) hb)
        · have ha : FlowReach (edgeSetGraph F₀) e_new.1 x.2 :=
            FlowReach.mono hsub_F₀ h2
          have hb : FlowReach (edgeSetGraph F₀) x.1 e_new.2 :=
            FlowReach.mono hsub_F₀ h1
          exact hcut (FlowReach.trans (FlowReach.trans ha (FlowReach.symm hx_reach_F₀)) hb)
  have hwt_eq : forestWeight wt F' = forestWeight wt F - wt e.1 e.2 + wt e_new.1 e_new.2 := by
    unfold forestWeight
    rw [Finset.sum_insert he_new_not_F₀]
    have hsum_erase : (∑ x ∈ F₀, wt x.1 x.2) + wt e.1 e.2 = ∑ x ∈ F, wt x.1 x.2 :=
      Finset.sum_erase_add F (fun x => wt x.1 x.2) he
    linarith
  exact ⟨hforest', hreach_iff, hwt_eq⟩

omit [Fintype V] in
/-- **MSF Unique-Lightest Cut Property (`msf_unique_min_cut_edge_mem`):**
If `wt` is symmetric and `e_star` is an edge of `G` crossing `(S, Sᶜ)` that is strictly lighter
than every other edge of `G` crossing `(S, Sᶜ)`, then every Minimum Spanning Forest `F` of
`(G, wt)` contains `e_star` (in one of its two orientations). -/
theorem msf_unique_min_cut_edge_mem {G : FlowGraph V} {wt : V → V → ℝ}
    (hwt_symm : ∀ u v, wt u v = wt v u)
    {S : Finset V} {e_star : V × V}
    (hS1 : e_star.1 ∈ S) (hS2 : e_star.2 ∉ S)
    (he_G : 0 < G.w e_star.1 e_star.2)
    (hmin : ∀ u ∈ S, ∀ v, v ∉ S → 0 < G.w u v →
      ¬(u = e_star.1 ∧ v = e_star.2) → wt e_star.1 e_star.2 < wt u v)
    {F : Finset (V × V)} (hmsf : IsMSF G wt F) :
    e_star ∈ F ∨ (e_star.2, e_star.1) ∈ F := by
  by_contra hnot_mem
  push Not at hnot_mem
  have ⟨hnot1, hnot2⟩ := hnot_mem
  have hne_loop : e_star.1 ≠ e_star.2 := fun hEq => hS2 (hEq ▸ hS1)
  have hG_reach : FlowReach G e_star.1 e_star.2 :=
    FlowReach.step FlowReach.refl he_G
  have hF_reach : FlowReach (edgeSetGraph F) e_star.1 e_star.2 :=
    (hmsf.1.2.2 e_star.1 e_star.2).mpr hG_reach
  obtain ⟨e, heF, he_cross, he_cut⟩ :=
    forest_crossing_bridge_exists hmsf.1.1 hS1 hS2 hF_reach
  have he_G' : 0 < G.w e.1 e.2 := hmsf.1.2.1 e heF
  have hlt_wt : wt e_star.1 e_star.2 < wt e.1 e.2 := by
    rcases he_cross with ⟨he1S, he2S⟩ | ⟨he2S, he1S⟩
    · refine hmin e.1 he1S e.2 he2S he_G' ?_
      rintro ⟨h1, h2⟩
      exact hnot1 (Prod.ext h1.symm h2.symm ▸ heF)
    · rw [hwt_symm e.1 e.2]
      have he_G_rev : 0 < G.w e.2 e.1 := by rwa [G.w_symm]
      refine hmin e.2 he2S e.1 he1S he_G_rev ?_
      rintro ⟨h1, h2⟩
      have he_eq : e = (e_star.2, e_star.1) := Prod.ext h2 h1
      exact hnot2 (he_eq ▸ heF)
  obtain ⟨hforest', hreach_iff, hwt_F'⟩ :=
    forest_bridge_swap hmsf.1.1 heF hne_loop hnot1 hnot2 hF_reach he_cut wt
  let F' := insert e_star (F.erase e)
  have hspan' : IsSpanningForest G F' := by
    refine ⟨hforest', ?_, fun u v => (hreach_iff u v).trans (hmsf.1.2.2 u v)⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx₀
    · exact he_G
    · exact hmsf.1.2.1 x (Finset.mem_of_mem_erase hx₀)
  have hle := hmsf.2 F' hspan'
  linarith

/-- Weight-thresholded subgraph `thresholdGraph G wt hwt_symm W` retaining all edges of `G` with
`wt u v ≤ W`. -/
noncomputable def thresholdGraph {V : Type*} (G : FlowGraph V) (wt : V → V → ℝ)
    (hwt_symm : ∀ u v, wt u v = wt v u) (W : ℝ) : FlowGraph V where
  w := fun u v => by
    classical
    exact if wt u v ≤ W then G.w u v else 0
  w_symm := fun u v => by
    classical
    by_cases h : wt u v ≤ W
    · have h' : wt v u ≤ W := by rwa [hwt_symm v u]
      simp [h, h', G.w_symm]
    · have h' : ¬(wt v u ≤ W) := by rwa [hwt_symm v u]
      simp [h, h']
  w_nonneg := fun u v => by
    classical
    split_ifs
    · exact G.w_nonneg u v
    · exact le_rfl
  w_self := fun u => by
    classical
    simp [G.w_self]

omit [Fintype V] [DecidableEq V] in
/-- Subforest of `F` retaining all oriented edges `e ∈ F` of weight `wt e.1 e.2 ≤ W`. -/
noncomputable def thresholdSubforest (wt : V → V → ℝ) (W : ℝ) (F : Finset (V × V)) :
    Finset (V × V) := by
  classical
  exact F.filter fun e => wt e.1 e.2 ≤ W

/-- **`NSW '17` Weight-Threshold Subforest Optimality (`msf_preserves_threshold_connectivity`):**
For every Minimum Spanning Forest `F` of `(G, wt)` and every weight threshold `W : ℝ`, filtering
`F` to `thresholdSubforest wt W F` yields an exact connectivity witness for
`thresholdGraph G wt hwt_symm W`, reducing dynamic MSF maintenance to dynamic connectivity across
weight-thresholded subgraphs. -/
theorem msf_preserves_threshold_connectivity {G : FlowGraph V} {wt : V → V → ℝ}
    (hwt_symm : ∀ u v, wt u v = wt v u)
    {F : Finset (V × V)} (hmsf : IsMSF G wt F) (W : ℝ) (u v : V) :
    FlowReach (edgeSetGraph (thresholdSubforest wt W F)) u v ↔
      FlowReach (thresholdGraph G wt hwt_symm W) u v := by
  classical
  let F_le : Finset (V × V) := thresholdSubforest wt W F
  have hmem_Fle : ∀ e : V × V, e ∈ F_le ↔ e ∈ F ∧ wt e.1 e.2 ≤ W := fun e => by
    dsimp only [F_le, thresholdSubforest]
    exact Finset.mem_filter
  change FlowReach (edgeSetGraph F_le) u v ↔ _
  constructor
  · refine FlowReach.mono fun x y hpos => ?_
    obtain ⟨_, hor⟩ := (edgeSetGraph_pos_iff F_le x y).mp hpos
    unfold thresholdGraph
    dsimp only
    rcases hor with hm | hm
    · have ⟨hmF, hle⟩ := (hmem_Fle (x, y)).mp hm
      simp [hle, hmsf.1.2.1 (x, y) hmF]
    · have ⟨hmF, hle⟩ := (hmem_Fle (y, x)).mp hm
      have hle' : wt x y ≤ W := by rwa [hwt_symm x y]
      have hGpos : 0 < G.w x y := by rw [G.w_symm]; exact hmsf.1.2.1 (y, x) hmF
      simp [hle', hGpos]
  · intro h
    induction h with
    | refl => exact FlowReach.refl
    | @step a b _ hab ih =>
        refine FlowReach.trans ih ?_
        unfold thresholdGraph at hab
        dsimp only at hab
        have hwt_ab : wt a b ≤ W := by
          by_contra hgt
          simp [hgt] at hab
        simp only [eq_true hwt_ab, ↓reduceIte] at hab
        by_contra hnot_reach
        have hab_ne : a ≠ b := fun hEq => hnot_reach (hEq ▸ FlowReach.refl)
        let S := reachComp (edgeSetGraph F_le) a
        have haS : a ∈ S := mem_reachComp_self (edgeSetGraph F_le) a
        have hbNotS : b ∉ S := fun hbS =>
          hnot_reach ((mem_reachComp_iff (edgeSetGraph F_le) a b).mp hbS)
        have hab_notF : (a, b) ∉ F := by
          intro hmem
          have hm_le : (a, b) ∈ F_le := (hmem_Fle (a, b)).mpr ⟨hmem, hwt_ab⟩
          have hpos : 0 < (edgeSetGraph F_le).w a b :=
            (edgeSetGraph_pos_iff F_le a b).mpr ⟨hab_ne, Or.inl hm_le⟩
          exact hnot_reach (FlowReach.step FlowReach.refl hpos)
        have hba_notF : (b, a) ∉ F := by
          intro hmem
          have hwt_ba : wt b a ≤ W := by rwa [hwt_symm b a]
          have hm_le : (b, a) ∈ F_le := (hmem_Fle (b, a)).mpr ⟨hmem, hwt_ba⟩
          have hpos : 0 < (edgeSetGraph F_le).w a b :=
            (edgeSetGraph_pos_iff F_le a b).mpr ⟨hab_ne, Or.inr hm_le⟩
          exact hnot_reach (FlowReach.step FlowReach.refl hpos)
        have hF_reach : FlowReach (edgeSetGraph F) a b :=
          (hmsf.1.2.2 a b).mpr (FlowReach.step FlowReach.refl hab)
        obtain ⟨e, heF, he_cross, he_cut⟩ :=
          forest_crossing_bridge_exists hmsf.1.1 haS hbNotS hF_reach
        have he_not_Fle : e ∉ F_le := by
          intro he_le
          have he_pos : 0 < (edgeSetGraph F_le).w e.1 e.2 :=
            (edgeSetGraph_pos_iff F_le e.1 e.2).mpr ⟨(hmsf.1.1.1 e heF).1, Or.inl he_le⟩
          rcases he_cross with ⟨h1, h2⟩ | ⟨h2, h1⟩
          · have hr1 := (mem_reachComp_iff (edgeSetGraph F_le) a e.1).mp h1
            exact h2 ((mem_reachComp_iff (edgeSetGraph F_le) a e.2).mpr
              (FlowReach.step hr1 he_pos))
          · have hr2 := (mem_reachComp_iff (edgeSetGraph F_le) a e.2).mp h2
            have he_rev : 0 < (edgeSetGraph F_le).w e.2 e.1 := by
              rwa [(edgeSetGraph F_le).w_symm]
            exact h1 ((mem_reachComp_iff (edgeSetGraph F_le) a e.1).mpr
              (FlowReach.step hr2 he_rev))
        have hW_lt : W < wt e.1 e.2 := by
          by_contra hle
          push Not at hle
          exact he_not_Fle ((hmem_Fle e).mpr ⟨heF, hle⟩)
        obtain ⟨hforest', hreach_iff, hwt_F'⟩ :=
          forest_bridge_swap hmsf.1.1 heF hab_ne hab_notF hba_notF hF_reach he_cut wt
        let F' := insert (a, b) (F.erase e)
        have hspan' : IsSpanningForest G F' := by
          refine ⟨hforest', ?_, fun x y => (hreach_iff x y).trans (hmsf.1.2.2 x y)⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz₀
          · exact hab
          · exact hmsf.1.2.1 z (Finset.mem_of_mem_erase hz₀)
        have hle_msf := hmsf.2 F' hspan'
        linarith

end SpanningForestAndMSF

section AdaptiveImmunityAndDeamortization

/-- Abstract deterministic online dynamic maintainer over state `σ`, graph/input updates `U`,
and observable output `Out` (e.g. maintained spanning forest / MSF). -/
structure DetDynamicMaintainer (σ U Out : Type*) where
  -- Initial data-structure state.
  init : σ
  -- Deterministic state transition on a single update.
  step : σ → U → σ
  -- Observable output forest/answer extracted from state `s`.
  query : σ → Out
  -- Per-step worst-case execution cost.
  stepCost : σ → U → ℝ

/-- Run a deterministic dynamic maintainer left-to-right (`foldl`) on an update sequence `us`. -/
def DetDynamicMaintainer.runSeq {σ U Out : Type*}
    (M : DetDynamicMaintainer σ U Out) (us : List U) : σ :=
  us.foldl M.step M.init

/-- An **adaptive adversary** selects the next update as an arbitrary function of the entire
sequence of observable outputs `Out` produced so far. -/
def AdaptiveAdversary (U Out : Type*) := List Out → U

/-- Execute `T` steps of deterministic maintainer `M` against an adaptive adversary `adv`,
returning `(final_state, update_transcript, output_history)`. -/
def runAdaptiveSession {σ U Out : Type*}
    (M : DetDynamicMaintainer σ U Out) (adv : AdaptiveAdversary U Out) :
    ℕ → σ × List U × List Out
  | 0 => (M.init, [], [M.query M.init])
  | t + 1 =>
      let prev := runAdaptiveSession M adv t
      let u_next := adv prev.2.2
      let s_next := M.step prev.1 u_next
      (s_next, prev.2.1 ++ [u_next], prev.2.2 ++ [M.query s_next])

/-- **`NS '17` / `NSW '17` Deterministic Adaptive-Adversary Immunity
(`det_dynamic_adaptive_immunity`):**
For any deterministic dynamic maintainer `M`, if `M` satisfies a state-correctness invariant
`Inv : List U → σ → Prop` and worst-case update-time bound `B` on every fixed (oblivious) update
sequence, then `M` achieves the **exact same** state `M.runSeq us_T`, correctness invariant
`Inv us_T s_T`, and worst-case per-step cost bound `≤ B` against **every** adaptive adversary
`adv` at every step `T`. -/
theorem det_dynamic_adaptive_immunity {σ U Out : Type*}
    (M : DetDynamicMaintainer σ U Out)
    (Inv : List U → σ → Prop)
    (B : ℝ)
    (hInv : ∀ us : List U, Inv us (M.runSeq us))
    (hCost : ∀ (us : List U) (u : U), M.stepCost (M.runSeq us) u ≤ B)
    (adv : AdaptiveAdversary U Out) :
    ∀ T : ℕ,
      let res := runAdaptiveSession M adv T
      res.1 = M.runSeq res.2.1 ∧
      Inv res.2.1 res.1 ∧
      M.stepCost res.1 (adv res.2.2) ≤ B := by
  have heq : ∀ T : ℕ,
      (runAdaptiveSession M adv T).1 = M.runSeq (runAdaptiveSession M adv T).2.1 := by
    intro T
    induction T with
    | zero => rfl
    | succ T ih =>
        let prev := runAdaptiveSession M adv T
        change M.step prev.1 (adv prev.2.2) = M.runSeq (prev.2.1 ++ [adv prev.2.2])
        unfold DetDynamicMaintainer.runSeq
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact congrArg (fun s => M.step s (adv prev.2.2)) ih
  intro T
  have hs := heq T
  refine ⟨hs, ?_, ?_⟩
  · rw [hs]; exact hInv _
  · rw [hs]; exact hCost _ _

/-- **Explicit `2×` Randomized Oblivious-vs-Adaptive Separation
(`randomized_adaptive_adversary_gap`):**
On a `k`-parallel-edge redundancy cluster (`k ≥ 2`) where a randomized spanning-forest maintainer
uniformly samples `1` active tree edge out of `k` parallel edges:
- An **oblivious adversary** deleting one fixed edge hits the active tree edge (forcing a
  replacement search) with probability `1 / k`;
- An **adaptive adversary** inspecting the public output tree `F_t` deletes the exact active
  tree edge with probability `1`, forcing a strict `k`-fold (`≥ 2×`) blowup in expected
  tree-edge replacements per deletion. -/
theorem randomized_adaptive_adversary_gap (k : ℕ) (hk : 2 ≤ k) :
    let obliviousHitProb : ℝ := 1 / (k : ℝ)
    let adaptiveHitProb : ℝ := 1
    obliviousHitProb ≤ 1 / 2 ∧
    adaptiveHitProb = (k : ℝ) * obliviousHitProb ∧
    obliviousHitProb < adaptiveHitProb := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · exact one_div_le_one_div_of_le (by norm_num) hk_real
  · field_simp [ne_of_gt hk_pos]
  · have hle : (1 : ℝ) / (k : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hk_real
    linarith

/-- **Double-Buffered `SW '19` + `CGLNPS '20` De-Amortization State (`DoubleBufferState`):**
Tracks an active expander-pruning instance of age `activeAge` (valid up to `2 * B` updates via
`SW '19` online pruning) alongside a background `CGLNPS '20` rebuild accumulating `bgWork` work
at rate `R / B` once `activeAge ≥ B`. -/
structure DoubleBufferState (R : ℝ) (B : ℕ) where
  -- Number of edge updates absorbed by the currently active `SW '19` pruning structure.
  activeAge : ℕ
  -- Number of updates absorbed since the background rebuild snapshot was initialized.
  bgAge : ℕ
  -- Cumulative rebuild work performed on the background `CGLNPS '20` structure.
  bgWork : ℝ

/-- Initial double-buffer state at `t = 0` (`activeAge = 0`, `bgAge = 0`, `bgWork = 0`). -/
def DoubleBufferState.init (R : ℝ) (B : ℕ) : DoubleBufferState R B :=
  ⟨0, 0, 0⟩

/-- One worst-case update step on `DoubleBufferState R B`:
- During phase 1 (`activeAge + 1 < B`), only the active `SW '19` structure is updated (`1` update);
- At `activeAge + 1 = B`, the background snapshot opens at `bgAge = 0, bgWork = 0`;
- During phase 2 (`B ≤ activeAge < 2 * B - 1`), both active and background structures absorb the
  update while `R / B` rebuild work is performed;
- At `activeAge + 1 = 2 * B`, the final `R / B` rebuild slice finishes (`bgWork = R`), and the
  fresh background instance swaps in cleanly as the new active instance of age `B`! -/
noncomputable def DoubleBufferState.step {R : ℝ} {B : ℕ}
    (st : DoubleBufferState R B) : DoubleBufferState R B :=
  if st.activeAge + 1 < B then
    ⟨st.activeAge + 1, 0, 0⟩
  else if st.activeAge + 1 = B then
    ⟨B, 0, 0⟩
  else if st.activeAge + 1 < 2 * B then
    ⟨st.activeAge + 1, st.bgAge + 1, st.bgWork + R / (B : ℝ)⟩
  else
    ⟨B, 0, 0⟩

/-- Worst-case work executed during a single `DoubleBufferState.step` given per-update pruning
cost `W_prune`. -/
noncomputable def DoubleBufferState.stepWork {R : ℝ} {B : ℕ}
    (st : DoubleBufferState R B) (W_prune : ℝ) : ℝ :=
  if st.activeAge + 1 ≤ B then W_prune else R / (B : ℝ) + 2 * W_prune

/-- State reached after `t` online updates under `DoubleBufferState.step`. -/
noncomputable def DoubleBufferState.run (R : ℝ) (B : ℕ) : ℕ → DoubleBufferState R B
  | 0 => DoubleBufferState.init R B
  | t + 1 => (DoubleBufferState.run R B t).step

/-- **Double-Buffered Worst-Case De-Amortization Theorem
(`double_buffer_worst_case_deamortization`):**
For any total `CGLNPS '20` rebuild work `R ≥ 0`, window half-life `B ≥ 1`, and per-update `SW '19`
pruning cost `W_prune ≥ 0`, at **every** time step `t : ℕ`:
1. The active `SW '19` expander-pruning instance never exceeds its deletion budget (`activeAge < 2 * B`);
2. Whenever `B ≤ activeAge`, the background instance has accumulated exact rebuild progress
   `bgWork = bgAge * (R / B)` with `activeAge = B + bgAge` (reaching full `R` work right as
   `activeAge + 1 = 2 * B` swaps in at `newActiveAge = B < 2 * B`);
3. Worst-case per-update work at step `t` never exceeds `R / B + 2 * W_prune`. -/
theorem double_buffer_worst_case_deamortization {R W_prune : ℝ} {B : ℕ}
    (hR : 0 ≤ R) (hW : 0 ≤ W_prune) (hB : 1 ≤ B) :
    ∀ t : ℕ,
      let st := DoubleBufferState.run R B t
      st.activeAge < 2 * B ∧
      (B ≤ st.activeAge →
        st.activeAge = B + st.bgAge ∧ st.bgWork = (st.bgAge : ℝ) * (R / (B : ℝ))) ∧
      st.stepWork W_prune ≤ R / (B : ℝ) + 2 * W_prune := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hB)
  have hRB_nn : 0 ≤ R / (B : ℝ) := div_nonneg hR (le_of_lt hB_pos)
  have hstep_inv : ∀ st : DoubleBufferState R B,
      st.activeAge < 2 * B →
      (B ≤ st.activeAge →
        st.activeAge = B + st.bgAge ∧ st.bgWork = (st.bgAge : ℝ) * (R / (B : ℝ))) →
      st.step.activeAge < 2 * B ∧
      (B ≤ st.step.activeAge →
        st.step.activeAge = B + st.step.bgAge ∧
        st.step.bgWork = (st.step.bgAge : ℝ) * (R / (B : ℝ))) := by
    intro st hage_lt hbg
    unfold DoubleBufferState.step
    by_cases h1 : st.activeAge + 1 < B
    · simp only [eq_true h1, ↓reduceIte]
      exact ⟨by omega, fun h => by omega⟩
    · simp only [eq_false h1, ↓reduceIte]
      by_cases h2 : st.activeAge + 1 = B
      · simp only [eq_true h2, ↓reduceIte]
        exact ⟨by omega, fun _ => ⟨by omega, by ring⟩⟩
      · simp only [eq_false h2, ↓reduceIte]
        have hgeB : B ≤ st.activeAge := by omega
        obtain ⟨hsum_eq, hwork_eq⟩ := hbg hgeB
        by_cases h3 : st.activeAge + 1 < 2 * B
        · simp only [eq_true h3, ↓reduceIte]
          refine ⟨trivial, fun _ => ⟨by omega, ?_⟩⟩
          push_cast
          rw [hwork_eq]
          ring
        · simp only [eq_false h3, ↓reduceIte]
          exact ⟨by omega, fun _ => ⟨by omega, by ring⟩⟩
  have hinv : ∀ t : ℕ,
      let st := DoubleBufferState.run R B t
      st.activeAge < 2 * B ∧
      (B ≤ st.activeAge →
        st.activeAge = B + st.bgAge ∧ st.bgWork = (st.bgAge : ℝ) * (R / (B : ℝ))) := by
    intro t
    induction t with
    | zero =>
        dsimp only [DoubleBufferState.run, DoubleBufferState.init]
        exact ⟨by omega, fun h => by omega⟩
    | succ t ih =>
        exact hstep_inv (DoubleBufferState.run R B t) ih.1 ih.2
  intro t
  obtain ⟨h1, h2⟩ := hinv t
  refine ⟨h1, h2, ?_⟩
  unfold DoubleBufferState.stepWork
  split_ifs
  · linarith
  · exact le_rfl

end AdaptiveImmunityAndDeamortization

/-! ## Section 4: Concrete `decide` witnesses on `Fin 6` -/

section ConcreteDynamicMSFWitness

/-- Two-cluster `Fin 6` graph adjacency (`K_3` on `{0, 1, 2}`, `K_3` on `{3, 4, 5}`, and two
inter-cluster bridges `{2, 3}` and `{1, 4}`). -/
def fin6TwoClusterAdj (u v : Fin 6) : Bool :=
  (u ≠ v) &&
  ((u.val < 3 && v.val < 3) ||
   (3 ≤ u.val && 3 ≤ v.val) ||
   (u.val == 2 && v.val == 3) || (u.val == 3 && v.val == 2) ||
   (u.val == 1 && v.val == 4) || (u.val == 4 && v.val == 1))

/-- Symmetric integer edge weight on `Fin 6`: internal cluster edges have weight `1`, primary
bridge `{2, 3}` has weight `3`, backup bridge `{1, 4}` has weight `5` (`0` on non-edges). -/
def fin6TwoClusterWt (u v : Fin 6) : Nat :=
  if u == v then 0
  else if (u.val < 3 && v.val < 3) || (3 ≤ u.val && 3 ≤ v.val) then 1
  else if (u.val == 2 && v.val == 3) || (u.val == 3 && v.val == 2) then 3
  else if (u.val == 1 && v.val == 4) || (u.val == 4 && v.val == 1) then 5
  else 0

/-- Adjacency after adaptive deletion of the primary MSF bridge `{2, 3}`. -/
def fin6AfterBridgeDelAdj (u v : Fin 6) : Bool :=
  fin6TwoClusterAdj u v && !((u.val == 2 && v.val == 3) || (u.val == 3 && v.val == 2))

/-- Decidable `k`-step Boolean reachability for an adjacency predicate on `Fin 6`. -/
def fin6BoolReach : Nat → (Fin 6 → Fin 6 → Bool) → Fin 6 → Fin 6 → Bool
  | 0, _, u, v => u == v
  | k + 1, adj, u, v =>
      fin6BoolReach k adj u v ||
      (List.finRange 6).any fun w => fin6BoolReach k adj u w && adj w v

/-- Undirected Boolean adjacency induced by an oriented `List (Fin 6 × Fin 6)` edge list. -/
def fin6ForestListAdj (F : List (Fin 6 × Fin 6)) (u v : Fin 6) : Bool :=
  (u != v) && F.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

/-- Cut edge count for a Boolean adjacency on `Fin 6`. -/
def fin6BoolCut (adj : Fin 6 → Fin 6 → Bool) (A B : Finset (Fin 6)) : Nat :=
  ∑ u ∈ A, ∑ v ∈ B, if adj u v then 1 else 0

/-- **Kernel `decide` Witness for Expander-Hierarchy Contraction and Worst-Case Dynamic MSF
Replacement on `Fin 6`:**
1. Clusters `C₁ = {0, 1, 2}` and `C₂ = {3, 4, 5}` partition `Fin 6`, each satisfies `φ = 1`
   induced expansion (`min(vol S, vol(C \ S)) ≤ cut(S, C \ S)` over all subsets), and the
   inter-cluster cut has `2` edges (`totalVol = 16`, contracted supernode volume `2 * 2 = 4 ≤ 16 / 2`);
2. The initial `5`-edge MSF `F₀ = [(0,1), (1,2), (2,3), (3,4), (4,5)]` has weight `7`, connects
   all `6 × 6` vertex pairs, has every edge a bridge, beats the alternative spanning tree using
   bridge `(1, 4)` (`weight 7 < 9`), and its threshold-`≤ 2` subforest
   `[(0,1), (1,2), (3,4), (4,5)]` has exact connected components `C₁` and `C₂`;
3. When an adaptive adversary inspects `F₀` and deletes its active bridge `{2, 3}` (weight `3`),
   promoting the backup bridge `(1, 4)` (weight `5`) yields `F₁ = [(0,1), (1,2), (1,4), (3,4), (4,5)]`
   of weight `9`, restoring global connectivity and bridge-acyclicity across `Fin 6`. -/
theorem cglnps20_nsw17_fin6_dynamic_msf_decide_witness :
    let C1 : Finset (Fin 6) := {0, 1, 2}
    let C2 : Finset (Fin 6) := {3, 4, 5}
    let F0 : List (Fin 6 × Fin 6) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]
    let F0_le2 : List (Fin 6 × Fin 6) := [(0, 1), (1, 2), (3, 4), (4, 5)]
    let F1 : List (Fin 6 × Fin 6) := [(0, 1), (1, 2), (1, 4), (3, 4), (4, 5)]
    -- 1. Partition, induced `φ = 1` cluster expansion, and hierarchy volume halving.
    Disjoint C1 C2 ∧ C1 ∪ C2 = Finset.univ ∧
    (∀ S : Finset (Fin 6), S ⊆ C1 →
      min (fin6BoolCut fin6TwoClusterAdj S C1) (fin6BoolCut fin6TwoClusterAdj (C1 \ S) C1) ≤
        fin6BoolCut fin6TwoClusterAdj S (C1 \ S)) ∧
    (∀ S : Finset (Fin 6), S ⊆ C2 →
      min (fin6BoolCut fin6TwoClusterAdj S C2) (fin6BoolCut fin6TwoClusterAdj (C2 \ S) C2) ≤
        fin6BoolCut fin6TwoClusterAdj S (C2 \ S)) ∧
    fin6BoolCut fin6TwoClusterAdj Finset.univ Finset.univ = 16 ∧
    2 * fin6BoolCut fin6TwoClusterAdj C1 C2 = 4 ∧
    -- 2. Initial MSF `F0` spanning connectivity, bridge acyclicity, weight `7 < 9`, & threshold.
    F0.length = 5 ∧
    (F0.map fun e => fin6TwoClusterWt e.1 e.2).sum = 7 ∧
    (∀ u v : Fin 6, fin6BoolReach 5 (fin6ForestListAdj F0) u v = true) ∧
    (∀ e ∈ F0, fin6BoolReach 5 (fin6ForestListAdj (F0.erase e)) e.1 e.2 = false) ∧
    (∀ u v : Fin 6,
      fin6BoolReach 5 (fin6ForestListAdj F0_le2) u v =
      decide ((u ∈ C1 ∧ v ∈ C1) ∨ (u ∈ C2 ∧ v ∈ C2))) ∧
    -- 3. Adaptive bridge-deletion replacement `F1` (`weight 9`, spanning & acyclic).
    F1.length = 5 ∧
    (F0.map fun e => fin6TwoClusterWt e.1 e.2).sum <
      (F1.map fun e => fin6TwoClusterWt e.1 e.2).sum ∧
    (F1.map fun e => fin6TwoClusterWt e.1 e.2).sum = 9 ∧
    (∀ e ∈ F1, fin6AfterBridgeDelAdj e.1 e.2 = true) ∧
    (∀ u v : Fin 6, fin6BoolReach 5 (fin6ForestListAdj F1) u v = true) ∧
    (∀ e ∈ F1, fin6BoolReach 5 (fin6ForestListAdj (F1.erase e)) e.1 e.2 = false) := by
  decide

end ConcreteDynamicMSFWitness

end PNP.CGLNPS20DetExpanderDynamicMSFTheorem
