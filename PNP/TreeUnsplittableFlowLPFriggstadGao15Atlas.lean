/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FriggstadGao15TreeUnsplittableFlowLPCore
import PNP.FriggstadGao15PrimalDualAndRankLP
import PNP.FriggstadGao15RankLPLowerBoundAndLSPlus

/-!
# Tree Unsplittable Flow LP Relaxations Atlas (`Friggstad & Gao 2015`)

Unified theorem atlas and certified concrete witnesses for the formalization of Zachary Friggstad
and Zhihan Gao, *"On Linear Programming Relaxations for Unsplittable Flow in Trees"*
(*APPROX/RANDOM 2015*, LIPIcs Vol. 40, pp. 265-283,
`doi:10.4230/LIPIcs.APPROX-RANDOM.2015.265`), built strictly over zero-Mathlib Lean 4 core `Rat`:

1. **Unified Atlas (`FriggstadGao15AtlasPackage` & `friggstadGao15_tree_unsplittable_flow_lp_atlas`):**
   Bundles all headline results across Modules 1-3:
   - Blocking-set clique and rank bounds (`Lemmas 3 & 19`), `Compact-LP` weak duality, and
     the staircase `Nat-LP` `Ω(n)` integrality gap.
   - Relaxed complementary slackness (`Lemma 11`), path-decomposition blocking cover (`Lemma 12`),
     telescoping dual construction (`Lemma 13`), terminal-symmetric `D_s` covering (`Lemma 14`),
     dual verification (`Lemma 15`), and intersecting unit-weight bounds (`Theorems 4 & 20`).
   - Packing rank dominance (`Lemma 16`), `Compact-LP` to `Rank-LP` scaling (`Theorem 5`),
     centroid/bucketing reductions (`Lemma 10`), and general `O(log n · log min(m, kn))`
     integrality-gap upper bounds (`Theorems 4, 7, & 20`).
   - Super-constant `T^h` `Compact-LP` and `Rank-LP` lower bounds (`Lemmas 17 & 18`, `Theorem 6`),
     star `k-TreePacking` lower bounds (`Lemma 8`: paper `k / 2` and tightened `(k + 1) / 2`),
     pure-`Rat` `LS_+^2` clique domination (`Lemma 21`, `Lemma 9`) and `LS_+^1` separation,
     and Section 2.1 leaf-attachment equivalence (`attachOneLeaf_equiv`).
2. **Certified Concrete Witnesses (kernel-checked):**
   - `T^2`, `T^5` (strict `Compact-LP` gap `≥ 5/4 > 1`), and `T^37` (strict `Rank-LP` gap
     `≥ 37/36 > 1`).
   - Staircase `n = 4` (`Nat-LP` gap `≥ 2`), star `k = 3` (paper `3/2` vs tightened `2`), and
     the 3-task single-edge `LS_+^1` vs `LS_+^2` clique separation.
   - Boundary and sharpness witnesses: small-tree `phiLog2` separation (`m = 1, 2, 4`),
     non-optimal weighted LP vector (`w = [100, 1], x = [0, 1]`) and `W = 0` guard,
     `t_i`-only blocking edge on an intersecting `UFP-tree` instance, and non-leaf load
     discontinuity paired with `attachOneLeaf` preservation.
-/

set_option autoImplicit false

namespace PNP.TreeUnsplittableFlowLPFriggstadGao15Atlas

open PNP.Kamiyama10QuasiAdditiveLPDualityCore
  (ratListSum ratListSum_nil ratListSum_cons ratListSum_congr)

open PNP.FriggstadGao15TreeUnsplittableFlowLPCore
open PNP.FriggstadGao15PrimalDualAndRankLP
open PNP.FriggstadGao15RankLPLowerBoundAndLSPlus

private theorem pathTree_isAnc_bool (m : Nat) (u v : Fin (m + 1)) :
    (pathTree m).isAnc u v = decide (u.val ≤ v.val) :=
  Bool.eq_iff_iff.mpr ((pathTree_isAnc u v).trans (Iff.of_eq decide_eq_true_eq.symm))

private theorem rat_nat_lt {a b : Nat} (h : a < b) : (a : Rat) < (b : Rat) :=
  Rat.not_le.mp fun hle => absurd (Rat.natCast_le_natCast.mp hle) (by omega)

private theorem rat_div_gt_of_mul_lt {a b c : Nat} (hb : 0 < b) (h : c * b < a) :
    (c : Rat) < (a : Rat) / (b : Rat) := by
  have hbp : (0 : Rat) < (b : Rat) := Rat.natCast_pos.mpr hb
  refine Rat.not_le.mp fun hle => ?_
  have h1 := (rat_div_le_iff hbp).mp hle
  rw [← Rat.natCast_mul] at h1
  have h2 := Rat.natCast_le_natCast.mp h1
  omega

/-! ## Section 1: Unified Theorem Atlas -/

/-- Master theorem bundle collecting every major structural lemma, upper bound, lower bound,
lift-and-project inclusion, and preprocessing equivalence from Friggstad & Gao (2015). -/
structure FriggstadGao15AtlasPackage : Prop where
  -- Lemma 3: Every blocking set `C(i, v, a)` is a pairwise infeasible clique.
  lemma3_blocking_clique : ∀ (I : TreePackingInst) {i : Fin I.n} {v a : Fin (I.m + 1)},
    I.spansVert i v = true → a ∈ I.terminals i →
    I.PairwiseInfeasibleClique (I.inBlockingSet i v a)
  -- Lemma 19: Every blocking set `C(i, v, a)` has integer packing rank at most `1`.
  lemma19_blocking_rank : ∀ (I : TreePackingInst) {i : Fin I.n} {v a : Fin (I.m + 1)},
    I.spansVert i v = true → a ∈ I.terminals i → I.rank (I.inBlockingSet i v a) ≤ 1
  -- Weak LP duality for `Compact-LP` on unit-weight instances.
  weak_duality : ∀ (I : TreePackingInst), I.IsUnitWeight →
    ∀ {x y z z'}, CompactLPFeasible I x → DualLPFeasible I y z z' →
    I.lpObj x ≤ I.dualObj y z z'
  -- Staircase `Nat-LP` lower bound (`p. 266`): `x = 1/2` gives value `n / 2` with `opt ≤ 1`.
  staircase_natLP_gap : ∀ n : Nat,
    let I := (staircaseInst n).toTreePacking
    NatLPFeasible I (fun _ => 1 / 2) ∧ I.lpObj (fun _ => 1 / 2) = (n : Rat) / 2 ∧
    I.optIntWeight ≤ 1
  -- Lemma 11: Relaxed complementary slackness implies `(4k + 1)`-approximation.
  lemma11_rcs : ∀ (I : TreePackingInst), I.IsUnitWeight →
    ∀ {S x y z z'}, CompactLPFeasible I x → DualLPFeasible I y z z' →
    (∀ i, S i = true → ratListSum (List.finRange I.m)
      (fun e => if I.span i e then I.demand i * y e else 0) ≤ (I.k : Rat)) →
    (∀ e, 0 < y e → I.cap e / 2 ≤ I.subsetLoad S e) →
    (ratListSum I.validBlockingTriples z + ratListSum (List.finRange I.n) z' ≤
      ((2 * I.k + 1 : Nat) : Rat) * (maskCard S : Rat)) →
    I.lpObj x ≤ ((4 * I.k + 1 : Nat) : Rat) * I.totalWeight S
  -- Lemma 12: At most `2k |S|` valid blocking sets cover every task in `D_u`.
  lemma12_cover : ∀ (I : TreePackingInst), I.IsSingletonFeasible →
    ∀ {r : Fin (I.m + 1)}, I.IsIntersectingAt r →
    let st := greedyRun I
    ∃ chosen : List (Fin I.n × Fin (I.m + 1) × Fin (I.m + 1)),
      chosen.length ≤ 2 * I.k * maskCard st.S ∧
      (∀ t ∈ chosen, t ∈ I.validBlockingTriples) ∧
      (∀ j, st.Du j = true → ∃ t ∈ chosen, I.inBlockingSet t.1 t.2.1 t.2.2 j = true)
  -- Lemma 13: Nonnegative telescoping edge dual `y` supported on minimal hitting set `F`.
  lemma13_dual : ∀ (I : TreePackingInst) {r : Fin (I.m + 1)}, I.IsIntersectingAt r →
    let st := greedyRun I; let F := minimalF I r st; let y := dualY I r st F
    (∀ e, 0 ≤ y e) ∧ (∀ e, F e = false → y e = 0) ∧
    (∀ e ie, F e = true → critTask I r st F e = some ie →
      ratListSum (List.finRange I.m)
        (fun e' => if I.tree.edgeInEdgePath e r e' then y e' else 0) = (1 : Rat) / I.demand ie ∧
      ratListSum (List.finRange I.m)
        (fun e' => if I.tree.edgeInEdgePath e r e' then I.demand ie * y e' else 0) = 1)
  -- Lemma 14: Every saturated-blocked task `i ∈ D_s` has `∑_{e ∈ span(i)} d_i y_e ≥ 1`.
  lemma14_ds : ∀ (I : TreePackingInst) {r : Fin (I.m + 1)}, I.IsIntersectingAt r →
    ∀ {i : Fin I.n}, (greedyRun I).Ds i = true →
    1 ≤ ratListSum (List.finRange I.m) (fun e =>
      if I.span i e then I.demand i * dualY I r (greedyRun I) (minimalF I r (greedyRun I)) e else 0)
  -- Lemma 15: Existence of dual variables `(y, z, z')` satisfying all RCS conditions.
  lemma15_rcs : ∀ (I : TreePackingInst), I.IsSingletonFeasible →
    ∀ {r : Fin (I.m + 1)}, I.IsIntersectingAt r →
    let st := greedyRun I
    ∃ (y : Fin I.m → Rat) (z : Fin I.n × Fin (I.m + 1) × Fin (I.m + 1) → Rat) (z' : Fin I.n → Rat),
      DualLPFeasible I y z z' ∧
      (∀ i, st.S i = true → ratListSum (List.finRange I.m)
        (fun e => if I.span i e then I.demand i * y e else 0) ≤ (I.k : Rat)) ∧
      (∀ e, 0 < y e → I.cap e / 2 ≤ I.subsetLoad st.S e) ∧
      ratListSum I.validBlockingTriples z + ratListSum (List.finRange I.n) z' ≤
        ((2 * I.k + 1 : Nat) : Rat) * (maskCard st.S : Rat)
  -- Theorem 20 (intersecting, unit-weight): `Compact-LP` gap `≤ 4k + 1` for `k-TreePacking`.
  theorem20_intersecting : ∀ (I : TreePackingInst), I.IsSingletonFeasible → I.IsUnitWeight →
    ∀ {r : Fin (I.m + 1)}, I.IsIntersectingAt r → ∀ {x}, CompactLPFeasible I x →
    I.FeasibleSubset (greedyRun I).S ∧
    I.lpObj x ≤ ((4 * I.k + 1 : Nat) : Rat) * I.totalWeight (greedyRun I).S ∧
    I.lpObj x ≤ ((4 * I.k + 1 : Nat) : Rat) * I.optIntWeight
  -- Theorem 4 (intersecting, unit-weight): `Compact-LP` gap `≤ 9` for `UFP-tree`.
  theorem4_intersecting : ∀ (U : UFPTreeInst),
    U.toTreePacking.IsSingletonFeasible → U.toTreePacking.IsUnitWeight →
    ∀ {r : Fin (U.m + 1)}, U.toTreePacking.IsIntersectingAt r →
    ∀ {x}, CompactLPFeasible U.toTreePacking x →
    U.toTreePacking.FeasibleSubset (greedyRun U.toTreePacking).S ∧
    U.toTreePacking.lpObj x ≤ 9 * U.toTreePacking.totalWeight (greedyRun U.toTreePacking).S ∧
    U.toTreePacking.lpObj x ≤ 9 * U.toTreePacking.optIntWeight
  -- Lemma 16: General nonnegative packing-LP dominance into rank inequalities.
  lemma16_rank_dom : ∀ {p n : Nat} (A : Fin p → Fin n → Rat) (b : Fin p → Rat),
    (∀ r j, 0 ≤ A r j) → ∀ (x : Fin n → Rat), (∀ j, 0 ≤ x j) → (∀ j, x j ≤ 1) →
    (∀ r, ratListSum (List.finRange n) (fun j => A r j * x j) ≤ b r) →
    ∀ (S : Fin n → Bool) (α : Rat),
    (∀ y : Fin n → Rat, (∀ j, 0 ≤ y j) → (∀ j, y j ≤ 1) →
      (∀ j, S j = false → y j = 0) →
      (∀ r, ratListSum (List.finRange n) (fun j => A r j * y j) ≤ b r) →
      ∃ M : Fin n → Bool, (∀ j, M j = true → S j = true) ∧
        (∀ r, ratListSum (List.finRange n) (fun j => if M j then A r j else 0) ≤ b r) ∧
        ratListSum (List.finRange n) y ≤ α * (maskCard M : Rat)) →
    ∃ M : Fin n → Bool, (∀ j, M j = true → S j = true) ∧
      (∀ r, ratListSum (List.finRange n) (fun j => if M j then A r j else 0) ≤ b r) ∧
      ratListSum (List.finRange n) (fun j => if S j then x j else 0) ≤ α * (maskCard M : Rat)
  -- Theorem 5 (`k-TreePacking`): Scaling any `Compact-LP` point by `1 / (4k + 1)` enters `Rank-LP`.
  theorem5_rankLP : ∀ (I : TreePackingInst), I.IsSingletonFeasible →
    ∀ {x}, CompactLPFeasible I x → RankLPFeasible I (fun i => x i / ((4 * I.k + 1 : Nat) : Rat))
  -- Theorem 5 (`UFP-tree`): Scaling any `Compact-LP` point by `1 / 9` enters `Rank-LP`.
  theorem5_ufp_rankLP : ∀ (U : UFPTreeInst), U.toTreePacking.IsSingletonFeasible →
    ∀ {x}, CompactLPFeasible U.toTreePacking x → RankLPFeasible U.toTreePacking (fun i => x i / 9)
  -- Lemma 10 (unit-weight centroid): Subset gap `(4k + 1) · min(phiLog2 m, phiLog2 (2kn))`.
  lemma10_unit_gap : ∀ (I : TreePackingInst), I.IsSingletonFeasible →
    ∀ {x}, CompactLPFeasible I x → ∀ (B : Fin I.n → Bool),
    ∃ M : Fin I.n → Bool, (∀ i, M i = true → B i = true) ∧ I.FeasibleSubset M ∧
      ratListSum (List.finRange I.n) (fun i => if B i then x i else 0) ≤
        ((4 * I.k + 1 : Nat) : Rat) *
          ((min (phiLog2 I.m) (phiLog2 (2 * I.k * I.n)) : Nat) : Rat) * (maskCard M : Rat)
  -- Lemma 10 (weighted bucketing): Weighted gap `4 · ceilLog2(2n) · β` without LP optimality.
  lemma10_weighted : ∀ (I : TreePackingInst), I.IsSingletonFeasible →
    ∀ {x}, CompactLPFeasible I x → ∀ {β : Rat}, 1 ≤ β →
    (∀ B : Fin I.n → Bool, ∃ M : Fin I.n → Bool,
      (∀ i, M i = true → B i = true) ∧ I.FeasibleSubset M ∧
      ratListSum (List.finRange I.n) (fun i => if B i then x i else 0) ≤ β * (maskCard M : Rat)) →
    I.lpObj x ≤ 4 * (ceilLog2 (2 * I.n) : Rat) * β * I.optIntWeight
  -- Theorem 20 (general `k-TreePacking`): Full `Compact-LP` integrality-gap upper bound.
  theorem20_general : ∀ (I : TreePackingInst), I.IsSingletonFeasible →
    ∀ {x}, CompactLPFeasible I x →
    I.lpObj x ≤ ((4 * ceilLog2 (2 * I.n) * (4 * I.k + 1) *
      min (phiLog2 I.m) (phiLog2 (2 * I.k * I.n)) : Nat) : Rat) * I.optIntWeight
  -- Theorems 4 & 7 (general `UFP-tree`): `36 · ceilLog2(2n) · min(phiLog2 m, phiLog2(4n))`.
  theorem4_general : ∀ (U : UFPTreeInst), U.toTreePacking.IsSingletonFeasible →
    ∀ {x}, CompactLPFeasible U.toTreePacking x →
    U.toTreePacking.lpObj x ≤ ((36 * ceilLog2 (2 * U.n) *
      min (phiLog2 U.m) (phiLog2 (4 * U.n)) : Nat) : Rat) * U.toTreePacking.optIntWeight
  -- Lemma 17: On `T^h` (`h ≥ 2`), `x = 1/2` is `Compact-LP`-feasible with objective `h / 2`.
  lemma17_Th_feasible : ∀ {h : Nat}, 2 ≤ h →
    CompactLPFeasible (thInst h).toTreePacking (fun _ => 1 / 2) ∧
    (thInst h).toTreePacking.lpObj (fun _ => 1 / 2) = (h : Rat) / 2
  -- Lemma 18: Every feasible integer solution on `T^h` (`h ≥ 2`) has weight at most `2`.
  lemma18_Th_opt : ∀ {h : Nat}, 2 ≤ h →
    (∀ S, (thInst h).toTreePacking.FeasibleSubset S → (thInst h).toTreePacking.totalWeight S ≤ 2) ∧
    (thInst h).toTreePacking.optIntWeight ≤ 2
  -- Theorem 6: `T^h` yields `Compact-LP` gap `≥ h / 4` and `Rank-LP` gap `≥ h / 36`.
  theorem6_rankLP_gap : ∀ {h : Nat}, 2 ≤ h →
    (thInst h).m + 1 ≤ 2 ^ (h * h) ∧
    (thInst h).toTreePacking.IsIntersectingAt 0 ∧
    CompactLPFeasible (thInst h).toTreePacking (fun _ => 1 / 2) ∧
    (thInst h).toTreePacking.lpObj (fun _ => 1 / 2) = (h : Rat) / 2 ∧
    RankLPFeasible (thInst h).toTreePacking (fun _ => (1 / 2 : Rat) / 9) ∧
    (thInst h).toTreePacking.lpObj (fun _ => (1 / 2 : Rat) / 9) = (h : Rat) / 18 ∧
    (thInst h).toTreePacking.optIntWeight ≤ 2 ∧
    ((h : Rat) / 4) * (thInst h).toTreePacking.optIntWeight ≤
      (thInst h).toTreePacking.lpObj (fun _ => 1 / 2) ∧
    ((h : Rat) / 36) * (thInst h).toTreePacking.optIntWeight ≤
      (thInst h).toTreePacking.lpObj (fun _ => (1 / 2 : Rat) / 9)
  -- Lemma 8 (paper `k / 2` star lower bound) for intersecting unit-weight `k-TreePacking`.
  lemma8_star_paper : ∀ (k : Nat) (hk : 2 ≤ k),
    (starInstPaper k hk).IsIntersectingAt 0 ∧ (starInstPaper k hk).IsUnitWeight ∧
    (starInstPaper k hk).IsSingletonFeasible ∧ CompactLPFeasible (starInstPaper k hk) (fun _ => 1 / 2) ∧
    (starInstPaper k hk).lpObj (fun _ => 1 / 2) = (k : Rat) / 2 ∧ (starInstPaper k hk).optIntWeight ≤ 1
  -- Lemma 8 (tightened `(k + 1) / 2` star lower bound) using all `k + 1` vertices of `K_{k+1}`.
  lemma8_star_full : ∀ (k : Nat) (hk : 2 ≤ k),
    (starInstFull k hk).IsIntersectingAt 0 ∧ (starInstFull k hk).IsUnitWeight ∧
    (starInstFull k hk).IsSingletonFeasible ∧ CompactLPFeasible (starInstFull k hk) (fun _ => 1 / 2) ∧
    (starInstFull k hk).lpObj (fun _ => 1 / 2) = ((k + 1 : Nat) : Rat) / 2 ∧
    (starInstFull k hk).optIntWeight ≤ 1
  -- Lemma 21 (sharp `LS_+(LS(Nat-LP))` and `LS_+^2(Nat-LP)`): Clique inequalities hold.
  lemma21_lsPlus_clique : ∀ (I : TreePackingInst) {x : Fin I.n → Rat},
    InLSPlus (InLS (NatLPFeasible I)) x → ∀ {S : Fin I.n → Bool},
    I.PairwiseInfeasibleClique S → ratListSum (List.finRange I.n) (fun i => if S i then x i else 0) ≤ 1
  -- Lemma 9 (`k-TreePacking` & `UFP-tree`): `LS_+^2(Nat-LP) ⊆ Compact-LP` and inherited gap bounds.
  lemma9_lsPlus2_gap : ∀ (I : TreePackingInst), I.IsSingletonFeasible →
    ∀ {x : Fin I.n → Rat}, InLSPlus2 (NatLPFeasible I) x →
    CompactLPFeasible I x ∧
    RankLPFeasible I (fun i => x i / ((4 * I.k + 1 : Nat) : Rat)) ∧
    I.lpObj x ≤ ((4 * ceilLog2 (2 * I.n) * (4 * I.k + 1) *
      min (phiLog2 I.m) (phiLog2 (2 * I.k * I.n)) : Nat) : Rat) * I.optIntWeight
  -- Strict separation: `LS_+^1(Nat-LP)` fails `Compact-LP` and `LS_+^2(Nat-LP)` on a 3-clique.
  ls1_separation :
    InLSPlus (NatLPFeasible ls1CounterInst.toTreePacking) (fun _ => 1 / 2) ∧
    ¬ CompactLPFeasible ls1CounterInst.toTreePacking (fun _ => 1 / 2) ∧
    ¬ InLSPlus2 (NatLPFeasible ls1CounterInst.toTreePacking) (fun _ => 1 / 2)
  -- Section 2.1 single-step leaf-attachment equivalence preserving integer and `Compact-LP` solutions.
  leaf_attachment : ∀ (I : TreePackingInst) (i₀ : Fin I.n),
    2 ≤ (I.terminals i₀).length → ∀ (p₀ : Fin (I.terminals i₀).length),
    (∀ S, (attachOneLeaf I i₀ p₀).FeasibleSubset S ↔ I.FeasibleSubset S) ∧
    (I.IsSingletonFeasible → (attachOneLeaf I i₀ p₀).IsSingletonFeasible) ∧
    (∀ r, I.IsIntersectingAt r → (attachOneLeaf I i₀ p₀).IsIntersectingAt r.castSucc) ∧
    (I.IsUnitWeight → (attachOneLeaf I i₀ p₀).IsUnitWeight) ∧
    (∀ x, CompactLPFeasible I x → CompactLPFeasible (attachOneLeaf I i₀ p₀) x) ∧
    (∀ e : Fin (I.m + 1), (attachOneLeaf I i₀ p₀).tree.parent e ≠ Fin.last (I.m + 1))

/-- **Master Theorem (`Friggstad & Gao 2015`):** Constructive witness inhabiting the full
`FriggstadGao15AtlasPackage` over zero-Mathlib Lean 4 core `Rat`. -/
theorem friggstadGao15_tree_unsplittable_flow_lp_atlas : FriggstadGao15AtlasPackage where
  lemma3_blocking_clique := fun I => I.lemma3_blockingSet_pairwise_infeasible
  lemma19_blocking_rank := fun I => I.lemma19_blockingSet_rank_le_one
  weak_duality := fun I => I.compactLP_weak_duality
  staircase_natLP_gap := staircaseInst_natLP_gap
  lemma11_rcs := lemma11_relaxed_cs
  lemma12_cover := lemma12_blocking_cover
  lemma13_dual := lemma13_dual_y
  lemma14_ds := lemma14_ds_covered
  lemma15_rcs := lemma15_rcs_verified
  theorem20_intersecting := theorem20_kTreePacking_intersecting_unit
  theorem4_intersecting := theorem4_ufp_intersecting_unit
  lemma16_rank_dom := lemma16_packing_rank_dominance
  theorem5_rankLP := theorem5_compactLP_to_rankLP
  theorem5_ufp_rankLP := theorem5_ufp_compactLP_to_rankLP
  lemma10_unit_gap := lemma10_unit_subset_gap
  lemma10_weighted := lemma10_weighted_to_unit
  theorem20_general := theorem20_kTreePacking_general
  theorem4_general := theorem4_ufp_general
  lemma17_Th_feasible := lemma17_Th_compactLP_feasible
  lemma18_Th_opt := lemma18_Th_opt_le_two
  theorem6_rankLP_gap := theorem6_rankLP_superconstant_gap
  lemma8_star_paper := lemma8_star_paper_gap
  lemma8_star_full := lemma8_star_full_gap
  lemma21_lsPlus_clique := lemma21_lsPlus_ls_clique_ineq
  lemma9_lsPlus2_gap := lemma9_lsPlus2_integrality_gap
  ls1_separation := ls1_strict_counterexample
  leaf_attachment := attachOneLeaf_equiv

/-! ## Section 2: Certified Concrete Witnesses (`T^h`, Staircase, Star, `LS_+^1`) -/

/-- Certified concrete witness on `T^2` (`h = 2`): `≤ 16` vertices, `Compact-LP` objective `1`,
`Rank-LP` objective `2 / 18`, and `optIntWeight ≤ 2`. -/
theorem witness_Th_2 :
    (thInst 2).m + 1 ≤ 2 ^ 4 ∧
    CompactLPFeasible (thInst 2).toTreePacking (fun _ => 1 / 2) ∧
    (thInst 2).toTreePacking.lpObj (fun _ => 1 / 2) = 1 ∧
    RankLPFeasible (thInst 2).toTreePacking (fun _ => (1 / 2 : Rat) / 9) ∧
    (thInst 2).toTreePacking.lpObj (fun _ => (1 / 2 : Rat) / 9) = (2 : Rat) / 18 ∧
    (thInst 2).toTreePacking.optIntWeight ≤ 2 := by
  obtain ⟨hm, _, hcmp, hobj, hrnk, hobj18, hopt, _, _⟩ := theorem6_rankLP_superconstant_gap (h := 2) (by decide)
  have h22 : ((2 : Nat) : Rat) / 2 = 1 := by
    rw [Rat.div_def]; exact Rat.mul_inv_cancel (2 : Rat) rat_two_ne_zero
  exact ⟨hm, hcmp, h22 ▸ hobj, hrnk, hobj18, hopt⟩

/-- Certified concrete witness on `T^5` (`h = 5`): strict `Compact-LP` integrality gap `≥ 5 / 4 > 1`,
with `lpObj (1/2) = 5 / 2 > 2 ≥ optIntWeight`. -/
theorem witness_Th_5 :
    (thInst 5).m + 1 ≤ 2 ^ 25 ∧
    CompactLPFeasible (thInst 5).toTreePacking (fun _ => 1 / 2) ∧
    (thInst 5).toTreePacking.lpObj (fun _ => 1 / 2) = (5 : Rat) / 2 ∧
    (thInst 5).toTreePacking.optIntWeight ≤ 2 ∧
    (2 : Rat) < (thInst 5).toTreePacking.lpObj (fun _ => 1 / 2) ∧
    ((5 : Rat) / 4) * (thInst 5).toTreePacking.optIntWeight ≤
      (thInst 5).toTreePacking.lpObj (fun _ => 1 / 2) := by
  obtain ⟨hm, _, hcmp, hobj, _, _, hopt, hgap, _⟩ := theorem6_rankLP_superconstant_gap (h := 5) (by decide)
  have hgt : (2 : Rat) < ((5 : Nat) : Rat) / 2 := rat_div_gt_of_mul_lt (by decide) (by decide)
  exact ⟨hm, hcmp, hobj, hopt, hobj.symm ▸ hgt, hgap⟩

/-- Certified concrete witness on `T^37` (`h = 37`): first height yielding a strict `Rank-LP`
integrality gap `≥ 37 / 36 > 1`, with `lpObj (1/18) = 37 / 18 > 2 ≥ optIntWeight`. -/
theorem witness_Th_37 :
    (thInst 37).m + 1 ≤ 2 ^ (37 * 37) ∧
    RankLPFeasible (thInst 37).toTreePacking (fun _ => (1 / 2 : Rat) / 9) ∧
    (thInst 37).toTreePacking.lpObj (fun _ => (1 / 2 : Rat) / 9) = (37 : Rat) / 18 ∧
    (thInst 37).toTreePacking.optIntWeight ≤ 2 ∧
    (2 : Rat) < (thInst 37).toTreePacking.lpObj (fun _ => (1 / 2 : Rat) / 9) ∧
    ((37 : Rat) / 36) * (thInst 37).toTreePacking.optIntWeight ≤
      (thInst 37).toTreePacking.lpObj (fun _ => (1 / 2 : Rat) / 9) := by
  obtain ⟨hm, _, _, _, hrnk, hobj18, hopt, _, hgap⟩ := theorem6_rankLP_superconstant_gap (h := 37) (by decide)
  have hgt : (2 : Rat) < ((37 : Nat) : Rat) / 18 := rat_div_gt_of_mul_lt (by decide) (by decide)
  exact ⟨hm, hrnk, hobj18, hopt, hobj18.symm ▸ hgt, hgap⟩

/-- Certified concrete staircase witness (`n = 4`): `Nat-LP` feasible `x = 1/2` achieves objective
`2` while `optIntWeight ≤ 1`. -/
theorem witness_staircase_4 :
    let I := (staircaseInst 4).toTreePacking
    NatLPFeasible I (fun _ => 1 / 2) ∧ I.lpObj (fun _ => 1 / 2) = 2 ∧ I.optIntWeight ≤ 1 := by
  obtain ⟨hnat, hobj, hopt⟩ := staircaseInst_natLP_gap 4
  have h42 : ((4 : Nat) : Rat) / 2 = 2 := by
    have h4 : ((4 : Nat) : Rat) = ((2 : Nat) : Rat) * ((2 : Nat) : Rat) := Rat.natCast_mul 2 2
    rw [h4, Rat.div_def, Rat.mul_assoc]; change (2 : Rat) * (2 * (2 : Rat)⁻¹) = 2
    rw [Rat.mul_inv_cancel (2 : Rat) rat_two_ne_zero, Rat.mul_one]
  rw [h42] at hobj
  exact ⟨hnat, hobj, hopt⟩

/-- Certified concrete `Lemma 8` star witness (`k = 3`): compares the paper's `3 / 2` gap
(`starInstPaper 3`) against the tightened `2` gap (`starInstFull 3`), with `3 / 2 < 2`. -/
theorem witness_star_3 :
    CompactLPFeasible (starInstPaper 3 (by decide)) (fun _ => 1 / 2) ∧
    (starInstPaper 3 (by decide)).lpObj (fun _ => 1 / 2) = (3 : Rat) / 2 ∧
    (starInstPaper 3 (by decide)).optIntWeight ≤ 1 ∧
    CompactLPFeasible (starInstFull 3 (by decide)) (fun _ => 1 / 2) ∧
    (starInstFull 3 (by decide)).lpObj (fun _ => 1 / 2) = 2 ∧
    (starInstFull 3 (by decide)).optIntWeight ≤ 1 ∧
    (starInstPaper 3 (by decide)).lpObj (fun _ => 1 / 2) <
      (starInstFull 3 (by decide)).lpObj (fun _ => 1 / 2) := by
  obtain ⟨_, _, _, hc1, ho1, hopt1⟩ := lemma8_star_paper_gap 3 (by decide)
  obtain ⟨_, _, _, hc2, ho2, hopt2⟩ := lemma8_star_full_gap 3 (by decide)
  have h42 : ((4 : Nat) : Rat) / 2 = 2 := by
    have h4 : ((4 : Nat) : Rat) = ((2 : Nat) : Rat) * ((2 : Nat) : Rat) := Rat.natCast_mul 2 2
    rw [h4, Rat.div_def, Rat.mul_assoc]; change (2 : Rat) * (2 * (2 : Rat)⁻¹) = 2
    rw [Rat.mul_inv_cancel (2 : Rat) rat_two_ne_zero, Rat.mul_one]
  have ho2' : (starInstFull 3 (by decide)).lpObj (fun _ => 1 / 2) = 2 := by rw [ho2]; exact h42
  have hlt : (3 : Rat) / 2 < 2 := by
    refine Rat.not_le.mp fun hle => ?_
    have h1 := (rat_le_div_iff rat_two_pos).mp hle
    change ((2 : Nat) : Rat) * ((2 : Nat) : Rat) ≤ ((3 : Nat) : Rat) at h1
    rw [← Rat.natCast_mul] at h1
    exact absurd (Rat.natCast_le_natCast.mp h1) (by decide)
  exact ⟨hc1, ho1, hopt1, hc2, ho2', hopt2, by rw [ho1, ho2']; exact hlt⟩

/-- Certified `LS_+^1` vs `LS_+^2` 3-clique separation witness on `ls1CounterInst`. -/
theorem witness_ls1_vs_ls2 :
    InLSPlus (NatLPFeasible ls1CounterInst.toTreePacking) (fun _ => 1 / 2) ∧
    ¬ CompactLPFeasible ls1CounterInst.toTreePacking (fun _ => 1 / 2) ∧
    ¬ InLSPlus2 (NatLPFeasible ls1CounterInst.toTreePacking) (fun _ => 1 / 2) :=
  ls1_strict_counterexample

/-! ## Section 3: Boundary, Sharpness, & Preprocessing Witnesses -/

/-- Small-tree logarithmic factor witness: `phiLog2` stays positive at `m = 1` (where `Nat.log2 1 = 0`)
and gives `phiLog2 2 = 2 > 1 = Nat.log2 2` via exact halving recursion. -/
theorem witness_phiLog2_small :
    phiLog2 0 = 1 ∧ phiLog2 1 = 1 ∧ phiLog2 2 = 2 ∧ Nat.log2 2 = 1 ∧
    phiLog2 4 = 3 ∧ ceilLog2 1 = 0 ∧ ceilLog2 2 = 1 ∧ ceilLog2 4 = 2 := by
  have h0 : phiLog2 0 = 1 := by rw [phiLog2.eq_def]; rfl
  have h1 : phiLog2 1 = 1 := by rw [phiLog2.eq_def]; rfl
  have h2 : phiLog2 2 = 2 := by rw [phiLog2_eq_succ_half (by decide : 2 ≤ 2)]; exact congrArg (1 + ·) h1
  have h4 : phiLog2 4 = 3 := by rw [phiLog2_eq_succ_half (by decide : 2 ≤ 4)]; exact congrArg (1 + ·) h2
  have hc1 : ceilLog2 1 = 0 := by rw [ceilLog2.eq_def]; rfl
  have hc2 : ceilLog2 2 = 1 := by rw [ceilLog2.eq_def]; change 1 + ceilLog2 1 = 1; rw [hc1]
  have hc4 : ceilLog2 4 = 2 := by rw [ceilLog2.eq_def]; change 1 + ceilLog2 2 = 2; rw [hc2]
  exact ⟨h0, h1, h2, by decide, h4, hc1, hc2, hc4⟩

/-- Two-task single-edge weighted instance with `w = [100, 1]` and unit capacities/demands,
used to show `theorem4_ufp_general` applies to suboptimal `x` with `w^T x < W`. -/
def suboptimalWeightedInst : UFPTreeInst where
  m := 1; n := 2; tree := pathTree 1
  cap _ := 1; cap_nonneg _ := by decide
  s _ := 0; t _ := 1
  demand _ := 1; demand_nonneg _ := by decide
  weight i := if i.val = 0 then 100 else 1
  weight_nonneg i := by by_cases h : i.val = 0 <;> simp [h] <;> decide

/-- Two-task single-edge zero-weight instance (`W = 0`) testing the zero-weight guard in
`lemma10_weighted_to_unit` and `theorem4_ufp_general`. -/
def zeroWeightInst : UFPTreeInst where
  m := 1; n := 2; tree := pathTree 1
  cap _ := 1; cap_nonneg _ := by decide
  s _ := 0; t _ := 1
  demand _ := 1; demand_nonneg _ := by decide
  weight _ := 0; weight_nonneg _ := by decide

/-- Certified weighted-bucketing edge-case witnesses:
(1) On `suboptimalWeightedInst`, `x = [0, 1]` is `CompactLPFeasible` with `lpObj x = 1 < 100 = w 0`
(violating `w^T x ≥ W`), yet `theorem4_ufp_general` holds unconditionally;
(2) On `zeroWeightInst` (`W = 0`), `x = [1/2, 1/2]` is `CompactLPFeasible` with `lpObj x = 0`,
and `theorem4_ufp_general` holds cleanly. -/
theorem witness_suboptimal_weighted_and_zero :
    let xSub : Fin 2 → Rat := fun i => if i.val = 0 then 0 else 1
    CompactLPFeasible suboptimalWeightedInst.toTreePacking xSub ∧
    suboptimalWeightedInst.toTreePacking.lpObj xSub = 1 ∧
    suboptimalWeightedInst.toTreePacking.lpObj xSub < suboptimalWeightedInst.weight ⟨0, by decide⟩ ∧
    suboptimalWeightedInst.toTreePacking.lpObj xSub ≤
      ((36 * ceilLog2 4 * min (phiLog2 1) (phiLog2 8) : Nat) : Rat) *
        suboptimalWeightedInst.toTreePacking.optIntWeight ∧
    CompactLPFeasible zeroWeightInst.toTreePacking (fun _ => 1 / 2) ∧
    zeroWeightInst.toTreePacking.lpObj (fun _ => 1 / 2) = 0 ∧
    zeroWeightInst.toTreePacking.lpObj (fun _ => 1 / 2) ≤
      ((36 * ceilLog2 4 * min (phiLog2 1) (phiLog2 8) : Nat) : Rat) *
        zeroWeightInst.toTreePacking.optIntWeight := by
  intro xSub
  have h1e : (pathTree 1).edgeInPath 0 1 ⟨0, by decide⟩ = true := by
    unfold RootedTree.edgeInPath; rw [pathTree_isAnc_bool, pathTree_isAnc_bool]; decide
  have hsub_span : ∀ i : Fin 2, suboptimalWeightedInst.toTreePacking.span i ⟨0, by decide⟩ = true := fun i => by
    have h := suboptimalWeightedInst.toTreePacking_span i ⟨0, by decide⟩
    change suboptimalWeightedInst.toTreePacking.span i ⟨0, by decide⟩ =
      (pathTree 1).edgeInPath 0 1 ⟨0, by decide⟩ at h
    rw [h]; exact h1e
  have hsub_sf : suboptimalWeightedInst.toTreePacking.IsSingletonFeasible := fun _ _ _ => Rat.le_refl
  have hsub_S : suboptimalWeightedInst.toTreePacking.FeasibleSubset (fun i => decide (i.val = 1)) := fun e =>
    match e with
    | ⟨0, _⟩ => by
        change ratListSum (List.finRange 2) (fun i : Fin 2 =>
          if decide (i.val = 1) && suboptimalWeightedInst.toTreePacking.span i ⟨0, by decide⟩
          then (1 : Rat) else 0) ≤ 1
        have h2 : List.finRange 2 = [0, 1] := rfl
        rw [h2]; simp only [ratListSum_cons, ratListSum_nil, Rat.add_zero, hsub_span]
        change (0 : Rat) + 1 ≤ 1; rw [Rat.zero_add]; exact Rat.le_refl
  have hxSub_eq : xSub = indVec (fun i : Fin 2 => decide (i.val = 1)) := by
    funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ => rfl
  have hsub_cmp : CompactLPFeasible suboptimalWeightedInst.toTreePacking xSub :=
    hxSub_eq ▸ suboptimalWeightedInst.toTreePacking.feasibleSubset_to_compactLP hsub_S
  have hsub_obj : suboptimalWeightedInst.toTreePacking.lpObj xSub = 1 := by
    change ratListSum (List.finRange 2) (fun i : Fin 2 => suboptimalWeightedInst.weight i * xSub i) = 1
    have h2 : List.finRange 2 = [0, 1] := rfl
    rw [h2]; simp only [ratListSum_cons, ratListSum_nil, Rat.add_zero]
    change (100 : Rat) * 0 + 1 * 1 = 1; rw [Rat.mul_zero, Rat.zero_add, Rat.one_mul]
  have hsub_lt : suboptimalWeightedInst.toTreePacking.lpObj xSub <
      suboptimalWeightedInst.weight ⟨0, by decide⟩ := by
    rw [hsub_obj]; exact rat_nat_lt (by decide : 1 < 100)
  have hsub_thm := theorem4_ufp_general suboptimalWeightedInst hsub_sf hsub_cmp
  have hz_span : ∀ i : Fin 2, zeroWeightInst.toTreePacking.span i ⟨0, by decide⟩ = true := fun i => by
    have h := zeroWeightInst.toTreePacking_span i ⟨0, by decide⟩
    change zeroWeightInst.toTreePacking.span i ⟨0, by decide⟩ = (pathTree 1).edgeInPath 0 1 ⟨0, by decide⟩ at h
    rw [h]; exact h1e
  have hz_sf : zeroWeightInst.toTreePacking.IsSingletonFeasible := fun _ _ _ => Rat.le_refl
  have hhalf_sum : (1 : Rat) / 2 + (1 : Rat) / 2 = 1 := by
    rw [Rat.div_def, ← Rat.add_mul, rat_one_add_one, Rat.mul_inv_cancel (2 : Rat) rat_two_ne_zero]
  have hz_cmp : CompactLPFeasible zeroWeightInst.toTreePacking (fun _ => 1 / 2) := by
    refine ⟨⟨fun _ => rat_zero_le_half, fun _ => rat_half_le_one, fun e => match e with
      | ⟨0, _⟩ => by
          change ratListSum (List.finRange 2) (fun i : Fin 2 =>
            if zeroWeightInst.toTreePacking.span i ⟨0, by decide⟩ then (1 : Rat) * (1 / 2) else 0) ≤ 1
          have h2 : List.finRange 2 = [0, 1] := rfl
          rw [h2]; simp only [ratListSum_cons, ratListSum_nil, Rat.add_zero, hz_span, ↓reduceIte, Rat.one_mul]
          rw [hhalf_sum]; exact Rat.le_refl⟩, fun i v a _ _ => ?_⟩
    change ratListSum (List.finRange 2) (fun j : Fin 2 =>
      if zeroWeightInst.toTreePacking.inBlockingSet i v a j then (1 : Rat) / 2 else 0) ≤ 1
    have hle := ratListSum_gate_le (l := List.finRange 2)
      (p := fun j : Fin 2 => zeroWeightInst.toTreePacking.inBlockingSet i v a j)
      (q := fun _ => true) (fun _ _ _ => rfl) (fun _ _ => rat_zero_le_half)
    have h2 : List.finRange 2 = [0, 1] := rfl
    have hsum1 : ratListSum (List.finRange 2) (fun _ : Fin 2 => if true then (1 : Rat) / 2 else 0) = 1 := by
      rw [h2]; simp only [ratListSum_cons, ratListSum_nil, Rat.add_zero, ↓reduceIte]; exact hhalf_sum
    exact Rat.le_trans hle (by rw [hsum1]; exact Rat.le_refl)
  have hz_obj : zeroWeightInst.toTreePacking.lpObj (fun _ => 1 / 2) = 0 := by
    change ratListSum (List.finRange 2) (fun _ : Fin 2 => (0 : Rat) * (1 / 2)) = 0
    have h2 : List.finRange 2 = [0, 1] := rfl
    rw [h2]; simp [ratListSum_cons, ratListSum_nil, Rat.add_zero]
  have hz_thm := theorem4_ufp_general zeroWeightInst hz_sf hz_cmp
  exact ⟨hsub_cmp, hsub_obj, hsub_lt, hsub_thm, hz_cmp, hz_obj, hz_thm⟩

/-- Intersecting unit-weight `UFP-tree` witness on `pathTree 2` (`0 — 1 — 2`, root `r = 1`) where
task `1` (`0 — 2`, demand `3`) is blocked by task `0` (`1 — 2`, demand `2`) strictly on
`P(t_1, r) = {edge 1}` (`cap 1 = 4 < 5`), and NOT on `P(s_1, r) = {edge 0}` (`cap 0 = 10`). -/
def tiOnlyBlockingInst : UFPTreeInst where
  m := 2; n := 2; tree := pathTree 2
  cap e := if e.val = 0 then 10 else 4
  cap_nonneg e := by by_cases h : e.val = 0 <;> simp [h] <;> decide
  s i := if i.val = 0 then 1 else 0
  t _ := 2
  demand i := if i.val = 0 then 2 else 3
  demand_nonneg i := by by_cases h : i.val = 0 <;> simp [h] <;> decide
  weight _ := 1; weight_nonneg _ := by decide

/-- Certified `t_i`-only blocking witness: on `tiOnlyBlockingInst` rooted at `r = 1`, task `1` has
zero blocking edges on `P(s_1, r)` yet is blocked by task `0` on `P(t_1, r)`, while
`theorem4_ufp_intersecting_unit` holds for every `Compact-LP`-feasible vector. -/
theorem witness_ti_only_blocking :
    let I := tiOnlyBlockingInst.toTreePacking
    let r : Fin 3 := ⟨1, by decide⟩
    I.IsIntersectingAt r ∧ I.IsSingletonFeasible ∧ I.IsUnitWeight ∧
    (∀ e : Fin 2, (pathTree 2).edgeInPath (tiOnlyBlockingInst.s ⟨1, by decide⟩) r e = true →
      I.span ⟨0, by decide⟩ e = false) ∧
    ((pathTree 2).edgeInPath (tiOnlyBlockingInst.t ⟨1, by decide⟩) r ⟨1, by decide⟩ = true ∧
      I.span ⟨0, by decide⟩ ⟨1, by decide⟩ = true ∧
      I.span ⟨1, by decide⟩ ⟨1, by decide⟩ = true ∧
      I.cap ⟨1, by decide⟩ < I.demand ⟨0, by decide⟩ + I.demand ⟨1, by decide⟩) ∧
    (∀ x, CompactLPFeasible I x → I.lpObj x ≤ 9 * I.optIntWeight) := by
  intro I r
  have hsp : ∀ (i : Fin I.n) (e : Fin I.m), I.span i e = decide (e.val = 1 ∨ i.val = 1) := by
    intro i e
    have h := tiOnlyBlockingInst.toTreePacking_span i e
    change I.span i e = (pathTree 2).edgeInPath (if i.val = 0 then 1 else 0) 2 e at h
    rw [h]; unfold RootedTree.edgeInPath; rw [pathTree_isAnc_bool, pathTree_isAnc_bool]
    match i, e with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => rfl
  have hint : I.IsIntersectingAt r := fun i =>
    match i with
    | ⟨0, _⟩ => (pathTree 2).vertInSubtree_of_mem List.mem_cons_self
    | ⟨1, _⟩ => by
        change (pathTree 2).vertInSubtree [0, 2] r = true
        unfold RootedTree.vertInSubtree; rw [Bool.or_eq_true]; right
        refine List.any_eq_true.mpr ⟨⟨0, by decide⟩, List.mem_finRange _, ?_⟩
        have h1 : I.span ⟨1, by decide⟩ ⟨0, by decide⟩ = true := hsp ⟨1, by decide⟩ ⟨0, by decide⟩
        change I.span ⟨1, by decide⟩ ⟨0, by decide⟩ &&
          ((pathTree 2).parent ⟨0, by decide⟩ == r || (⟨0, by decide⟩ : Fin 2).succ == r) = true
        rw [h1]; decide
  have hsf : I.IsSingletonFeasible := fun i e _ =>
    match i, e with
    | ⟨0, _⟩, ⟨0, _⟩ => Rat.natCast_le_natCast.mpr (by decide)
    | ⟨0, _⟩, ⟨1, _⟩ => Rat.natCast_le_natCast.mpr (by decide)
    | ⟨1, _⟩, ⟨0, _⟩ => Rat.natCast_le_natCast.mpr (by decide)
    | ⟨1, _⟩, ⟨1, _⟩ => Rat.natCast_le_natCast.mpr (by decide)
  have hno_si : ∀ e : Fin 2,
      (pathTree 2).edgeInPath (tiOnlyBlockingInst.s ⟨1, by decide⟩) r e = true →
      I.span ⟨0, by decide⟩ e = false := fun e hep => by
    change (pathTree 2).edgeInPath 0 r e = true at hep
    unfold RootedTree.edgeInPath at hep; rw [pathTree_isAnc_bool, pathTree_isAnc_bool] at hep
    match e with
    | ⟨0, _⟩ => exact hsp ⟨0, by decide⟩ ⟨0, by decide⟩
    | ⟨1, _⟩ => exact absurd hep (by change false ≠ true; decide)
  have hti_ep : (pathTree 2).edgeInPath (tiOnlyBlockingInst.t ⟨1, by decide⟩) r ⟨1, by decide⟩ = true := by
    change (pathTree 2).edgeInPath 2 r ⟨1, by decide⟩ = true
    unfold RootedTree.edgeInPath; rw [pathTree_isAnc_bool, pathTree_isAnc_bool]; decide
  have hcap_lt : I.cap ⟨1, by decide⟩ < I.demand ⟨0, by decide⟩ + I.demand ⟨1, by decide⟩ := by
    change ((4 : Nat) : Rat) < ((2 : Nat) : Rat) + ((3 : Nat) : Rat)
    rw [← Rat.natCast_add]; exact rat_nat_lt (by decide)
  exact ⟨hint, hsf, fun _ => rfl, hno_si,
    ⟨hti_ep, hsp ⟨0, by decide⟩ ⟨1, by decide⟩, hsp ⟨1, by decide⟩ ⟨1, by decide⟩, hcap_lt⟩,
    fun x hx => (theorem4_ufp_intersecting_unit tiOnlyBlockingInst hsf (fun _ => rfl) hint hx).2.2⟩

/-- Certified leaf-attachment and non-leaf load-discontinuity witness bundling
`nonLeafLoadInst_witness` with the `k = 3` star gap strengthening. -/
theorem witness_leaf_attachment :
    let S : Fin 2 → Bool := fun _ => true
    ¬ HasLeafTerminals nonLeafLoadInst.toTreePacking ∧
    nonLeafLoadInst.toTreePacking.FeasibleSubset S ∧
    nonLeafLoadInst.toTreePacking.subsetLoad S ⟨0, by decide⟩ = 2 ∧
    nonLeafLoadInst.toTreePacking.subsetLoad S ⟨1, by decide⟩ = 1 ∧
    (attachOneLeaf nonLeafLoadInst.toTreePacking ⟨0, by decide⟩ ⟨1, by decide⟩).FeasibleSubset S ∧
    (∀ e : Fin 3,
      (attachOneLeaf nonLeafLoadInst.toTreePacking ⟨0, by decide⟩ ⟨1, by decide⟩).tree.parent e ≠
        Fin.last 3) ∧
    (starInstPaper 3 (by decide)).lpObj (fun _ => 1 / 2) <
      (starInstFull 3 (by decide)).lpObj (fun _ => 1 / 2) := by
  obtain ⟨hnl, hfeas, hl0, hl1, _, hatt⟩ := nonLeafLoadInst_witness
  have hleaf := (attachOneLeaf_equiv nonLeafLoadInst.toTreePacking ⟨0, by decide⟩ (by decide)
    ⟨1, by decide⟩).2.2.2.2.2
  exact ⟨hnl, hfeas, hl0, hl1, hatt, hleaf, witness_star_3.2.2.2.2.2.2⟩

end PNP.TreeUnsplittableFlowLPFriggstadGao15Atlas
