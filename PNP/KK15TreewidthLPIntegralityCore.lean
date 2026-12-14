/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KK15NiceTreeDecompAndCSPCore
import PNP.RationalPolyhedronBitSizeCore

/-!
# Treewidth CSP Extended Formulation, Conditional-Product Integrality, and Rational Polyhedral Bridge

This module formalizes Section 2 and Theorem 1.1 of Petr Kolman and Martin Koutecký,
*Extended Formulation for CSP that is Compact for Instances of Bounded Treewidth*,
*The Electronic Journal of Combinatorics* **22**(4), article P4.30 (2015),
`https://doi.org/10.37236/5474`, together with the sharper direct arbitrary-tree-decomposition
edge-marginal linear program and an exact bridge to `PNP.RationalPolyhedronBitSizeCore` over `ℚ`:

1. **Finite Positive-Weight Convex Hulls (`Section 0`):**
   Self-contained characterization `mem_convexHull_iff_exists_fin_pos` over any linearly ordered
   field `𝕜` (`ℚ`, `ℝ`, etc.), ensuring strictly positive combination weights throughout all
   conditional-product inductions without denominator clearing or Minkowski–Weyl black boxes.
2. **Direct Arbitrary-TD Edge-Marginal LP `P_{edge}(Q, T)` (`Section 1`):**
   - Node-indexed variables `f(a, K)` over `EdgeVarIdx Q T` with bag-normalization and
     tree-edge separator marginal equations on `T.bag a ∩ T.bag b`.
   - Exact size bounds: `≤ |V_T| · D^{τ+1}` variables, and for non-redundant `T` on `n > 0`
     variables with `1 ≤ D`, `≤ n · D^{τ+1}` variables and `≤ n + (n - 1) · D^τ` equations.
   - Running-intersection bag-independence (`edgeLP_marginal_bag_independent`) and Clique-in-Bag
     projection `proj2Edge : (EdgeVarIdx Q T → 𝕜) →ₗ[𝕜] (BasicIdx Q → 𝕜)` satisfying (8)–(9) for
     every containing bag.
   - Direct leaf-peeling conditional-product integrality proof (`bagTree_leaf_peeling_integrality`,
     `edgePolytope_eq_convexHull_binary`, `kk15_edgeLP_extended_formulation`,
     `kk15_nonRedundant_edgeLP_compact_ef`), handling infeasible instances (`F(Q) = ∅`) identically.
3. **Node-Indexed Nice-TD LP `P_{nice}(Q, N)` and Theorem 1.1 (`Section 2`):**
   - Structural formulation `(4)–(7)` with explicit node-indexed join equalities
     `f(c_1, K) = f(c, K) = f(c_2, K)` preventing bag-set collisions.
   - Exact variable bound `≤ |V_T| · D^{τ+1}` and equation bound `≤ |V_T| · (1 + 2 · D^{τ+1})`.
   - Explicit 4-case bottom-up conditional-product induction (`kk15_lemma2_1_conditional_product`:
     `Leaf`, `Forget`, `Introduce`, `Join`) directly formalizing Lemma 2.1 of Kolman–Koutecký.
   - Equivalence with `P_{edge}(Q, N.toTreeDecomp)` and full Theorem 1.1 (`kk15_theorem1_1`).
4. **Rational and Integer Polyhedron Bridge over `ℚ` (`Section 3`):**
   - Reindexing `EdgeVarIdx`, `NiceVarIdx`, and `BasicIdx` to `Fin d → ℚ`, proving
     `IsIntegerPolyhedron` for both `edgePolytopeFin Q T` and `nicePolytopeFin Q N`, and proving
     `IsRationalPolyhedron ∧ ¬IsIntegerPolyhedron` for `basicPolytopeFin (k3IndSetCSP ℚ)`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix
open PNP.KK15NiceTreeDecompAndCSPCore PNP.RationalPolyhedronBitSizeCore

namespace PNP.KK15TreewidthLPIntegralityCore

/-! ## Section 0: Finite Positive-Weight Convex Hulls -/

section ConvexHelpers

/-- Helper rewriting `(∑ i ∈ s, f i) / c = ∑ i ∈ s, f i / c` over any field. -/
theorem sum_div_eq {𝕜 ι : Type*} [Field 𝕜] (s : Finset ι) (f : ι → 𝕜) (c : 𝕜) :
    (∑ i ∈ s, f i) / c = ∑ i ∈ s, f i / c := by
  simp_rw [div_eq_mul_inv, Finset.sum_mul]

/-- Summing over a filtered product `Finset (α × β)` splits into an iterated sum. -/
theorem sum_filter_prod {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    (P : α → β → Prop) [DecidablePred fun p : α × β => P p.1 p.2]
    [∀ a, DecidablePred (P a)] (F : α × β → M) :
    (∑ p ∈ Finset.univ.filter (fun p : α × β => P p.1 p.2), F p) =
      ∑ a : α, ∑ b ∈ Finset.univ.filter (fun b : β => P a b), F (a, b) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_filter]

/-- Summing over a filtered product `Finset (α × β)` splits into an iterated sum (right-outer). -/
theorem sum_filter_prod_right {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    (P : α → β → Prop) [DecidablePred fun p : α × β => P p.1 p.2]
    [∀ b, DecidablePred (fun a => P a b)] (F : α × β → M) :
    (∑ p ∈ Finset.univ.filter (fun p : α × β => P p.1 p.2), F p) =
      ∑ b : β, ∑ a ∈ Finset.univ.filter (fun a : α => P a b), F (a, b) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_filter]

/-- Any nonnegative-weight finite convex combination of points in `S` lies in `convexHull 𝕜 S`. -/
theorem sum_smul_mem_convexHull {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {S : Set E} :
    ∀ {r : ℕ} {w : Fin r → 𝕜} {g : Fin r → E},
      (∀ t, 0 ≤ w t) → (∑ t, w t = 1) → (∀ t, g t ∈ S) →
      (∑ t, w t • g t) ∈ convexHull 𝕜 S
  | 0, w, _, _, hsum, _ => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    exact absurd hsum zero_ne_one
  | r + 1, w, g, hw, hsum, hg => by
    rw [Fin.sum_univ_succ] at hsum ⊢
    set s : 𝕜 := ∑ i : Fin r, w i.succ
    have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun i _ => hw i.succ
    by_cases hs0 : s = 0
    · have hw_succ : ∀ i : Fin r, w i.succ = 0 := fun i =>
        le_antisymm (by
          have hle : w i.succ ≤ s :=
            Finset.single_le_sum (fun j _ => hw j.succ) (Finset.mem_univ i)
          linarith) (hw i.succ)
      have hw0 : w 0 = 1 := by linarith
      have hrest : ∑ i : Fin r, w i.succ • g i.succ = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hw_succ i, zero_smul]
      rw [hw0, one_smul, hrest, add_zero]
      exact subset_convexHull 𝕜 S (hg 0)
    · have hs_pos : 0 < s := lt_of_le_of_ne hs_nonneg (Ne.symm hs0)
      let w' : Fin r → 𝕜 := fun i => w i.succ / s
      have hw'_nonneg : ∀ i, 0 ≤ w' i := fun i => div_nonneg (hw i.succ) hs_nonneg
      have hw'_sum : ∑ i : Fin r, w' i = 1 := by
        simp only [w', ← sum_div_eq]
        exact div_self hs0
      have hy_mem : (∑ i : Fin r, w' i • g i.succ) ∈ convexHull 𝕜 S :=
        sum_smul_mem_convexHull hw'_nonneg hw'_sum (fun i => hg i.succ)
      have hcomb := (convex_convexHull 𝕜 S) (subset_convexHull 𝕜 S (hg 0)) hy_mem
        (hw 0) hs_nonneg hsum
      have hscale : s • ∑ i : Fin r, w' i • g i.succ = ∑ i : Fin r, w i.succ • g i.succ := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul]; dsimp only [w']
        rw [mul_div_cancel₀ _ hs0]
      rwa [hscale] at hcomb

/-- Finite strictly-positive-weight convex-combination characterization of `convexHull 𝕜 S`. -/
theorem mem_convexHull_iff_exists_fin_pos {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] {S : Set E} {x : E} :
    x ∈ convexHull 𝕜 S ↔
      ∃ (r : ℕ) (w : Fin r → 𝕜) (g : Fin r → E),
        (∀ t, 0 < w t) ∧ (∑ t, w t = 1) ∧ (∀ t, g t ∈ S) ∧ ∑ t, w t • g t = x := by
  constructor
  · intro hx
    let T : Set E :=
      {y | ∃ (r : ℕ) (w : Fin r → 𝕜) (g : Fin r → E),
        (∀ t, 0 < w t) ∧ (∑ t, w t = 1) ∧ (∀ t, g t ∈ S) ∧ ∑ t, w t • g t = y}
    have hsub : S ⊆ T := fun y hy =>
      ⟨1, fun _ => 1, fun _ => y, fun _ => zero_lt_one, by simp, fun _ => hy, by simp⟩
    have hconv : Convex 𝕜 T := by
      rintro x1 ⟨r1, w1, g1, hw1, hsum1, hg1, hx1⟩ x2 ⟨r2, w2, g2, hw2, hsum2, hg2, hx2⟩
        a b ha hb hab
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        refine ⟨r2, w2, g2, hw2, hsum2, hg2, ?_⟩
        rw [ha0, hb1, zero_smul, one_smul, zero_add]; exact hx2
      · by_cases hb0 : b = 0
        · have ha1 : a = 1 := by linarith
          refine ⟨r1, w1, g1, hw1, hsum1, hg1, ?_⟩
          rw [ha1, hb0, one_smul, zero_smul, add_zero]; exact hx1
        · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
          let w : Fin (r1 + r2) → 𝕜 := Fin.addCases (fun i => a * w1 i) (fun j => b * w2 j)
          let g : Fin (r1 + r2) → E := Fin.addCases g1 g2
          refine ⟨r1 + r2, w, g, ?_, ?_, ?_, ?_⟩
          · intro t; refine Fin.addCases (fun i => ?_) (fun j => ?_) t
            · simpa [w] using mul_pos ha_pos (hw1 i)
            · simpa [w] using mul_pos hb_pos (hw2 j)
          · rw [Fin.sum_univ_add]
            simp only [w, Fin.addCases_left, Fin.addCases_right, ← Finset.mul_sum, hsum1, hsum2,
              mul_one]
            exact hab
          · intro t; refine Fin.addCases (fun i => ?_) (fun j => ?_) t
            · simpa [g] using hg1 i
            · simpa [g] using hg2 j
          · rw [Fin.sum_univ_add]
            simp only [w, g, Fin.addCases_left, Fin.addCases_right]
            have h1 : ∑ i : Fin r1, (a * w1 i) • g1 i = a • x1 := by
              rw [← hx1, Finset.smul_sum]
              exact Finset.sum_congr rfl fun i _ => mul_smul a (w1 i) (g1 i)
            have h2 : ∑ j : Fin r2, (b * w2 j) • g2 j = b • x2 := by
              rw [← hx2, Finset.smul_sum]
              exact Finset.sum_congr rfl fun j _ => mul_smul b (w2 j) (g2 j)
            rw [h1, h2]
    exact convexHull_min hsub hconv hx
  · rintro ⟨r, w, g, hw, hsum, hg, rfl⟩
    exact sum_smul_mem_convexHull (fun t => le_of_lt (hw t)) hsum hg

/-- A `Finset`-indexed nonnegative convex combination of points in `S` lies in `convexHull 𝕜 S`. -/
theorem finset_sum_smul_mem_convexHull {𝕜 E ι : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] {S : Set E}
    {s : Finset ι} {w : ι → 𝕜} {g : ι → E}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (hg : ∀ i ∈ s, g i ∈ S) :
    (∑ i ∈ s, w i • g i) ∈ convexHull 𝕜 S := by
  let e : {i // i ∈ s} ≃ Fin s.card := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  have h1 : ∑ t : Fin s.card, w (e.symm t).1 = 1 := by
    rw [← hsum]
    refine Finset.sum_nbij (fun t => (e.symm t).1) (fun t _ => (e.symm t).2)
      (fun t1 _ t2 _ h => e.symm.injective (Subtype.ext h))
      (fun i hi => ⟨e ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
  have h2 : ∑ t : Fin s.card, w (e.symm t).1 • g (e.symm t).1 = ∑ i ∈ s, w i • g i :=
    Finset.sum_nbij (fun t => (e.symm t).1) (fun t _ => (e.symm t).2)
      (fun t1 _ t2 _ h => e.symm.injective (Subtype.ext h))
      (fun i hi => ⟨e ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
  rw [← h2]
  exact sum_smul_mem_convexHull (fun t => hw _ (e.symm t).2) h1 (fun t => hg _ (e.symm t).2)

/-- Linear maps commute with `convexHull 𝕜`. -/
theorem image_convexHull_linearMap {𝕜 E F : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (L : E →ₗ[𝕜] F) (S : Set E) :
    L '' convexHull 𝕜 S = convexHull 𝕜 (L '' S) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨r, w, g, hw, hsum, hg, rfl⟩ := mem_convexHull_iff_exists_fin_pos.mp hx
    rw [map_sum]
    simp_rw [LinearMap.map_smul]
    exact sum_smul_mem_convexHull (fun t => le_of_lt (hw t)) hsum (fun t => ⟨g t, hg t, rfl⟩)
  · intro hy
    obtain ⟨r, w, h, hw, hsum, hh, rfl⟩ := mem_convexHull_iff_exists_fin_pos.mp hy
    choose g hgS hLg using hh
    refine ⟨∑ t, w t • g t,
      sum_smul_mem_convexHull (fun t => le_of_lt (hw t)) hsum hgS, ?_⟩
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [LinearMap.map_smul, hLg t]

end ConvexHelpers

/-! ## Section 1: Direct Arbitrary-TD Edge-Marginal LP `P_{edge}(Q, T)` -/

section EdgeMarginalLP

/-- A finite tree of bags over `Fin Q.n` satisfying running intersection (without requiring
vertex or edge coverage), preserved under leaf peeling for fixed `Q`. -/
structure BagTree {𝕜 : Type*} (Q : CSPInstance 𝕜) where
  -- Number of tree nodes `m ≥ 1`.
  numNodes : ℕ
  -- Positivity of node count.
  numNodes_pos : 0 < numNodes
  -- Underlying tree graph on `Fin numNodes`.
  tree : SimpleGraph (Fin numNodes)
  -- Proof that `tree` is a tree.
  isTree : tree.IsTree
  -- Bag assignment `B : Fin numNodes → Finset (Fin Q.n)`.
  bag : Fin numNodes → Finset (Fin Q.n)
  -- Running-intersection property along unique tree paths.
  running_inter : HasRunningInter tree bag

/-- Node-indexed variable set `Σ a, K(B_a)` for a `BagTree Q`. -/
abbrev BagTreeVarIdx {𝕜 : Type*} [DecidableEq 𝕜] (Q : CSPInstance 𝕜) (B : BagTree Q) : Type _ :=
  Σ a : Fin B.numNodes, {K // K ∈ configs Q (B.bag a)}

/-- Marginal sum `∑_{L ∈ K(B_a) : L ↾ U = K} f(a, L)` at node `a` on subset `U`. -/
noncomputable def bagMarginal {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {Q : CSPInstance 𝕜} {B : BagTree Q} (f : BagTreeVarIdx Q B → 𝕜)
    (a : Fin B.numNodes) (U : Finset (Fin Q.n)) (K : Fin Q.n → Option 𝕜) : 𝕜 :=
  ∑ L ∈ Finset.univ.filter (fun L : {L // L ∈ configs Q (B.bag a)} => restrictCfg L.1 U = K),
    f ⟨a, L⟩

/-- Linearity of `bagMarginal` under vector addition. -/
theorem bagMarginal_add {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {Q : CSPInstance 𝕜} {B : BagTree Q} (f g : BagTreeVarIdx Q B → 𝕜)
    (a : Fin B.numNodes) (U : Finset (Fin Q.n)) (K : Fin Q.n → Option 𝕜) :
    bagMarginal (f + g) a U K = bagMarginal f a U K + bagMarginal g a U K := by
  simp only [bagMarginal, Pi.add_apply, Finset.sum_add_distrib]

/-- Homogeneity of `bagMarginal` under scalar multiplication. -/
theorem bagMarginal_smul {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {Q : CSPInstance 𝕜} {B : BagTree Q} (c : 𝕜) (f : BagTreeVarIdx Q B → 𝕜)
    (a : Fin B.numNodes) (U : Finset (Fin Q.n)) (K : Fin Q.n → Option 𝕜) :
    bagMarginal (c • f) a U K = c * bagMarginal f a U K := by
  simp only [bagMarginal, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- Nonnegativity of `bagMarginal` for nonnegative vectors `f`. -/
theorem bagMarginal_nonneg {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {Q : CSPInstance 𝕜} {B : BagTree Q} {f : BagTreeVarIdx Q B → 𝕜} (hf : ∀ idx, 0 ≤ f idx)
    (a : Fin B.numNodes) (U : Finset (Fin Q.n)) (K : Fin Q.n → Option 𝕜) :
    0 ≤ bagMarginal f a U K :=
  Finset.sum_nonneg fun L _ => hf ⟨a, L⟩

/-- `bagMarginal f a U K = 0` when `U ⊆ B.bag a` and `K ∉ configs Q U`. -/
theorem bagMarginal_eq_zero_of_notMem {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {Q : CSPInstance 𝕜} {B : BagTree Q} (f : BagTreeVarIdx Q B → 𝕜)
    (a : Fin B.numNodes) {U : Finset (Fin Q.n)} (hUa : U ⊆ B.bag a)
    {K : Fin Q.n → Option 𝕜} (hK : K ∉ configs Q U) :
    bagMarginal f a U K = 0 := by
  unfold bagMarginal
  refine Finset.sum_eq_zero fun L hL => ?_
  have hEq : restrictCfg L.1 U = K := (Finset.mem_filter.mp hL).2
  exact absurd (hEq ▸ restrictCfg_mem_configs hUa L.2) hK

/-- Tower property: summing `bagMarginal f a U M` over `M ∈ K(U)` with `M ↾ V = K` equals
`bagMarginal f a V K` whenever `V ⊆ U ⊆ B.bag a`. -/
theorem bagMarginal_tower {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {Q : CSPInstance 𝕜} {B : BagTree Q} (f : BagTreeVarIdx Q B → 𝕜)
    (a : Fin B.numNodes) {V U : Finset (Fin Q.n)} (hVU : V ⊆ U) (hUa : U ⊆ B.bag a)
    (K : Fin Q.n → Option 𝕜) :
    (∑ M ∈ Finset.univ.filter (fun M : {M // M ∈ configs Q U} => restrictCfg M.1 V = K),
      bagMarginal f a U M.1) = bagMarginal f a V K := by
  unfold bagMarginal
  let S : Finset {L // L ∈ configs Q (B.bag a)} :=
    Finset.univ.filter (fun L => restrictCfg L.1 V = K)
  let T : Finset {M // M ∈ configs Q U} :=
    Finset.univ.filter (fun M => restrictCfg M.1 V = K)
  let g : {L // L ∈ configs Q (B.bag a)} → {M // M ∈ configs Q U} :=
    fun L => ⟨restrictCfg L.1 U, restrictCfg_mem_configs hUa L.2⟩
  have hmaps : ∀ L ∈ S, g L ∈ T := fun L hL => by
    have hLV : restrictCfg L.1 V = K := (Finset.mem_filter.mp hL).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa [g, restrictCfg_restrictCfg L.1 hVU] using hLV
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun L => f ⟨a, L⟩)]
  refine Finset.sum_congr rfl fun M hM => ?_
  have hMV : restrictCfg M.1 V = K := (Finset.mem_filter.mp hM).2
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext L
  simp only [S, g, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff]
  constructor
  · intro hLU
    refine ⟨?_, hLU⟩
    rw [← restrictCfg_restrictCfg L.1 hVU, hLU, hMV]
  · exact And.right

/-- Summing `bagMarginal f a U M` over all `M ∈ K(U)` equals `∑ L, f(a, L)` when `U ⊆ B.bag a`. -/
theorem sum_bagMarginal_eq_sum_bag {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {Q : CSPInstance 𝕜} {B : BagTree Q} (f : BagTreeVarIdx Q B → 𝕜)
    (a : Fin B.numNodes) {U : Finset (Fin Q.n)} (hUa : U ⊆ B.bag a) :
    (∑ M : {M // M ∈ configs Q U}, bagMarginal f a U M.1) =
      ∑ L : {L // L ∈ configs Q (B.bag a)}, f ⟨a, L⟩ := by
  have h := bagMarginal_tower f a (Finset.empty_subset U) hUa (fun _ => none)
  have hL : Finset.univ.filter (fun M : {M // M ∈ configs Q U} =>
      restrictCfg M.1 ∅ = fun _ => none) = Finset.univ := by
    ext M; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    funext v; simp [restrictCfg]
  have hR : Finset.univ.filter (fun L : {L // L ∈ configs Q (B.bag a)} =>
      restrictCfg L.1 ∅ = fun _ => none) = Finset.univ := by
    ext L; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    funext v; simp [restrictCfg]
  simpa only [bagMarginal, hL, hR] using h

/-- Edge-marginal LP constraints on a `BagTree Q`: bag normalization, tree-edge separator
marginal consistency on `B.bag a ∩ B.bag b`, and nonnegativity. -/
def InBagTreeLP {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (Q : CSPInstance 𝕜) (B : BagTree Q) (f : BagTreeVarIdx Q B → 𝕜) : Prop :=
  (∀ a : Fin B.numNodes, ∑ K : {K // K ∈ configs Q (B.bag a)}, f ⟨a, K⟩ = 1) ∧
  (∀ a b : Fin B.numNodes, B.tree.Adj a b →
    ∀ K : {K // K ∈ configs Q (B.bag a ∩ B.bag b)},
      bagMarginal f a (B.bag a ∩ B.bag b) K.1 = bagMarginal f b (B.bag a ∩ B.bag b) K.1) ∧
  (∀ idx : BagTreeVarIdx Q B, 0 ≤ f idx)

/-- Polytope of feasible points of `InBagTreeLP Q B`. -/
def bagTreePolytope {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (Q : CSPInstance 𝕜) (B : BagTree Q) : Set (BagTreeVarIdx Q B → 𝕜) :=
  {f | InBagTreeLP Q B f}

/-- Every coordinate of a point in `InBagTreeLP Q B` lies in `[0, 1]`. -/
theorem InBagTreeLP.le_one {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {Q : CSPInstance 𝕜} {B : BagTree Q} {f : BagTreeVarIdx Q B → 𝕜}
    (hf : InBagTreeLP Q B f) (idx : BagTreeVarIdx Q B) : f idx ≤ 1 := by
  rcases idx with ⟨a, K⟩
  rw [← hf.1 a]
  exact Finset.single_le_sum (f := fun L => f ⟨a, L⟩) (fun L _ => hf.2.2 ⟨a, L⟩) (Finset.mem_univ K)

/-- `bagTreePolytope Q B` is convex over `𝕜`. -/
theorem convex_bagTreePolytope {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (Q : CSPInstance 𝕜) (B : BagTree Q) : Convex 𝕜 (bagTreePolytope Q B) := by
  intro f hf g hg c d hc hd hcd
  refine ⟨fun a => ?_, fun a b hab K => ?_, fun idx => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hf.1 a, hg.1 a, mul_one]
    exact hcd
  · rw [bagMarginal_add, bagMarginal_smul, bagMarginal_smul, bagMarginal_add, bagMarginal_smul,
      bagMarginal_smul, hf.2.1 a b hab K, hg.2.1 a b hab K]
  · exact add_nonneg (mul_nonneg hc (hf.2.2 idx)) (mul_nonneg hd (hg.2.2 idx))

/-- **Direct Leaf-Peeling Conditional-Product Integrality (`[KK15-E4, E7]`):**
Every point `f ∈ bagTreePolytope Q B` over any linearly ordered field `𝕜` is a finite convex
combination of binary points in `bagTreePolytope Q B`, proved by peeling leaves without
denominator clearing, Minkowski–Weyl black boxes, or nice-tree conversion. -/
theorem bagTree_leaf_peeling_integrality {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] (Q : CSPInstance 𝕜) :
    ∀ (m : ℕ) (B : BagTree Q), B.numNodes = m →
      ∀ f ∈ bagTreePolytope Q B,
        f ∈ convexHull 𝕜 (bagTreePolytope Q B ∩ {g | IsBinaryVec g}) := by
  intro m
  induction m with
  | zero =>
    intro B hB
    exact absurd hB (Nat.ne_of_gt B.numNodes_pos)
  | succ m ih =>
    cases m with
    | zero =>
      intro B hB f hf
      let a0 : Fin B.numNodes := ⟨0, by omega⟩
      have ha_eq : ∀ a : Fin B.numNodes, a = a0 := fun a => Fin.ext (by omega)
      let eVec : {K // K ∈ configs Q (B.bag a0)} → BagTreeVarIdx Q B → 𝕜 :=
        fun K idx => if idx.2.1 = K.1 then 1 else 0
      have he_mem : ∀ K : {K // K ∈ configs Q (B.bag a0)},
          eVec K ∈ bagTreePolytope Q B ∩ {g | IsBinaryVec g} := by
        intro K
        refine ⟨⟨fun a => ?_, fun a b hab => ?_, fun idx => ?_⟩, fun idx => ?_⟩
        · have ha0 := ha_eq a; subst ha0
          rw [Finset.sum_eq_single K]
          · simp [eVec]
          · intro L _ hne
            have hval : L.1 ≠ K.1 := fun h => hne (Subtype.ext h)
            simp [eVec, hval]
          · intro h; exact absurd (Finset.mem_univ K) h
        · exact absurd ((ha_eq a).trans (ha_eq b).symm) hab.ne
        · dsimp only [eVec]; split_ifs
          · exact zero_le_one
          · exact le_rfl
        · dsimp only [eVec]; split_ifs
          · exact Or.inr rfl
          · exact Or.inl rfl
      have hf_eq : (∑ K : {K // K ∈ configs Q (B.bag a0)}, f ⟨a0, K⟩ • eVec K) = f := by
        funext idx; rcases idx with ⟨a, L⟩
        have ha0 := ha_eq a; subst ha0
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eVec]
        rw [Finset.sum_eq_single L]
        · simp
        · intro K _ hne
          have hval : L.1 ≠ K.1 := fun h => hne (Subtype.ext h.symm)
          simp [hval]
        · intro h; exact absurd (Finset.mem_univ L) h
      rw [← hf_eq]
      exact finset_sum_smul_mem_convexHull (fun K _ => hf.2.2 ⟨a0, K⟩) (hf.1 a0)
        (fun K _ => he_mem K)
    | succ k =>
      intro B hB f hf
      have htree_eq : B.numNodes = k + 2 := hB
      -- Reindex `B` onto `Fin (k + 2)` via `Fin.cast htree_eq` to apply leaf-peeling lemmas.
      let cFin : Fin (k + 2) ≃ Fin B.numNodes := finCongr htree_eq.symm
      let G : SimpleGraph (Fin (k + 2)) := B.tree.comap cFin
      have hG_tree : G.IsTree := by
        have iso : G ≃g B.tree := ⟨cFin, Iff.rfl⟩
        exact iso.isTree_iff.mpr B.isTree
      obtain ⟨u, p, hup, huniq_u⟩ := isTree_exists_leaf hG_tree
      have hpu_ne : p ≠ u := hup.ne.symm
      obtain ⟨p', hp'⟩ := Fin.exists_succAbove_eq hpu_ne
      let B' : BagTree Q :=
        { numNodes := k + 1
          numNodes_pos := Nat.succ_pos k
          tree := deleteLeafGraph G u
          isTree := deleteLeafGraph_isTree hG_tree hup huniq_u
          bag := fun i => B.bag (cFin (u.succAbove i))
          running_inter := by
            have hriG : HasRunningInter G (fun x => B.bag (cFin x)) := by
              intro a b c path hc v ha hb
              let hom : G →g B.tree := ⟨cFin, fun h => h⟩
              let pathB : B.tree.Path (cFin a) (cFin b) :=
                ⟨path.1.map hom, path.2.map cFin.injective⟩
              have hcB : cFin c ∈ pathB.1.support := by
                simp only [pathB, SimpleGraph.Walk.support_map, List.mem_map, hom]
                exact ⟨c, hc, rfl⟩
              exact B.running_inter _ _ _ pathB hcB v ha hb
            exact hasRunningInter_deleteLeaf hriG u }
      let f' : BagTreeVarIdx Q B' → 𝕜 := fun ⟨i, K⟩ => f ⟨cFin (u.succAbove i), K⟩
      have hf'_mem : f' ∈ bagTreePolytope Q B' := by
        refine ⟨fun i => hf.1 (cFin (u.succAbove i)), fun i j hij K => ?_,
          fun ⟨i, K⟩ => hf.2.2 ⟨cFin (u.succAbove i), K⟩⟩
        exact hf.2.1 (cFin (u.succAbove i)) (cFin (u.succAbove j)) hij K
      have hih := ih B' rfl f' hf'_mem
      obtain ⟨r, w, g, hw_pos, hw_sum, hg_mem, hg_eq⟩ :=
        mem_convexHull_iff_exists_fin_pos.mp hih
      -- Extract the unique active configuration `Kp t` of `g t` at parent node `p'`.
      have hKp_ex : ∀ t : Fin r, ∃! K : {K // K ∈ configs Q (B'.bag p')}, g t ⟨p', K⟩ = 1 := by
        intro t
        obtain ⟨K0, ⟨_, hK0⟩, huniq⟩ := existsUnique_one_of_binary_sum_eq_one
          (s := Finset.univ) (f := fun K => g t ⟨p', K⟩)
          (fun K _ => (hg_mem t).2 ⟨p', K⟩) ((hg_mem t).1.1 p')
        exact ⟨K0, hK0, fun K hK => huniq K ⟨Finset.mem_univ K, hK⟩⟩
      let Kp : Fin r → {K // K ∈ configs Q (B'.bag p')} := fun t => (hKp_ex t).choose
      have hKp_one : ∀ t, g t ⟨p', Kp t⟩ = 1 := fun t => (hKp_ex t).choose_spec.1
      have hKp_uniq : ∀ t (K : {K // K ∈ configs Q (B'.bag p')}),
          g t ⟨p', K⟩ = 1 → K = Kp t := fun t K hK =>
        ((hKp_ex t).choose_spec.2 K hK)
      have hbag_p : B'.bag p' = B.bag (cFin p) := by dsimp only [B']; rw [hp']
      -- Separator `S = B(u) ∩ B(p)` and active separator configuration `M t = Kp t ↾ S`.
      let S : Finset (Fin Q.n) := B.bag (cFin u) ∩ B.bag (cFin p)
      let M : Fin r → Fin Q.n → Option 𝕜 := fun t => restrictCfg (Kp t).1 S
      have hM_mem : ∀ t, M t ∈ configs Q S := fun t =>
        restrictCfg_mem_configs Finset.inter_subset_right (hbag_p ▸ (Kp t).2)
      have hmarg_eq_up : ∀ K : {K // K ∈ configs Q S},
          bagMarginal f (cFin u) S K.1 = bagMarginal f (cFin p) S K.1 :=
        fun K => hf.2.1 (cFin u) (cFin p) hup K
      -- Marginal sum of `g t` at `p'` over `S` equals indicator `[M t = K]`.
      have hgt_marg : ∀ t (K : Fin Q.n → Option 𝕜),
          bagMarginal (g t) p' S K = if M t = K then 1 else 0 := by
        intro t K
        unfold bagMarginal
        have hother : ∀ L : {L // L ∈ configs Q (B'.bag p')}, L ≠ Kp t → g t ⟨p', L⟩ = 0 := by
          intro L hne
          exact ((hg_mem t).2 ⟨p', L⟩).resolve_right fun h1 => hne (hKp_uniq t L h1)
        by_cases hMK : M t = K
        · rw [ite_eq_left_iff.mpr (fun hn => absurd hMK hn)]
          have hL0_in : Kp t ∈ Finset.univ.filter
              (fun L : {L // L ∈ configs Q (B'.bag p')} => restrictCfg L.1 S = K) := by
            simp [M, hMK]
          rw [Finset.sum_eq_single (Kp t)]
          · exact hKp_one t
          · intro L _ hne; exact hother L hne
          · intro h; exact absurd hL0_in h
        · simp only [hMK, ↓reduceIte]
          refine Finset.sum_eq_zero fun L hL => ?_
          have hne : L ≠ Kp t := fun heq => by
            have h1 := (Finset.mem_filter.mp hL).2
            rw [heq] at h1; exact hMK h1
          exact hother L hne
      -- Therefore `bagMarginal f (cFin p) S K = ∑_{t : M t = K} w t`.
      have hmarg_p_eq : ∀ K : Fin Q.n → Option 𝕜,
          bagMarginal f (cFin p) S K =
            ∑ t ∈ Finset.univ.filter (fun t : Fin r => M t = K), w t := by
        intro K
        have hfp : bagMarginal f (cFin p) S K = bagMarginal f' p' S K := by
          have hp_eq : cFin p = cFin (u.succAbove p') := by rw [hp']
          rw [hp_eq]; rfl
        rw [hfp, ← hg_eq]
        have hlin : bagMarginal (∑ t : Fin r, w t • g t) p' S K =
            ∑ t : Fin r, w t * bagMarginal (g t) p' S K := by
          unfold bagMarginal
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
        rw [hlin]
        simp_rw [hgt_marg]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs <;> ring
      -- For every `t : Fin r`, `bagMarginal f (cFin p) S (M t) > 0`.
      have hmarg_pos : ∀ t : Fin r, 0 < bagMarginal f (cFin p) S (M t) := fun t => by
        rw [hmarg_p_eq (M t)]
        have hle : w t ≤ ∑ s ∈ Finset.univ.filter (fun s : Fin r => M s = M t), w s :=
          Finset.single_le_sum (fun s _ => le_of_lt (hw_pos s))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩)
        exact lt_of_lt_of_le (hw_pos t) hle
      -- Build the conditional-product index set `J = {(t, Ku) | restrictCfg Ku S = M t}`.
      let J : Finset (Fin r × {Ku // Ku ∈ configs Q (B.bag (cFin u))}) :=
        Finset.univ.filter fun pair => restrictCfg pair.2.1 S = M pair.1
      let μ : Fin r × {Ku // Ku ∈ configs Q (B.bag (cFin u))} → 𝕜 :=
        fun pair => w pair.1 * f ⟨cFin u, pair.2⟩ / bagMarginal f (cFin p) S (M pair.1)
      let extG : Fin r × {Ku // Ku ∈ configs Q (B.bag (cFin u))} → BagTreeVarIdx Q B → 𝕜 :=
        fun pair idx =>
          if h : cFin.symm idx.1 = u then
            if idx.2.1 = pair.2.1 then 1 else 0
          else
            let i := (Fin.exists_succAbove_eq h).choose
            have hi : u.succAbove i = cFin.symm idx.1 := (Fin.exists_succAbove_eq h).choose_spec
            have hbag : B'.bag i = B.bag idx.1 := by
              dsimp only [B']; rw [hi, cFin.apply_symm_apply]
            g pair.1 ⟨i, ⟨idx.2.1, hbag.symm ▸ idx.2.2⟩⟩
      -- Helper evaluation lemmas for `extG`.
      have hextG_u : ∀ pair (Ku : {Ku // Ku ∈ configs Q (B.bag (cFin u))}),
          extG pair ⟨cFin u, Ku⟩ = if Ku.1 = pair.2.1 then 1 else 0 := by
        intro pair Ku; dsimp only [extG]
        have hu : cFin.symm (cFin u) = u := cFin.symm_apply_apply u
        simp only [hu, ↓reduceDIte]
      have hsigma_eq : ∀ {i1 i2 : Fin (k + 1)} (hi : i1 = i2)
          (K1 : {K // K ∈ configs Q (B'.bag i1)}) (K2 : {K // K ∈ configs Q (B'.bag i2)}),
          K1.1 = K2.1 → (⟨i1, K1⟩ : BagTreeVarIdx Q B') = ⟨i2, K2⟩ := by
        rintro i1 _ rfl K1 K2 hval; exact congrArg (Sigma.mk i1) (Subtype.ext hval)
      have hextG_succ : ∀ pair (i : Fin (k + 1)) (K : {K // K ∈ configs Q (B'.bag i)}),
          extG pair ⟨cFin (u.succAbove i), K⟩ = g pair.1 ⟨i, K⟩ := by
        intro pair i K; dsimp only [extG]
        have hne : cFin.symm (cFin (u.succAbove i)) ≠ u := by
          rw [cFin.symm_apply_apply]; exact Fin.succAbove_ne u i
        simp only [hne, ↓reduceDIte]
        have hi_eq : (Fin.exists_succAbove_eq hne).choose = i := by
          apply Fin.succAbove_right_injective (p := u)
          rw [(Fin.exists_succAbove_eq hne).choose_spec, cFin.symm_apply_apply]
        exact congrArg (g pair.1) (hsigma_eq hi_eq _ _ rfl)
      -- Check `0 ≤ μ pair` on `J`.
      have hμ_nonneg : ∀ pair ∈ J, 0 ≤ μ pair := fun pair _ =>
        div_nonneg (mul_nonneg (le_of_lt (hw_pos pair.1)) (hf.2.2 ⟨cFin u, pair.2⟩))
          (le_of_lt (hmarg_pos pair.1))
      -- Check `∑_{Ku : restrict = M t} μ (t, Ku) = w t`.
      have hμ_fiber : ∀ t : Fin r,
          (∑ Ku ∈ Finset.univ.filter (fun Ku : {Ku // Ku ∈ configs Q (B.bag (cFin u))} =>
            restrictCfg Ku.1 S = M t), μ (t, Ku)) = w t := by
        intro t
        have hdenom : bagMarginal f (cFin p) S (M t) ≠ 0 := ne_of_gt (hmarg_pos t)
        calc (∑ Ku ∈ Finset.univ.filter (fun Ku : {Ku // Ku ∈ configs Q (B.bag (cFin u))} =>
                restrictCfg Ku.1 S = M t),
                w t * f ⟨cFin u, Ku⟩ / bagMarginal f (cFin p) S (M t))
            = w t * (∑ Ku ∈ Finset.univ.filter (fun Ku : {Ku // Ku ∈ configs Q (B.bag (cFin u))} =>
                restrictCfg Ku.1 S = M t), f ⟨cFin u, Ku⟩) / bagMarginal f (cFin p) S (M t) := by
              rw [← sum_div_eq, ← Finset.mul_sum]
          _ = w t * bagMarginal f (cFin u) S (M t) / bagMarginal f (cFin p) S (M t) := rfl
          _ = w t * bagMarginal f (cFin p) S (M t) / bagMarginal f (cFin p) S (M t) := by
              rw [hmarg_eq_up ⟨M t, hM_mem t⟩]
          _ = w t := mul_div_cancel_right₀ (w t) hdenom
      -- Check `∑ pair ∈ J, μ pair = 1`.
      have hμ_sum : ∑ pair ∈ J, μ pair = 1 := by
        dsimp only [J]
        rw [sum_filter_prod (fun t Ku => restrictCfg Ku.1 S = M t) μ]
        simp_rw [hμ_fiber]
        exact hw_sum
      -- Check `extG pair ∈ bagTreePolytope Q B ∩ {g | IsBinaryVec g}` for every `pair ∈ J`.
      have hextG_mem : ∀ pair ∈ J,
          extG pair ∈ bagTreePolytope Q B ∩ {h | IsBinaryVec h} := by
        intro pair hpair
        have hpair_M : restrictCfg pair.2.1 S = M pair.1 := (Finset.mem_filter.mp hpair).2
        have hbin_ext : IsBinaryVec (extG pair) := fun idx => by
          rcases idx with ⟨a, K⟩
          by_cases ha : cFin.symm a = u
          · have ha' : a = cFin u := by rw [← ha, cFin.apply_symm_apply]
            subst ha'; rw [hextG_u]; split_ifs
            · exact Or.inr rfl
            · exact Or.inl rfl
          · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq ha
            have ha' : a = cFin (u.succAbove i) := by rw [hi, cFin.apply_symm_apply]
            subst ha'; rw [hextG_succ]
            exact (hg_mem pair.1).2 ⟨i, K⟩
        refine ⟨⟨fun a => ?_, fun a b hab K => ?_, fun idx => ?_⟩, hbin_ext⟩
        · by_cases ha : cFin.symm a = u
          · have ha' : a = cFin u := by rw [← ha, cFin.apply_symm_apply]
            subst ha'
            simp_rw [hextG_u]
            rw [Finset.sum_eq_single pair.2]
            · simp
            · intro Ku _ hne
              have : Ku.1 ≠ pair.2.1 := fun h => hne (Subtype.ext h)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ pair.2) h
          · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq ha
            have ha' : a = cFin (u.succAbove i) := by rw [hi, cFin.apply_symm_apply]
            subst ha'
            simp_rw [hextG_succ]
            exact (hg_mem pair.1).1.1 i
        · -- Edge `a ~ b` in `B.tree`.
          have habG : G.Adj (cFin.symm a) (cFin.symm b) := by
            show B.tree.Adj (cFin (cFin.symm a)) (cFin (cFin.symm b))
            simpa only [cFin.apply_symm_apply] using hab
          -- Helper for marginals on `u ~ p`.
          have hup_case : ∀ K0 : Fin Q.n → Option 𝕜,
              bagMarginal (extG pair) (cFin u) S K0 = bagMarginal (extG pair) (cFin p) S K0 := by
            intro K0
            have hL : bagMarginal (extG pair) (cFin u) S K0 =
                if M pair.1 = K0 then 1 else 0 := by
              unfold bagMarginal; simp_rw [hextG_u]
              by_cases hMK : M pair.1 = K0
              · rw [ite_eq_left_iff.mpr (fun hn => absurd hMK hn)]
                have hin : pair.2 ∈ Finset.univ.filter
                    (fun L : {L // L ∈ configs Q (B.bag (cFin u))} => restrictCfg L.1 S = K0) := by
                  simp [hpair_M, hMK]
                rw [Finset.sum_eq_single pair.2]
                · simp
                · intro L _ hne
                  have : L.1 ≠ pair.2.1 := fun h => hne (Subtype.ext h)
                  simp [this]
                · intro h; exact absurd hin h
              · simp only [hMK, ↓reduceIte]
                refine Finset.sum_eq_zero fun L hL => ?_
                have hne : L.1 ≠ pair.2.1 := fun heq => by
                  have h1 := (Finset.mem_filter.mp hL).2
                  rw [heq, hpair_M] at h1; exact hMK h1
                simp [hne]
            have hR : bagMarginal (extG pair) (cFin p) S K0 =
                bagMarginal (g pair.1) p' S K0 := by
              have hp_eq : cFin p = cFin (u.succAbove p') := by rw [hp']
              rw [hp_eq]
              unfold bagMarginal
              refine Finset.sum_congr rfl fun L _ => hextG_succ pair p' L
            rw [hL, hR, hgt_marg pair.1 K0]
          by_cases ha : cFin.symm a = u
          · have hb : cFin.symm b = p := huniq_u (cFin.symm b) (ha ▸ habG)
            have ha' : a = cFin u := by rw [← ha, cFin.apply_symm_apply]
            have hb' : b = cFin p := by rw [← hb, cFin.apply_symm_apply]
            subst ha'; subst hb'; exact hup_case K.1
          · by_cases hb : cFin.symm b = u
            · have ha_p : cFin.symm a = p := huniq_u (cFin.symm a) (hb ▸ habG.symm)
              have ha' : a = cFin p := by rw [← ha_p, cFin.apply_symm_apply]
              have hb' : b = cFin u := by rw [← hb, cFin.apply_symm_apply]
              subst ha'; subst hb'
              simpa only [S, Finset.inter_comm] using (hup_case K.1).symm
            · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq ha
              obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hb
              have ha' : a = cFin (u.succAbove i) := by rw [hi, cFin.apply_symm_apply]
              have hb' : b = cFin (u.succAbove j) := by rw [hj, cFin.apply_symm_apply]
              subst ha'; subst hb'
              have hij : B'.tree.Adj i j := by
                show G.Adj (u.succAbove i) (u.succAbove j)
                simpa [G] using hab
              have hL : bagMarginal (extG pair) (cFin (u.succAbove i))
                  (B.bag (cFin (u.succAbove i)) ∩ B.bag (cFin (u.succAbove j))) K.1 =
                  bagMarginal (g pair.1) i (B'.bag i ∩ B'.bag j) K.1 := by
                unfold bagMarginal
                exact Finset.sum_congr rfl fun L _ => hextG_succ pair i L
              have hR : bagMarginal (extG pair) (cFin (u.succAbove j))
                  (B.bag (cFin (u.succAbove i)) ∩ B.bag (cFin (u.succAbove j))) K.1 =
                  bagMarginal (g pair.1) j (B'.bag i ∩ B'.bag j) K.1 := by
                unfold bagMarginal
                exact Finset.sum_congr rfl fun L _ => hextG_succ pair j L
              rw [hL, hR]
              exact (hg_mem pair.1).1.2.1 i j hij K
        · rcases hbin_ext idx with h0 | h1
          · rw [h0]
          · rw [h1]; exact zero_le_one
      -- Check `∑ pair ∈ J, μ pair • extG pair = f`.
      have hcomb_eq : (∑ pair ∈ J, μ pair • extG pair) = f := by
        funext idx; rcases idx with ⟨a, L⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        by_cases ha : cFin.symm a = u
        · have ha' : a = cFin u := by rw [← ha, cFin.apply_symm_apply]
          subst ha'
          simp_rw [hextG_u]
          let M0 : Fin Q.n → Option 𝕜 := restrictCfg L.1 S
          have hM0_mem : M0 ∈ configs Q S :=
            restrictCfg_mem_configs Finset.inter_subset_left L.2
          dsimp only [J]
          rw [sum_filter_prod (fun t Ku => restrictCfg Ku.1 S = M t)
            (fun pair => μ pair * if L.1 = pair.2.1 then 1 else 0)]
          have hinner : ∀ t : Fin r,
              (∑ Ku ∈ Finset.univ.filter (fun Ku : {Ku // Ku ∈ configs Q (B.bag (cFin u))} =>
                restrictCfg Ku.1 S = M t),
                μ (t, Ku) * if L.1 = Ku.1 then 1 else 0) =
              if M t = M0 then w t * f ⟨cFin u, L⟩ / bagMarginal f (cFin p) S M0 else 0 := by
            intro t
            by_cases hMt : M t = M0
            · rw [ite_eq_left_iff.mpr (fun hn => absurd hMt hn)]
              have hL_in : L ∈ Finset.univ.filter
                  (fun Ku : {Ku // Ku ∈ configs Q (B.bag (cFin u))} =>
                    restrictCfg Ku.1 S = M t) := by
                simp [M0, hMt]
              rw [Finset.sum_eq_single L]
              · simp [μ, hMt]
              · intro Ku _ hne
                have : L.1 ≠ Ku.1 := fun h => hne (Subtype.ext h.symm)
                simp [this]
              · intro h; exact absurd hL_in h
            · simp only [hMt, ↓reduceIte]
              refine Finset.sum_eq_zero fun Ku hKu => ?_
              have hne : L.1 ≠ Ku.1 := fun heq => by
                have h1 := (Finset.mem_filter.mp hKu).2
                rw [← heq] at h1; exact hMt h1.symm
              simp [hne]
          simp_rw [hinner]
          by_cases hmp0 : bagMarginal f (cFin p) S M0 = 0
          · have hno : ∀ t : Fin r, M t ≠ M0 := fun t hMt => by
              have hpos := hmarg_pos t
              rw [hMt, hmp0] at hpos; exact lt_irrefl _ hpos
            have hLHS : ∑ t : Fin r,
                (if M t = M0 then w t * f ⟨cFin u, L⟩ / bagMarginal f (cFin p) S M0 else 0) = 0 :=
              Finset.sum_eq_zero fun t _ => by simp [hno t]
            have hmu0 : bagMarginal f (cFin u) S M0 = 0 := by
              rw [hmarg_eq_up ⟨M0, hM0_mem⟩, hmp0]
            have hfL0 : f ⟨cFin u, L⟩ = 0 := le_antisymm (by
              have hle : f ⟨cFin u, L⟩ ≤ bagMarginal f (cFin u) S M0 :=
                Finset.single_le_sum (f := fun K => f ⟨cFin u, K⟩)
                  (fun K _ => hf.2.2 ⟨cFin u, K⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ L, rfl⟩)
              linarith) (hf.2.2 ⟨cFin u, L⟩)
            rw [hLHS, hfL0]
          · rw [← Finset.sum_filter]
            calc (∑ t ∈ Finset.univ.filter (fun t : Fin r => M t = M0),
                    w t * f ⟨cFin u, L⟩ / bagMarginal f (cFin p) S M0)
                = (∑ t ∈ Finset.univ.filter (fun t : Fin r => M t = M0), w t) *
                    f ⟨cFin u, L⟩ / bagMarginal f (cFin p) S M0 := by
                  rw [← sum_div_eq, ← Finset.sum_mul]
              _ = bagMarginal f (cFin p) S M0 * f ⟨cFin u, L⟩ /
                    bagMarginal f (cFin p) S M0 := by rw [← hmarg_p_eq M0]
              _ = f ⟨cFin u, L⟩ := mul_div_cancel_left₀ _ hmp0
        · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq ha
          have ha' : a = cFin (u.succAbove i) := by rw [hi, cFin.apply_symm_apply]
          subst ha'
          simp_rw [hextG_succ]
          dsimp only [J]
          rw [sum_filter_prod (fun t Ku => restrictCfg Ku.1 S = M t)
            (fun pair => μ pair * g pair.1 ⟨i, L⟩)]
          have hstep : ∀ t : Fin r,
              (∑ Ku ∈ Finset.univ.filter (fun Ku : {Ku // Ku ∈ configs Q (B.bag (cFin u))} =>
                restrictCfg Ku.1 S = M t), μ (t, Ku) * g t ⟨i, L⟩) = w t * g t ⟨i, L⟩ := by
            intro t
            rw [← Finset.sum_mul, hμ_fiber t]
          simp_rw [hstep]
          have hval := congrFun hg_eq ⟨i, L⟩
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f'] using hval
      rw [← hcomb_eq]
      exact finset_sum_smul_mem_convexHull hμ_nonneg hμ_sum hextG_mem

/-- Forget vertex/edge coverage of `T : TreeDecomp (constraintGraph Q)` to obtain a `BagTree Q`. -/
abbrev toBagTree {𝕜 : Type*} {Q : CSPInstance 𝕜}
    (T : TreeDecomp Q.constraintGraph) : BagTree Q where
  numNodes := T.numNodes
  numNodes_pos := T.numNodes_pos
  tree := T.tree
  isTree := T.isTree
  bag := T.bag
  running_inter := T.running_inter

/-- Variable index set `Σ a, K(B_a)` for the direct arbitrary-TD edge-marginal LP `P_{edge}(Q, T)`. -/
abbrev EdgeVarIdx {𝕜 : Type*} [DecidableEq 𝕜] (Q : CSPInstance 𝕜)
    (T : TreeDecomp Q.constraintGraph) : Type _ :=
  BagTreeVarIdx Q (toBagTree T)

/-- Marginal sum at node `a` on subset `U` in `P_{edge}(Q, T)`. -/
noncomputable abbrev edgeMarginal {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {Q : CSPInstance 𝕜} {T : TreeDecomp Q.constraintGraph} (f : EdgeVarIdx Q T → 𝕜)
    (a : Fin T.numNodes) (U : Finset (Fin Q.n)) (K : Fin Q.n → Option 𝕜) : 𝕜 :=
  bagMarginal (B := toBagTree T) f a U K

/-- Direct arbitrary-TD edge-marginal LP predicate `InEdgeLP Q T f`. -/
abbrev InEdgeLP {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (Q : CSPInstance 𝕜) (T : TreeDecomp Q.constraintGraph) (f : EdgeVarIdx Q T → 𝕜) : Prop :=
  InBagTreeLP Q (toBagTree T) f

/-- Edge-marginal LP polytope `P_{edge}(Q, T)`. -/
abbrev edgePolytope {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (Q : CSPInstance 𝕜) (T : TreeDecomp Q.constraintGraph) : Set (EdgeVarIdx Q T → 𝕜) :=
  bagTreePolytope Q (toBagTree T)

/-- Exact variable-count upper bound `|EdgeVarIdx Q T| ≤ |V_T| · D^{τ+1}` (`[KK15-E2]`). -/
theorem card_edgeVarIdx_le {𝕜 : Type*} [DecidableEq 𝕜] (Q : CSPInstance 𝕜)
    (T : TreeDecomp Q.constraintGraph) (hD : 1 ≤ Q.maxDomSize) :
    Fintype.card (EdgeVarIdx Q T) ≤ T.numNodes * Q.maxDomSize ^ (T.width + 1) := by
  rw [Fintype.card_sigma]
  calc (∑ a : Fin T.numNodes, Fintype.card {K // K ∈ configs Q (T.bag a)})
      = ∑ a : Fin T.numNodes, (configs Q (T.bag a)).card := by
        simp_rw [Fintype.card_coe]
    _ ≤ ∑ _a : Fin T.numNodes, Q.maxDomSize ^ (T.width + 1) := by
        refine Finset.sum_le_sum fun a _ => le_trans (card_configs_le Q (T.bag a)) ?_
        exact Nat.pow_le_pow_right hD (T.hasWidth_width a)
    _ = T.numNodes * Q.maxDomSize ^ (T.width + 1) := by simp

/-- Sharp non-redundant variable bound `|EdgeVarIdx Q T| ≤ n · D^{τ+1}` (`[KK15-E2, E7]`). -/
theorem card_edgeVarIdx_le_of_nonRedundant {𝕜 : Type*} [DecidableEq 𝕜] (Q : CSPInstance 𝕜)
    (hn : 0 < Q.n) (hD : 1 ≤ Q.maxDomSize) (T : TreeDecomp Q.constraintGraph)
    (hnr : T.IsNonRedundant) :
    Fintype.card (EdgeVarIdx Q T) ≤ Q.n * Q.maxDomSize ^ (T.width + 1) := by
  have : Nonempty (Fin Q.n) := ⟨⟨0, hn⟩⟩
  have hcard : T.numNodes ≤ Q.n := by
    simpa [Fintype.card_fin] using T.nonRedundant_card_le hnr
  exact le_trans (card_edgeVarIdx_le Q T hD) (Nat.mul_le_mul_right _ hcard)

/-- Exact number of linear equations in `P_{edge}(Q, T)`: one bag-normalization equation per
node plus one separator marginal equation per `(e, K)` with `e = {a, b} ∈ E(T)` and
`K ∈ K(B_a ∩ B_b)`. -/
noncomputable def numEdgeLPEqs {𝕜 : Type*} [DecidableEq 𝕜] (Q : CSPInstance 𝕜)
    (T : TreeDecomp Q.constraintGraph) : ℕ :=
  letI : DecidableRel T.tree.Adj := Classical.decRel _
  T.numNodes + ∑ e ∈ T.tree.edgeFinset,
    (configs Q (Sym2.lift ⟨fun a b => T.bag a ∩ T.bag b, fun _ _ => Finset.inter_comm _ _⟩ e)).card

/-- Sharp non-redundant equation bound `numEdgeLPEqs Q T ≤ n + (n - 1) · D^τ` (`[KK15-E2, E7]`). -/
theorem numEdgeLPEqs_le_of_nonRedundant {𝕜 : Type*} [DecidableEq 𝕜] (Q : CSPInstance 𝕜)
    (hn : 0 < Q.n) (hD : 1 ≤ Q.maxDomSize) (T : TreeDecomp Q.constraintGraph)
    (hnr : T.IsNonRedundant) :
    numEdgeLPEqs Q T ≤ Q.n + (Q.n - 1) * Q.maxDomSize ^ T.width := by
  have : Nonempty (Fin Q.n) := ⟨⟨0, hn⟩⟩
  have hcard : T.numNodes ≤ Q.n := by
    simpa [Fintype.card_fin] using T.nonRedundant_card_le hnr
  unfold numEdgeLPEqs
  let : DecidableRel T.tree.Adj := Classical.decRel _
  have hedge_card : T.tree.edgeFinset.card + 1 = T.numNodes := by
    simpa [Fintype.card_fin] using T.isTree.card_edgeFinset
  have hsum_le : ∑ e ∈ T.tree.edgeFinset,
      (configs Q (Sym2.lift ⟨fun a b => T.bag a ∩ T.bag b,
        fun _ _ => Finset.inter_comm _ _⟩ e)).card ≤
      T.tree.edgeFinset.card * Q.maxDomSize ^ T.width := by
    calc (∑ e ∈ T.tree.edgeFinset,
            (configs Q (Sym2.lift ⟨fun a b => T.bag a ∩ T.bag b,
              fun _ _ => Finset.inter_comm _ _⟩ e)).card)
        ≤ ∑ _e ∈ T.tree.edgeFinset, Q.maxDomSize ^ T.width := by
          refine Finset.sum_le_sum fun e he => ?_
          induction e using Sym2.ind with
          | _ a b =>
            have hab : T.tree.Adj a b := SimpleGraph.mem_edgeFinset.mp he
            simp only [Sym2.lift_mk]
            exact le_trans (card_configs_le Q (T.bag a ∩ T.bag b))
              (Nat.pow_le_pow_right hD (T.nonRedundant_inter_card_le hnr hab))
      _ = T.tree.edgeFinset.card * Q.maxDomSize ^ T.width := by simp
  have hmul : T.tree.edgeFinset.card * Q.maxDomSize ^ T.width ≤
      (Q.n - 1) * Q.maxDomSize ^ T.width :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- **Running-Intersection Bag-Independence (`[KK15-E6]`):**
For any `f ∈ edgePolytope Q T`, any two bags `a, b` containing `U`, and any `K`, the marginals
`edgeMarginal f a U K` and `edgeMarginal f b U K` coincide. -/
theorem edgeLP_marginal_bag_independent {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {Q : CSPInstance 𝕜} {T : TreeDecomp Q.constraintGraph}
    {f : EdgeVarIdx Q T → 𝕜} (hf : InEdgeLP Q T f)
    {a b : Fin T.numNodes} {U : Finset (Fin Q.n)} (ha : U ⊆ T.bag a) (hb : U ⊆ T.bag b)
    (K : Fin Q.n → Option 𝕜) :
    edgeMarginal f a U K = edgeMarginal f b U K := by
  have hwalk : ∀ {x y : Fin T.numNodes} (w : T.tree.Walk x y),
      (∀ c ∈ w.support, U ⊆ T.bag c) → edgeMarginal f x U K = edgeMarginal f y U K := by
    intro x y w
    induction w with
    | nil => intro _; rfl
    | @cons x y z hxy w' ih =>
      intro hsup
      have hx : U ⊆ T.bag x := hsup x (by simp)
      have hy : U ⊆ T.bag y := hsup y (by simp)
      have hxy_sub : U ⊆ T.bag x ∩ T.bag y := Finset.subset_inter hx hy
      have hstep : edgeMarginal f x U K = edgeMarginal f y U K := by
        dsimp only [edgeMarginal]
        rw [← bagMarginal_tower (B := toBagTree T) f x hxy_sub Finset.inter_subset_left K,
            ← bagMarginal_tower (B := toBagTree T) f y hxy_sub Finset.inter_subset_right K]
        refine Finset.sum_congr rfl fun M _ => hf.2.1 x y hxy M
      exact hstep.trans (ih fun c hc => hsup c (List.mem_cons_of_mem x hc))
  obtain ⟨p, hp⟩ := T.isTree.connected.exists_isPath a b
  exact hwalk p fun c hc v hv => T.running_inter a b c ⟨p, hp⟩ hc v (ha hv) (hb hv)

/-- Chosen bag containing variable `v : Fin Q.n`. -/
noncomputable def bagOfVert {𝕜 : Type*} (Q : CSPInstance 𝕜)
    (T : TreeDecomp Q.constraintGraph) (v : Fin Q.n) : Fin T.numNodes :=
  (T.cover_vert v).choose

/-- Membership `v ∈ T.bag (bagOfVert Q T v)`. -/
theorem mem_bagOfVert {𝕜 : Type*} (Q : CSPInstance 𝕜)
    (T : TreeDecomp Q.constraintGraph) (v : Fin Q.n) :
    v ∈ T.bag (bagOfVert Q T v) :=
  (T.cover_vert v).choose_spec

/-- Chosen bag containing the scope of hard constraint `j` (`[KK15-E5]` Clique-in-Bag). -/
noncomputable def bagOfHard {𝕜 : Type*} (Q : CSPInstance 𝕜)
    (T : TreeDecomp Q.constraintGraph) (j : Fin Q.numHard) : Fin T.numNodes :=
  (Q.exists_bag_superset_hard T j).choose

/-- Scope containment `(Q.hard j).scope ⊆ T.bag (bagOfHard Q T j)`. -/
theorem scope_subset_bagOfHard {𝕜 : Type*} (Q : CSPInstance 𝕜)
    (T : TreeDecomp Q.constraintGraph) (j : Fin Q.numHard) :
    (Q.hard j).scope ⊆ T.bag (bagOfHard Q T j) :=
  (Q.exists_bag_superset_hard T j).choose_spec

/-- Chosen bag containing the scope of soft constraint `j` (`[KK15-E5]` Clique-in-Bag). -/
noncomputable def bagOfSoft {𝕜 : Type*} (Q : CSPInstance 𝕜)
    (T : TreeDecomp Q.constraintGraph) (j : Fin Q.numSoft) : Fin T.numNodes :=
  (Q.exists_bag_superset_soft T j).choose

/-- Scope containment `(Q.soft j).scope ⊆ T.bag (bagOfSoft Q T j)`. -/
theorem scope_subset_bagOfSoft {𝕜 : Type*} (Q : CSPInstance 𝕜)
    (T : TreeDecomp Q.constraintGraph) (j : Fin Q.numSoft) :
    (Q.soft j).scope ⊆ T.bag (bagOfSoft Q T j) :=
  (Q.exists_bag_superset_soft T j).choose_spec

/-- Singleton partial configuration assigning `α` to `v` and `none` elsewhere. -/
def singleCfg {𝕜 : Type*} {n : ℕ} (v : Fin n) (α : 𝕜) : Fin n → Option 𝕜 :=
  fun x => if x = v then some α else none

/-- Equality `restrictCfg L {v} = singleCfg v α ↔ L v = some α`. -/
theorem restrictCfg_singleton_eq_singleCfg_iff {𝕜 : Type*} {n : ℕ}
    (L : Fin n → Option 𝕜) (v : Fin n) (α : 𝕜) :
    restrictCfg L {v} = singleCfg v α ↔ L v = some α := by
  constructor
  · intro h; have := congrFun h v; simpa [restrictCfg, singleCfg] using this
  · intro h; funext x; by_cases hx : x = v
    · subst hx; simp [restrictCfg, singleCfg, h]
    · simp [restrictCfg, singleCfg, hx]

/-- Linear projection `proj2Edge : (EdgeVarIdx Q T → 𝕜) →ₗ[𝕜] (BasicIdx Q → 𝕜)` implementing
equations `(8)–(9)` of Kolman–Koutecký via Clique-in-Bag (`[KK15-E5]`). -/
noncomputable def proj2Edge {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (Q : CSPInstance 𝕜) (T : TreeDecomp Q.constraintGraph) :
    (EdgeVarIdx Q T → 𝕜) →ₗ[𝕜] (BasicIdx Q → 𝕜) where
  toFun f
    | Sum.inl ⟨v, i⟩ => edgeMarginal f (bagOfVert Q T v) {v} (singleCfg v i.1)
    | Sum.inr (Sum.inl ⟨j, K⟩) => edgeMarginal f (bagOfHard Q T j) (Q.hard j).scope K.1
    | Sum.inr (Sum.inr ⟨j, K⟩) => edgeMarginal f (bagOfSoft Q T j) (Q.soft j).scope K.1
  map_add' f g := by
    funext idx; rcases idx with ⟨v, i⟩ | ⟨j, K⟩ | ⟨j, K⟩ <;> exact bagMarginal_add f g _ _ _
  map_smul' c f := by
    funext idx; rcases idx with ⟨v, i⟩ | ⟨j, K⟩ | ⟨j, K⟩ <;> exact bagMarginal_smul c f _ _ _

/-- Equation `(8)` holds for EVERY bag `a` containing `v` (`[KK15-E6]`). -/
theorem proj2Edge_eq_any_bag_Y {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {Q : CSPInstance 𝕜} {T : TreeDecomp Q.constraintGraph} {f : EdgeVarIdx Q T → 𝕜}
    (hf : InEdgeLP Q T f) (v : Fin Q.n) (i : {α // α ∈ Q.dom v})
    (a : Fin T.numNodes) (ha : v ∈ T.bag a) :
    basicY (proj2Edge Q T f) v i =
      ∑ L ∈ Finset.univ.filter (fun L : {L // L ∈ configs Q (T.bag a)} => L.1 v = some i.1),
        f ⟨a, L⟩ := by
  have h1 : basicY (proj2Edge Q T f) v i = edgeMarginal f a {v} (singleCfg v i.1) :=
    edgeLP_marginal_bag_independent hf (Finset.singleton_subset_iff.mpr (mem_bagOfVert Q T v))
      (Finset.singleton_subset_iff.mpr ha) (singleCfg v i.1)
  rw [h1]; unfold edgeMarginal bagMarginal
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext L; simp [restrictCfg_singleton_eq_singleCfg_iff]

/-- Equation `(9)` for hard constraints holds for EVERY bag `a` containing `(Q.hard j).scope`
(`[KK15-E6]`). -/
theorem proj2Edge_eq_any_bag_GH {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {Q : CSPInstance 𝕜} {T : TreeDecomp Q.constraintGraph} {f : EdgeVarIdx Q T → 𝕜}
    (hf : InEdgeLP Q T f) (j : Fin Q.numHard)
    (K : {K // K ∈ configs Q (Q.hard j).scope}) (a : Fin T.numNodes)
    (ha : (Q.hard j).scope ⊆ T.bag a) :
    basicGH (proj2Edge Q T f) j K = edgeMarginal f a (Q.hard j).scope K.1 :=
  edgeLP_marginal_bag_independent hf (scope_subset_bagOfHard Q T j) ha K.1

/-- Equation `(9)` for soft constraints holds for EVERY bag `a` containing `(Q.soft j).scope`
(`[KK15-E6]`). -/
theorem proj2Edge_eq_any_bag_GS {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {Q : CSPInstance 𝕜} {T : TreeDecomp Q.constraintGraph} {f : EdgeVarIdx Q T → 𝕜}
    (hf : InEdgeLP Q T f) (j : Fin Q.numSoft)
    (K : {K // K ∈ configs Q (Q.soft j).scope}) (a : Fin T.numNodes)
    (ha : (Q.soft j).scope ⊆ T.bag a) :
    basicGS (proj2Edge Q T f) j K = edgeMarginal f a (Q.soft j).scope K.1 :=
  edgeLP_marginal_bag_independent hf (scope_subset_bagOfSoft Q T j) ha K.1

/-- `proj2Edge Q T` maps `edgePolytope Q T` into `basicPolytope Q`. -/
theorem proj2Edge_mem_basicPolytope {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {Q : CSPInstance 𝕜} {T : TreeDecomp Q.constraintGraph} {f : EdgeVarIdx Q T → 𝕜}
    (hf : f ∈ edgePolytope Q T) :
    proj2Edge Q T f ∈ basicPolytope Q := by
  have hY_sum : ∀ v : Fin Q.n, ∑ i : {α // α ∈ Q.dom v}, basicY (proj2Edge Q T f) v i = 1 := by
    intro v
    let a := bagOfVert Q T v
    have hv : v ∈ T.bag a := mem_bagOfVert Q T v
    simp_rw [proj2Edge_eq_any_bag_Y hf v _ a hv]
    have hpart : ∀ L : {L // L ∈ configs Q (T.bag a)},
        ∃ α : {α // α ∈ Q.dom v}, L.1 v = some α.1 := fun L => by
      obtain ⟨α, hα, hLv⟩ := ((mem_configs Q (T.bag a) L.1).mp L.2).1 v hv
      exact ⟨⟨α, hα⟩, hLv⟩
    let g : {L // L ∈ configs Q (T.bag a)} → {α // α ∈ Q.dom v} := fun L => (hpart L).choose
    have hg : ∀ L, L.1 v = some (g L).1 := fun L => (hpart L).choose_spec
    have hfib : (∑ i : {α // α ∈ Q.dom v},
        ∑ L ∈ Finset.univ.filter (fun L : {L // L ∈ configs Q (T.bag a)} => L.1 v = some i.1),
          f ⟨a, L⟩) = ∑ L : {L // L ∈ configs Q (T.bag a)}, f ⟨a, L⟩ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := g)
        (fun _ _ => Finset.mem_univ _) (fun L => f ⟨a, L⟩)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr ?_ (fun _ _ => rfl)
      ext L; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hg L, Option.some.injEq, Subtype.ext_iff]
    rw [hfib, hf.1 a]
  have hGH_sum : ∀ j : Fin Q.numHard,
      ∑ K : {K // K ∈ configs Q (Q.hard j).scope}, basicGH (proj2Edge Q T f) j K = 1 := fun j => by
    simp_rw [proj2Edge_eq_any_bag_GH hf j _ (bagOfHard Q T j) (scope_subset_bagOfHard Q T j)]
    rw [sum_bagMarginal_eq_sum_bag (B := toBagTree T) f (bagOfHard Q T j)
      (scope_subset_bagOfHard Q T j), hf.1]
  have hGS_sum : ∀ j : Fin Q.numSoft,
      ∑ K : {K // K ∈ configs Q (Q.soft j).scope}, basicGS (proj2Edge Q T f) j K = 1 := fun j => by
    simp_rw [proj2Edge_eq_any_bag_GS hf j _ (bagOfSoft Q T j) (scope_subset_bagOfSoft Q T j)]
    rw [sum_bagMarginal_eq_sum_bag (B := toBagTree T) f (bagOfSoft Q T j)
      (scope_subset_bagOfSoft Q T j), hf.1]
  have hconsH : ∀ j : Fin Q.numHard, ∀ v ∈ (Q.hard j).scope, ∀ i : {α // α ∈ Q.dom v},
      (∑ K ∈ Finset.univ.filter (fun K : {K // K ∈ configs Q (Q.hard j).scope} =>
        K.1 v = some i.1), basicGH (proj2Edge Q T f) j K) = basicY (proj2Edge Q T f) v i := by
    intro j v hv i
    let a := bagOfHard Q T j
    have ha : (Q.hard j).scope ⊆ T.bag a := scope_subset_bagOfHard Q T j
    have hva : v ∈ T.bag a := ha hv
    rw [proj2Edge_eq_any_bag_Y hf v i a hva]
    have hfilt : Finset.univ.filter (fun K : {K // K ∈ configs Q (Q.hard j).scope} =>
          K.1 v = some i.1) =
        Finset.univ.filter (fun K : {K // K ∈ configs Q (Q.hard j).scope} =>
          restrictCfg K.1 {v} = singleCfg v i.1) := by
      ext K; simp [restrictCfg_singleton_eq_singleCfg_iff]
    rw [hfilt]
    simp_rw [proj2Edge_eq_any_bag_GH hf j _ a ha]
    rw [bagMarginal_tower (B := toBagTree T) f a (Finset.singleton_subset_iff.mpr hv) ha
      (singleCfg v i.1)]
    unfold bagMarginal
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext L; simp [restrictCfg_singleton_eq_singleCfg_iff]
  have hconsS : ∀ j : Fin Q.numSoft, ∀ v ∈ (Q.soft j).scope, ∀ i : {α // α ∈ Q.dom v},
      (∑ K ∈ Finset.univ.filter (fun K : {K // K ∈ configs Q (Q.soft j).scope} =>
        K.1 v = some i.1), basicGS (proj2Edge Q T f) j K) = basicY (proj2Edge Q T f) v i := by
    intro j v hv i
    let a := bagOfSoft Q T j
    have ha : (Q.soft j).scope ⊆ T.bag a := scope_subset_bagOfSoft Q T j
    have hva : v ∈ T.bag a := ha hv
    rw [proj2Edge_eq_any_bag_Y hf v i a hva]
    have hfilt : Finset.univ.filter (fun K : {K // K ∈ configs Q (Q.soft j).scope} =>
          K.1 v = some i.1) =
        Finset.univ.filter (fun K : {K // K ∈ configs Q (Q.soft j).scope} =>
          restrictCfg K.1 {v} = singleCfg v i.1) := by
      ext K; simp [restrictCfg_singleton_eq_singleCfg_iff]
    rw [hfilt]
    simp_rw [proj2Edge_eq_any_bag_GS hf j _ a ha]
    rw [bagMarginal_tower (B := toBagTree T) f a (Finset.singleton_subset_iff.mpr hv) ha
      (singleCfg v i.1)]
    unfold bagMarginal
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext L; simp [restrictCfg_singleton_eq_singleCfg_iff]
  refine ⟨hY_sum, hGH_sum, hGS_sum, hconsH, hconsS, fun idx => ?_⟩
  have h0 : 0 ≤ proj2Edge Q T f idx := by
    rcases idx with ⟨v, i⟩ | ⟨j, K⟩ | ⟨j, K⟩ <;>
      exact bagMarginal_nonneg (B := toBagTree T) hf.2.2 _ _ _
  have h1 : proj2Edge Q T f idx ≤ 1 := by
    rcases idx with ⟨v, i⟩ | ⟨j, K⟩ | ⟨j, K⟩
    · rw [← hY_sum v]
      exact Finset.single_le_sum (f := basicY (proj2Edge Q T f) v)
        (fun i' _ => bagMarginal_nonneg (B := toBagTree T) hf.2.2 _ _ _) (Finset.mem_univ i)
    · rw [← hGH_sum j]
      exact Finset.single_le_sum (f := basicGH (proj2Edge Q T f) j)
        (fun K' _ => bagMarginal_nonneg (B := toBagTree T) hf.2.2 _ _ _) (Finset.mem_univ K)
    · rw [← hGS_sum j]
      exact Finset.single_le_sum (f := basicGS (proj2Edge Q T f) j)
        (fun K' _ => bagMarginal_nonneg (B := toBagTree T) hf.2.2 _ _ _) (Finset.mem_univ K)
  exact ⟨h0, h1⟩

/-- `proj2Edge Q T` sends binary solutions of `edgePolytope Q T` to binary vectors. -/
theorem proj2Edge_isBinary {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {Q : CSPInstance 𝕜} {T : TreeDecomp Q.constraintGraph} {f : EdgeVarIdx Q T → 𝕜}
    (hf : f ∈ edgePolytope Q T) (hbin : IsBinaryVec f) :
    IsBinaryVec (proj2Edge Q T f) := by
  have hmarg_bin : ∀ (a : Fin T.numNodes) (U : Finset (Fin Q.n)) (K : Fin Q.n → Option 𝕜),
      edgeMarginal f a U K = 0 ∨ edgeMarginal f a U K = 1 := by
    intro a U K
    obtain ⟨L0, ⟨_, hL0⟩, huniq⟩ := existsUnique_one_of_binary_sum_eq_one
      (s := Finset.univ) (f := fun L => f ⟨a, L⟩) (fun L _ => hbin ⟨a, L⟩) (hf.1 a)
    have hother : ∀ L : {L // L ∈ configs Q (T.bag a)}, L ≠ L0 → f ⟨a, L⟩ = 0 := fun L hne =>
      (hbin ⟨a, L⟩).resolve_right fun h1 => hne (huniq L ⟨Finset.mem_univ L, h1⟩)
    unfold edgeMarginal bagMarginal
    by_cases hK : restrictCfg L0.1 U = K
    · right
      rw [Finset.sum_eq_single L0]
      · exact hL0
      · intro L _ hne; exact hother L hne
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ L0, hK⟩) h
    · left
      refine Finset.sum_eq_zero fun L hL => hother L ?_
      intro heq; exact hK (heq ▸ (Finset.mem_filter.mp hL).2)
  intro idx
  rcases idx with ⟨v, i⟩ | ⟨j, K⟩ | ⟨j, K⟩ <;> exact hmarg_bin _ _ _

/-- Canonical `{0, 1}`-encoding of a feasible assignment `z ∈ F(Q)` in `P_{edge}(Q, T)`. -/
noncomputable def encodeEdge {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (Q : CSPInstance 𝕜) (T : TreeDecomp Q.constraintGraph) (z : Fin Q.n → 𝕜) :
    EdgeVarIdx Q T → 𝕜 :=
  fun ⟨a, K⟩ => if restrictCfg (assignToCfg z) (T.bag a) = K.1 then 1 else 0

/-- Marginal of `encodeEdge Q T z` at bag `a` on `U ⊆ T.bag a` is `[z ↾ U = K]`. -/
theorem edgeMarginal_encodeEdge {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {Q : CSPInstance 𝕜} (T : TreeDecomp Q.constraintGraph) {z : Fin Q.n → 𝕜}
    (hz : z ∈ feasibleAssigns Q) (a : Fin T.numNodes) {U : Finset (Fin Q.n)}
    (hUa : U ⊆ T.bag a) (K : Fin Q.n → Option 𝕜) :
    edgeMarginal (encodeEdge Q T z) a U K =
      if restrictCfg (assignToCfg z) U = K then 1 else 0 := by
  let L0 : {L // L ∈ configs Q (T.bag a)} :=
    ⟨restrictCfg (assignToCfg z) (T.bag a), restrictCfg_assignToCfg_mem_configs hz (T.bag a)⟩
  unfold edgeMarginal bagMarginal
  by_cases hK : restrictCfg (assignToCfg z) U = K
  · rw [ite_eq_left_iff.mpr (fun hn => absurd hK hn)]
    have hL0_in : L0 ∈ Finset.univ.filter
        (fun L : {L // L ∈ configs Q (T.bag a)} => restrictCfg L.1 U = K) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [L0, restrictCfg_restrictCfg _ hUa] using hK
    rw [Finset.sum_eq_single L0]
    · simp [encodeEdge, L0]
    · intro L _ hne
      have : restrictCfg (assignToCfg z) (T.bag a) ≠ L.1 := fun h => hne (Subtype.ext h.symm)
      simp [encodeEdge, this]
    · intro h; exact absurd hL0_in h
  · simp only [hK, ↓reduceIte]
    refine Finset.sum_eq_zero fun L hL => ?_
    have hne : restrictCfg (assignToCfg z) (T.bag a) ≠ L.1 := fun heq => by
      have h1 := (Finset.mem_filter.mp hL).2
      rw [← heq, restrictCfg_restrictCfg _ hUa] at h1
      exact hK h1
    simp [encodeEdge, hne]

/-- Every `z ∈ F(Q)` encodes to a binary point in `edgePolytope Q T`. -/
theorem encodeEdge_mem_edgePolytope_and_binary {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {Q : CSPInstance 𝕜} (T : TreeDecomp Q.constraintGraph)
    {z : Fin Q.n → 𝕜} (hz : z ∈ feasibleAssigns Q) :
    encodeEdge Q T z ∈ edgePolytope Q T ∧ IsBinaryVec (encodeEdge Q T z) := by
  have hbin : IsBinaryVec (encodeEdge Q T z) := fun ⟨a, K⟩ => by
    dsimp only [encodeEdge]; split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  refine ⟨⟨fun a => ?_, fun a b _ K => ?_, fun idx => ?_⟩, hbin⟩
  · let L0 : {L // L ∈ configs Q (T.bag a)} :=
      ⟨restrictCfg (assignToCfg z) (T.bag a), restrictCfg_assignToCfg_mem_configs hz (T.bag a)⟩
    rw [Finset.sum_eq_single L0]
    · simp [encodeEdge, L0]
    · intro L _ hne
      have : restrictCfg (assignToCfg z) (T.bag a) ≠ L.1 := fun h => hne (Subtype.ext h.symm)
      simp [encodeEdge, this]
    · intro h; exact absurd (Finset.mem_univ L0) h
  · change edgeMarginal (encodeEdge Q T z) a (T.bag a ∩ T.bag b) K.1 =
      edgeMarginal (encodeEdge Q T z) b (T.bag a ∩ T.bag b) K.1
    rw [edgeMarginal_encodeEdge T hz a Finset.inter_subset_left K.1,
        edgeMarginal_encodeEdge T hz b Finset.inter_subset_right K.1]
  · rcases hbin idx with h0 | h1
    · rw [h0]
    · rw [h1]; exact zero_le_one

/-- `proj2Edge Q T (encodeEdge Q T z) = encodeBasic Q z` for every `z ∈ F(Q)`. -/
theorem proj2Edge_encodeEdge {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {Q : CSPInstance 𝕜} (T : TreeDecomp Q.constraintGraph) {z : Fin Q.n → 𝕜}
    (hz : z ∈ feasibleAssigns Q) :
    proj2Edge Q T (encodeEdge Q T z) = encodeBasic Q z := by
  funext idx; rcases idx with ⟨v, i⟩ | ⟨j, K⟩ | ⟨j, K⟩
  · change edgeMarginal (encodeEdge Q T z) (bagOfVert Q T v) {v} (singleCfg v i.1) = _
    rw [edgeMarginal_encodeEdge T hz (bagOfVert Q T v)
      (Finset.singleton_subset_iff.mpr (mem_bagOfVert Q T v))]
    have hiff : restrictCfg (assignToCfg z) {v} = singleCfg v i.1 ↔ z v = i.1 := by
      rw [restrictCfg_singleton_eq_singleCfg_iff]; simp [assignToCfg]
    by_cases hzi : z v = i.1
    · simp [encodeBasic, hzi, hiff.mpr hzi]
    · have hne : restrictCfg (assignToCfg z) {v} ≠ singleCfg v i.1 := fun h => hzi (hiff.mp h)
      simp [encodeBasic, hzi, hne]
  · change edgeMarginal (encodeEdge Q T z) (bagOfHard Q T j) (Q.hard j).scope K.1 = _
    rw [edgeMarginal_encodeEdge T hz (bagOfHard Q T j) (scope_subset_bagOfHard Q T j)]
    rfl
  · change edgeMarginal (encodeEdge Q T z) (bagOfSoft Q T j) (Q.soft j).scope K.1 = _
    rw [edgeMarginal_encodeEdge T hz (bagOfSoft Q T j) (scope_subset_bagOfSoft Q T j)]
    rfl

/-- Composite projection `proj_1 ∘ proj2Edge` sends `encodeEdge Q T z` to `extAssign Q z`. -/
theorem proj1_proj2Edge_encodeEdge {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {Q : CSPInstance 𝕜} (T : TreeDecomp Q.constraintGraph) {z : Fin Q.n → 𝕜}
    (hz : z ∈ feasibleAssigns Q) :
    proj1 Q (proj2Edge Q T (encodeEdge Q T z)) = extAssign Q z := by
  rw [proj2Edge_encodeEdge T hz, proj1_encodeBasic hz]

/-- Every binary point in `edgePolytope Q T` is `encodeEdge Q T z` for a unique `z ∈ F(Q)`. -/
theorem eq_encodeEdge_of_binary_mem_edgePolytope {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {Q : CSPInstance 𝕜} {T : TreeDecomp Q.constraintGraph}
    {f : EdgeVarIdx Q T → 𝕜} (hf : f ∈ edgePolytope Q T) (hbin : IsBinaryVec f) :
    ∃! z : Fin Q.n → 𝕜, z ∈ feasibleAssigns Q ∧ f = encodeEdge Q T z := by
  have hx_mem := proj2Edge_mem_basicPolytope hf
  have hx_bin := proj2Edge_isBinary hf hbin
  obtain ⟨z, ⟨hz_feas, hx_eq⟩, huniq_z⟩ := eq_encodeBasic_of_binary_mem_basicPolytope hx_mem hx_bin
  have hf_eq : f = encodeEdge Q T z := by
    funext ⟨a, K⟩
    obtain ⟨L0, ⟨_, hL0⟩, huniq_L⟩ := existsUnique_one_of_binary_sum_eq_one
      (s := Finset.univ) (f := fun L => f ⟨a, L⟩) (fun L _ => hbin ⟨a, L⟩) (hf.1 a)
    have hL0_eq : L0.1 = restrictCfg (assignToCfg z) (T.bag a) := by
      funext v; by_cases hv : v ∈ T.bag a
      · obtain ⟨α, hα, hLv⟩ := ((mem_configs Q (T.bag a) L0.1).mp L0.2).1 v hv
        have hy_ge : f ⟨a, L0⟩ ≤ basicY (proj2Edge Q T f) v ⟨α, hα⟩ := by
          rw [proj2Edge_eq_any_bag_Y hf v ⟨α, hα⟩ a hv]
          exact Finset.single_le_sum (f := fun L => f ⟨a, L⟩)
            (fun L _ => hf.2.2 ⟨a, L⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ L0, hLv⟩)
        have hy1 : basicY (encodeBasic Q z) v ⟨α, hα⟩ = 1 := by
          rw [← hx_eq]
          exact le_antisymm (hx_mem.2.2.2.2.2 (Sum.inl ⟨v, ⟨α, hα⟩⟩)).2 (hL0 ▸ hy_ge)
        have hzv : z v = α := by
          by_contra hne
          simp [basicY, encodeBasic, hne] at hy1
        simp [restrictCfg, assignToCfg, hv, hLv, hzv]
      · simp [restrictCfg, hv, ((mem_configs Q (T.bag a) L0.1).mp L0.2).2.1 v hv]
    dsimp only [encodeEdge]
    by_cases hK : restrictCfg (assignToCfg z) (T.bag a) = K.1
    · have hKL0 : K = L0 := Subtype.ext (hK.symm.trans hL0_eq.symm)
      rw [ite_eq_left_iff.mpr (fun hn => absurd hK hn), hKL0]; exact hL0
    · simp only [hK, ↓reduceIte]
      exact (hbin ⟨a, K⟩).resolve_right fun h1 =>
        hK (hL0_eq.symm.trans (congrArg Subtype.val (huniq_L K ⟨Finset.mem_univ K, h1⟩).symm))
  refine ⟨z, ⟨hz_feas, hf_eq⟩, ?_⟩
  rintro z' ⟨hz', hf'⟩
  refine huniq_z z' ⟨hz', ?_⟩
  rw [hf', proj2Edge_encodeEdge T hz']

/-- Binary points of `edgePolytope Q T` are exactly `encodeEdge Q T '' feasibleAssigns Q`. -/
theorem binary_edgePolytope_eq_image_encodeEdge {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] (Q : CSPInstance 𝕜) (T : TreeDecomp Q.constraintGraph) :
    edgePolytope Q T ∩ {f | IsBinaryVec f} = encodeEdge Q T '' feasibleAssigns Q := by
  ext f; constructor
  · rintro ⟨hf, hbin⟩
    obtain ⟨z, ⟨hz, rfl⟩, _⟩ := eq_encodeEdge_of_binary_mem_edgePolytope hf hbin
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact encodeEdge_mem_edgePolytope_and_binary T hz

/-- **Integrality of `P_{edge}(Q, T)` over any linearly ordered field `𝕜` (`[KK15-E4, E7]`):**
`edgePolytope Q T` equals the convex hull of its `{0, 1}`-points. -/
theorem edgePolytope_eq_convexHull_binary {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] (Q : CSPInstance 𝕜) (T : TreeDecomp Q.constraintGraph) :
    edgePolytope Q T = convexHull 𝕜 (edgePolytope Q T ∩ {f | IsBinaryVec f}) :=
  Set.Subset.antisymm
    (fun f hf => bagTree_leaf_peeling_integrality Q T.numNodes (toBagTree T) rfl f hf)
    (convexHull_min Set.inter_subset_left (convex_bagTreePolytope Q (toBagTree T)))

/-- `edgePolytope Q T = convexHull 𝕜 (encodeEdge Q T '' feasibleAssigns Q)`. -/
theorem edgePolytope_eq_convexHull_encodeEdge {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] (Q : CSPInstance 𝕜) (T : TreeDecomp Q.constraintGraph) :
    edgePolytope Q T = convexHull 𝕜 (encodeEdge Q T '' feasibleAssigns Q) := by
  rw [edgePolytope_eq_convexHull_binary, binary_edgePolytope_eq_image_encodeEdge]

/-- Infeasible CSPs (`F(Q) = ∅`) yield an empty edge-marginal polytope `P_{edge}(Q, T) = ∅`
(`[KK15-E4]`). -/
theorem edgePolytope_eq_empty_iff {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (Q : CSPInstance 𝕜) (T : TreeDecomp Q.constraintGraph) :
    edgePolytope Q T = ∅ ↔ feasibleAssigns Q = ∅ := by
  rw [edgePolytope_eq_convexHull_encodeEdge]
  constructor
  · intro h
    by_contra hne
    obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hmem : encodeEdge Q T z ∈ convexHull 𝕜 (encodeEdge Q T '' feasibleAssigns Q) :=
      subset_convexHull 𝕜 _ ⟨z, hz, rfl⟩
    rw [h] at hmem; exact hmem
  · intro h; rw [h, Set.image_empty, convexHull_empty]

/-- **Exact Extended Formulation Theorem for `P_{edge}(Q, T)` (`[KK15-E4, E5, E6, E7]`):**
Under `proj_1 ∘ proj2Edge`, `edgePolytope Q T` projects onto `CSP(Q)`, and under
`proj_V ∘ proj_1 ∘ proj2Edge` it projects onto `CSP'(Q)`. -/
theorem kk15_edgeLP_extended_formulation {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] (Q : CSPInstance 𝕜) (T : TreeDecomp Q.constraintGraph) :
    (proj1 Q ∘ₗ proj2Edge Q T) '' edgePolytope Q T = cspPolytope Q ∧
    (projV 𝕜 Q ∘ₗ proj1 Q ∘ₗ proj2Edge Q T) '' edgePolytope Q T = cspAssignPolytope Q := by
  have h1 : (proj1 Q ∘ₗ proj2Edge Q T) '' edgePolytope Q T = cspPolytope Q := by
    rw [edgePolytope_eq_convexHull_encodeEdge, image_convexHull_linearMap, ← Set.image_comp]
    have himg : ((proj1 Q ∘ₗ proj2Edge Q T) ∘ encodeEdge Q T) '' feasibleAssigns Q =
        extFeasibleAssigns Q := by
      ext p; constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, (proj1_proj2Edge_encodeEdge T hz).symm⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, proj1_proj2Edge_encodeEdge T hz⟩
    rw [himg]; rfl
  refine ⟨h1, ?_⟩
  rw [show (projV 𝕜 Q ∘ₗ proj1 Q ∘ₗ proj2Edge Q T) '' edgePolytope Q T =
        projV 𝕜 Q '' ((proj1 Q ∘ₗ proj2Edge Q T) '' edgePolytope Q T) by
      rw [← Set.image_comp]; rfl, h1, projV_image_cspPolytope]

/-- **Compact Arbitrary-TD Extended Formulation (`[KK15-E2, E7]`):**
Given any tree decomposition `T` of `constraintGraph Q` of width `τ` (`0 < n`, `1 ≤ D`), there
exists a non-redundant tree decomposition `T'` of width `≤ τ` whose direct edge-marginal LP has
at most `n · D^{τ+1}` variables and at most `n + (n - 1) · D^τ` equations and projects onto both
`CSP(Q)` and `CSP'(Q)` with zero nice-TD blowup. -/
theorem kk15_nonRedundant_edgeLP_compact_ef {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] (Q : CSPInstance 𝕜) (hn : 0 < Q.n) (hD : 1 ≤ Q.maxDomSize)
    (T : TreeDecomp Q.constraintGraph) :
    ∃ T' : TreeDecomp Q.constraintGraph,
      T'.width ≤ T.width ∧
      T'.IsNonRedundant ∧
      Fintype.card (EdgeVarIdx Q T') ≤ Q.n * Q.maxDomSize ^ (T.width + 1) ∧
      numEdgeLPEqs Q T' ≤ Q.n + (Q.n - 1) * Q.maxDomSize ^ T.width ∧
      (proj1 Q ∘ₗ proj2Edge Q T') '' edgePolytope Q T' = cspPolytope Q ∧
      (projV 𝕜 Q ∘ₗ proj1 Q ∘ₗ proj2Edge Q T') '' edgePolytope Q T' = cspAssignPolytope Q := by
  obtain ⟨T', hnr, _, hw⟩ := T.exists_nonRedundant
  have hvars : Fintype.card (EdgeVarIdx Q T') ≤ Q.n * Q.maxDomSize ^ (T.width + 1) :=
    le_trans (card_edgeVarIdx_le_of_nonRedundant Q hn hD T' hnr)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hD (Nat.add_le_add_right hw 1)))
  have heqs : numEdgeLPEqs Q T' ≤ Q.n + (Q.n - 1) * Q.maxDomSize ^ T.width :=
    le_trans (numEdgeLPEqs_le_of_nonRedundant Q hn hD T' hnr)
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hD hw)) Q.n)
  obtain ⟨hEF1, hEF2⟩ := kk15_edgeLP_extended_formulation Q T'
  exact ⟨T', hw, hnr, hvars, heqs, hEF1, hEF2⟩

end EdgeMarginalLP

/-! ## Section 2: Node-Indexed Nice-TD LP `P_{nice}(Q, N)`, Lemma 2.1, and Theorem 1.1 -/

section NiceTreeLP

/-- Node-indexed variable set `Σ a : NodeAddr t, K(B_a)` for `P_{nice}(Q, t)` (`[KK15-E1]`). -/
abbrev NiceVarIdx {𝕜 : Type*} [DecidableEq 𝕜] (Q : CSPInstance 𝕜) (t : NiceTree (Fin Q.n)) :
    Type _ :=
  Σ a : NodeAddr t, {K // K ∈ configs Q (t.bagAt a)}

/-- Restrict a vector on `.introduce v c` to its child subtree `c`. -/
def restrictIntroVec {𝕜 : Type*} [DecidableEq 𝕜] {Q : CSPInstance 𝕜} {v : Fin Q.n}
    {c : NiceTree (Fin Q.n)} (f : NiceVarIdx Q (.introduce v c) → 𝕜) : NiceVarIdx Q c → 𝕜 :=
  fun ⟨a, K⟩ => f ⟨.introChild a, K⟩

/-- Restrict a vector on `.forget v c` to its child subtree `c`. -/
def restrictForgetVec {𝕜 : Type*} [DecidableEq 𝕜] {Q : CSPInstance 𝕜} {v : Fin Q.n}
    {c : NiceTree (Fin Q.n)} (f : NiceVarIdx Q (.forget v c) → 𝕜) : NiceVarIdx Q c → 𝕜 :=
  fun ⟨a, K⟩ => f ⟨.forgetChild a, K⟩

/-- Restrict a vector on `.join l r` to its left child subtree `l`. -/
def restrictJoinLeftVec {𝕜 : Type*} [DecidableEq 𝕜] {Q : CSPInstance 𝕜}
    {l r : NiceTree (Fin Q.n)} (f : NiceVarIdx Q (.join l r) → 𝕜) : NiceVarIdx Q l → 𝕜 :=
  fun ⟨a, K⟩ => f ⟨.joinLeft a, K⟩

/-- Restrict a vector on `.join l r` to its right child subtree `r`. -/
def restrictJoinRightVec {𝕜 : Type*} [DecidableEq 𝕜] {Q : CSPInstance 𝕜}
    {l r : NiceTree (Fin Q.n)} (f : NiceVarIdx Q (.join l r) → 𝕜) : NiceVarIdx Q r → 𝕜 :=
  fun ⟨a, K⟩ => f ⟨.joinRight a, K⟩

/-- Structural formulation of Kolman–Koutecký's LP `(4)–(7)` on a nice tree `t`, with
node-indexed variables `f(a, K)` and explicit join equalities
`f(joinLeft .here, K) = f(.here, K) = f(joinRight .here, K)` (`[KK15-E1]`). -/
def InNiceLP {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (Q : CSPInstance 𝕜) : (t : NiceTree (Fin Q.n)) → (NiceVarIdx Q t → 𝕜) → Prop
  | .leaf v, f =>
    (∑ K : {K // K ∈ configs Q {v}}, f ⟨.here, K⟩ = 1) ∧
    (∀ K : {K // K ∈ configs Q {v}}, 0 ≤ f ⟨.here, K⟩)
  | .introduce v c, f =>
    InNiceLP Q c (restrictIntroVec f) ∧
    (∑ K : {K // K ∈ configs Q (insert v c.rootBag)}, f ⟨.here, K⟩ = 1) ∧
    (∀ K : {K // K ∈ configs Q (insert v c.rootBag)}, 0 ≤ f ⟨.here, K⟩) ∧
    (∀ K : {K // K ∈ configs Q c.rootBag},
      f ⟨.introChild .here, K⟩ =
        ∑ K' ∈ Finset.univ.filter (fun K' : {K' // K' ∈ configs Q (insert v c.rootBag)} =>
          restrictCfg K'.1 c.rootBag = K.1), f ⟨.here, K'⟩)
  | .forget v c, f =>
    InNiceLP Q c (restrictForgetVec f) ∧
    (∑ K : {K // K ∈ configs Q (c.rootBag.erase v)}, f ⟨.here, K⟩ = 1) ∧
    (∀ K : {K // K ∈ configs Q (c.rootBag.erase v)}, 0 ≤ f ⟨.here, K⟩) ∧
    (∀ K : {K // K ∈ configs Q (c.rootBag.erase v)},
      f ⟨.here, K⟩ =
        ∑ K' ∈ Finset.univ.filter (fun K' : {K' // K' ∈ configs Q c.rootBag} =>
          restrictCfg K'.1 (c.rootBag.erase v) = K.1), f ⟨.forgetChild .here, K'⟩)
  | .join l r, f =>
    InNiceLP Q l (restrictJoinLeftVec f) ∧
    InNiceLP Q r (restrictJoinRightVec f) ∧
    (∑ K : {K // K ∈ configs Q l.rootBag}, f ⟨.here, K⟩ = 1) ∧
    (∀ K : {K // K ∈ configs Q l.rootBag}, 0 ≤ f ⟨.here, K⟩) ∧
    (∀ K : {K // K ∈ configs Q l.rootBag}, f ⟨.joinLeft .here, K⟩ = f ⟨.here, K⟩) ∧
    (∀ (K : Fin Q.n → Option 𝕜) (hL : K ∈ configs Q l.rootBag) (hR : K ∈ configs Q r.rootBag),
      f ⟨.joinRight .here, ⟨K, hR⟩⟩ = f ⟨.here, ⟨K, hL⟩⟩)

/-- Polytope `P_{nice}(Q, t)` of feasible vectors for `InNiceLP Q t`. -/
def nicePolytope {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (Q : CSPInstance 𝕜) (t : NiceTree (Fin Q.n)) : Set (NiceVarIdx Q t → 𝕜) :=
  {f | InNiceLP Q t f}

/-- Every `f ∈ nicePolytope Q t` is nonnegative at every coordinate. -/
theorem InNiceLP.nonneg {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {Q : CSPInstance 𝕜} :
    ∀ {t : NiceTree (Fin Q.n)} {f : NiceVarIdx Q t → 𝕜},
      InNiceLP Q t f → ∀ idx : NiceVarIdx Q t, 0 ≤ f idx
  | .leaf _, _, hf, ⟨.here, K⟩ => hf.2 K
  | .introduce _ _, _, hf, ⟨.here, K⟩ => hf.2.2.1 K
  | .introduce _ _, _, hf, ⟨.introChild a, K⟩ => InNiceLP.nonneg hf.1 ⟨a, K⟩
  | .forget _ _, _, hf, ⟨.here, K⟩ => hf.2.2.1 K
  | .forget _ _, _, hf, ⟨.forgetChild a, K⟩ => InNiceLP.nonneg hf.1 ⟨a, K⟩
  | .join _ _, _, hf, ⟨.here, K⟩ => hf.2.2.2.1 K
  | .join _ _, _, hf, ⟨.joinLeft a, K⟩ => InNiceLP.nonneg hf.1 ⟨a, K⟩
  | .join _ _, _, hf, ⟨.joinRight a, K⟩ => InNiceLP.nonneg hf.2.1 ⟨a, K⟩

/-- Every `f ∈ nicePolytope Q t` satisfies `(4)` (`∑ K, f(a, K) = 1`) at every node `a`. -/
theorem InNiceLP.sum_eq_one {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {Q : CSPInstance 𝕜} :
    ∀ {t : NiceTree (Fin Q.n)} {f : NiceVarIdx Q t → 𝕜},
      InNiceLP Q t f → ∀ a : NodeAddr t,
        ∑ K : {K // K ∈ configs Q (t.bagAt a)}, f ⟨a, K⟩ = 1
  | .leaf _, _, hf, .here => hf.1
  | .introduce _ _, _, hf, .here => hf.2.1
  | .introduce _ _, _, hf, .introChild a => InNiceLP.sum_eq_one hf.1 a
  | .forget _ _, _, hf, .here => hf.2.1
  | .forget _ _, _, hf, .forgetChild a => InNiceLP.sum_eq_one hf.1 a
  | .join _ _, _, hf, .here => hf.2.2.1
  | .join _ _, _, hf, .joinLeft a => InNiceLP.sum_eq_one hf.1 a
  | .join _ _, _, hf, .joinRight a => InNiceLP.sum_eq_one hf.2.1 a

/-- Every coordinate of a point in `InNiceLP Q t` is at most `1`. -/
theorem InNiceLP.le_one {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {Q : CSPInstance 𝕜} {t : NiceTree (Fin Q.n)} {f : NiceVarIdx Q t → 𝕜}
    (hf : InNiceLP Q t f) (idx : NiceVarIdx Q t) : f idx ≤ 1 := by
  rcases idx with ⟨a, K⟩
  rw [← hf.sum_eq_one a]
  exact Finset.single_le_sum (f := fun L => f ⟨a, L⟩)
    (fun L _ => hf.nonneg ⟨a, L⟩) (Finset.mem_univ K)

/-- `nicePolytope Q t` is convex over `𝕜`. -/
theorem convex_nicePolytope {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (Q : CSPInstance 𝕜) :
    ∀ t : NiceTree (Fin Q.n), Convex 𝕜 (nicePolytope Q t)
  | .leaf v => by
    intro f hf g hg a b ha hb hab
    refine ⟨?_, fun K => add_nonneg (mul_nonneg ha (hf.2 K)) (mul_nonneg hb (hg.2 K))⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hf.1, hg.1, mul_one]; exact hab
  | .introduce v c => by
    intro f hf g hg a b ha hb hab
    refine ⟨convex_nicePolytope Q c hf.1 hg.1 ha hb hab, ?_,
      fun K => add_nonneg (mul_nonneg ha (hf.2.2.1 K)) (mul_nonneg hb (hg.2.2.1 K)), fun K => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        hf.2.1, hg.2.1, mul_one]; exact hab
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← hf.2.2.2 K, ← hg.2.2.2 K]
  | .forget v c => by
    intro f hf g hg a b ha hb hab
    refine ⟨convex_nicePolytope Q c hf.1 hg.1 ha hb hab, ?_,
      fun K => add_nonneg (mul_nonneg ha (hf.2.2.1 K)) (mul_nonneg hb (hg.2.2.1 K)), fun K => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        hf.2.1, hg.2.1, mul_one]; exact hab
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← hf.2.2.2 K, ← hg.2.2.2 K]
  | .join l r => by
    intro f hf g hg a b ha hb hab
    refine ⟨convex_nicePolytope Q l hf.1 hg.1 ha hb hab,
      convex_nicePolytope Q r hf.2.1 hg.2.1 ha hb hab, ?_,
      fun K => add_nonneg (mul_nonneg ha (hf.2.2.2.1 K)) (mul_nonneg hb (hg.2.2.2.1 K)),
      fun K => ?_, fun K hL hR => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        hf.2.2.1, hg.2.2.1, mul_one]; exact hab
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf.2.2.2.2.1 K, hg.2.2.2.2.1 K]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf.2.2.2.2.2 K hL hR,
        hg.2.2.2.2.2 K hL hR]

/-- Exact variable count bound `|NiceVarIdx Q t| ≤ |V_T| · D^{τ+1}` (`[KK15-E2]`). -/
theorem card_niceVarIdx_le {𝕜 : Type*} [DecidableEq 𝕜] (Q : CSPInstance 𝕜)
    (t : NiceTree (Fin Q.n)) (hD : 1 ≤ Q.maxDomSize) :
    Fintype.card (NiceVarIdx Q t) ≤ t.numNodes * Q.maxDomSize ^ (t.width + 1) := by
  rw [Fintype.card_sigma]
  calc (∑ a : NodeAddr t, Fintype.card {K // K ∈ configs Q (t.bagAt a)})
      = ∑ a : NodeAddr t, (configs Q (t.bagAt a)).card := by simp_rw [Fintype.card_coe]
    _ ≤ ∑ _a : NodeAddr t, Q.maxDomSize ^ (t.width + 1) := by
        refine Finset.sum_le_sum fun a _ => le_trans (card_configs_le Q (t.bagAt a)) ?_
        exact Nat.pow_le_pow_right hD (t.bagAt_card_le_width_succ a)
    _ = t.numNodes * Q.maxDomSize ^ (t.width + 1) := by simp [card_nodeAddr]

/-- Exact equation count of `InNiceLP Q t` (`(4)` normalization plus `(5)/(6)/(6')` consistency). -/
noncomputable def numNiceLPEqs {𝕜 : Type*} [DecidableEq 𝕜] (Q : CSPInstance 𝕜) :
    NiceTree (Fin Q.n) → ℕ
  | .leaf _ => 1
  | .introduce _ c => numNiceLPEqs Q c + 1 + (configs Q c.rootBag).card
  | .forget v c => numNiceLPEqs Q c + 1 + (configs Q (c.rootBag.erase v)).card
  | .join l r => numNiceLPEqs Q l + numNiceLPEqs Q r + 1 +
      (configs Q l.rootBag).card + (configs Q r.rootBag).card

/-- Exact upper bound `numNiceLPEqs Q t ≤ |V_T| · (1 + 2 · D^{τ+1})` (`[KK15-E2]`). -/
theorem numNiceLPEqs_le {𝕜 : Type*} [DecidableEq 𝕜] (Q : CSPInstance 𝕜)
    (hD : 1 ≤ Q.maxDomSize) :
    ∀ (t : NiceTree (Fin Q.n)) (W : ℕ), t.width ≤ W →
      numNiceLPEqs Q t ≤ t.numNodes * (1 + 2 * Q.maxDomSize ^ (W + 1)) := by
  intro t
  induction t with
  | leaf v =>
    intro W _
    simp only [numNiceLPEqs, NiceTree.numNodes, one_mul]; omega
  | introduce v c ih =>
    intro W hW
    have hWc : c.width ≤ W := by
      refine le_trans ?_ hW
      unfold NiceTree.width
      refine Finset.sup_le fun a _ => ?_
      exact Finset.le_sup
        (f := fun b : NodeAddr (.introduce v c) => ((NiceTree.introduce v c).bagAt b).card - 1)
        (Finset.mem_univ (.introChild a))
    have hroot : (configs Q c.rootBag).card ≤ Q.maxDomSize ^ (W + 1) :=
      le_trans (card_configs_le Q c.rootBag)
        (Nat.pow_le_pow_right hD (le_trans (c.bagAt_card_le_width_succ .here) (by omega)))
    have hih := ih W hWc
    simp only [numNiceLPEqs, NiceTree.numNodes]
    rw [Nat.add_mul, one_mul]; omega
  | forget v c ih =>
    intro W hW
    have hWc : c.width ≤ W := by
      refine le_trans ?_ hW
      unfold NiceTree.width
      refine Finset.sup_le fun a _ => ?_
      exact Finset.le_sup
        (f := fun b : NodeAddr (.forget v c) => ((NiceTree.forget v c).bagAt b).card - 1)
        (Finset.mem_univ (.forgetChild a))
    have hroot : (configs Q (c.rootBag.erase v)).card ≤ Q.maxDomSize ^ (W + 1) := by
      have hcard : (c.rootBag.erase v).card ≤ W + 1 := by
        have h1 : (c.rootBag.erase v).card ≤ c.rootBag.card := Finset.card_erase_le
        have h2 : c.rootBag.card ≤ c.width + 1 := c.bagAt_card_le_width_succ .here
        omega
      exact le_trans (card_configs_le Q _) (Nat.pow_le_pow_right hD hcard)
    have hih := ih W hWc
    simp only [numNiceLPEqs, NiceTree.numNodes]
    rw [Nat.add_mul, one_mul]; omega
  | join l r ihl ihr =>
    intro W hW
    have hWl : l.width ≤ W := by
      refine le_trans ?_ hW
      unfold NiceTree.width
      refine Finset.sup_le fun a _ => ?_
      exact Finset.le_sup
        (f := fun b : NodeAddr (.join l r) => ((NiceTree.join l r).bagAt b).card - 1)
        (Finset.mem_univ (.joinLeft a))
    have hWr : r.width ≤ W := by
      refine le_trans ?_ hW
      unfold NiceTree.width
      refine Finset.sup_le fun a _ => ?_
      exact Finset.le_sup
        (f := fun b : NodeAddr (.join l r) => ((NiceTree.join l r).bagAt b).card - 1)
        (Finset.mem_univ (.joinRight a))
    have hl_card : (configs Q l.rootBag).card ≤ Q.maxDomSize ^ (W + 1) :=
      le_trans (card_configs_le Q l.rootBag)
        (Nat.pow_le_pow_right hD (le_trans (l.bagAt_card_le_width_succ .here) (by omega)))
    have hr_card : (configs Q r.rootBag).card ≤ Q.maxDomSize ^ (W + 1) :=
      le_trans (card_configs_le Q r.rootBag)
        (Nat.pow_le_pow_right hD (le_trans (r.bagAt_card_le_width_succ .here) (by omega)))
    have h1 := ihl W hWl
    have h2 := ihr W hWr
    simp only [numNiceLPEqs, NiceTree.numNodes]
    rw [Nat.add_mul, Nat.add_mul, one_mul]; omega

/-- **Lemma 2.1 (Explicit 4-Case Conditional-Product Induction on `NiceTree`, `[KK15-E4]`):**
For every well-formed nice tree `t` and every linearly ordered field `𝕜`, every feasible point
`f ∈ nicePolytope Q t` is a convex combination of binary points in `nicePolytope Q t`:
- `Leaf`: direct convex combination `∑ K, f(here, K) · e_K`.
- `Forget`: pushforward of child convex combination (zero division).
- `Introduce`: conditional-product weights `λ_t · f(here, K') / f(child, K_t)`.
- `Join`: conditional-product weights `α_s · β_t / f(here, K)` over root-agreeing pairs `(s, t)`. -/
theorem kk15_lemma2_1_conditional_product {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] (Q : CSPInstance 𝕜) :
    ∀ (t : NiceTree (Fin Q.n)), t.IsWellFormed →
      nicePolytope Q t = convexHull 𝕜 (nicePolytope Q t ∩ {g | IsBinaryVec g}) := by
  intro t hwf
  refine Set.Subset.antisymm ?_
    (convexHull_min Set.inter_subset_left (convex_nicePolytope Q t))
  induction t with
  | leaf v =>
    intro f hf
    let eVec : {K // K ∈ configs Q {v}} → NiceVarIdx Q (.leaf v) → 𝕜 :=
      fun K idx => if idx.2.1 = K.1 then 1 else 0
    have he_mem : ∀ K : {K // K ∈ configs Q {v}},
        eVec K ∈ nicePolytope Q (.leaf v) ∩ {g | IsBinaryVec g} := fun K => by
      refine ⟨⟨?_, fun L => by dsimp only [eVec]; split_ifs <;> norm_num⟩,
        fun idx => by dsimp only [eVec]; split_ifs <;> simp⟩
      rw [Finset.sum_eq_single K]
      · simp [eVec]
      · intro L _ hne
        have : L.1 ≠ K.1 := fun h => hne (Subtype.ext h)
        simp [eVec, this]
      · intro h; exact absurd (Finset.mem_univ K) h
    have hf_eq : (∑ K : {K // K ∈ configs Q {v}}, f ⟨.here, K⟩ • eVec K) = f := by
      funext ⟨a, L⟩; cases a
      let L' : {K // K ∈ configs Q {v}} := L
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eVec]
      exact (Finset.sum_eq_single L'
        (fun K _ hne => by
          have : L.1 ≠ K.1 := fun h => hne (Subtype.ext h.symm)
          simp [this])
        (fun h => absurd (Finset.mem_univ L') h)).trans (by simp [L'])
    rw [← hf_eq]
    exact finset_sum_smul_mem_convexHull (fun K _ => hf.2 K) hf.1 (fun K _ => he_mem K)
  | forget v c ih =>
    intro f hf
    obtain ⟨r, w, g, hw_pos, hw_sum, hg_mem, hg_eq⟩ :=
      mem_convexHull_iff_exists_fin_pos.mp (ih hwf.2 hf.1)
    -- Pushforward each child binary solution `g t` onto `.forget v c`.
    let pushG : Fin r → NiceVarIdx Q (.forget v c) → 𝕜 := fun t idx =>
      match idx with
      | ⟨.here, K⟩ =>
        ∑ K' ∈ Finset.univ.filter (fun K' : {K' // K' ∈ configs Q c.rootBag} =>
          restrictCfg K'.1 (c.rootBag.erase v) = K.1), g t ⟨.here, K'⟩
      | ⟨.forgetChild a, K⟩ => g t ⟨a, K⟩
    have hpush_mem : ∀ t : Fin r,
        pushG t ∈ nicePolytope Q (.forget v c) ∩ {h | IsBinaryVec h} := by
      intro t
      have hgt := (hg_mem t).1
      have hbin := (hg_mem t).2
      obtain ⟨K0, ⟨_, hK0⟩, huniq⟩ := existsUnique_one_of_binary_sum_eq_one
        (s := Finset.univ) (f := fun K' => g t ⟨.here, K'⟩)
        (fun K' _ => hbin ⟨.here, K'⟩) (hgt.sum_eq_one .here)
      have hother : ∀ K' : {K' // K' ∈ configs Q c.rootBag}, K' ≠ K0 → g t ⟨.here, K'⟩ = 0 :=
        fun K' hne => (hbin ⟨.here, K'⟩).resolve_right fun h1 => hne (huniq K' ⟨Finset.mem_univ _, h1⟩)
      have hroot_val : ∀ K : {K // K ∈ configs Q (c.rootBag.erase v)},
          pushG t ⟨.here, K⟩ = if restrictCfg K0.1 (c.rootBag.erase v) = K.1 then 1 else 0 := by
        intro K; dsimp only [pushG]
        by_cases hK : restrictCfg K0.1 (c.rootBag.erase v) = K.1
        · rw [ite_eq_left_iff.mpr (fun hn => absurd hK hn)]
          exact (Finset.sum_eq_single K0
            (fun K' _ hne => hother K' hne)
            (fun h => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ K0, hK⟩) h)).trans hK0
        · simp only [hK, ↓reduceIte]
          refine Finset.sum_eq_zero fun K' hK' => hother K' ?_
          intro heq; exact hK (heq ▸ (Finset.mem_filter.mp hK').2)
      let M0 : {K // K ∈ configs Q (c.rootBag.erase v)} :=
        ⟨restrictCfg K0.1 (c.rootBag.erase v),
          restrictCfg_mem_configs (Finset.erase_subset v c.rootBag) K0.2⟩
      refine ⟨⟨hgt, ?_, fun K => ?_, fun K => rfl⟩, fun idx => ?_⟩
      · simp_rw [hroot_val]
        rw [Finset.sum_eq_single M0]
        · simp [M0]
        · intro K _ hne
          have : M0.1 ≠ K.1 := fun h => hne (Subtype.ext h.symm)
          simp [M0, this]
        · intro h; exact absurd (Finset.mem_univ M0) h
      · rw [hroot_val K]; split_ifs <;> norm_num
      · rcases idx with ⟨a, K⟩; cases a with
        | here => rw [hroot_val K]; split_ifs <;> simp
        | forgetChild a' => exact hbin ⟨a', K⟩
    have hcomb_eq : (∑ t : Fin r, w t • pushG t) = f := by
      funext ⟨a, K⟩; cases a with
      | here =>
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pushG, Finset.mul_sum]
        rw [Finset.sum_comm, hf.2.2.2 K]
        refine Finset.sum_congr rfl fun K' _ => ?_
        have := congrFun hg_eq ⟨.here, K'⟩
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, restrictForgetVec] using this
      | forgetChild a' =>
        have := congrFun hg_eq ⟨a', K⟩
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pushG, restrictForgetVec] using this
    rw [← hcomb_eq]
    exact sum_smul_mem_convexHull (fun t => le_of_lt (hw_pos t)) hw_sum hpush_mem
  | introduce v c ih =>
    intro f hf
    obtain ⟨r, w, g, hw_pos, hw_sum, hg_mem, hg_eq⟩ :=
      mem_convexHull_iff_exists_fin_pos.mp (ih hwf.2 hf.1)
    have hKt_ex : ∀ t : Fin r, ∃! K : {K // K ∈ configs Q c.rootBag}, g t ⟨.here, K⟩ = 1 :=
      fun t => by
        obtain ⟨K0, ⟨_, hK0⟩, huniq⟩ := existsUnique_one_of_binary_sum_eq_one
          (s := Finset.univ) (f := fun K => g t ⟨.here, K⟩)
          (fun K _ => (hg_mem t).2 ⟨.here, K⟩) ((hg_mem t).1.sum_eq_one .here)
        exact ⟨K0, hK0, fun K hK => huniq K ⟨Finset.mem_univ K, hK⟩⟩
    let Kt : Fin r → {K // K ∈ configs Q c.rootBag} := fun t => (hKt_ex t).choose
    have hKt_one : ∀ t, g t ⟨.here, Kt t⟩ = 1 := fun t => (hKt_ex t).choose_spec.1
    have hgt_root : ∀ t (K : {K // K ∈ configs Q c.rootBag}),
        g t ⟨.here, K⟩ = if (Kt t).1 = K.1 then 1 else 0 := fun t K => by
      by_cases h : (Kt t).1 = K.1
      · have hEq : Kt t = K := Subtype.ext h
        subst hEq; rw [ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]; exact hKt_one t
      · simp only [h, ↓reduceIte]
        exact ((hg_mem t).2 ⟨.here, K⟩).resolve_right fun h1 =>
          h (congrArg Subtype.val ((hKt_ex t).choose_spec.2 K h1).symm)
    have hchild_eq : ∀ K : {K // K ∈ configs Q c.rootBag},
        f ⟨.introChild .here, K⟩ =
          ∑ t ∈ Finset.univ.filter (fun t : Fin r => (Kt t).1 = K.1), w t := by
      intro K
      have h1 := congrFun hg_eq ⟨.here, K⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, restrictIntroVec] at h1
      rw [← h1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hgt_root t K]; split_ifs <;> ring
    have hchild_pos : ∀ t : Fin r, 0 < f ⟨.introChild .here, Kt t⟩ := fun t => by
      rw [hchild_eq (Kt t)]
      exact lt_of_lt_of_le (hw_pos t)
        (Finset.single_le_sum (fun s _ => le_of_lt (hw_pos s))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩))
    let J : Finset (Fin r × {K' // K' ∈ configs Q (insert v c.rootBag)}) :=
      Finset.univ.filter fun pair => restrictCfg pair.2.1 c.rootBag = (Kt pair.1).1
    let μ : Fin r × {K' // K' ∈ configs Q (insert v c.rootBag)} → 𝕜 :=
      fun pair => w pair.1 * f ⟨.here, pair.2⟩ / f ⟨.introChild .here, Kt pair.1⟩
    let extG : Fin r × {K' // K' ∈ configs Q (insert v c.rootBag)} →
        NiceVarIdx Q (.introduce v c) → 𝕜 :=
      fun pair idx => match idx with
        | ⟨.here, K'⟩ => if K'.1 = pair.2.1 then 1 else 0
        | ⟨.introChild a, K⟩ => g pair.1 ⟨a, K⟩
    have hμ_nonneg : ∀ pair ∈ J, 0 ≤ μ pair := fun pair _ =>
      div_nonneg (mul_nonneg (le_of_lt (hw_pos pair.1)) (hf.2.2.1 pair.2))
        (le_of_lt (hchild_pos pair.1))
    have hμ_fiber : ∀ t : Fin r,
        (∑ K' ∈ Finset.univ.filter (fun K' : {K' // K' ∈ configs Q (insert v c.rootBag)} =>
          restrictCfg K'.1 c.rootBag = (Kt t).1), μ (t, K')) = w t := by
      intro t
      have hne : f ⟨.introChild .here, Kt t⟩ ≠ 0 := ne_of_gt (hchild_pos t)
      calc (∑ K' ∈ Finset.univ.filter (fun K' : {K' // K' ∈ configs Q (insert v c.rootBag)} =>
              restrictCfg K'.1 c.rootBag = (Kt t).1),
              w t * f ⟨.here, K'⟩ / f ⟨.introChild .here, Kt t⟩)
          = w t * (∑ K' ∈ Finset.univ.filter (fun K' : {K' // K' ∈ configs Q (insert v c.rootBag)} =>
              restrictCfg K'.1 c.rootBag = (Kt t).1), f ⟨.here, K'⟩) /
              f ⟨.introChild .here, Kt t⟩ := by rw [← sum_div_eq, ← Finset.mul_sum]
        _ = w t * f ⟨.introChild .here, Kt t⟩ / f ⟨.introChild .here, Kt t⟩ := by
            rw [← hf.2.2.2 (Kt t)]
        _ = w t := mul_div_cancel_right₀ (w t) hne
    have hμ_sum : ∑ pair ∈ J, μ pair = 1 := by
      dsimp only [J]
      rw [sum_filter_prod (fun t K' => restrictCfg K'.1 c.rootBag = (Kt t).1) μ]
      simp_rw [hμ_fiber]
      exact hw_sum
    have hextG_mem : ∀ pair ∈ J,
        extG pair ∈ nicePolytope Q (.introduce v c) ∩ {h | IsBinaryVec h} := by
      intro pair hpair
      have hp_res : restrictCfg pair.2.1 c.rootBag = (Kt pair.1).1 := (Finset.mem_filter.mp hpair).2
      refine ⟨⟨(hg_mem pair.1).1, ?_, fun K' => by dsimp only [extG]; split_ifs <;> norm_num,
        fun K => ?_⟩, fun idx => ?_⟩
      · dsimp only [extG]
        rw [Finset.sum_eq_single pair.2]
        · simp
        · intro K' _ hne
          have : K'.1 ≠ pair.2.1 := fun h => hne (Subtype.ext h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ pair.2) h
      · change g pair.1 ⟨.here, K⟩ = ∑ K' ∈ Finset.univ.filter
          (fun K' : {K' // K' ∈ configs Q (insert v c.rootBag)} =>
            restrictCfg K'.1 c.rootBag = K.1), if K'.1 = pair.2.1 then 1 else 0
        rw [hgt_root pair.1 K]
        by_cases hK : (Kt pair.1).1 = K.1
        · rw [ite_eq_left_iff.mpr (fun hn => absurd hK hn)]
          have hin : pair.2 ∈ Finset.univ.filter
              (fun K' : {K' // K' ∈ configs Q (insert v c.rootBag)} =>
                restrictCfg K'.1 c.rootBag = K.1) := by
            simp [hp_res, hK]
          rw [Finset.sum_eq_single pair.2]
          · simp
          · intro K' _ hne
            have : K'.1 ≠ pair.2.1 := fun h => hne (Subtype.ext h)
            simp [this]
          · intro h; exact absurd hin h
        · simp only [hK, ↓reduceIte]
          refine (Finset.sum_eq_zero fun K' hK' => ?_).symm
          have hne : K'.1 ≠ pair.2.1 := fun heq => by
            have h1 := (Finset.mem_filter.mp hK').2
            rw [heq, hp_res] at h1; exact hK h1
          simp [hne]
      · rcases idx with ⟨a, K⟩; cases a with
        | here => dsimp only [extG]; split_ifs <;> simp
        | introChild a' => exact (hg_mem pair.1).2 ⟨a', K⟩
    have hcomb_eq : (∑ pair ∈ J, μ pair • extG pair) = f := by
      funext ⟨a, K⟩; cases a with
      | here =>
        let K' : {K // K ∈ configs Q (insert v c.rootBag)} := K
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, extG]
        let K0 : {K // K ∈ configs Q c.rootBag} :=
          ⟨restrictCfg K'.1 c.rootBag, restrictCfg_mem_configs (Finset.subset_insert v _) K'.2⟩
        dsimp only [J]
        rw [sum_filter_prod (fun t L => restrictCfg L.1 c.rootBag = (Kt t).1)
          (fun pair => μ pair * if K'.1 = pair.2.1 then 1 else 0)]
        have hinner : ∀ t : Fin r,
            (∑ L ∈ Finset.univ.filter (fun L : {L // L ∈ configs Q (insert v c.rootBag)} =>
              restrictCfg L.1 c.rootBag = (Kt t).1),
              μ (t, L) * if K'.1 = L.1 then 1 else 0) =
            if (Kt t).1 = K0.1 then w t * f ⟨.here, K'⟩ / f ⟨.introChild .here, K0⟩ else 0 := by
          intro t; by_cases hKt : (Kt t).1 = K0.1
          · rw [ite_eq_left_iff.mpr (fun hn => absurd hKt hn)]
            have hKt_eq : Kt t = K0 := Subtype.ext hKt
            have hK'_in : K' ∈ Finset.univ.filter
                (fun L : {L // L ∈ configs Q (insert v c.rootBag)} =>
                  restrictCfg L.1 c.rootBag = (Kt t).1) := by
              simp [K0, hKt]
            rw [Finset.sum_eq_single K']
            · simp [μ, hKt_eq]
            · intro L _ hne
              have : K'.1 ≠ L.1 := fun h => hne (Subtype.ext h.symm)
              simp [this]
            · intro h; exact absurd hK'_in h
          · simp only [hKt, ↓reduceIte]
            refine Finset.sum_eq_zero fun L hL => ?_
            have hne : K'.1 ≠ L.1 := fun heq => by
              have h1 := (Finset.mem_filter.mp hL).2
              rw [← heq] at h1; exact hKt h1.symm
            simp [hne]
        simp_rw [hinner]
        by_cases hf0 : f ⟨.introChild .here, K0⟩ = 0
        · have hno : ∀ t : Fin r, (Kt t).1 ≠ K0.1 := fun t hKt => by
            have hpos := hchild_pos t
            rw [Subtype.ext hKt, hf0] at hpos; exact lt_irrefl _ hpos
          have hLHS : ∑ t : Fin r,
              (if (Kt t).1 = K0.1 then w t * f ⟨.here, K'⟩ / f ⟨.introChild .here, K0⟩ else 0) = 0 :=
            Finset.sum_eq_zero fun t _ => by simp [hno t]
          have hfK'0 : f ⟨.here, K'⟩ = 0 := le_antisymm (by
            have hle : f ⟨.here, K'⟩ ≤ f ⟨.introChild .here, K0⟩ := by
              rw [hf.2.2.2 K0]
              exact Finset.single_le_sum (f := fun L => f ⟨.here, L⟩)
                (fun L _ => hf.2.2.1 L) (Finset.mem_filter.mpr ⟨Finset.mem_univ K', rfl⟩)
            linarith) (hf.2.2.1 K')
          rw [hLHS, hfK'0]
        · rw [← Finset.sum_filter]
          calc (∑ t ∈ Finset.univ.filter (fun t : Fin r => (Kt t).1 = K0.1),
                  w t * f ⟨.here, K'⟩ / f ⟨.introChild .here, K0⟩)
              = (∑ t ∈ Finset.univ.filter (fun t : Fin r => (Kt t).1 = K0.1), w t) *
                  f ⟨.here, K'⟩ / f ⟨.introChild .here, K0⟩ := by
                rw [← sum_div_eq, ← Finset.sum_mul]
            _ = f ⟨.introChild .here, K0⟩ * f ⟨.here, K'⟩ / f ⟨.introChild .here, K0⟩ := by
                rw [← hchild_eq K0]
            _ = f ⟨.here, K'⟩ := mul_div_cancel_left₀ _ hf0
      | introChild a' =>
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, extG]
        dsimp only [J]
        rw [sum_filter_prod (fun t L => restrictCfg L.1 c.rootBag = (Kt t).1)
          (fun pair => μ pair * g pair.1 ⟨a', K⟩)]
        have hstep : ∀ t : Fin r,
            (∑ L ∈ Finset.univ.filter (fun L : {L // L ∈ configs Q (insert v c.rootBag)} =>
              restrictCfg L.1 c.rootBag = (Kt t).1), μ (t, L) * g t ⟨a', K⟩) =
              w t * g t ⟨a', K⟩ := fun t => by rw [← Finset.sum_mul, hμ_fiber t]
        simp_rw [hstep]
        have h1 := congrFun hg_eq ⟨a', K⟩
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, restrictIntroVec] using h1
    rw [← hcomb_eq]
    exact finset_sum_smul_mem_convexHull hμ_nonneg hμ_sum hextG_mem
  | join l r ihl ihr =>
    intro f hf
    have hlr : l.rootBag = r.rootBag := hwf.1
    obtain ⟨rL, α, gL, hα_pos, hα_sum, hgL_mem, hgL_eq⟩ :=
      mem_convexHull_iff_exists_fin_pos.mp (ihl hwf.2.1 hf.1)
    obtain ⟨rR, β, gR, hβ_pos, hβ_sum, hgR_mem, hgR_eq⟩ :=
      mem_convexHull_iff_exists_fin_pos.mp (ihr hwf.2.2 hf.2.1)
    have hKL_ex : ∀ s : Fin rL, ∃! K : {K // K ∈ configs Q l.rootBag}, gL s ⟨.here, K⟩ = 1 :=
      fun s => by
        obtain ⟨K0, ⟨_, hK0⟩, huniq⟩ := existsUnique_one_of_binary_sum_eq_one
          (s := Finset.univ) (f := fun K => gL s ⟨.here, K⟩)
          (fun K _ => (hgL_mem s).2 ⟨.here, K⟩) ((hgL_mem s).1.sum_eq_one .here)
        exact ⟨K0, hK0, fun K hK => huniq K ⟨Finset.mem_univ K, hK⟩⟩
    have hKR_ex : ∀ t : Fin rR, ∃! K : {K // K ∈ configs Q r.rootBag}, gR t ⟨.here, K⟩ = 1 :=
      fun t => by
        obtain ⟨K0, ⟨_, hK0⟩, huniq⟩ := existsUnique_one_of_binary_sum_eq_one
          (s := Finset.univ) (f := fun K => gR t ⟨.here, K⟩)
          (fun K _ => (hgR_mem t).2 ⟨.here, K⟩) ((hgR_mem t).1.sum_eq_one .here)
        exact ⟨K0, hK0, fun K hK => huniq K ⟨Finset.mem_univ K, hK⟩⟩
    let KL : Fin rL → {K // K ∈ configs Q l.rootBag} := fun s => (hKL_ex s).choose
    let KR : Fin rR → {K // K ∈ configs Q r.rootBag} := fun t => (hKR_ex t).choose
    have hgL_root : ∀ s (K : {K // K ∈ configs Q l.rootBag}),
        gL s ⟨.here, K⟩ = if (KL s).1 = K.1 then 1 else 0 := fun s K => by
      by_cases h : (KL s).1 = K.1
      · have hEq : KL s = K := Subtype.ext h
        subst hEq; rw [ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]
        exact (hKL_ex s).choose_spec.1
      · simp only [h, ↓reduceIte]
        exact ((hgL_mem s).2 ⟨.here, K⟩).resolve_right fun h1 =>
          h (congrArg Subtype.val ((hKL_ex s).choose_spec.2 K h1).symm)
    have hgR_root : ∀ t (K : {K // K ∈ configs Q r.rootBag}),
        gR t ⟨.here, K⟩ = if (KR t).1 = K.1 then 1 else 0 := fun t K => by
      by_cases h : (KR t).1 = K.1
      · have hEq : KR t = K := Subtype.ext h
        subst hEq; rw [ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]
        exact (hKR_ex t).choose_spec.1
      · simp only [h, ↓reduceIte]
        exact ((hgR_mem t).2 ⟨.here, K⟩).resolve_right fun h1 =>
          h (congrArg Subtype.val ((hKR_ex t).choose_spec.2 K h1).symm)
    have hf_eq_L : ∀ K : {K // K ∈ configs Q l.rootBag},
        f ⟨.here, K⟩ = ∑ s ∈ Finset.univ.filter (fun s : Fin rL => (KL s).1 = K.1), α s := by
      intro K
      have h1 := congrFun hgL_eq ⟨.here, K⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, restrictJoinLeftVec] at h1
      rw [← hf.2.2.2.2.1 K, ← h1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hgL_root s K]; split_ifs <;> ring
    have hf_eq_R : ∀ K : {K // K ∈ configs Q l.rootBag},
        f ⟨.here, K⟩ = ∑ t ∈ Finset.univ.filter (fun t : Fin rR => (KR t).1 = K.1), β t := by
      intro K
      have hKR : K.1 ∈ configs Q r.rootBag := hlr ▸ K.2
      have h1 : (∑ t : Fin rR, β t * gR t ⟨.here, ⟨K.1, hKR⟩⟩) =
          f ⟨.joinRight .here, ⟨K.1, hKR⟩⟩ := by
        have hraw := congrFun hgR_eq ⟨.here, ⟨K.1, hKR⟩⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, restrictJoinRightVec] at hraw
        exact hraw
      have hjoinR : f ⟨.joinRight .here, ⟨K.1, hKR⟩⟩ = f ⟨.here, K⟩ :=
        hf.2.2.2.2.2 K.1 K.2 hKR
      rw [← hjoinR, ← h1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hval : gR t ⟨.here, ⟨K.1, hKR⟩⟩ = if (KR t).1 = K.1 then 1 else 0 :=
        hgR_root t ⟨K.1, hKR⟩
      exact (congrArg (β t * ·) hval).trans (by split_ifs <;> ring)
    have hf_pos_L : ∀ s : Fin rL, 0 < f ⟨.here, KL s⟩ := fun s => by
      rw [hf_eq_L (KL s)]
      exact lt_of_lt_of_le (hα_pos s)
        (Finset.single_le_sum (fun s' _ => le_of_lt (hα_pos s'))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ s, rfl⟩))
    let J : Finset (Fin rL × Fin rR) :=
      Finset.univ.filter fun pair => (KL pair.1).1 = (KR pair.2).1
    let μ : Fin rL × Fin rR → 𝕜 :=
      fun pair => α pair.1 * β pair.2 / f ⟨.here, KL pair.1⟩
    let joinG : Fin rL × Fin rR → NiceVarIdx Q (.join l r) → 𝕜 :=
      fun pair idx => match idx with
        | ⟨.here, K⟩ => if K.1 = (KL pair.1).1 then 1 else 0
        | ⟨.joinLeft a, K⟩ => gL pair.1 ⟨a, K⟩
        | ⟨.joinRight a, K⟩ => gR pair.2 ⟨a, K⟩
    have hμ_nonneg : ∀ pair ∈ J, 0 ≤ μ pair := fun pair _ =>
      div_nonneg (mul_nonneg (le_of_lt (hα_pos pair.1)) (le_of_lt (hβ_pos pair.2)))
        (le_of_lt (hf_pos_L pair.1))
    have hμ_fiber_L : ∀ s : Fin rL,
        (∑ t ∈ Finset.univ.filter (fun t : Fin rR => (KL s).1 = (KR t).1), μ (s, t)) = α s := by
      intro s
      have hne : f ⟨.here, KL s⟩ ≠ 0 := ne_of_gt (hf_pos_L s)
      have hfilt : Finset.univ.filter (fun t : Fin rR => (KL s).1 = (KR t).1) =
          Finset.univ.filter (fun t : Fin rR => (KR t).1 = (KL s).1) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact eq_comm
      rw [hfilt]
      calc (∑ t ∈ Finset.univ.filter (fun t : Fin rR => (KR t).1 = (KL s).1),
              α s * β t / f ⟨.here, KL s⟩)
          = α s * (∑ t ∈ Finset.univ.filter (fun t : Fin rR => (KR t).1 = (KL s).1), β t) /
              f ⟨.here, KL s⟩ := by rw [← sum_div_eq, ← Finset.mul_sum]
        _ = α s * f ⟨.here, KL s⟩ / f ⟨.here, KL s⟩ := by rw [← hf_eq_R (KL s)]
        _ = α s := mul_div_cancel_right₀ (α s) hne
    have hμ_fiber_R : ∀ t : Fin rR,
        (∑ s ∈ Finset.univ.filter (fun s : Fin rL => (KL s).1 = (KR t).1), μ (s, t)) = β t := by
      intro t
      let KtL : {K // K ∈ configs Q l.rootBag} := ⟨(KR t).1, hlr.symm ▸ (KR t).2⟩
      have hpos : 0 < f ⟨.here, KtL⟩ := by
        rw [hf_eq_R KtL]
        exact lt_of_lt_of_le (hβ_pos t)
          (Finset.single_le_sum (fun t' _ => le_of_lt (hβ_pos t'))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩))
      have hne : f ⟨.here, KtL⟩ ≠ 0 := ne_of_gt hpos
      have hcongr : (∑ s ∈ Finset.univ.filter (fun s : Fin rL => (KL s).1 = (KR t).1), μ (s, t)) =
          ∑ s ∈ Finset.univ.filter (fun s : Fin rL => (KL s).1 = KtL.1),
            α s * β t / f ⟨.here, KtL⟩ := by
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs' : KL s = KtL := Subtype.ext (Finset.mem_filter.mp hs).2
        simp [μ, hs']
      rw [hcongr, ← sum_div_eq, ← Finset.sum_mul, ← hf_eq_L KtL]
      exact mul_div_cancel_left₀ (β t) hne
    have hμ_sum : ∑ pair ∈ J, μ pair = 1 := by
      dsimp only [J]
      rw [sum_filter_prod (fun s t => (KL s).1 = (KR t).1) μ]
      simp_rw [hμ_fiber_L]
      exact hα_sum
    have hjoinG_mem : ∀ pair ∈ J,
        joinG pair ∈ nicePolytope Q (.join l r) ∩ {h | IsBinaryVec h} := by
      intro pair hpair
      have heq_K : (KL pair.1).1 = (KR pair.2).1 := (Finset.mem_filter.mp hpair).2
      refine ⟨⟨(hgL_mem pair.1).1, (hgR_mem pair.2).1, ?_,
        fun K => by dsimp only [joinG]; split_ifs <;> norm_num,
        fun K => ?_, fun K hL hR => ?_⟩, fun idx => ?_⟩
      · dsimp only [joinG]
        rw [Finset.sum_eq_single (KL pair.1)]
        · simp
        · intro K _ hne
          have : K.1 ≠ (KL pair.1).1 := fun h => hne (Subtype.ext h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ (KL pair.1)) h
      · change gL pair.1 ⟨.here, K⟩ = if K.1 = (KL pair.1).1 then 1 else 0
        rw [hgL_root pair.1 K]
        by_cases h : (KL pair.1).1 = K.1
        · rw [h]
        · simp [h, Ne.symm h]
      · change gR pair.2 ⟨.here, ⟨K, hR⟩⟩ = if K = (KL pair.1).1 then 1 else 0
        have hR' := hgR_root pair.2 ⟨K, hR⟩
        refine hR'.trans ?_
        rw [← heq_K]
        by_cases h : (KL pair.1).1 = K
        · rw [h]
        · simp [h, Ne.symm h]
      · rcases idx with ⟨a, K⟩; cases a with
        | here => dsimp only [joinG]; split_ifs <;> simp
        | joinLeft a' => exact (hgL_mem pair.1).2 ⟨a', K⟩
        | joinRight a' => exact (hgR_mem pair.2).2 ⟨a', K⟩
    have hcomb_eq : (∑ pair ∈ J, μ pair • joinG pair) = f := by
      funext ⟨a, K⟩; cases a with
      | here =>
        let K' : {K // K ∈ configs Q l.rootBag} := K
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, joinG]
        dsimp only [J]
        rw [sum_filter_prod (fun s t => (KL s).1 = (KR t).1)
          (fun pair => μ pair * if K'.1 = (KL pair.1).1 then 1 else 0)]
        have hstep : ∀ s : Fin rL,
            (∑ t ∈ Finset.univ.filter (fun t : Fin rR => (KL s).1 = (KR t).1),
              μ (s, t) * if K'.1 = (KL s).1 then 1 else 0) = if K'.1 = (KL s).1 then α s else 0 := by
          intro s; rw [← Finset.sum_mul, hμ_fiber_L s]; split_ifs <;> ring
        simp_rw [hstep]
        change (∑ s : Fin rL, if K'.1 = (KL s).1 then α s else 0) = f ⟨.here, K'⟩
        rw [hf_eq_L K', Finset.sum_filter]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases h : K'.1 = (KL s).1
        · rw [h]
        · simp [h, Ne.symm h]
      | joinLeft a' =>
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, joinG]
        dsimp only [J]
        rw [sum_filter_prod (fun s t => (KL s).1 = (KR t).1)
          (fun pair => μ pair * gL pair.1 ⟨a', K⟩)]
        have hstep : ∀ s : Fin rL,
            (∑ t ∈ Finset.univ.filter (fun t : Fin rR => (KL s).1 = (KR t).1),
              μ (s, t) * gL s ⟨a', K⟩) = α s * gL s ⟨a', K⟩ :=
          fun s => by rw [← Finset.sum_mul, hμ_fiber_L s]
        simp_rw [hstep]
        have h1 := congrFun hgL_eq ⟨a', K⟩
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, restrictJoinLeftVec] using h1
      | joinRight a' =>
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, joinG]
        dsimp only [J]
        rw [sum_filter_prod_right (fun s t => (KL s).1 = (KR t).1)
          (fun pair => μ pair * gR pair.2 ⟨a', K⟩)]
        have hstep : ∀ t : Fin rR,
            (∑ s ∈ Finset.univ.filter (fun s : Fin rL => (KL s).1 = (KR t).1),
              μ (s, t) * gR t ⟨a', K⟩) = β t * gR t ⟨a', K⟩ :=
          fun t => by rw [← Finset.sum_mul, hμ_fiber_R t]
        simp_rw [hstep]
        have h1 := congrFun hgR_eq ⟨a', K⟩
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, restrictJoinRightVec] using h1
    rw [← hcomb_eq]
    exact finset_sum_smul_mem_convexHull hμ_nonneg hμ_sum hjoinG_mem

/-- Reindex `NiceVarIdx Q N.tree` onto `EdgeVarIdx Q N.toTreeDecomp` via `NodeAddr.equivFin`. -/
def niceToEdgeIdxEquiv {𝕜 : Type*} [DecidableEq 𝕜] (Q : CSPInstance 𝕜)
    (N : NiceTreeDecomp Q.constraintGraph) :
    NiceVarIdx Q N.tree ≃ EdgeVarIdx Q N.toTreeDecomp :=
  let e := NodeAddr.equivFin N.tree
  { toFun := fun ⟨a, K⟩ =>
      ⟨e a, ⟨K.1, by
        have hK := K.2
        simpa only [NiceTreeDecomp.toTreeDecomp, e, Equiv.symm_apply_apply] using hK⟩⟩
    invFun := fun ⟨i, K⟩ => ⟨e.symm i, K⟩
    left_inv := fun ⟨a, K⟩ => by
      have hN : ∀ {a1 a2 : NodeAddr N.tree} (ha : a1 = a2)
          (K1 : {K // K ∈ configs Q (N.tree.bagAt a1)})
          (K2 : {K // K ∈ configs Q (N.tree.bagAt a2)}),
          K1.1 = K2.1 → (⟨a1, K1⟩ : NiceVarIdx Q N.tree) = ⟨a2, K2⟩ := by
        rintro a1 _ rfl K1 K2 hval; exact congrArg (Sigma.mk a1) (Subtype.ext hval)
      exact hN (e.symm_apply_apply a) _ _ rfl
    right_inv := fun ⟨i, K⟩ => by
      have hE : ∀ {i1 i2 : Fin N.toTreeDecomp.numNodes} (hi : i1 = i2)
          (K1 : {K // K ∈ configs Q (N.toTreeDecomp.bag i1)})
          (K2 : {K // K ∈ configs Q (N.toTreeDecomp.bag i2)}),
          K1.1 = K2.1 → (⟨i1, K1⟩ : EdgeVarIdx Q N.toTreeDecomp) = ⟨i2, K2⟩ := by
        rintro i1 _ rfl K1 K2 hval; exact congrArg (Sigma.mk i1) (Subtype.ext hval)
      exact hE (e.apply_symm_apply i) _ _ rfl }

/-- Linear isomorphism `(NiceVarIdx Q N.tree → 𝕜) ≃ₗ[𝕜] (EdgeVarIdx Q N.toTreeDecomp → 𝕜)`. -/
def reindexNiceToEdge {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (Q : CSPInstance 𝕜) (N : NiceTreeDecomp Q.constraintGraph) :
    (NiceVarIdx Q N.tree → 𝕜) ≃ₗ[𝕜] (EdgeVarIdx Q N.toTreeDecomp → 𝕜) :=
  LinearEquiv.funCongrLeft 𝕜 𝕜 (niceToEdgeIdxEquiv Q N).symm

/-- Helper evaluating `reindexNiceToEdge Q N f` at `⟨NodeAddr.equivFin N.tree a, K⟩`. -/
theorem reindexNiceToEdge_apply_equiv {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] (Q : CSPInstance 𝕜) (N : NiceTreeDecomp Q.constraintGraph)
    (f : NiceVarIdx Q N.tree → 𝕜) (a : NodeAddr N.tree)
    (K : {K // K ∈ configs Q (N.tree.bagAt a)}) :
    reindexNiceToEdge Q N f
      ⟨NodeAddr.equivFin N.tree a,
        ⟨K.1, by
          have hK := K.2
          simpa only [NiceTreeDecomp.toTreeDecomp, Equiv.symm_apply_apply] using hK⟩⟩ =
      f ⟨a, K⟩ := by
  change f ((niceToEdgeIdxEquiv Q N).symm (niceToEdgeIdxEquiv Q N ⟨a, K⟩)) = f ⟨a, K⟩
  rw [(niceToEdgeIdxEquiv Q N).symm_apply_apply]

/-- Helper evaluating `reindexNiceToEdge Q N f` at `⟨i, K⟩`. -/
theorem reindexNiceToEdge_apply {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (Q : CSPInstance 𝕜) (N : NiceTreeDecomp Q.constraintGraph)
    (f : NiceVarIdx Q N.tree → 𝕜) (i : Fin N.toTreeDecomp.numNodes)
    (K : {K // K ∈ configs Q (N.toTreeDecomp.bag i)}) :
    reindexNiceToEdge Q N f ⟨i, K⟩ = f ⟨(NodeAddr.equivFin N.tree).symm i, K⟩ := rfl

/-- Every non-root `NodeAddr` has a `some` parent. -/
theorem parent?_eq_some_of_ne_here {V : Type} :
    ∀ {t : NiceTree V} {a : NodeAddr t}, a ≠ .here → ∃ p, NodeAddr.parent? a = some p
  | _, .here, h => absurd rfl h
  | _, .introChild _, _ => ⟨_, rfl⟩
  | _, .forgetChild _, _ => ⟨_, rfl⟩
  | _, .joinLeft _, _ => ⟨_, rfl⟩
  | _, .joinRight _, _ => ⟨_, rfl⟩

/-- Helper: parent relation inside an `.introduce v c` child lifts from `c`. -/
theorem isParent_introChild_of_ne_here {V : Type} {v : V} {c : NiceTree V}
    {p : NodeAddr (.introduce v c)} {a' : NodeAddr c} (hne : a' ≠ .here)
    (hpa : NiceTree.IsParent p (.introChild a')) :
    ∃ p' : NodeAddr c, p = .introChild p' ∧ NiceTree.IsParent p' a' := by
  obtain ⟨p', hp'⟩ := parent?_eq_some_of_ne_here hne
  simp only [NiceTree.IsParent, NodeAddr.parent?, hp', Option.elim_some, Option.some.injEq] at hpa
  exact ⟨p', hpa.symm, hp'⟩

/-- Helper: parent relation inside a `.forget v c` child lifts from `c`. -/
theorem isParent_forgetChild_of_ne_here {V : Type} {v : V} {c : NiceTree V}
    {p : NodeAddr (.forget v c)} {a' : NodeAddr c} (hne : a' ≠ .here)
    (hpa : NiceTree.IsParent p (.forgetChild a')) :
    ∃ p' : NodeAddr c, p = .forgetChild p' ∧ NiceTree.IsParent p' a' := by
  obtain ⟨p', hp'⟩ := parent?_eq_some_of_ne_here hne
  simp only [NiceTree.IsParent, NodeAddr.parent?, hp', Option.elim_some, Option.some.injEq] at hpa
  exact ⟨p', hpa.symm, hp'⟩

/-- Helper: parent relation inside a `.join l r` left child lifts from `l`. -/
theorem isParent_joinLeft_of_ne_here {V : Type} {l r : NiceTree V}
    {p : NodeAddr (.join l r)} {a' : NodeAddr l} (hne : a' ≠ .here)
    (hpa : NiceTree.IsParent p (.joinLeft a')) :
    ∃ p' : NodeAddr l, p = .joinLeft p' ∧ NiceTree.IsParent p' a' := by
  obtain ⟨p', hp'⟩ := parent?_eq_some_of_ne_here hne
  simp only [NiceTree.IsParent, NodeAddr.parent?, hp', Option.elim_some, Option.some.injEq] at hpa
  exact ⟨p', hpa.symm, hp'⟩

/-- Helper: parent relation inside a `.join l r` right child lifts from `r`. -/
theorem isParent_joinRight_of_ne_here {V : Type} {l r : NiceTree V}
    {p : NodeAddr (.join l r)} {a' : NodeAddr r} (hne : a' ≠ .here)
    (hpa : NiceTree.IsParent p (.joinRight a')) :
    ∃ p' : NodeAddr r, p = .joinRight p' ∧ NiceTree.IsParent p' a' := by
  obtain ⟨p', hp'⟩ := parent?_eq_some_of_ne_here hne
  simp only [NiceTree.IsParent, NodeAddr.parent?, hp', Option.elim_some, Option.some.injEq] at hpa
  exact ⟨p', hpa.symm, hp'⟩

/-- Helper: congruence of filtered sums over `configs Q B₁` and `configs Q B₂` when `B₁ = B₂`. -/
theorem sum_configs_filter_congr {𝕜 : Type*} [AddCommMonoid 𝕜] [DecidableEq 𝕜]
    {Q : CSPInstance 𝕜} {B₁ B₂ : Finset (Fin Q.n)} (hB : B₁ = B₂)
    (p : (Fin Q.n → Option 𝕜) → Prop) [DecidablePred p]
    (g₁ : {L // L ∈ configs Q B₁} → 𝕜) (g₂ : {L // L ∈ configs Q B₂} → 𝕜)
    (hg : ∀ (L : Fin Q.n → Option 𝕜) (h1 : L ∈ configs Q B₁) (h2 : L ∈ configs Q B₂),
      g₁ ⟨L, h1⟩ = g₂ ⟨L, h2⟩) :
    (∑ L ∈ Finset.univ.filter (fun L : {L // L ∈ configs Q B₁} => p L.1), g₁ L) =
      ∑ L ∈ Finset.univ.filter (fun L : {L // L ∈ configs Q B₂} => p L.1), g₂ L := by
  subst hB
  exact Finset.sum_congr rfl fun L _ => hg L.1 L.2 L.2

/-- Helper: congruence of total sums over `configs Q B₁` and `configs Q B₂` when `B₁ = B₂`. -/
theorem sum_configs_congr {𝕜 : Type*} [AddCommMonoid 𝕜] [DecidableEq 𝕜]
    {Q : CSPInstance 𝕜} {B₁ B₂ : Finset (Fin Q.n)} (hB : B₁ = B₂)
    (g₁ : {L // L ∈ configs Q B₁} → 𝕜) (g₂ : {L // L ∈ configs Q B₂} → 𝕜)
    (hg : ∀ (L : Fin Q.n → Option 𝕜) (h1 : L ∈ configs Q B₁) (h2 : L ∈ configs Q B₂),
      g₁ ⟨L, h1⟩ = g₂ ⟨L, h2⟩) :
    (∑ L : {L // L ∈ configs Q B₁}, g₁ L) = ∑ L : {L // L ∈ configs Q B₂}, g₂ L := by
  subst hB
  exact Finset.sum_congr rfl fun L _ => hg L.1 L.2 L.2

/-- Helper: filtering `K(B)` by `restrictCfg L U = K` when `U = B` evaluates to `g ⟨K, hK⟩`. -/
theorem sum_filter_restrictCfg_self {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {Q : CSPInstance 𝕜} {B U : Finset (Fin Q.n)} (hUB : U = B)
    (g : {L // L ∈ configs Q B} → 𝕜) (K : Fin Q.n → Option 𝕜) (hK : K ∈ configs Q B) :
    (∑ L ∈ Finset.univ.filter (fun L : {L // L ∈ configs Q B} =>
      restrictCfg L.1 U = K), g L) = g ⟨K, hK⟩ := by
  subst hUB
  exact Finset.sum_eq_single (a := (⟨K, hK⟩ : {L // L ∈ configs Q U}))
    (fun L hL hne => by
      have h1 := (Finset.mem_filter.mp hL).2
      rw [restrictCfg_eq_self_of_mem_configs L.2] at h1
      exact absurd (Subtype.ext h1) hne)
    (fun hnot => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨K, hK⟩ : {L // L ∈ configs Q U}),
      restrictCfg_eq_self_of_mem_configs hK⟩) hnot)

/-- Exact parent-child characterization of `InNiceLP Q t f`: equivalent to `(4)`, nonnegativity,
and edge-marginal equality on every parent-child edge of `t.toSimpleGraph`. -/
theorem inNiceLP_iff_parent_marginals {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] (Q : CSPInstance 𝕜) :
    ∀ (t : NiceTree (Fin Q.n)), t.IsWellFormed → ∀ f : NiceVarIdx Q t → 𝕜,
      InNiceLP Q t f ↔
        (∀ a : NodeAddr t, ∑ K : {K // K ∈ configs Q (t.bagAt a)}, f ⟨a, K⟩ = 1) ∧
        (∀ idx : NiceVarIdx Q t, 0 ≤ f idx) ∧
        (∀ p a : NodeAddr t, NiceTree.IsParent p a →
          ∀ K : {K // K ∈ configs Q (t.bagAt p ∩ t.bagAt a)},
            (∑ L ∈ Finset.univ.filter (fun L : {L // L ∈ configs Q (t.bagAt p)} =>
              restrictCfg L.1 (t.bagAt p ∩ t.bagAt a) = K.1), f ⟨p, L⟩) =
            (∑ L ∈ Finset.univ.filter (fun L : {L // L ∈ configs Q (t.bagAt a)} =>
              restrictCfg L.1 (t.bagAt p ∩ t.bagAt a) = K.1), f ⟨a, L⟩)) := by
  intro t
  induction t with
  | leaf v =>
    intro _ f
    constructor
    · intro hf
      refine ⟨fun .here => hf.1, fun ⟨.here, K⟩ => hf.2 K, fun p a hpa => ?_⟩
      cases p; cases a; simp [NiceTree.IsParent, NodeAddr.parent?] at hpa
    · rintro ⟨hsum, h0, _⟩
      exact ⟨hsum .here, fun K => h0 ⟨.here, K⟩⟩
  | introduce v c ih =>
    intro hwf f
    have hinter : insert v c.rootBag ∩ c.rootBag = c.rootBag :=
      Finset.inter_eq_right.mpr (Finset.subset_insert v c.rootBag)
    have hchild_iff := ih hwf.2 (restrictIntroVec f)
    constructor
    · intro hf
      obtain ⟨hsum_c, h0_c, hpar_c⟩ := hchild_iff.mp hf.1
      refine ⟨fun a => match a with | .here => hf.2.1 | .introChild a' => hsum_c a',
        fun idx => hf.nonneg idx, fun p a hpa K => ?_⟩
      cases a with
      | here => simp [NiceTree.IsParent, NodeAddr.parent?] at hpa
      | introChild a' =>
        by_cases ha' : a' = .here
        · subst ha'
          have hp : p = .here := by
            simp only [NiceTree.IsParent, NodeAddr.parent?, Option.some.injEq] at hpa; exact hpa.symm
          subst hp
          let Kv : Fin Q.n → Option 𝕜 := K.1
          have hK_c : Kv ∈ configs Q c.rootBag := by
            have hK : Kv ∈ configs Q (insert v c.rootBag ∩ c.rootBag) := K.2
            rwa [hinter] at hK
          have hRHS : (∑ L ∈ Finset.univ.filter (fun L : {L // L ∈ configs Q c.rootBag} =>
              restrictCfg L.1 (insert v c.rootBag ∩ c.rootBag) = Kv), f ⟨.introChild .here, L⟩) =
              f ⟨.introChild .here, ⟨Kv, hK_c⟩⟩ :=
            sum_filter_restrictCfg_self hinter (fun L => f ⟨.introChild .here, L⟩) Kv hK_c
          have hLHS : (∑ L ∈ Finset.univ.filter (fun L : {L // L ∈ configs Q (insert v c.rootBag)} =>
              restrictCfg L.1 (insert v c.rootBag ∩ c.rootBag) = Kv), f ⟨.here, L⟩) =
              f ⟨.introChild .here, ⟨Kv, hK_c⟩⟩ :=
            (Finset.sum_congr (by ext L; simp [hinter]) (fun _ _ => rfl)).trans
              (hf.2.2.2 ⟨Kv, hK_c⟩).symm
          exact hLHS.trans hRHS.symm
        · obtain ⟨p', rfl, hp'⟩ := isParent_introChild_of_ne_here ha' hpa
          exact hpar_c p' a' hp' K
    · rintro ⟨hsum, h0, hpar⟩
      have hc : InNiceLP Q c (restrictIntroVec f) := hchild_iff.mpr
        ⟨fun a => hsum (.introChild a), fun ⟨a, K⟩ => h0 ⟨.introChild a, K⟩,
          fun p' a' hpa' K => hpar (.introChild p') (.introChild a')
            (by
              change NodeAddr.parent? a' = some p' at hpa'
              simp only [NiceTree.IsParent, NodeAddr.parent?, hpa', Option.elim_some]) K⟩
      refine ⟨hc, hsum .here, fun K => h0 ⟨.here, K⟩, fun K => ?_⟩
      have hK_inter : K.1 ∈ configs Q ((NiceTree.introduce v c).bagAt .here ∩
          (NiceTree.introduce v c).bagAt (.introChild .here)) := by
        have hK := K.2
        simpa only [NiceTree.bagAt, NiceTree.subtreeAt, NiceTree.rootBag, hinter] using hK
      have hpe : (∑ L ∈ Finset.univ.filter (fun L : {L // L ∈ configs Q (insert v c.rootBag)} =>
          restrictCfg L.1 (insert v c.rootBag ∩ c.rootBag) = K.1), f ⟨.here, L⟩) =
        (∑ L ∈ Finset.univ.filter (fun L : {L // L ∈ configs Q c.rootBag} =>
          restrictCfg L.1 (insert v c.rootBag ∩ c.rootBag) = K.1), f ⟨.introChild .here, L⟩) :=
        hpar .here (.introChild .here) (by simp [NiceTree.IsParent, NodeAddr.parent?]) ⟨K.1, hK_inter⟩
      have hRHS := sum_filter_restrictCfg_self hinter (fun L => f ⟨.introChild .here, L⟩) K.1 K.2
      exact (hRHS.symm.trans hpe.symm).trans
        (Finset.sum_congr (by ext L; simp [hinter]) (fun _ _ => rfl))
  | forget v c ih =>
    intro hwf f
    have hinter : c.rootBag.erase v ∩ c.rootBag = c.rootBag.erase v :=
      Finset.inter_eq_left.mpr (Finset.erase_subset v c.rootBag)
    have hchild_iff := ih hwf.2 (restrictForgetVec f)
    constructor
    · intro hf
      obtain ⟨hsum_c, h0_c, hpar_c⟩ := hchild_iff.mp hf.1
      refine ⟨fun a => match a with | .here => hf.2.1 | .forgetChild a' => hsum_c a',
        fun idx => hf.nonneg idx, fun p a hpa K => ?_⟩
      cases a with
      | here => simp [NiceTree.IsParent, NodeAddr.parent?] at hpa
      | forgetChild a' =>
        by_cases ha' : a' = .here
        · subst ha'
          have hp : p = .here := by
            simp only [NiceTree.IsParent, NodeAddr.parent?, Option.some.injEq] at hpa; exact hpa.symm
          subst hp
          let Kv : Fin Q.n → Option 𝕜 := K.1
          have hK_r : Kv ∈ configs Q (c.rootBag.erase v) := by
            have hK : Kv ∈ configs Q (c.rootBag.erase v ∩ c.rootBag) := K.2
            rwa [hinter] at hK
          have hLHS : (∑ L ∈ Finset.univ.filter (fun L : {L // L ∈ configs Q (c.rootBag.erase v)} =>
              restrictCfg L.1 (c.rootBag.erase v ∩ c.rootBag) = Kv), f ⟨.here, L⟩) =
              f ⟨.here, ⟨Kv, hK_r⟩⟩ :=
            sum_filter_restrictCfg_self hinter (fun L => f ⟨.here, L⟩) Kv hK_r
          have hRHS : f ⟨.here, ⟨Kv, hK_r⟩⟩ =
              ∑ L ∈ Finset.univ.filter (fun L : {L // L ∈ configs Q c.rootBag} =>
                restrictCfg L.1 (c.rootBag.erase v ∩ c.rootBag) = Kv), f ⟨.forgetChild .here, L⟩ :=
            (hf.2.2.2 ⟨Kv, hK_r⟩).trans (Finset.sum_congr (by ext L; simp [hinter]) (fun _ _ => rfl))
          exact hLHS.trans hRHS
        · obtain ⟨p', rfl, hp'⟩ := isParent_forgetChild_of_ne_here ha' hpa
          exact hpar_c p' a' hp' K
    · rintro ⟨hsum, h0, hpar⟩
      have hc : InNiceLP Q c (restrictForgetVec f) := hchild_iff.mpr
        ⟨fun a => hsum (.forgetChild a), fun ⟨a, K⟩ => h0 ⟨.forgetChild a, K⟩,
          fun p' a' hpa' K => hpar (.forgetChild p') (.forgetChild a')
            (by
              change NodeAddr.parent? a' = some p' at hpa'
              simp only [NiceTree.IsParent, NodeAddr.parent?, hpa', Option.elim_some]) K⟩
      refine ⟨hc, hsum .here, fun K => h0 ⟨.here, K⟩, fun K => ?_⟩
      have hK_inter : K.1 ∈ configs Q ((NiceTree.forget v c).bagAt .here ∩
          (NiceTree.forget v c).bagAt (.forgetChild .here)) := by
        have hK := K.2
        simpa only [NiceTree.bagAt, NiceTree.subtreeAt, NiceTree.rootBag, hinter] using hK
      have hpe : (∑ L ∈ Finset.univ.filter (fun L : {L // L ∈ configs Q (c.rootBag.erase v)} =>
          restrictCfg L.1 (c.rootBag.erase v ∩ c.rootBag) = K.1), f ⟨.here, L⟩) =
        (∑ L ∈ Finset.univ.filter (fun L : {L // L ∈ configs Q c.rootBag} =>
          restrictCfg L.1 (c.rootBag.erase v ∩ c.rootBag) = K.1), f ⟨.forgetChild .here, L⟩) :=
        hpar .here (.forgetChild .here) (by simp [NiceTree.IsParent, NodeAddr.parent?]) ⟨K.1, hK_inter⟩
      have hLHS := sum_filter_restrictCfg_self hinter (fun L => f ⟨.here, L⟩) K.1 K.2
      exact (hLHS.symm.trans hpe).trans
        (Finset.sum_congr (by ext L; simp [hinter]) (fun _ _ => rfl))
  | join l r ihl ihr =>
    intro hwf f
    have hlr : l.rootBag = r.rootBag := hwf.1
    have hL_iff := ihl hwf.2.1 (restrictJoinLeftVec f)
    have hR_iff := ihr hwf.2.2 (restrictJoinRightVec f)
    constructor
    · intro hf
      obtain ⟨hsumL, h0L, hparL⟩ := hL_iff.mp hf.1
      obtain ⟨hsumR, h0R, hparR⟩ := hR_iff.mp hf.2.1
      refine ⟨fun a => match a with
          | .here => hf.2.2.1 | .joinLeft a' => hsumL a' | .joinRight a' => hsumR a',
        fun idx => hf.nonneg idx, fun p a hpa K => ?_⟩
      cases a with
      | here => simp [NiceTree.IsParent, NodeAddr.parent?] at hpa
      | joinLeft a' =>
        by_cases ha' : a' = .here
        · subst ha'
          have hp : p = .here := by
            simp only [NiceTree.IsParent, NodeAddr.parent?, Option.some.injEq] at hpa; exact hpa.symm
          subst hp
          let Kv : Fin Q.n → Option 𝕜 := K.1
          have hKL : Kv ∈ configs Q l.rootBag := by
            have hK : Kv ∈ configs Q (l.rootBag ∩ l.rootBag) := K.2
            rwa [Finset.inter_self] at hK
          have h1 := sum_filter_restrictCfg_self (Finset.inter_self l.rootBag)
            (fun L => f ⟨.here, L⟩) Kv hKL
          have h2 := sum_filter_restrictCfg_self (Finset.inter_self l.rootBag)
            (fun L => f ⟨.joinLeft .here, L⟩) Kv hKL
          exact (h1.trans (hf.2.2.2.2.1 ⟨Kv, hKL⟩).symm).trans h2.symm
        · obtain ⟨p', rfl, hp'⟩ := isParent_joinLeft_of_ne_here ha' hpa
          exact hparL p' a' hp' K
      | joinRight a' =>
        by_cases ha' : a' = .here
        · subst ha'
          have hp : p = .here := by
            simp only [NiceTree.IsParent, NodeAddr.parent?, Option.some.injEq] at hpa; exact hpa.symm
          subst hp
          let Kv : Fin Q.n → Option 𝕜 := K.1
          have hinterL : l.rootBag ∩ r.rootBag = l.rootBag := by simp [hlr]
          have hinterR : l.rootBag ∩ r.rootBag = r.rootBag := by simp [hlr]
          have hKL : Kv ∈ configs Q l.rootBag := by
            have hK : Kv ∈ configs Q (l.rootBag ∩ r.rootBag) := K.2
            rwa [hinterL] at hK
          have hKR : Kv ∈ configs Q r.rootBag := by
            have hK : Kv ∈ configs Q (l.rootBag ∩ r.rootBag) := K.2
            rwa [hinterR] at hK
          have h1 := sum_filter_restrictCfg_self hinterL (fun L => f ⟨.here, L⟩) Kv hKL
          have h2 := sum_filter_restrictCfg_self hinterR (fun L => f ⟨.joinRight .here, L⟩) Kv hKR
          exact (h1.trans (hf.2.2.2.2.2 Kv hKL hKR).symm).trans h2.symm
        · obtain ⟨p', rfl, hp'⟩ := isParent_joinRight_of_ne_here ha' hpa
          exact hparR p' a' hp' K
    · rintro ⟨hsum, h0, hpar⟩
      have hl : InNiceLP Q l (restrictJoinLeftVec f) := hL_iff.mpr
        ⟨fun a => hsum (.joinLeft a), fun ⟨a, K⟩ => h0 ⟨.joinLeft a, K⟩,
          fun p' a' hpa' K => hpar (.joinLeft p') (.joinLeft a')
            (by
              change NodeAddr.parent? a' = some p' at hpa'
              simp only [NiceTree.IsParent, NodeAddr.parent?, hpa', Option.elim_some]) K⟩
      have hr : InNiceLP Q r (restrictJoinRightVec f) := hR_iff.mpr
        ⟨fun a => hsum (.joinRight a), fun ⟨a, K⟩ => h0 ⟨.joinRight a, K⟩,
          fun p' a' hpa' K => hpar (.joinRight p') (.joinRight a')
            (by
              change NodeAddr.parent? a' = some p' at hpa'
              simp only [NiceTree.IsParent, NodeAddr.parent?, hpa', Option.elim_some]) K⟩
      refine ⟨hl, hr, hsum .here, fun K => h0 ⟨.here, K⟩, fun K => ?_, fun K hL hR => ?_⟩
      · have hK_inter : K.1 ∈ configs Q ((NiceTree.join l r).bagAt .here ∩
            (NiceTree.join l r).bagAt (.joinLeft .here)) := by
          have hK := K.2
          simpa only [NiceTree.bagAt, NiceTree.subtreeAt, NiceTree.rootBag,
            Finset.inter_self] using hK
        have hpe : (∑ L ∈ Finset.univ.filter (fun L : {L // L ∈ configs Q l.rootBag} =>
            restrictCfg L.1 (l.rootBag ∩ l.rootBag) = K.1), f ⟨.here, L⟩) =
          (∑ L ∈ Finset.univ.filter (fun L : {L // L ∈ configs Q l.rootBag} =>
            restrictCfg L.1 (l.rootBag ∩ l.rootBag) = K.1), f ⟨.joinLeft .here, L⟩) :=
          hpar .here (.joinLeft .here) (by simp [NiceTree.IsParent, NodeAddr.parent?]) ⟨K.1, hK_inter⟩
        have h1 := sum_filter_restrictCfg_self (Finset.inter_self l.rootBag)
          (fun L => f ⟨.here, L⟩) K.1 K.2
        have h2 := sum_filter_restrictCfg_self (Finset.inter_self l.rootBag)
          (fun L => f ⟨.joinLeft .here, L⟩) K.1 K.2
        exact h2.symm.trans (hpe.symm.trans h1)
      · have hK_inter : K ∈ configs Q ((NiceTree.join l r).bagAt .here ∩
            (NiceTree.join l r).bagAt (.joinRight .here)) := by
          simpa only [NiceTree.bagAt, NiceTree.subtreeAt, NiceTree.rootBag, hlr,
            Finset.inter_self] using hR
        have hinterL : l.rootBag ∩ r.rootBag = l.rootBag := by simp [hlr]
        have hinterR : l.rootBag ∩ r.rootBag = r.rootBag := by simp [hlr]
        have hpe : (∑ L ∈ Finset.univ.filter (fun L : {L // L ∈ configs Q l.rootBag} =>
            restrictCfg L.1 (l.rootBag ∩ r.rootBag) = K), f ⟨.here, L⟩) =
          (∑ L ∈ Finset.univ.filter (fun L : {L // L ∈ configs Q r.rootBag} =>
            restrictCfg L.1 (l.rootBag ∩ r.rootBag) = K), f ⟨.joinRight .here, L⟩) :=
          hpar .here (.joinRight .here) (by simp [NiceTree.IsParent, NodeAddr.parent?]) ⟨K, hK_inter⟩
        have h1 := sum_filter_restrictCfg_self hinterL (fun L => f ⟨.here, L⟩) K hL
        have h2 := sum_filter_restrictCfg_self hinterR (fun L => f ⟨.joinRight .here, L⟩) K hR
        exact h2.symm.trans (hpe.symm.trans h1)

/-- Exact equivalence between `InNiceLP Q N.tree f` and `InEdgeLP Q N.toTreeDecomp
(reindexNiceToEdge Q N f)`. -/
theorem inNiceLP_iff_inEdgeLP {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (Q : CSPInstance 𝕜) (N : NiceTreeDecomp Q.constraintGraph) (f : NiceVarIdx Q N.tree → 𝕜) :
    InNiceLP Q N.tree f ↔ InEdgeLP Q N.toTreeDecomp (reindexNiceToEdge Q N f) := by
  rw [inNiceLP_iff_parent_marginals Q N.tree N.wf f]
  let e := NodeAddr.equivFin N.tree
  have hbag_e : ∀ a : NodeAddr N.tree, N.toTreeDecomp.bag (e a) = N.tree.bagAt a := fun a => by
    simp only [NiceTreeDecomp.toTreeDecomp, e, Equiv.symm_apply_apply]
  have hval_e : ∀ (a : NodeAddr N.tree) (L : Fin Q.n → Option 𝕜)
      (h1 : L ∈ configs Q (N.toTreeDecomp.bag (e a))) (h2 : L ∈ configs Q (N.tree.bagAt a)),
      reindexNiceToEdge Q N f ⟨e a, ⟨L, h1⟩⟩ = f ⟨a, ⟨L, h2⟩⟩ := fun a L h1 h2 =>
    reindexNiceToEdge_apply_equiv Q N f a ⟨L, h2⟩
  constructor
  · rintro ⟨hsum, h0, hpar⟩
    refine ⟨fun i => hsum (e.symm i), fun i j hij K => ?_, fun ⟨i, K⟩ => h0 ⟨e.symm i, K⟩⟩
    have hadj : N.tree.toSimpleGraph.Adj (e.symm i) (e.symm j) := hij
    rcases hadj with hpa | hap
    · exact hpar (e.symm i) (e.symm j) hpa K
    · have hK' : K.1 ∈ configs Q (N.tree.bagAt (e.symm j) ∩ N.tree.bagAt (e.symm i)) := by
        have hK := K.2
        simpa only [NiceTreeDecomp.toTreeDecomp, e, Finset.inter_comm] using hK
      have hres := (hpar (e.symm j) (e.symm i) hap ⟨K.1, hK'⟩).symm
      have hL : (∑ L ∈ Finset.univ.filter (fun L : {L // L ∈ configs Q (N.tree.bagAt (e.symm i))} =>
          restrictCfg L.1 (N.tree.bagAt (e.symm i) ∩ N.tree.bagAt (e.symm j)) = K.1),
          f ⟨e.symm i, L⟩) =
        ∑ L ∈ Finset.univ.filter (fun L : {L // L ∈ configs Q (N.tree.bagAt (e.symm i))} =>
          restrictCfg L.1 (N.tree.bagAt (e.symm j) ∩ N.tree.bagAt (e.symm i)) = K.1),
          f ⟨e.symm i, L⟩ :=
        Finset.sum_congr (by ext L; simp [Finset.inter_comm]) (fun _ _ => rfl)
      have hR : (∑ L ∈ Finset.univ.filter (fun L : {L // L ∈ configs Q (N.tree.bagAt (e.symm j))} =>
          restrictCfg L.1 (N.tree.bagAt (e.symm i) ∩ N.tree.bagAt (e.symm j)) = K.1),
          f ⟨e.symm j, L⟩) =
        ∑ L ∈ Finset.univ.filter (fun L : {L // L ∈ configs Q (N.tree.bagAt (e.symm j))} =>
          restrictCfg L.1 (N.tree.bagAt (e.symm j) ∩ N.tree.bagAt (e.symm i)) = K.1),
          f ⟨e.symm j, L⟩ :=
        Finset.sum_congr (by ext L; simp [Finset.inter_comm]) (fun _ _ => rfl)
      exact (hL.trans hres).trans hR.symm
  · rintro ⟨hsum, hedge, h0⟩
    refine ⟨fun a => ?_, fun ⟨a, K⟩ => ?_, fun p a hpa K => ?_⟩
    · have h1 := sum_configs_congr (hbag_e a)
        (fun L => reindexNiceToEdge Q N f ⟨e a, L⟩) (fun L => f ⟨a, L⟩) (hval_e a)
      exact h1.symm.trans (hsum (e a))
    · have hK' : K.1 ∈ configs Q (N.toTreeDecomp.bag (e a)) := (hbag_e a).symm ▸ K.2
      have hres := h0 ⟨e a, ⟨K.1, hK'⟩⟩
      rwa [reindexNiceToEdge_apply_equiv] at hres
    · have hadj : N.toTreeDecomp.tree.Adj (e p) (e a) := by
        show N.tree.toSimpleGraph.Adj (e.symm (e p)) (e.symm (e a))
        rw [e.symm_apply_apply, e.symm_apply_apply]
        exact Or.inl hpa
      have hinter_eq : N.toTreeDecomp.bag (e p) ∩ N.toTreeDecomp.bag (e a) =
          N.tree.bagAt p ∩ N.tree.bagAt a := by rw [hbag_e p, hbag_e a]
      have hK' : K.1 ∈ configs Q (N.toTreeDecomp.bag (e p) ∩ N.toTreeDecomp.bag (e a)) :=
        hinter_eq.symm ▸ K.2
      have hres := hedge (e p) (e a) hadj ⟨K.1, hK'⟩
      dsimp only [bagMarginal] at hres
      rw [hinter_eq] at hres
      have hL := sum_configs_filter_congr (hbag_e p)
        (fun L => restrictCfg L (N.tree.bagAt p ∩ N.tree.bagAt a) = K.1)
        (fun L => reindexNiceToEdge Q N f ⟨e p, L⟩) (fun L => f ⟨p, L⟩) (hval_e p)
      have hR := sum_configs_filter_congr (hbag_e a)
        (fun L => restrictCfg L (N.tree.bagAt p ∩ N.tree.bagAt a) = K.1)
        (fun L => reindexNiceToEdge Q N f ⟨e a, L⟩) (fun L => f ⟨a, L⟩) (hval_e a)
      exact hL.symm.trans (hres.trans hR)

/-- `reindexNiceToEdge Q N` maps `nicePolytope Q N.tree` onto `edgePolytope Q N.toTreeDecomp`. -/
theorem reindexNiceToEdge_image_nicePolytope {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] (Q : CSPInstance 𝕜) (N : NiceTreeDecomp Q.constraintGraph) :
    (reindexNiceToEdge Q N) '' nicePolytope Q N.tree = edgePolytope Q N.toTreeDecomp := by
  ext g; constructor
  · rintro ⟨f, hf, rfl⟩; exact (inNiceLP_iff_inEdgeLP Q N f).mp hf
  · intro hg
    refine ⟨(reindexNiceToEdge Q N).symm g, ?_, (reindexNiceToEdge Q N).apply_symm_apply g⟩
    exact (inNiceLP_iff_inEdgeLP Q N _).mpr
      (by rw [(reindexNiceToEdge Q N).apply_symm_apply]; exact hg)

/-- Projection `proj_2` from `P_{nice}(Q, N)` to `BasicIdx Q → 𝕜` (equations `(8)–(9)`). -/
noncomputable def proj2Nice {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (Q : CSPInstance 𝕜) (N : NiceTreeDecomp Q.constraintGraph) :
    (NiceVarIdx Q N.tree → 𝕜) →ₗ[𝕜] (BasicIdx Q → 𝕜) :=
  (proj2Edge Q N.toTreeDecomp).comp (reindexNiceToEdge Q N).toLinearMap

/-- Canonical `{0, 1}`-encoding of `z ∈ F(Q)` in `P_{nice}(Q, N)`. -/
noncomputable def encodeNice {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (Q : CSPInstance 𝕜) (t : NiceTree (Fin Q.n)) (z : Fin Q.n → 𝕜) :
    NiceVarIdx Q t → 𝕜 :=
  fun ⟨a, K⟩ => if restrictCfg (assignToCfg z) (t.bagAt a) = K.1 then 1 else 0

/-- `proj2Nice Q N` maps `nicePolytope Q N.tree` into `basicPolytope Q`. -/
theorem proj2Nice_mem_basicPolytope {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {Q : CSPInstance 𝕜} {N : NiceTreeDecomp Q.constraintGraph} {f : NiceVarIdx Q N.tree → 𝕜}
    (hf : f ∈ nicePolytope Q N.tree) :
    proj2Nice Q N f ∈ basicPolytope Q :=
  proj2Edge_mem_basicPolytope ((inNiceLP_iff_inEdgeLP Q N f).mp hf)

/-- Equation `(8)` for `proj2Nice Q N` at every node `a : NodeAddr N.tree` containing `v`. -/
theorem proj2Nice_eq_any_bag_Y {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {Q : CSPInstance 𝕜} {N : NiceTreeDecomp Q.constraintGraph} {f : NiceVarIdx Q N.tree → 𝕜}
    (hf : InNiceLP Q N.tree f) (v : Fin Q.n) (i : {α // α ∈ Q.dom v})
    (a : NodeAddr N.tree) (ha : v ∈ N.tree.bagAt a) :
    basicY (proj2Nice Q N f) v i =
      ∑ L ∈ Finset.univ.filter (fun L : {L // L ∈ configs Q (N.tree.bagAt a)} =>
        L.1 v = some i.1), f ⟨a, L⟩ := by
  let e := NodeAddr.equivFin N.tree
  have hbag_e : N.toTreeDecomp.bag (e a) = N.tree.bagAt a := by
    simp only [NiceTreeDecomp.toTreeDecomp, e, Equiv.symm_apply_apply]
  have ha' : v ∈ N.toTreeDecomp.bag (e a) := hbag_e.symm ▸ ha
  have h1 := proj2Edge_eq_any_bag_Y ((inNiceLP_iff_inEdgeLP Q N f).mp hf) v i (e a) ha'
  have h2 := sum_configs_filter_congr hbag_e (fun L => L v = some i.1)
    (fun L => reindexNiceToEdge Q N f ⟨e a, L⟩) (fun L => f ⟨a, L⟩)
    (fun L _ h2 => reindexNiceToEdge_apply_equiv Q N f a ⟨L, h2⟩)
  exact h1.trans h2

/-- **Theorem 1.1 (Kolman–Koutecký 2015, Nice-TD Extended Formulation with `[KK15-E1..E7]`):**
Given any CSP instance `Q` (`0 < n`, `1 ≤ D`) and any tree decomposition `T` of
`constraintGraph Q` of width `τ` with `b` bags, there exists a nice tree decomposition `N` of
width `≤ τ` with `|V_N| ≤ (3 τ + 4) · min(b, n)` (and `≤ τ + 1` if `b = 1`) whose node-indexed
LP `P_{nice}(Q, N)` has at most `|V_N| · D^{τ+1}` variables and at most
`|V_N| · (1 + 2 · D^{τ+1})` equations, is integral over every linearly ordered field `𝕜`, and
projects linearly onto both `CSP(Q)` and `CSP'(Q)`. -/
theorem kk15_theorem1_1 {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (Q : CSPInstance 𝕜) (hn : 0 < Q.n) (hD : 1 ≤ Q.maxDomSize)
    (T : TreeDecomp Q.constraintGraph) :
    ∃ N : NiceTreeDecomp Q.constraintGraph,
      N.tree.width ≤ T.width ∧
      N.tree.numNodes ≤ (3 * T.width + 4) * min T.numNodes Q.n ∧
      (T.numNodes = 1 → N.tree.numNodes ≤ T.width + 1) ∧
      Fintype.card (NiceVarIdx Q N.tree) ≤ N.tree.numNodes * Q.maxDomSize ^ (T.width + 1) ∧
      numNiceLPEqs Q N.tree ≤ N.tree.numNodes * (1 + 2 * Q.maxDomSize ^ (T.width + 1)) ∧
      nicePolytope Q N.tree = convexHull 𝕜 (nicePolytope Q N.tree ∩ {g | IsBinaryVec g}) ∧
      (proj1 Q ∘ₗ proj2Nice Q N) '' nicePolytope Q N.tree = cspPolytope Q ∧
      (projV 𝕜 Q ∘ₗ proj1 Q ∘ₗ proj2Nice Q N) '' nicePolytope Q N.tree = cspAssignPolytope Q := by
  have : Nonempty (Fin Q.n) := ⟨⟨0, hn⟩⟩
  obtain ⟨T', hnr, hTnum', hTw'⟩ := T.exists_nonRedundant
  have hT'n : T'.numNodes ≤ Q.n := by
    simpa [Fintype.card_fin] using T'.nonRedundant_card_le hnr
  obtain ⟨N, hNw, hNnum, hNb1⟩ := T'.exists_niceTreeDecomp
  have hNwT : N.tree.width ≤ T.width := le_trans hNw hTw'
  have hNnum_min : N.tree.numNodes ≤ (3 * T.width + 4) * min T.numNodes Q.n := by
    have h1 : (3 * T'.width + 4) * T'.numNodes ≤ (3 * T.width + 4) * min T.numNodes Q.n :=
      Nat.mul_le_mul (by omega) (le_min hTnum' hT'n)
    exact le_trans hNnum h1
  have hNb1_T : T.numNodes = 1 → N.tree.numNodes ≤ T.width + 1 := fun hb1 => by
    have hT'1 : T'.numNodes = 1 := by have := T'.numNodes_pos; omega
    exact le_trans (hNb1 hT'1) (by omega)
  have hvars : Fintype.card (NiceVarIdx Q N.tree) ≤ N.tree.numNodes * Q.maxDomSize ^ (T.width + 1) :=
    le_trans (card_niceVarIdx_le Q N.tree hD)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hD (Nat.add_le_add_right hNwT 1)))
  have heqs : numNiceLPEqs Q N.tree ≤ N.tree.numNodes * (1 + 2 * Q.maxDomSize ^ (T.width + 1)) :=
    numNiceLPEqs_le Q hD N.tree T.width hNwT
  have hint := kk15_lemma2_1_conditional_product Q N.tree N.wf
  obtain ⟨hEF1, hEF2⟩ := kk15_edgeLP_extended_formulation Q N.toTreeDecomp
  have hEF1_nice : (proj1 Q ∘ₗ proj2Nice Q N) '' nicePolytope Q N.tree = cspPolytope Q := by
    have hcomp : (proj1 Q ∘ₗ proj2Nice Q N) '' nicePolytope Q N.tree =
        (proj1 Q ∘ₗ proj2Edge Q N.toTreeDecomp) '' ((reindexNiceToEdge Q N) '' nicePolytope Q N.tree) := by
      rw [← Set.image_comp]; rfl
    rw [hcomp, reindexNiceToEdge_image_nicePolytope, hEF1]
  have hEF2_nice :
      (projV 𝕜 Q ∘ₗ proj1 Q ∘ₗ proj2Nice Q N) '' nicePolytope Q N.tree = cspAssignPolytope Q := by
    have hcomp : (projV 𝕜 Q ∘ₗ proj1 Q ∘ₗ proj2Nice Q N) '' nicePolytope Q N.tree =
        projV 𝕜 Q '' ((proj1 Q ∘ₗ proj2Nice Q N) '' nicePolytope Q N.tree) := by
      rw [← Set.image_comp]; rfl
    rw [hcomp, hEF1_nice, projV_image_cspPolytope]
  exact ⟨N, hNwT, hNnum_min, hNb1_T, hvars, heqs, hint, hEF1_nice, hEF2_nice⟩

end NiceTreeLP

/-! ## Section 3: Bridge to `PNP.RationalPolyhedronBitSizeCore` over `ℚ` -/

section RationalPolyhedronBridge

/-- Any finite system of rational linear inequalities `a i ⬝ᵥ x ≤ c i` defines a rational
polyhedron in `Fin d → ℚ`. -/
theorem isRationalPolyhedron_of_fin_ineqs {d : ℕ} {I : Type*} [Fintype I]
    (a : I → Fin d → ℚ) (c : I → ℚ) :
    IsRationalPolyhedron {x : Fin d → ℚ | ∀ i : I, a i ⬝ᵥ x ≤ c i} := by
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  refine ⟨Fintype.card I, Matrix.of (fun r => a (e.symm r)), fun r => c (e.symm r), ?_⟩
  ext x; simp only [Set.mem_ofPred_eq, Pi.le_def, Matrix.mulVec, Matrix.of_apply]
  constructor
  · intro h r; exact h (e.symm r)
  · intro h i; simpa only [e.symm_apply_apply] using h (e i)

/-- Any finite system of rational linear equalities and inequalities defines a rational
polyhedron in `Fin d → ℚ`. -/
theorem isRationalPolyhedron_of_eqs_and_ineqs {d : ℕ} {E I : Type*} [Fintype E] [Fintype I]
    (ae : E → Fin d → ℚ) (ce : E → ℚ) (ai : I → Fin d → ℚ) (ci : I → ℚ) :
    IsRationalPolyhedron {x : Fin d → ℚ |
      (∀ j : E, ae j ⬝ᵥ x = ce j) ∧ (∀ i : I, ai i ⬝ᵥ x ≤ ci i)} := by
  let row : (E ⊕ E) ⊕ I → Fin d → ℚ
    | Sum.inl (Sum.inl j) => ae j
    | Sum.inl (Sum.inr j) => -ae j
    | Sum.inr i => ai i
  let rhs : (E ⊕ E) ⊕ I → ℚ
    | Sum.inl (Sum.inl j) => ce j
    | Sum.inl (Sum.inr j) => -ce j
    | Sum.inr i => ci i
  have hset : {x : Fin d → ℚ |
      (∀ j : E, ae j ⬝ᵥ x = ce j) ∧ (∀ i : I, ai i ⬝ᵥ x ≤ ci i)} =
      {x : Fin d → ℚ | ∀ r : (E ⊕ E) ⊕ I, row r ⬝ᵥ x ≤ rhs r} := by
    ext x; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨heq, hineq⟩ r
      rcases r with (j | j) | i
      · exact le_of_eq (heq j)
      · simp only [row, rhs, neg_dotProduct, heq j, le_refl]
      · exact hineq i
    · intro h
      refine ⟨fun j => le_antisymm (h (Sum.inl (Sum.inl j))) ?_, fun i => h (Sum.inr i)⟩
      have hneg := h (Sum.inl (Sum.inr j))
      simp only [row, rhs, neg_dotProduct, neg_le_neg_iff] at hneg
      exact hneg
  rw [hset]
  exact isRationalPolyhedron_of_fin_ineqs row rhs

/-- A rational vector in `[0, 1]^d` lies in `integerPoints d` iff it is `{0, 1}`-valued. -/
theorem mem_integerPoints_iff_isBinaryVec_of_Icc {d : ℕ} {x : Fin d → ℚ}
    (hx : ∀ i : Fin d, 0 ≤ x i ∧ x i ≤ 1) :
    x ∈ integerPoints d ↔ IsBinaryVec x := by
  constructor
  · rintro ⟨z, rfl⟩ i
    have h0 : (0 : ℤ) ≤ z i := by
      have hq : ((0 : ℤ) : ℚ) ≤ (z i : ℚ) := by simpa using (hx i).1
      exact Int.cast_le.mp hq
    have h1 : z i ≤ (1 : ℤ) := by
      have hq : (z i : ℚ) ≤ (1 : ℤ) := by simpa using (hx i).2
      exact Int.cast_le.mp hq
    have hcases : z i = 0 ∨ z i = 1 := by omega
    rcases hcases with h | h <;> simp [h]
  · intro hbin
    refine ⟨fun i => if x i = 1 then 1 else 0, ?_⟩
    funext i; rcases hbin i with h0 | h1
    · have hne : (0 : ℚ) ≠ 1 := zero_ne_one
      simp [h0, hne]
    · simp [h1]

/-- Any rational polyhedron `P ⊆ [0, 1]^d` equal to the convex hull of its binary points is an
`IsIntegerPolyhedron` in the sense of `PNP.RationalPolyhedronBitSizeCore`. -/
theorem isIntegerPolyhedron_of_Icc_eq_convexHull_binary {d : ℕ} {P : Set (Fin d → ℚ)}
    (hRat : IsRationalPolyhedron P) (hIcc : ∀ x ∈ P, ∀ i : Fin d, 0 ≤ x i ∧ x i ≤ 1)
    (hConv : P = convexHull ℚ (P ∩ {x | IsBinaryVec x})) :
    IsIntegerPolyhedron P := by
  refine ⟨hRat, ?_⟩
  unfold integerHull
  have hinter : P ∩ integerPoints d = P ∩ {x | IsBinaryVec x} := by
    ext x; constructor
    · rintro ⟨hxP, hxInt⟩
      exact ⟨hxP, (mem_integerPoints_iff_isBinaryVec_of_Icc (hIcc x hxP)).mp hxInt⟩
    · rintro ⟨hxP, hxBin⟩
      exact ⟨hxP, (mem_integerPoints_iff_isBinaryVec_of_Icc (hIcc x hxP)).mpr hxBin⟩
  rw [hinter, ← hConv]

/-- Coordinate reindexing of any finite-indexed set `P ⊆ (ι → ℚ)` into `Fin (Fintype.card ι) → ℚ`. -/
noncomputable def reindexToFin {ι : Type*} [Fintype ι] (P : Set (ι → ℚ)) :
    Set (Fin (Fintype.card ι) → ℚ) :=
  let e := Fintype.equivFin ι
  (LinearEquiv.funCongrLeft ℚ ℚ e.symm) '' P

/-- Reindexed edge-marginal polytope `edgePolytopeFin Q T ⊆ ℚ^d`. -/
noncomputable def edgePolytopeFin (Q : CSPInstance ℚ) (T : TreeDecomp Q.constraintGraph) :
    Set (Fin (Fintype.card (EdgeVarIdx Q T)) → ℚ) :=
  reindexToFin (edgePolytope Q T)

/-- Reindexed nice-TD polytope `nicePolytopeFin Q N ⊆ ℚ^d`. -/
noncomputable def nicePolytopeFin (Q : CSPInstance ℚ) (N : NiceTreeDecomp Q.constraintGraph) :
    Set (Fin (Fintype.card (NiceVarIdx Q N.tree)) → ℚ) :=
  reindexToFin (nicePolytope Q N.tree)

/-- Reindexed Basic LP polytope `basicPolytopeFin Q ⊆ ℚ^d`. -/
noncomputable def basicPolytopeFin (Q : CSPInstance ℚ) :
    Set (Fin (Fintype.card (BasicIdx Q)) → ℚ) :=
  reindexToFin (basicPolytope Q)

/-- Helper: indicator dot product `indRow S ⬝ᵥ x = ∑ i ∈ S, x i`. -/
theorem dotProduct_ite_one_zero {d : ℕ} (P : Fin d → Prop) [DecidablePred P] (x : Fin d → ℚ) :
    (fun i => if P i then (1 : ℚ) else 0) ⬝ᵥ x = ∑ i ∈ Finset.univ.filter P, x i := by
  unfold dotProduct
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : P i <;> simp [h]

/-- Indicator dot product via equivalence `e : ι ≃ Fin (Fintype.card ι)`. -/
theorem dotProduct_ind_equiv {ι : Type*} [Fintype ι]
    (e : ι ≃ Fin (Fintype.card ι)) (p : ι → Prop) [DecidablePred p]
    (x : Fin (Fintype.card ι) → ℚ) :
    (fun r => if p (e.symm r) then (1 : ℚ) else 0) ⬝ᵥ x =
      ∑ idx ∈ Finset.univ.filter p, x (e idx) := by
  rw [dotProduct_ite_one_zero]
  refine Finset.sum_nbij (fun r => e.symm r)
    (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
    (fun _ _ _ _ h => e.symm.injective h)
    (fun idx hidx => ⟨e idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simpa using (Finset.mem_filter.mp hidx).2⟩, e.symm_apply_apply idx⟩)
    (fun r _ => by simp)

/-- Filter a `Sigma` sum to a single fiber `a0` satisfying predicate `q`. -/
theorem sum_filter_sigma_eq {α : Type*} {β : α → Type*} [Fintype α] [DecidableEq α]
    [∀ a, Fintype (β a)] (a0 : α) (q : ∀ a, β a → Prop) [∀ a, DecidablePred (q a)]
    (f : (Σ a, β a) → ℚ) :
    (∑ idx ∈ Finset.univ.filter (fun idx : Σ a, β a => idx.1 = a0 ∧ q idx.1 idx.2), f idx) =
      ∑ b ∈ Finset.univ.filter (fun b : β a0 => q a0 b), f ⟨a0, b⟩ := by
  symm
  refine Finset.sum_nbij (fun b => (⟨a0, b⟩ : Σ a, β a)) ?_ ?_ ?_ ?_
  · intro b hb; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp hb).2⟩
  · intro b1 _ b2 _ h; exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
  · intro idx hidx
    rcases Finset.mem_filter.mp hidx with ⟨_, h1, h2⟩
    rcases idx with ⟨a, b⟩; dsimp only at h1 h2; subst h1
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩
  · intro _ _; rfl

/-- Single-coordinate negation dot product `(if r = r0 then -1 else 0) ⬝ᵥ x = -x r0`. -/
theorem dotProduct_neg_single {d : ℕ} (r0 : Fin d) (x : Fin d → ℚ) :
    (fun r => if r = r0 then (-1 : ℚ) else 0) ⬝ᵥ x = -x r0 := by
  unfold dotProduct
  rw [Finset.sum_eq_single r0]
  · simp
  · intro r _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ r0) h

/-- Single-coordinate indicator dot product `(if r = r0 then 1 else 0) ⬝ᵥ x = x r0`. -/
theorem dotProduct_pos_single {d : ℕ} (r0 : Fin d) (x : Fin d → ℚ) :
    (fun r => if r = r0 then (1 : ℚ) else 0) ⬝ᵥ x = x r0 := by
  unfold dotProduct
  rw [Finset.sum_eq_single r0]
  · simp
  · intro r _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ r0) h

/-- `reindexToFin` commutes with `convexHull ℚ` and preserves `{0, 1}`-valuedness. -/
theorem reindexToFin_eq_convexHull_binary {ι : Type*} [Fintype ι] {P : Set (ι → ℚ)}
    (hConv : P = convexHull ℚ (P ∩ {f | IsBinaryVec f})) :
    reindexToFin P = convexHull ℚ (reindexToFin P ∩ {x | IsBinaryVec x}) := by
  let e := Fintype.equivFin ι
  let L := LinearEquiv.funCongrLeft ℚ ℚ e.symm
  change L '' P = convexHull ℚ ((L '' P) ∩ {x | IsBinaryVec x})
  conv_lhs => rw [hConv]
  rw [show L '' convexHull ℚ (P ∩ {f | IsBinaryVec f}) =
      L.toLinearMap '' convexHull ℚ (P ∩ {f | IsBinaryVec f}) from rfl,
    image_convexHull_linearMap]
  congr 1
  ext x; constructor
  · rintro ⟨f, ⟨hfP, hfBin⟩, rfl⟩
    exact ⟨⟨f, hfP, rfl⟩, fun r => hfBin (e.symm r)⟩
  · rintro ⟨⟨f, hfP, rfl⟩, hxBin⟩
    exact ⟨f, ⟨hfP, fun idx => by simpa [L, LinearEquiv.funCongrLeft] using hxBin (e idx)⟩, rfl⟩

/-- `IsRationalPolyhedron` is invariant under coordinate reindexing `perm : Fin d₁ ≃ Fin d₂`. -/
theorem isRationalPolyhedron_of_equiv {d₁ d₂ : ℕ} (perm : Fin d₁ ≃ Fin d₂)
    {P₁ : Set (Fin d₁ → ℚ)} (hRat : IsRationalPolyhedron P₁) :
    IsRationalPolyhedron ((LinearEquiv.funCongrLeft ℚ ℚ perm.symm) '' P₁) := by
  obtain ⟨m, A, b, hP₁⟩ := hRat
  let A' : Matrix (Fin m) (Fin d₂) ℚ := Matrix.of fun i j => A i (perm.symm j)
  refine ⟨m, A', b, ?_⟩
  ext x
  have hmul : ∀ i : Fin m, (A' *ᵥ x) i = (A *ᵥ (fun k => x (perm k))) i := by
    intro i; simp only [Matrix.mulVec, dotProduct, A', Matrix.of_apply]
    refine Finset.sum_nbij (fun j => perm.symm j) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => perm.symm.injective h)
      (fun k _ => ⟨perm k, Finset.mem_univ _, perm.symm_apply_apply k⟩)
      (fun j _ => by simp)
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    rw [hP₁] at hy
    have hEq : (fun k => (LinearEquiv.funCongrLeft ℚ ℚ perm.symm y) (perm k)) = y := by
      funext k; simp [LinearEquiv.funCongrLeft]
    rw [hmul i, hEq]
    exact hy i
  · intro hx
    refine ⟨fun k => x (perm k), ?_, ?_⟩
    · rw [hP₁]; intro i; rw [← hmul i]; exact hx i
    · funext j; simp [LinearEquiv.funCongrLeft]

/-- **Rational & Integer Polyhedron Theorem for `P_{edge}(Q, T)` over `ℚ`:**
`edgePolytopeFin Q T` is an `IsIntegerPolyhedron` in `PNP.RationalPolyhedronBitSizeCore`. -/
theorem edgePolytopeFin_isIntegerPolyhedron (Q : CSPInstance ℚ)
    (T : TreeDecomp Q.constraintGraph) :
    IsIntegerPolyhedron (edgePolytopeFin Q T) := by
  let e := Fintype.equivFin (EdgeVarIdx Q T)
  let L := LinearEquiv.funCongrLeft ℚ ℚ e.symm
  have hmem_iff : ∀ x : Fin (Fintype.card (EdgeVarIdx Q T)) → ℚ,
      x ∈ edgePolytopeFin Q T ↔ (fun idx => x (e idx)) ∈ edgePolytope Q T := by
    intro x; unfold edgePolytopeFin reindexToFin
    constructor
    · rintro ⟨f, hf, rfl⟩
      have hEq : (fun idx => L f (e idx)) = f := by
        funext idx; simp [L, LinearEquiv.funCongrLeft]
      rwa [hEq]
    · intro hx
      refine ⟨fun idx => x (e idx), hx, ?_⟩
      funext r; simp [e, LinearEquiv.funCongrLeft]
  let : DecidableRel T.tree.Adj := Classical.decRel _
  let E_edge := Σ ab : {ab : Fin T.numNodes × Fin T.numNodes // T.tree.Adj ab.1 ab.2},
    {K // K ∈ configs Q (T.bag ab.1.1 ∩ T.bag ab.1.2)}
  let E := Fin T.numNodes ⊕ E_edge
  let ae : E → Fin (Fintype.card (EdgeVarIdx Q T)) → ℚ
    | Sum.inl a => fun r => if (e.symm r).1 = a then 1 else 0
    | Sum.inr ⟨⟨⟨a, b⟩, _⟩, K⟩ => fun r =>
      (if (e.symm r).1 = a ∧ restrictCfg (e.symm r).2.1 (T.bag a ∩ T.bag b) = K.1 then 1 else 0) -
      (if (e.symm r).1 = b ∧ restrictCfg (e.symm r).2.1 (T.bag a ∩ T.bag b) = K.1 then 1 else 0)
  let ce : E → ℚ
    | Sum.inl _ => 1
    | Sum.inr _ => 0
  let ai : Fin (Fintype.card (EdgeVarIdx Q T)) → Fin (Fintype.card (EdgeVarIdx Q T)) → ℚ :=
    fun r0 r => if r = r0 then -1 else 0
  let ci : Fin (Fintype.card (EdgeVarIdx Q T)) → ℚ := fun _ => 0
  have hRat : IsRationalPolyhedron (edgePolytopeFin Q T) := by
    have hset : edgePolytopeFin Q T = {x | (∀ j : E, ae j ⬝ᵥ x = ce j) ∧
        (∀ r0, ai r0 ⬝ᵥ x ≤ ci r0)} := by
      ext x; rw [hmem_iff]
      simp only [Set.mem_ofPred_eq]
      have hnorm : ∀ a : Fin T.numNodes,
          ae (Sum.inl a) ⬝ᵥ x = ∑ K : {K // K ∈ configs Q (T.bag a)}, x (e ⟨a, K⟩) := by
        intro a; dsimp only [ae]
        have h1 := dotProduct_ind_equiv e (fun idx : EdgeVarIdx Q T => idx.1 = a ∧ True) x
        have h2 := sum_filter_sigma_eq (α := Fin T.numNodes)
          (β := fun c => {K // K ∈ configs Q (T.bag c)}) a (fun _ _ => True)
          (fun idx => x (e idx))
        simpa using h1.trans h2
      have hedge : ∀ (a b : Fin T.numNodes) (hab : T.tree.Adj a b)
          (K : {K // K ∈ configs Q (T.bag a ∩ T.bag b)}),
          ae (Sum.inr ⟨⟨⟨a, b⟩, hab⟩, K⟩) ⬝ᵥ x =
            edgeMarginal (fun idx => x (e idx)) a (T.bag a ∩ T.bag b) K.1 -
            edgeMarginal (fun idx => x (e idx)) b (T.bag a ∩ T.bag b) K.1 := by
        intro a b hab K; dsimp only [ae]
        have hsub_dot :
            (fun r =>
              (if (e.symm r).1 = a ∧ restrictCfg (e.symm r).2.1 (T.bag a ∩ T.bag b) = K.1
                then (1 : ℚ) else 0) -
              (if (e.symm r).1 = b ∧ restrictCfg (e.symm r).2.1 (T.bag a ∩ T.bag b) = K.1
                then (1 : ℚ) else 0)) ⬝ᵥ x =
            (fun r => if (e.symm r).1 = a ∧ restrictCfg (e.symm r).2.1 (T.bag a ∩ T.bag b) = K.1
              then (1 : ℚ) else 0) ⬝ᵥ x -
            (fun r => if (e.symm r).1 = b ∧ restrictCfg (e.symm r).2.1 (T.bag a ∩ T.bag b) = K.1
              then (1 : ℚ) else 0) ⬝ᵥ x := sub_dotProduct _ _ x
        rw [hsub_dot]
        have hA := (dotProduct_ind_equiv e (fun idx : EdgeVarIdx Q T =>
          idx.1 = a ∧ restrictCfg idx.2.1 (T.bag a ∩ T.bag b) = K.1) x).trans
          (sum_filter_sigma_eq (α := Fin T.numNodes)
            (β := fun c => {L // L ∈ configs Q (T.bag c)}) a
            (fun _ L => restrictCfg L.1 (T.bag a ∩ T.bag b) = K.1) (fun idx => x (e idx)))
        have hB := (dotProduct_ind_equiv e (fun idx : EdgeVarIdx Q T =>
          idx.1 = b ∧ restrictCfg idx.2.1 (T.bag a ∩ T.bag b) = K.1) x).trans
          (sum_filter_sigma_eq (α := Fin T.numNodes)
            (β := fun c => {L // L ∈ configs Q (T.bag c)}) b
            (fun _ L => restrictCfg L.1 (T.bag a ∩ T.bag b) = K.1) (fun idx => x (e idx)))
        rw [hA, hB]; rfl
      have hneg : ∀ r0, ai r0 ⬝ᵥ x ≤ ci r0 ↔ 0 ≤ x r0 := fun r0 => by
        dsimp only [ai, ci]; rw [dotProduct_neg_single]; constructor <;> intro h <;> linarith
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨fun j => ?_, fun r0 => (hneg r0).mpr ?_⟩
        · rcases j with a | ⟨⟨⟨a, b⟩, hab⟩, K⟩
          · rw [hnorm a]; exact h1 a
          · rw [hedge a b hab K]; dsimp only [edgeMarginal, ce]
            rw [h2 a b hab K, sub_self]
        · simpa using h3 (e.symm r0)
      · rintro ⟨heq, hineq⟩
        refine ⟨fun a => ?_, fun a b hab K => ?_, fun idx => ?_⟩
        · rw [← hnorm a]; exact heq (Sum.inl a)
        · have hsub := heq (Sum.inr ⟨⟨⟨a, b⟩, hab⟩, K⟩)
          rw [hedge a b hab K] at hsub
          exact sub_eq_zero.mp hsub
        · exact (hneg (e idx)).mp (hineq (e idx))
    rw [hset]
    exact isRationalPolyhedron_of_eqs_and_ineqs ae ce ai ci
  have hIcc : ∀ x ∈ edgePolytopeFin Q T,
      ∀ r : Fin (Fintype.card (EdgeVarIdx Q T)), 0 ≤ x r ∧ x r ≤ 1 := by
    intro x hx r
    have hx' : InBagTreeLP Q (toBagTree T) (fun idx => x (e idx)) := (hmem_iff x).mp hx
    have h0 := hx'.2.2 (e.symm r)
    have h1 := hx'.le_one (e.symm r)
    simpa only [e.apply_symm_apply] using And.intro h0 h1
  have hConv : edgePolytopeFin Q T =
      convexHull ℚ (edgePolytopeFin Q T ∩ {x | IsBinaryVec x}) :=
    reindexToFin_eq_convexHull_binary (edgePolytope_eq_convexHull_binary Q T)
  exact isIntegerPolyhedron_of_Icc_eq_convexHull_binary hRat hIcc hConv

/-- **Rational & Integer Polyhedron Theorem for `P_{nice}(Q, N)` over `ℚ`:**
`nicePolytopeFin Q N` is an `IsIntegerPolyhedron` in `PNP.RationalPolyhedronBitSizeCore`. -/
theorem nicePolytopeFin_isIntegerPolyhedron (Q : CSPInstance ℚ)
    (N : NiceTreeDecomp Q.constraintGraph) :
    IsIntegerPolyhedron (nicePolytopeFin Q N) := by
  let eN := Fintype.equivFin (NiceVarIdx Q N.tree)
  let eE := Fintype.equivFin (EdgeVarIdx Q N.toTreeDecomp)
  let perm : Fin (Fintype.card (EdgeVarIdx Q N.toTreeDecomp)) ≃
      Fin (Fintype.card (NiceVarIdx Q N.tree)) :=
    eE.symm.trans ((niceToEdgeIdxEquiv Q N).symm.trans eN)
  have himg : nicePolytopeFin Q N =
      (LinearEquiv.funCongrLeft ℚ ℚ perm.symm) '' edgePolytopeFin Q N.toTreeDecomp := by
    ext x; unfold nicePolytopeFin edgePolytopeFin reindexToFin
    constructor
    · rintro ⟨f, hf, rfl⟩
      refine ⟨LinearEquiv.funCongrLeft ℚ ℚ eE.symm (reindexNiceToEdge Q N f),
        ⟨reindexNiceToEdge Q N f, (inNiceLP_iff_inEdgeLP Q N f).mp hf, rfl⟩, ?_⟩
      funext r; simp [LinearEquiv.funCongrLeft, reindexNiceToEdge, perm, eN, eE]
    · rintro ⟨y, ⟨g, hg, rfl⟩, rfl⟩
      refine ⟨(reindexNiceToEdge Q N).symm g,
        (inNiceLP_iff_inEdgeLP Q N _).mpr (by rw [(reindexNiceToEdge Q N).apply_symm_apply]; exact hg), ?_⟩
      funext r; simp [LinearEquiv.funCongrLeft, reindexNiceToEdge, perm, eN, eE]
  have hRat : IsRationalPolyhedron (nicePolytopeFin Q N) := by
    rw [himg]
    exact isRationalPolyhedron_of_equiv perm (edgePolytopeFin_isIntegerPolyhedron Q N.toTreeDecomp).1
  have hIcc : ∀ x ∈ nicePolytopeFin Q N,
      ∀ r : Fin (Fintype.card (NiceVarIdx Q N.tree)), 0 ≤ x r ∧ x r ≤ 1 := by
    rintro x ⟨f, hf, rfl⟩ r
    exact ⟨hf.nonneg (eN.symm r), hf.le_one (eN.symm r)⟩
  have hConv : nicePolytopeFin Q N =
      convexHull ℚ (nicePolytopeFin Q N ∩ {x | IsBinaryVec x}) :=
    reindexToFin_eq_convexHull_binary (kk15_lemma2_1_conditional_product Q N.tree N.wf)
  exact isIntegerPolyhedron_of_Icc_eq_convexHull_binary hRat hIcc hConv

/-- Every Basic LP polytope `basicPolytopeFin Q` over `ℚ` is a rational polyhedron. -/
theorem basicPolytopeFin_isRationalPolyhedron (Q : CSPInstance ℚ) :
    IsRationalPolyhedron (basicPolytopeFin Q) := by
  let e := Fintype.equivFin (BasicIdx Q)
  let L := LinearEquiv.funCongrLeft ℚ ℚ e.symm
  have hmem_iff : ∀ x : Fin (Fintype.card (BasicIdx Q)) → ℚ,
      x ∈ basicPolytopeFin Q ↔ (fun idx => x (e idx)) ∈ basicPolytope Q := by
    intro x; unfold basicPolytopeFin reindexToFin
    constructor
    · rintro ⟨f, hf, rfl⟩
      have hEq : (fun idx => L f (e idx)) = f := by
        funext idx; simp [L, LinearEquiv.funCongrLeft]
      rwa [hEq]
    · intro hx
      refine ⟨fun idx => x (e idx), hx, ?_⟩
      funext r; simp [e, LinearEquiv.funCongrLeft]
  let E_H := Σ j : Fin Q.numHard, Σ v : {v // v ∈ (Q.hard j).scope}, {α // α ∈ Q.dom v.1}
  let E_S := Σ j : Fin Q.numSoft, Σ v : {v // v ∈ (Q.soft j).scope}, {α // α ∈ Q.dom v.1}
  let E := ((Fin Q.n ⊕ Fin Q.numHard) ⊕ Fin Q.numSoft) ⊕ (E_H ⊕ E_S)
  let ae : E → Fin (Fintype.card (BasicIdx Q)) → ℚ
    | Sum.inl (Sum.inl (Sum.inl v)) => fun r =>
      match e.symm r with | Sum.inl ⟨v', _⟩ => if v' = v then 1 else 0 | _ => 0
    | Sum.inl (Sum.inl (Sum.inr j)) => fun r =>
      match e.symm r with | Sum.inr (Sum.inl ⟨j', _⟩) => if j' = j then 1 else 0 | _ => 0
    | Sum.inl (Sum.inr j) => fun r =>
      match e.symm r with | Sum.inr (Sum.inr ⟨j', _⟩) => if j' = j then 1 else 0 | _ => 0
    | Sum.inr (Sum.inl ⟨j, v, i⟩) => fun r =>
      (match e.symm r with
        | Sum.inr (Sum.inl ⟨j', K⟩) => if j' = j ∧ K.1 v.1 = some i.1 then 1 else 0
        | _ => 0) -
      (if r = e (Sum.inl ⟨v.1, i⟩) then 1 else 0)
    | Sum.inr (Sum.inr ⟨j, v, i⟩) => fun r =>
      (match e.symm r with
        | Sum.inr (Sum.inr ⟨j', K⟩) => if j' = j ∧ K.1 v.1 = some i.1 then 1 else 0
        | _ => 0) -
      (if r = e (Sum.inl ⟨v.1, i⟩) then 1 else 0)
  let ce : E → ℚ
    | Sum.inl _ => 1
    | Sum.inr _ => 0
  let I := Fin (Fintype.card (BasicIdx Q)) ⊕ Fin (Fintype.card (BasicIdx Q))
  let ai : I → Fin (Fintype.card (BasicIdx Q)) → ℚ
    | Sum.inl r0 => fun r => if r = r0 then -1 else 0
    | Sum.inr r0 => fun r => if r = r0 then 1 else 0
  let ci : I → ℚ
    | Sum.inl _ => 0
    | Sum.inr _ => 1
  have hset : basicPolytopeFin Q = {x | (∀ j : E, ae j ⬝ᵥ x = ce j) ∧
      (∀ i : I, ai i ⬝ᵥ x ≤ ci i)} := by
    ext x; rw [hmem_iff]; simp only [Set.mem_ofPred_eq]
    have hY : ∀ v : Fin Q.n,
        ae (Sum.inl (Sum.inl (Sum.inl v))) ⬝ᵥ x =
          ∑ i : {α // α ∈ Q.dom v}, basicY (fun idx => x (e idx)) v i := by
      intro v
      let : DecidablePred (fun idx : BasicIdx Q => ∃ i, idx = Sum.inl ⟨v, i⟩) :=
        Classical.decPred _
      have hrow : ae (Sum.inl (Sum.inl (Sum.inl v))) =
          fun r => if (∃ i, e.symm r = Sum.inl ⟨v, i⟩) then 1 else 0 := by
        funext r; dsimp only [ae]
        cases h : e.symm r with
        | inl p =>
          rcases p with ⟨v', i'⟩
          by_cases hv : v' = v
          · subst hv; simp
          · simp [hv]
        | inr _ => simp
      rw [hrow, dotProduct_ind_equiv e (fun idx : BasicIdx Q => ∃ i, idx = Sum.inl ⟨v, i⟩) x]
      symm
      refine Finset.sum_nbij (fun i => Sum.inl ⟨v, i⟩) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, rfl⟩⟩
      · intro i1 _ i2 _ h; simp only [Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
        exact h
      · intro idx hidx
        obtain ⟨i, rfl⟩ := (Finset.mem_filter.mp hidx).2
        exact ⟨i, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    have hGH : ∀ j : Fin Q.numHard,
        ae (Sum.inl (Sum.inl (Sum.inr j))) ⬝ᵥ x =
          ∑ K : {K // K ∈ configs Q (Q.hard j).scope}, basicGH (fun idx => x (e idx)) j K := by
      intro j
      let : DecidablePred (fun idx : BasicIdx Q => ∃ K, idx = Sum.inr (Sum.inl ⟨j, K⟩)) :=
        Classical.decPred _
      have hrow : ae (Sum.inl (Sum.inl (Sum.inr j))) =
          fun r => if (∃ K, e.symm r = Sum.inr (Sum.inl ⟨j, K⟩)) then 1 else 0 := by
        funext r; dsimp only [ae]
        cases h : e.symm r with
        | inl _ => simp
        | inr s => cases s with
          | inl p =>
            rcases p with ⟨j', K'⟩
            by_cases hj : j' = j
            · subst hj; simp
            · simp [hj]
          | inr _ => simp
      rw [hrow, dotProduct_ind_equiv e (fun idx : BasicIdx Q => ∃ K, idx = Sum.inr (Sum.inl ⟨j, K⟩)) x]
      symm
      refine Finset.sum_nbij (fun K => Sum.inr (Sum.inl ⟨j, K⟩)) ?_ ?_ ?_ ?_
      · intro K _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨K, rfl⟩⟩
      · intro K1 _ K2 _ h
        simp only [Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
        exact h
      · intro idx hidx
        obtain ⟨K, rfl⟩ := (Finset.mem_filter.mp hidx).2
        exact ⟨K, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    have hGS : ∀ j : Fin Q.numSoft,
        ae (Sum.inl (Sum.inr j)) ⬝ᵥ x =
          ∑ K : {K // K ∈ configs Q (Q.soft j).scope}, basicGS (fun idx => x (e idx)) j K := by
      intro j
      let : DecidablePred (fun idx : BasicIdx Q => ∃ K, idx = Sum.inr (Sum.inr ⟨j, K⟩)) :=
        Classical.decPred _
      have hrow : ae (Sum.inl (Sum.inr j)) =
          fun r => if (∃ K, e.symm r = Sum.inr (Sum.inr ⟨j, K⟩)) then 1 else 0 := by
        funext r; dsimp only [ae]
        cases h : e.symm r with
        | inl _ => simp
        | inr s => cases s with
          | inl _ => simp
          | inr p =>
            rcases p with ⟨j', K'⟩
            by_cases hj : j' = j
            · subst hj; simp
            · simp [hj]
      rw [hrow, dotProduct_ind_equiv e (fun idx : BasicIdx Q => ∃ K, idx = Sum.inr (Sum.inr ⟨j, K⟩)) x]
      symm
      refine Finset.sum_nbij (fun K => Sum.inr (Sum.inr ⟨j, K⟩)) ?_ ?_ ?_ ?_
      · intro K _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨K, rfl⟩⟩
      · intro K1 _ K2 _ h
        simp only [Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
        exact h
      · intro idx hidx
        obtain ⟨K, rfl⟩ := (Finset.mem_filter.mp hidx).2
        exact ⟨K, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    have hCH : ∀ (j : Fin Q.numHard) (v : {v // v ∈ (Q.hard j).scope}) (i : {α // α ∈ Q.dom v.1}),
        ae (Sum.inr (Sum.inl ⟨j, v, i⟩)) ⬝ᵥ x =
          (∑ K ∈ Finset.univ.filter (fun K : {K // K ∈ configs Q (Q.hard j).scope} =>
            K.1 v.1 = some i.1), basicGH (fun idx => x (e idx)) j K) -
          basicY (fun idx => x (e idx)) v.1 i := by
      intro j v i; dsimp only [ae]
      have hsub :
          (fun r => (match e.symm r with
            | Sum.inr (Sum.inl ⟨j', K⟩) => if j' = j ∧ K.1 v.1 = some i.1 then (1 : ℚ) else 0
            | _ => 0) - (if r = e (Sum.inl ⟨v.1, i⟩) then 1 else 0)) ⬝ᵥ x =
          (fun r => match e.symm r with
            | Sum.inr (Sum.inl ⟨j', K⟩) => if j' = j ∧ K.1 v.1 = some i.1 then (1 : ℚ) else 0
            | _ => 0) ⬝ᵥ x -
          (fun r => if r = e (Sum.inl ⟨v.1, i⟩) then (1 : ℚ) else 0) ⬝ᵥ x := sub_dotProduct _ _ x
      rw [hsub, dotProduct_pos_single]
      congr 1
      let : DecidablePred (fun idx : BasicIdx Q =>
          ∃ K, idx = Sum.inr (Sum.inl ⟨j, K⟩) ∧ K.1 v.1 = some i.1) := Classical.decPred _
      have hrow : (fun r => match e.symm r with
            | Sum.inr (Sum.inl ⟨j', K⟩) => if j' = j ∧ K.1 v.1 = some i.1 then (1 : ℚ) else 0
            | _ => 0) =
          fun r => if (∃ K, e.symm r = Sum.inr (Sum.inl ⟨j, K⟩) ∧ K.1 v.1 = some i.1)
                   then (1 : ℚ) else 0 := by
        funext r; cases h : e.symm r with
        | inl _ => simp
        | inr s => cases s with
          | inl p =>
            rcases p with ⟨j', K'⟩
            by_cases hj : j' = j
            · subst hj; simp
            · simp [hj]
          | inr _ => simp
      rw [hrow, dotProduct_ind_equiv e
        (fun idx : BasicIdx Q => ∃ K, idx = Sum.inr (Sum.inl ⟨j, K⟩) ∧ K.1 v.1 = some i.1) x]
      symm
      refine Finset.sum_nbij (fun K => Sum.inr (Sum.inl ⟨j, K⟩)) ?_ ?_ ?_ ?_
      · intro K hK
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨K, rfl, (Finset.mem_filter.mp hK).2⟩⟩
      · intro K1 _ K2 _ h
        simp only [Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
        exact h
      · intro idx hidx
        obtain ⟨K, rfl, hKv⟩ := (Finset.mem_filter.mp hidx).2
        exact ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKv⟩, rfl⟩
      · intro _ _; rfl
    have hCS : ∀ (j : Fin Q.numSoft) (v : {v // v ∈ (Q.soft j).scope}) (i : {α // α ∈ Q.dom v.1}),
        ae (Sum.inr (Sum.inr ⟨j, v, i⟩)) ⬝ᵥ x =
          (∑ K ∈ Finset.univ.filter (fun K : {K // K ∈ configs Q (Q.soft j).scope} =>
            K.1 v.1 = some i.1), basicGS (fun idx => x (e idx)) j K) -
          basicY (fun idx => x (e idx)) v.1 i := by
      intro j v i; dsimp only [ae]
      have hsub :
          (fun r => (match e.symm r with
            | Sum.inr (Sum.inr ⟨j', K⟩) => if j' = j ∧ K.1 v.1 = some i.1 then (1 : ℚ) else 0
            | _ => 0) - (if r = e (Sum.inl ⟨v.1, i⟩) then 1 else 0)) ⬝ᵥ x =
          (fun r => match e.symm r with
            | Sum.inr (Sum.inr ⟨j', K⟩) => if j' = j ∧ K.1 v.1 = some i.1 then (1 : ℚ) else 0
            | _ => 0) ⬝ᵥ x -
          (fun r => if r = e (Sum.inl ⟨v.1, i⟩) then (1 : ℚ) else 0) ⬝ᵥ x := sub_dotProduct _ _ x
      rw [hsub, dotProduct_pos_single]
      congr 1
      let : DecidablePred (fun idx : BasicIdx Q =>
          ∃ K, idx = Sum.inr (Sum.inr ⟨j, K⟩) ∧ K.1 v.1 = some i.1) := Classical.decPred _
      have hrow : (fun r => match e.symm r with
            | Sum.inr (Sum.inr ⟨j', K⟩) => if j' = j ∧ K.1 v.1 = some i.1 then (1 : ℚ) else 0
            | _ => 0) =
          fun r => if (∃ K, e.symm r = Sum.inr (Sum.inr ⟨j, K⟩) ∧ K.1 v.1 = some i.1)
                   then (1 : ℚ) else 0 := by
        funext r; cases h : e.symm r with
        | inl _ => simp
        | inr s => cases s with
          | inl _ => simp
          | inr p =>
            rcases p with ⟨j', K'⟩
            by_cases hj : j' = j
            · subst hj; simp
            · simp [hj]
      rw [hrow, dotProduct_ind_equiv e
        (fun idx : BasicIdx Q => ∃ K, idx = Sum.inr (Sum.inr ⟨j, K⟩) ∧ K.1 v.1 = some i.1) x]
      symm
      refine Finset.sum_nbij (fun K => Sum.inr (Sum.inr ⟨j, K⟩)) ?_ ?_ ?_ ?_
      · intro K hK
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨K, rfl, (Finset.mem_filter.mp hK).2⟩⟩
      · intro K1 _ K2 _ h
        simp only [Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
        exact h
      · intro idx hidx
        obtain ⟨K, rfl, hKv⟩ := (Finset.mem_filter.mp hidx).2
        exact ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKv⟩, rfl⟩
      · intro _ _; rfl
    have hineq_iff : (∀ i : I, ai i ⬝ᵥ x ≤ ci i) ↔
        ∀ idx : BasicIdx Q, 0 ≤ x (e idx) ∧ x (e idx) ≤ 1 := by
      constructor
      · intro h idx
        have h0 := h (Sum.inl (e idx)); dsimp only [ai, ci] at h0; rw [dotProduct_neg_single] at h0
        have h1 := h (Sum.inr (e idx)); dsimp only [ai, ci] at h1; rw [dotProduct_pos_single] at h1
        exact ⟨by linarith, h1⟩
      · intro h i; rcases i with r0 | r0
        · dsimp only [ai, ci]; rw [dotProduct_neg_single]
          have := (h (e.symm r0)).1; simp only [e.apply_symm_apply] at this; linarith
        · dsimp only [ai, ci]; rw [dotProduct_pos_single]
          have := (h (e.symm r0)).2; simpa only [e.apply_symm_apply] using this
    constructor
    · rintro ⟨hy, hgh, hgs, hch, hcs, h01⟩
      refine ⟨fun j => ?_, hineq_iff.mpr h01⟩
      rcases j with ((v | j) | j) | (⟨j, v, i⟩ | ⟨j, v, i⟩)
      · rw [hY v]; exact hy v
      · rw [hGH j]; exact hgh j
      · rw [hGS j]; exact hgs j
      · rw [hCH j v i, hch j v.1 v.2 i, sub_self]
      · rw [hCS j v i, hcs j v.1 v.2 i, sub_self]
    · rintro ⟨heq, hineq⟩
      refine ⟨fun v => by rw [← hY v]; exact heq (Sum.inl (Sum.inl (Sum.inl v))),
        fun j => by rw [← hGH j]; exact heq (Sum.inl (Sum.inl (Sum.inr j))),
        fun j => by rw [← hGS j]; exact heq (Sum.inl (Sum.inr j)),
        fun j v hv i => sub_eq_zero.mp (by rw [← hCH j ⟨v, hv⟩ i]; exact heq (Sum.inr (Sum.inl ⟨j, ⟨v, hv⟩, i⟩))),
        fun j v hv i => sub_eq_zero.mp (by rw [← hCS j ⟨v, hv⟩ i]; exact heq (Sum.inr (Sum.inr ⟨j, ⟨v, hv⟩, i⟩))),
        hineq_iff.mp hineq⟩
  rw [hset]
  exact isRationalPolyhedron_of_eqs_and_ineqs ae ce ai ci

/-- **Non-Integrality of the Basic LP on `K_3` (`NC5` bridged to `RatPoly`):**
`basicPolytopeFin (k3IndSetCSP ℚ)` is a rational polyhedron (`IsRationalPolyhedron`) that is NOT
an integer polyhedron (`¬IsIntegerPolyhedron`). -/
theorem basicPolytopeFin_k3_isRational_not_integer :
    IsRationalPolyhedron (basicPolytopeFin (k3IndSetCSP ℚ)) ∧
    ¬IsIntegerPolyhedron (basicPolytopeFin (k3IndSetCSP ℚ)) := by
  refine ⟨basicPolytopeFin_isRationalPolyhedron (k3IndSetCSP ℚ), ?_⟩
  rintro ⟨_, hInt⟩
  obtain ⟨hHalf_mem, hHalf_obj, hCSP_le, hHalf_not⟩ := kk15_nc5_k3_basicLP_gap ℚ
  let e := Fintype.equivFin (BasicIdx (k3IndSetCSP ℚ))
  let L := LinearEquiv.funCongrLeft ℚ ℚ e.symm
  let xHalf : Fin (Fintype.card (BasicIdx (k3IndSetCSP ℚ))) → ℚ := L (k3HalfBasicPoint ℚ)
  have hxHalf_mem : xHalf ∈ basicPolytopeFin (k3IndSetCSP ℚ) := ⟨k3HalfBasicPoint ℚ, hHalf_mem, rfl⟩
  rw [← hInt] at hxHalf_mem
  have hproj_in : proj1 (k3IndSetCSP ℚ) (L.symm xHalf) ∈ cspPolytope (k3IndSetCSP ℚ) := by
    have hL : (proj1 (k3IndSetCSP ℚ) ∘ₗ L.symm.toLinearMap) ''
        integerHull (basicPolytopeFin (k3IndSetCSP ℚ)) ⊆ cspPolytope (k3IndSetCSP ℚ) := by
      unfold integerHull
      rw [image_convexHull_linearMap]
      refine convexHull_min ?_ (convex_convexHull ℚ _)
      rintro _ ⟨x, ⟨⟨f, hfP, rfl⟩, hxInt⟩, rfl⟩
      have hIcc : ∀ r, 0 ≤ L f r ∧ L f r ≤ 1 := fun r => hfP.2.2.2.2.2 (e.symm r)
      have hxBin : IsBinaryVec (L f) := (mem_integerPoints_iff_isBinaryVec_of_Icc hIcc).mp hxInt
      have hfBin : IsBinaryVec f := fun idx => by
        simpa [L, LinearEquiv.funCongrLeft] using hxBin (e idx)
      obtain ⟨z, ⟨hz, rfl⟩, _⟩ := eq_encodeBasic_of_binary_mem_basicPolytope hfP hfBin
      have hsymm : L.symm (L (encodeBasic (k3IndSetCSP ℚ) z)) = encodeBasic (k3IndSetCSP ℚ) z :=
        L.symm_apply_apply _
      change proj1 (k3IndSetCSP ℚ) (L.symm (L (encodeBasic (k3IndSetCSP ℚ) z))) ∈ _
      rw [hsymm, proj1_encodeBasic hz]
      exact subset_convexHull ℚ _ ⟨z, hz, rfl⟩
    exact hL ⟨xHalf, hxHalf_mem, rfl⟩
  have hsymm_half : L.symm xHalf = k3HalfBasicPoint ℚ := L.symm_apply_apply _
  rw [hsymm_half] at hproj_in
  exact hHalf_not hproj_in

end RationalPolyhedronBridge

end PNP.KK15TreewidthLPIntegralityCore
