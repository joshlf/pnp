/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ThinPathsetDensityMeasureCore
import PNP.RossmanDistConnCircuitCore
import PNP.RossmanPathsetFormulaMeasureCore
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

/-!
# Rossman Pathset Complexity `χ*`, Join-Tree Potential `Φ`, and `n^{Ω(log k)}` Lower Bound

This module formalizes the combinatorial heart of Benjamin Rossman's
*Formulas versus Circuits for Small Distance Connectivity* (*STOC 2014*, pp. 203–212,
`doi:10.1145/2591796.2591828`; *SIAM J. Comput.* 47(5):1986–2028, 2018,
`doi:10.1137/15m1027310`):

1. **Binary Patterns & Operations (`Section 1`):**
   - Defines binary join-tree patterns `Pattern k` (`empty`, `edge i`, `join l r`), underlying
     pattern graph `Pattern.graph`, sub-pattern enumeration `Pattern.subPatterns`, `S`-restriction
     `Pattern.restrict`, away-restriction `Pattern.away` (`A ⊖ B`), and strict patterns
     `strictPatterns G` with cardinality bound `|strictPatterns G| ≤ 2 ^ (4 * 2 ^ |E_G|)`.

2. **Pattern-Indexed & Unrestricted Pathset Complexity (`pcost`, `chiStar`, `Section 2`):**
   - Defines `pcost m A X` (`χ_A(X)`) and `chiStar m G X` (`χ_G(X)`) via finite coverings by
     joins of `(m)`-small pathsets.
   - Proves the four structural axioms (base case, monotonicity, sub-additivity, small-join rule),
     projection monotonicity (`pcost_proj_le`, Rossman Lemma 10.2), respecting-restriction
     monotonicity (`pcost_restrict_le`, Rossman Lemma 10.3), and the strict-pattern reduction
     from `chiStar` to `pcost` (`exists_strict_pattern_pcost_le`, Rossman Lemma 9.3 / Cor. 9.4).

3. **Join-Tree Potential `Φ(A)` & `n^{Ω(log k)}` Lower Bound (`Section 3`):**
   - Defines Rossman's recursive potential `phi A : ℝ` (`Φ(A)`) as the least fixed point of the
     one-sided (`†`) and balanced (`‡`) inequalities over all sub-pattern pairs.
   - Proves `pcost_ge_rpow_phi_mul_density`: `m ^ Φ(A) * δ(X) ≤ χ_A(X)` (Rossman Lemma 11.2,
     via the three-factor split and AM-GM).
   - Proves `phi_ge_restrict_add_compl`: `Φ(A) ≥ Φ(A ↾ S) + c(A ↾ Sᶜ)` (Rossman Lemma 11.3).
   - Proves `phi_ge_log_longestPath_add_compCount`: `Φ(A) ≥ (1 / 6) * log₂(ℓ(A)) + c(A)`
     (Rossman Lemma 11.4, complete 5-case structural induction).
   - Concludes Rossman's main combinatorial theorem `chiStar_full_lb`:
     `m ^ ((1 / 6) * log₂ k + 1) * δ(X) ≤ 2 ^ (4 * 2 ^ k) * χ_{P_k}(X)`.

4. **Concrete `L = 3, W = 2` Savitch Witness (`Section 4`):**
   - Exhibits the exact `10`-leaf Savitch monotone formula `savitchL3W2` on `N = 6` vertices and
     verifies that it separates all `4` layered paths (`XDom 2 2`) from all `16` cuts (`YDom 2 2`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RossmanPathsetPotentialLBCore

open scoped BigOperators
open PNP.ThinPathsetDensityMeasureCore

-- Align `DecidableEq (PathTuple k W)` with `ThinPathsetDensityMeasureCore`.
private local instance (priority := high) instDecEqPathTuple {k W : Nat} :
    DecidableEq (Fin (k + 1) → Fin W) :=
  Fintype.decidablePiFintype

/-! ## Section 1: Binary Patterns, Sub-Patterns, Restrictions, and Strict Patterns -/

/-- A rooted binary join-tree pattern whose leaves are labeled by edges of `P_k` (or empty). -/
inductive Pattern (k : Nat) where
  | empty : Pattern k
  | edge : Fin k → Pattern k
  | join : Pattern k → Pattern k → Pattern k
  deriving DecidableEq

/-- Node count of a pattern (strictly decreases on strict sub-patterns). -/
def Pattern.size {k : Nat} : Pattern k → Nat
  | .empty => 1
  | .edge _ => 1
  | .join l r => 1 + l.size + r.size

/-- Every pattern has size at least `1`. -/
theorem Pattern.size_pos {k : Nat} (A : Pattern k) : 1 ≤ A.size := by
  cases A with
  | empty => exact le_refl 1
  | edge _ => exact le_refl 1
  | join l r => simp [Pattern.size]; omega

/-- Underlying pattern graph `G_A ⊆ P_k` of a pattern `A`. -/
def Pattern.graph {k : Nat} : Pattern k → PatternGraph k
  | .empty => ∅
  | .edge i => {i}
  | .join l r => l.graph ∪ r.graph

/-- Vertex set `V_A` of a pattern `A`. -/
def Pattern.verts {k : Nat} (A : Pattern k) : Finset (Fin (k + 1)) :=
  A.graph.verts

/-- Component count `c(A)` of a pattern `A`. -/
def Pattern.compCount {k : Nat} (A : Pattern k) : Nat :=
  A.graph.compCount

/-- Longest path length `ℓ(A)` of a pattern `A`. -/
def Pattern.longestPath {k : Nat} (A : Pattern k) : Nat :=
  A.graph.longestPath

/-- Complete list of sub-patterns `A' ⪯ A` of a pattern `A` (including `A` itself). -/
def Pattern.subPatterns {k : Nat} : Pattern k → List (Pattern k)
  | .empty => [.empty]
  | .edge i => [.edge i]
  | .join l r => .join l r :: (l.subPatterns ++ r.subPatterns)

/-- Every pattern is a sub-pattern of itself. -/
theorem Pattern.self_mem_subPatterns {k : Nat} (A : Pattern k) : A ∈ A.subPatterns := by
  cases A <;> simp [Pattern.subPatterns]

/-- `subPatterns` is transitive. -/
theorem Pattern.subPatterns_trans {k : Nat} {A B C : Pattern k}
    (h1 : A ∈ B.subPatterns) (h2 : B ∈ C.subPatterns) : A ∈ C.subPatterns := by
  induction C with
  | empty =>
      simp only [Pattern.subPatterns, List.mem_singleton] at h2
      subst h2; exact h1
  | edge i =>
      simp only [Pattern.subPatterns, List.mem_singleton] at h2
      subst h2; exact h1
  | join l r ihl ihr =>
      simp only [Pattern.subPatterns, List.mem_cons, List.mem_append] at h2 ⊢
      rcases h2 with rfl | hl | hr
      · simpa [Pattern.subPatterns] using h1
      · exact Or.inr (Or.inl (ihl hl))
      · exact Or.inr (Or.inr (ihr hr))

/-- Left and right children of a join belong to its `subPatterns`. -/
theorem Pattern.left_mem_subPatterns {k : Nat} (l r : Pattern k) :
    l ∈ (Pattern.join l r).subPatterns := by
  simp [Pattern.subPatterns, Pattern.self_mem_subPatterns]

/-- Right child of a join belongs to its `subPatterns`. -/
theorem Pattern.right_mem_subPatterns {k : Nat} (l r : Pattern k) :
    r ∈ (Pattern.join l r).subPatterns := by
  simp [Pattern.subPatterns, Pattern.self_mem_subPatterns]

/-- Sub-patterns have `size ≤` the parent pattern's size. -/
theorem Pattern.size_le_of_mem_subPatterns {k : Nat} {A B : Pattern k}
    (h : A ∈ B.subPatterns) : A.size ≤ B.size := by
  induction B with
  | empty => simp only [Pattern.subPatterns, List.mem_singleton] at h; subst h; exact le_refl _
  | edge i => simp only [Pattern.subPatterns, List.mem_singleton] at h; subst h; exact le_refl _
  | join l r ihl ihr =>
      simp only [Pattern.subPatterns, List.mem_cons, List.mem_append] at h
      rcases h with rfl | hl | hr
      · exact le_refl _
      · have := ihl hl; simp [Pattern.size]; omega
      · have := ihr hr; simp [Pattern.size]; omega

/-- Sub-patterns have underlying graph contained in the parent's graph. -/
theorem Pattern.graph_subset_of_mem_subPatterns {k : Nat} {A B : Pattern k}
    (h : A ∈ B.subPatterns) : A.graph ⊆ B.graph := by
  induction B with
  | empty =>
      simp only [Pattern.subPatterns, List.mem_singleton] at h
      subst h; exact Finset.Subset.rfl
  | edge i =>
      simp only [Pattern.subPatterns, List.mem_singleton] at h
      subst h; exact Finset.Subset.rfl
  | join l r ihl ihr =>
      simp only [Pattern.subPatterns, List.mem_cons, List.mem_append] at h
      rcases h with rfl | hl | hr
      · exact Finset.Subset.rfl
      · exact (ihl hl).trans Finset.subset_union_left
      · exact (ihr hr).trans Finset.subset_union_right

/-- Restriction `A ↾ S` of a pattern `A` to a vertex set `S`: prunes every leaf edge whose
endpoints do not both lie in `S`, preserving the internal `join` skeleton. -/
def Pattern.restrict {k : Nat} : Pattern k → Finset (Fin (k + 1)) → Pattern k
  | .empty, _ => .empty
  | .edge i, S => if i.castSucc ∈ S ∧ i.succ ∈ S then .edge i else .empty
  | .join l r, S => .join (l.restrict S) (r.restrict S)

/-- `Pattern.restrict` preserves `size` identically. -/
@[simp] theorem Pattern.size_restrict {k : Nat} (A : Pattern k) (S : Finset (Fin (k + 1))) :
    (A.restrict S).size = A.size := by
  induction A with
  | empty => rfl
  | edge i =>
      dsimp only [Pattern.restrict]
      split <;> rfl
  | join l r ihl ihr =>
      simp [Pattern.restrict, Pattern.size, ihl, ihr]

/-- The underlying graph of `A.restrict S` is `A.graph.restrict S`. -/
@[simp] theorem Pattern.graph_restrict {k : Nat} (A : Pattern k) (S : Finset (Fin (k + 1))) :
    (A.restrict S).graph = A.graph.restrict S := by
  induction A with
  | empty => simp [Pattern.restrict, Pattern.graph, PatternGraph.restrict]
  | edge i =>
      dsimp only [Pattern.restrict]
      split_ifs with h
      · ext j
        simp only [Pattern.graph, PatternGraph.restrict, Finset.mem_singleton, Finset.mem_filter]
        exact ⟨fun hj => ⟨hj, hj ▸ h⟩, fun hj => hj.1⟩
      · ext j
        simp only [Pattern.graph, PatternGraph.restrict, Finset.notMem_empty, Finset.mem_filter,
          Finset.mem_singleton, false_iff]
        rintro ⟨rfl, hj⟩; exact h hj
  | join l r ihl ihr =>
      simp only [Pattern.restrict, Pattern.graph, ihl, ihr, patternGraph_restrict_union]

/-- Restricting a pattern to a superset of its vertices leaves it unchanged. -/
theorem Pattern.restrict_eq_self_of_verts_subset {k : Nat} {A : Pattern k}
    {S : Finset (Fin (k + 1))} (h : A.verts ⊆ S) : A.restrict S = A := by
  induction A with
  | empty => rfl
  | edge i =>
      have h1 : i.castSucc ∈ S := h (by simp [Pattern.verts, Pattern.graph])
      have h2 : i.succ ∈ S := h (by simp [Pattern.verts, Pattern.graph])
      simp [Pattern.restrict, h1, h2]
  | join l r ihl ihr =>
      have hl : l.verts ⊆ S := (verts_mono Finset.subset_union_left).trans h
      have hr : r.verts ⊆ S := (verts_mono Finset.subset_union_right).trans h
      simp [Pattern.restrict, ihl hl, ihr hr]

/-- Sub-patterns of `A.restrict S` are precisely `A'.restrict S` for `A' ∈ A.subPatterns`. -/
theorem Pattern.subPatterns_restrict {k : Nat} (A : Pattern k) (S : Finset (Fin (k + 1))) :
    (A.restrict S).subPatterns = A.subPatterns.map (fun B => B.restrict S) := by
  induction A with
  | empty => rfl
  | edge i =>
      by_cases h : i.castSucc ∈ S ∧ i.succ ∈ S <;> simp [Pattern.restrict, Pattern.subPatterns, h]
  | join l r ihl ihr =>
      simp [Pattern.restrict, Pattern.subPatterns, ihl, ihr]

/-- Pattern away-restriction `A ⊖ T`: restricts `A` to components of `G_A` disjoint from `T`. -/
def Pattern.away {k : Nat} (A : Pattern k) (T : Finset (Fin (k + 1))) : Pattern k :=
  A.restrict (awayVerts A.graph T)

/-- Underlying graph of `A.away T` is `A.graph.away T`. -/
@[simp] theorem Pattern.graph_away {k : Nat} (A : Pattern k) (T : Finset (Fin (k + 1))) :
    (A.away T).graph = A.graph.away T :=
  Pattern.graph_restrict A (awayVerts A.graph T)

/-- `Pattern.away` preserves `size`. -/
@[simp] theorem Pattern.size_away {k : Nat} (A : Pattern k) (T : Finset (Fin (k + 1))) :
    (A.away T).size = A.size :=
  Pattern.size_restrict A (awayVerts A.graph T)

/-- Away-restriction commutes with `S`-restriction when `S` is `A.graph`-respecting:
`(A.away T).restrict S` and `(A.restrict S).away (T ∩ S)` have the exact same graph (and in fact
`(A.restrict S).away T` has the same graph as `(A.away T).restrict S` when `IsRespecting A.graph S`
and `S` separates components). -/
theorem awayVerts_restrict_of_respecting {k : Nat} {G : PatternGraph k}
    {S : Finset (Fin (k + 1))} (hS : IsRespecting G S) (T : Finset (Fin (k + 1))) :
    awayVerts (G.restrict S) T = awayVerts G T ∩ S := by
  ext u
  simp only [awayVerts, Finset.mem_filter, Finset.mem_inter, verts_restrict_of_respecting hS]
  constructor
  · rintro ⟨⟨huG, huS⟩, hno⟩
    refine ⟨⟨huG, fun w hwT hpc => ?_⟩, huS⟩
    have hwS : w ∈ S := (pathConnected_mem_iff_of_respecting hS hpc).mp huS
    have hpcS : PathConnected (G.restrict S) u w := by
      refine ⟨verts_restrict_of_respecting hS ▸ Finset.mem_inter.mpr ⟨huG, huS⟩,
        verts_restrict_of_respecting hS ▸ Finset.mem_inter.mpr ⟨hpc.2.1, hwS⟩,
        fun i h1 h2 => ?_⟩
      have hiG : i ∈ G := hpc.2.2 i h1 h2
      have hpc_i : PathConnected G u i.castSucc := by
        refine ⟨huG, mem_verts_iff.mpr ⟨i, hiG, Or.inl rfl⟩, fun j hj1 hj2 => ?_⟩
        have hic : i.castSucc.val = i.val := rfl
        rw [hic] at hj1 hj2
        exact hpc.2.2 j (by omega) (by omega)
      have hiS1 : i.castSucc ∈ S := (pathConnected_mem_iff_of_respecting hS hpc_i).mp huS
      exact Finset.mem_filter.mpr ⟨hiG, hiS1, (hS i hiG).mp hiS1⟩
    exact hno w hwT hpcS
  · rintro ⟨⟨huG, hno⟩, huS⟩
    exact ⟨⟨huG, huS⟩, fun w hwT hpcS => hno w hwT (pathConnected_mono (restrict_subset G S) hpcS)⟩

/-- For any `A.graph`-respecting `S` and any `T`, `(A.restrict S).away T = (A.away T).restrict S`. -/
theorem Pattern.away_restrict_comm {k : Nat} {A : Pattern k} {S : Finset (Fin (k + 1))}
    (hS : IsRespecting A.graph S) (T : Finset (Fin (k + 1))) :
    (A.restrict S).away T = (A.away T).restrict S := by
  unfold Pattern.away
  rw [Pattern.graph_restrict, awayVerts_restrict_of_respecting hS T]
  have aux : ∀ (P : Pattern k) (U V : Finset (Fin (k + 1))),
      (P.restrict U).restrict (V ∩ U) = (P.restrict V).restrict U := by
    intro P U V
    induction P with
    | empty => rfl
    | edge i =>
        by_cases hU : i.castSucc ∈ U ∧ i.succ ∈ U
        · by_cases hV : i.castSucc ∈ V ∧ i.succ ∈ V
          · have hVU : i.castSucc ∈ V ∩ U ∧ i.succ ∈ V ∩ U :=
              ⟨Finset.mem_inter.mpr ⟨hV.1, hU.1⟩, Finset.mem_inter.mpr ⟨hV.2, hU.2⟩⟩
            simp [Pattern.restrict, hU, hV, hVU]
          · have hnot : ¬ (i.castSucc ∈ V ∩ U ∧ i.succ ∈ V ∩ U) := by
              simp only [Finset.mem_inter]; tauto
            simp [Pattern.restrict, hU, hV, hnot]
        · by_cases hV : i.castSucc ∈ V ∧ i.succ ∈ V <;> simp [Pattern.restrict, hU, hV]
    | join l r ihl ihr =>
        simp [Pattern.restrict, ihl, ihr]
  exact aux A S (awayVerts A.graph T)

/-- Strict patterns for a pattern graph `G`: every child of a join has strictly smaller graph. -/
def strictPatterns {k : Nat} (G : PatternGraph k) : Finset (Pattern k) :=
  if G.card = 0 then
    {.empty}
  else if G.card = 1 then
    G.image Pattern.edge
  else
    (G.powerset.filter (· ≠ G)).biUnion fun H =>
      ((G.powerset.filter (fun K => K ≠ G ∧ H ∪ K = G)).biUnion fun K =>
        if _hH : H.card < G.card then
          if _hK : K.card < G.card then
            (strictPatterns H).biUnion fun l =>
              (strictPatterns K).image fun r => Pattern.join l r
          else ∅
        else ∅)
termination_by G.card

/-- Every pattern in `strictPatterns G` has underlying graph equal to `G`. -/
theorem graph_eq_of_mem_strictPatterns {k : Nat} (G : PatternGraph k) :
    ∀ P ∈ strictPatterns G, P.graph = G := by
  intro P hP
  unfold strictPatterns at hP
  split_ifs at hP with h0 h1
  · simp only [Finset.mem_singleton] at hP
    subst hP
    exact (Finset.card_eq_zero.mp h0).symm
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
    rw [hj, Finset.mem_singleton] at hi
    rw [hj, hi]; rfl
  · obtain ⟨H, hH, hP1⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨K, hK, hP2⟩ := Finset.mem_biUnion.mp hP1
    split_ifs at hP2 with hHc hKc
    · obtain ⟨l, hl, hP3⟩ := Finset.mem_biUnion.mp hP2
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hP3
      have hlg := graph_eq_of_mem_strictPatterns H l hl
      have hrg := graph_eq_of_mem_strictPatterns K r hr
      have hHK : H ∪ K = G := (Finset.mem_filter.mp hK).2.2
      simp [Pattern.graph, hlg, hrg, hHK]
    · simp at hP2
    · simp at hP2
termination_by G.card

/-- Joining two strict patterns on proper subgraphs `H, K ⊂ G` with `H ∪ K = G` produces a
strict pattern in `strictPatterns G`. -/
theorem join_mem_strictPatterns {k : Nat} {G H K : PatternGraph k}
    (hH : H ⊂ G) (hK : K ⊂ G) (hHK : H ∪ K = G)
    {l r : Pattern k} (hl : l ∈ strictPatterns H) (hr : r ∈ strictPatterns K) :
    Pattern.join l r ∈ strictPatterns G := by
  have hHc : H.card < G.card := Finset.card_lt_card hH
  have hKc : K.card < G.card := Finset.card_lt_card hK
  have hG2 : 2 ≤ G.card := by
    by_contra hlt
    have hle1 : G.card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · omega
    · have hH0 : H = ∅ := Finset.card_eq_zero.mp (by omega)
      have hK0 : K = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hH0, hK0, Finset.empty_union] at hHK
      rw [← hHK] at h1; simp at h1
  unfold strictPatterns
  simp only [show G.card ≠ 0 by omega, show G.card ≠ 1 by omega, ↓reduceIte]
  refine Finset.mem_biUnion.mpr ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hH.1, hH.ne⟩, ?_⟩
  refine Finset.mem_biUnion.mpr
    ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hK.1, hK.ne, hHK⟩, ?_⟩
  simp only [hHc, hKc, ↓reduceDIte]
  exact Finset.mem_biUnion.mpr ⟨l, hl, Finset.mem_image.mpr ⟨r, hr, rfl⟩⟩

private def strictBound : Nat → Nat
  | 0 => 1
  | r + 1 => 2 ^ (4 * 2 ^ (r + 1) - 2 * (r + 1) - 4)

private theorem strictBound_mono {a b : Nat} (h : a ≤ b) : strictBound a ≤ strictBound b := by
  induction h with
  | refl => exact le_refl _
  | @step b hab ih =>
      refine Nat.le_trans ih ?_
      cases b with
      | zero => simp [strictBound]
      | succ b =>
          simp only [strictBound]
          apply Nat.pow_le_pow_right (by decide)
          have hpow : 2 ^ (b + 1) ≥ 2 := by
            calc 2 = 2 ^ 1 := rfl
              _ ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have h2 : 2 ^ (b + 2) = 2 * 2 ^ (b + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          omega

/-- **Cardinality bound on strict patterns (Rossman Lemma 9.2):**
For every pattern graph `G`, `(strictPatterns G).card ≤ 2 ^ (4 * 2 ^ G.card)`. -/
theorem card_strictPatterns_le {k : Nat} (G : PatternGraph k) :
    (strictPatterns G).card ≤ strictBound G.card := by
  unfold strictPatterns
  split_ifs with h0 h1
  · rw [h0]; simp [strictBound]
  · rw [h1]
    calc (G.image Pattern.edge).card ≤ G.card := Finset.card_image_le
      _ = 1 := h1
      _ ≤ strictBound 1 := by decide
  · have hG2 : 2 ≤ G.card := by omega
    let r := G.card - 1
    have hGr : G.card = r + 1 := by omega
    have hr1 : 1 ≤ r := by omega
    have hsub : ∀ H ∈ G.powerset.filter (· ≠ G),
        ((G.powerset.filter (fun K => K ≠ G ∧ H ∪ K = G)).biUnion fun K =>
          if _hH : H.card < G.card then
            if _hK : K.card < G.card then
              (strictPatterns H).biUnion fun l =>
                (strictPatterns K).image fun r => Pattern.join l r
            else ∅
          else ∅).card ≤ 2 ^ G.card * (strictBound r * strictBound r) := by
      intro H hH
      have hHsub : H ⊆ G := Finset.mem_powerset.mp (Finset.mem_filter.mp hH).1
      have hHne : H ≠ G := (Finset.mem_filter.mp hH).2
      have hHc : H.card < G.card := Finset.card_lt_card ⟨hHsub, fun h => hHne (Finset.Subset.antisymm hHsub h)⟩
      have hHr : H.card ≤ r := by omega
      have hIH_H : (strictPatterns H).card ≤ strictBound r :=
        Nat.le_trans (card_strictPatterns_le H) (strictBound_mono hHr)
      refine Nat.le_trans Finset.card_biUnion_le ?_
      have hterm : ∀ K ∈ G.powerset.filter (fun K => K ≠ G ∧ H ∪ K = G),
          (if _hH : H.card < G.card then
            if _hK : K.card < G.card then
              (strictPatterns H).biUnion fun l =>
                (strictPatterns K).image fun r => Pattern.join l r
            else ∅
          else ∅).card ≤ strictBound r * strictBound r := by
        intro K hK
        have hKsub : K ⊆ G := Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1
        have hKne : K ≠ G := (Finset.mem_filter.mp hK).2.1
        have hKc : K.card < G.card :=
          Finset.card_lt_card ⟨hKsub, fun h => hKne (Finset.Subset.antisymm hKsub h)⟩
        have hKr : K.card ≤ r := by omega
        have hIH_K : (strictPatterns K).card ≤ strictBound r :=
          Nat.le_trans (card_strictPatterns_le K) (strictBound_mono hKr)
        simp only [hHc, hKc, ↓reduceDIte]
        refine Nat.le_trans Finset.card_biUnion_le ?_
        calc ∑ l ∈ strictPatterns H, ((strictPatterns K).image (Pattern.join l)).card
            ≤ ∑ _l ∈ strictPatterns H, (strictPatterns K).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_image_le
          _ = (strictPatterns H).card * (strictPatterns K).card := by simp
          _ ≤ strictBound r * strictBound r := Nat.mul_le_mul hIH_H hIH_K
      calc ∑ K ∈ G.powerset.filter (fun K => K ≠ G ∧ H ∪ K = G), _
          ≤ (G.powerset.filter (fun K => K ≠ G ∧ H ∪ K = G)).card *
              (strictBound r * strictBound r) := by
            simpa using Finset.sum_le_sum hterm
        _ ≤ 2 ^ G.card * (strictBound r * strictBound r) := by
            apply Nat.mul_le_mul_right
            calc (G.powerset.filter _).card ≤ G.powerset.card := Finset.card_filter_le _ _
              _ = 2 ^ G.card := Finset.card_powerset G
    have htot :
        ((G.powerset.filter (· ≠ G)).biUnion fun H =>
          (G.powerset.filter (fun K => K ≠ G ∧ H ∪ K = G)).biUnion fun K =>
            if _hH : H.card < G.card then
              if _hK : K.card < G.card then
                (strictPatterns H).biUnion fun l =>
                  (strictPatterns K).image fun r => Pattern.join l r
              else ∅
            else ∅).card ≤
          2 ^ G.card * (2 ^ G.card * (strictBound r * strictBound r)) := by
      refine Nat.le_trans Finset.card_biUnion_le ?_
      calc ∑ H ∈ G.powerset.filter (· ≠ G), _
          ≤ (G.powerset.filter (· ≠ G)).card * (2 ^ G.card * (strictBound r * strictBound r)) := by
            simpa using Finset.sum_le_sum hsub
        _ ≤ 2 ^ G.card * (2 ^ G.card * (strictBound r * strictBound r)) := by
            apply Nat.mul_le_mul_right
            calc (G.powerset.filter _).card ≤ G.powerset.card := Finset.card_filter_le _ _
              _ = 2 ^ G.card := Finset.card_powerset G
    refine Nat.le_trans htot ?_
    rw [hGr]
    have hsb : strictBound r = 2 ^ (4 * 2 ^ r - 2 * r - 4) := by
      cases hr : r with
      | zero => omega
      | succ r' => rfl
    rw [hsb]
    simp only [strictBound]
    have hpow2 : 2 ^ r ≥ 2 := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr1
    have hr_le : 2 * r + 4 ≤ 4 * 2 ^ r := by
      have aux : ∀ n : Nat, 1 ≤ n → 2 * n + 4 ≤ 4 * 2 ^ n := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => decide
        | succ m _ ih => rw [Nat.pow_succ]; omega
      exact aux r hr1
    have hmul : 2 ^ (r + 1) * (2 ^ (r + 1) * (2 ^ (4 * 2 ^ r - 2 * r - 4) *
        2 ^ (4 * 2 ^ r - 2 * r - 4))) =
        2 ^ ((r + 1) + ((r + 1) + ((4 * 2 ^ r - 2 * r - 4) + (4 * 2 ^ r - 2 * r - 4)))) := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
    rw [hmul]
    apply Nat.pow_le_pow_right (by decide)
    have h2 : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
    omega
termination_by G.card

/-- Simplified doubly exponential upper bound `(strictPatterns G).card ≤ 2 ^ (4 * 2 ^ G.card)`. -/
theorem card_strictPatterns_le_two_pow {k : Nat} (G : PatternGraph k) :
    (strictPatterns G).card ≤ 2 ^ (4 * 2 ^ G.card) := by
  refine Nat.le_trans (card_strictPatterns_le G) ?_
  cases h : G.card with
  | zero => simp [strictBound]
  | succ r =>
      simp only [strictBound]
      exact Nat.pow_le_pow_right (by decide) (by omega)

/-! ## Section 2: Pathset Complexity `pcost` (`χ_A`) and `chiStar` (`χ_G`) -/

/-- Number of distinct endpoint pairs `(x i, x (i + 1))` realized by tuples `x ∈ A` on edge `i`. -/
def edgePairCount {k W : Nat} (i : Fin k) (A : CylPathset k W) : Nat :=
  ((Finset.univ : Finset (Fin W × Fin W)).filter
    fun p => ∃ x ∈ A, x i.castSucc = p.1 ∧ x i.succ = p.2).card

/-- `edgePairCount i ∅ = 0`. -/
@[simp] theorem edgePairCount_empty {k W : Nat} (i : Fin k) :
    edgePairCount i (∅ : CylPathset k W) = 0 := by
  simp [edgePairCount]

/-- `edgePairCount` is monotone in `A`. -/
theorem edgePairCount_mono {k W : Nat} (i : Fin k) {A B : CylPathset k W} (h : A ⊆ B) :
    edgePairCount i A ≤ edgePairCount i B := by
  apply Finset.card_le_card
  intro p hp
  obtain ⟨_, x, hx, h1, h2⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, h hx, h1, h2⟩

/-- `edgePairCount` is sub-additive under binary union. -/
theorem edgePairCount_union_le {k W : Nat} (i : Fin k) (A B : CylPathset k W) :
    edgePairCount i (A ∪ B) ≤ edgePairCount i A + edgePairCount i B := by
  unfold edgePairCount
  have hsub :
      (Finset.univ.filter fun p : Fin W × Fin W =>
          ∃ x ∈ A ∪ B, x i.castSucc = p.1 ∧ x i.succ = p.2) ⊆
        (Finset.univ.filter fun p : Fin W × Fin W =>
            ∃ x ∈ A, x i.castSucc = p.1 ∧ x i.succ = p.2) ∪
          (Finset.univ.filter fun p : Fin W × Fin W =>
            ∃ x ∈ B, x i.castSucc = p.1 ∧ x i.succ = p.2) := by
    intro p hp
    obtain ⟨_, x, hx, h1, h2⟩ := Finset.mem_filter.mp hp
    rcases Finset.mem_union.mp hx with hxA | hxB
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxA, h1, h2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxB, h1, h2⟩)
  exact Nat.le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/-- **Base-case density bound:** `W ^ 2 * density A ≤ edgePairCount i A`. -/
theorem sq_mul_density_le_edgePairCount {k W : Nat} (hW : 1 ≤ W) (i : Fin k)
    (A : CylPathset k W) :
    (W : ℚ) ^ 2 * density A ≤ (edgePairCount i A : ℚ) := by
  let P := (Finset.univ : Finset (Fin W × Fin W)).filter
    fun p => ∃ x ∈ A, x i.castSucc = p.1 ∧ x i.succ = p.2
  have hcard : A.card ≤ P.card * W ^ (k - 1) := by
    let fiber (p : Fin W × Fin W) : Finset (PathTuple k W) :=
      Finset.univ.filter fun x => x i.castSucc = p.1 ∧ x i.succ = p.2
    have hcov : A ⊆ P.biUnion fiber := by
      intro x hx
      refine Finset.mem_biUnion.mpr ⟨(x i.castSucc, x i.succ),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, rfl, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩
    have hfib : ∀ p : Fin W × Fin W, (fiber p).card = W ^ (k - 1) := by
      intro p
      have hne : i.castSucc ≠ i.succ := by
        intro h; have := congrArg Fin.val h; simp at this
      let S : Finset (Fin (k + 1)) := {i.castSucc, i.succ}
      have hScard : S.card = 2 := Finset.card_pair hne
      have hbij : (fiber p).card =
          (Finset.univ : Finset ({v : Fin (k + 1) // v ∉ S} → Fin W)).card := by
        refine Finset.card_bij (fun x _ v => x v.val) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro x hx y hy heq
          obtain ⟨_, hx1, hx2⟩ := Finset.mem_filter.mp hx
          obtain ⟨_, hy1, hy2⟩ := Finset.mem_filter.mp hy
          funext v
          by_cases hv : v ∈ S
          · rcases Finset.mem_insert.mp hv with rfl | hv2
            · exact hx1.trans hy1.symm
            · rw [Finset.mem_singleton.mp hv2]; exact hx2.trans hy2.symm
          · exact congrFun heq ⟨v, hv⟩
        · intro f _
          let x : PathTuple k W := fun v =>
            if h1 : v = i.castSucc then p.1
            else if h2 : v = i.succ then p.2
            else f ⟨v, by simp [S, h1, h2]⟩
          refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [x], by simp [x, hne.symm]⟩,
            ?_⟩
          funext ⟨v, hv⟩
          have h1 : v ≠ i.castSucc := fun h => hv (by simp [S, h])
          have h2 : v ≠ i.succ := fun h => hv (by simp [S, h])
          simp [x, h1, h2]
      rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      have hcomp : Fintype.card {v : Fin (k + 1) // v ∉ S} = k - 1 := by
        have h1 : Fintype.card {v : Fin (k + 1) // v ∉ S} = Sᶜ.card := by
          rw [Fintype.card_subtype]
          congr 1; ext v; simp
        rw [h1, Finset.card_compl, Fintype.card_fin, hScard]
        have hk : 1 ≤ k := by have := i.isLt; omega
        omega
      rw [hcomp]
    calc A.card ≤ (P.biUnion fiber).card := Finset.card_le_card hcov
      _ ≤ ∑ p ∈ P, (fiber p).card := Finset.card_biUnion_le
      _ = P.card * W ^ (k - 1) := by simp [hfib]
  have hk : 1 ≤ k := by have := i.isLt; omega
  have hWpos : (0 : ℚ) < W := by exact_mod_cast (show 0 < W by omega)
  unfold density
  have hpow : (W : ℚ) ^ (k + 1) = (W : ℚ) ^ 2 * (W : ℚ) ^ (k - 1) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow, ← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero 2 (ne_of_gt hWpos))]
  rw [div_le_iff₀ (pow_pos hWpos _)]
  exact_mod_cast hcard

/-- Singleton cylinder fixing coordinates in `S` to match `x`. -/
def cylPoint {k W : Nat} (S : Finset (Fin (k + 1))) (x : PathTuple k W) : CylPathset k W :=
  Finset.univ.filter fun y => ∀ v ∈ S, y v = x v

/-- `x ∈ cylPoint S x`. -/
theorem self_mem_cylPoint {k W : Nat} (S : Finset (Fin (k + 1))) (x : PathTuple k W) :
    x ∈ cylPoint S x :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩

/-- `cylPoint S x` depends only on `S`. -/
theorem dependsOn_cylPoint {k W : Nat} (S : Finset (Fin (k + 1))) (x : PathTuple k W) :
    DependsOn S (cylPoint S x) := by
  intro a b hab
  simp only [cylPoint, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h v hv => (hab v hv).symm.trans (h v hv), fun h v hv => (hab v hv).trans (h v hv)⟩

/-- Cardinality of `cylPoint S x` is `W ^ (k + 1 - S.card)`. -/
theorem card_cylPoint {k W : Nat} (S : Finset (Fin (k + 1))) (x : PathTuple k W) :
    (cylPoint S x).card = W ^ (k + 1 - S.card) := by
  have hbij : (cylPoint S x).card =
      (Finset.univ : Finset ({v : Fin (k + 1) // v ∉ S} → Fin W)).card := by
    refine Finset.card_bij (fun y _ v => y v.val) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro a ha b hb heq
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      funext v
      by_cases hv : v ∈ S
      · exact (ha' v hv).trans (hb' v hv).symm
      · exact congrFun heq ⟨v, hv⟩
    · intro f _
      refine ⟨fun v => if h : v ∈ S then x v else f ⟨v, h⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => by simp [hv]⟩, ?_⟩
      funext ⟨v, hv⟩; simp [hv]
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hcomp : Fintype.card {v : Fin (k + 1) // v ∉ S} = k + 1 - S.card := by
    have h1 : Fintype.card {v : Fin (k + 1) // v ∉ S} = Sᶜ.card := by
      rw [Fintype.card_subtype]; congr 1; ext v; simp
    rw [h1, Finset.card_compl, Fintype.card_fin]
  rw [hcomp]

/-- Every pattern graph `G` satisfies `G.compCount ≤ G.verts.card`. -/
theorem compCount_le_verts_card {k : Nat} (G : PatternGraph k) :
    G.compCount ≤ G.verts.card := by
  unfold PatternGraph.compCount; omega

/-- Every singleton cylinder `cylPoint G.verts x` is `(m, G)`-small whenever `1 ≤ m ≤ W`. -/
theorem isSmall_cylPoint {k W : Nat} (hW : 1 ≤ W) {m : ℚ} (hm1 : 1 ≤ m) (hmW : m ≤ W)
    (G : PatternGraph k) (x : PathTuple k W) :
    IsSmall m G (cylPoint G.verts x) := by
  refine ⟨dependsOn_cylPoint G.verts x, fun S hS => ?_⟩
  refine (condDensity_le_iff hW).mpr fun z => ?_
  let U := G.verts ∩ S
  have hsub : restrict S z (cylPoint G.verts x) ⊆ cylPoint U x := by
    intro y hy
    have hmem := (Finset.mem_filter.mp (mem_restrict_iff.mp hy)).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
    have hvG : v ∈ G.verts := (Finset.mem_inter.mp hv).1
    have hvS : v ∈ S := (Finset.mem_inter.mp hv).2
    simpa [coordSwap, hvS] using hmem v hvG
  have hWpos : (0 : ℚ) < W := by exact_mod_cast (show 0 < W by omega)
  have hmpos : (0 : ℚ) < m := by linarith
  have hU_eq : U = (G.restrict S).verts := (verts_restrict_of_respecting hS).symm
  have hc_le : (G.restrict S).compCount ≤ U.card := by
    rw [hU_eq]; exact compCount_le_verts_card _
  have hU_le : U.card ≤ k + 1 := by
    calc U.card ≤ Fintype.card (Fin (k + 1)) := Finset.card_le_univ U
      _ = k + 1 := Fintype.card_fin _
  calc density (restrict S z (cylPoint G.verts x))
      ≤ density (cylPoint U x) := density_mono hsub
    _ = ((W : ℚ) ^ (k + 1 - U.card)) / (W : ℚ) ^ (k + 1) := by
        unfold density; rw [card_cylPoint]; simp
    _ = ((W : ℚ)⁻¹) ^ U.card := by
        rw [inv_pow]
        have hpow : (W : ℚ) ^ (k + 1) = (W : ℚ) ^ (k + 1 - U.card) * (W : ℚ) ^ U.card := by
          rw [← pow_add]; congr 1; omega
        rw [hpow, div_mul_eq_div_div, div_self (pow_ne_zero _ (ne_of_gt hWpos)), one_div]
    _ ≤ (m⁻¹) ^ U.card := by
        apply pow_le_pow_left₀ (inv_nonneg.mpr hWpos.le)
        exact inv_anti₀ hmpos hmW
    _ ≤ (m⁻¹) ^ (G.restrict S).compCount :=
        pow_le_pow_of_le_one (inv_nonneg.mpr hmpos.le) (inv_le_one_of_one_le₀ hm1) hc_le

/-- **Pattern-indexed pathset complexity `pcost m A X` (`χ_A(X)`, Rossman Def. 8.2):**
minimum sum of child costs over finite coverings of `X` by joins of `(m)`-small pathsets.
On `.empty`, the nonempty pathset costs `1` (matching `m ^ Φ(∅) · δ(X) ≤ 1`) and `∅` costs `0`. -/
noncomputable def pcost {k W : Nat} (m : ℚ) : Pattern k → CylPathset k W → Nat
  | .empty, A => if A.Nonempty then 1 else 0
  | .edge i, A => edgePairCount i A
  | .join B C, A =>
      sInf {cost : Nat | ∃ pairs : List (CylPathset k W × CylPathset k W),
        (∀ p ∈ pairs, IsSmall m B.graph p.1 ∧ IsSmall m C.graph p.2) ∧
        (∀ x ∈ A, ∃ p ∈ pairs, x ∈ p.1 ∧ x ∈ p.2) ∧
        cost = (pairs.map fun p => pcost m B p.1 + pcost m C p.2).sum}

/-- For `1 ≤ m ≤ W`, the covering set of `pcost m (.join B C) A` is nonempty, so `sInf` is
attained by an explicit finite covering list. -/
theorem pcost_join_spec {k W : Nat} (hW : 1 ≤ W) {m : ℚ} (hm1 : 1 ≤ m) (hmW : m ≤ W)
    (B C : Pattern k) (A : CylPathset k W) :
    ∃ pairs : List (CylPathset k W × CylPathset k W),
      (∀ p ∈ pairs, IsSmall m B.graph p.1 ∧ IsSmall m C.graph p.2) ∧
      (∀ x ∈ A, ∃ p ∈ pairs, x ∈ p.1 ∧ x ∈ p.2) ∧
      (pairs.map fun p => pcost m B p.1 + pcost m C p.2).sum = pcost m (.join B C) A := by
  let pairs0 := A.toList.map fun x => (cylPoint B.verts x, cylPoint C.verts x)
  have hne : {cost : Nat | ∃ pairs : List (CylPathset k W × CylPathset k W),
      (∀ p ∈ pairs, IsSmall m B.graph p.1 ∧ IsSmall m C.graph p.2) ∧
      (∀ x ∈ A, ∃ p ∈ pairs, x ∈ p.1 ∧ x ∈ p.2) ∧
      cost = (pairs.map fun p => pcost m B p.1 + pcost m C p.2).sum}.Nonempty := by
    refine ⟨(pairs0.map fun p => pcost m B p.1 + pcost m C p.2).sum, pairs0, ?_, ?_, rfl⟩
    · intro p hp
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
      exact ⟨isSmall_cylPoint hW hm1 hmW B.graph x, isSmall_cylPoint hW hm1 hmW C.graph x⟩
    · intro x hx
      refine ⟨(cylPoint B.verts x, cylPoint C.verts x),
        List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hx, rfl⟩,
        self_mem_cylPoint B.verts x, self_mem_cylPoint C.verts x⟩
  obtain ⟨pairs, hsm, hcov, hcost⟩ := Nat.sInf_mem hne
  exact ⟨pairs, hsm, hcov, hcost.symm⟩

/-- Upper bound for `pcost` on a join from any valid finite small covering. -/
theorem pcost_join_le {k W : Nat} {m : ℚ} {B C : Pattern k} {A : CylPathset k W}
    (pairs : List (CylPathset k W × CylPathset k W))
    (hsm : ∀ p ∈ pairs, IsSmall m B.graph p.1 ∧ IsSmall m C.graph p.2)
    (hcov : ∀ x ∈ A, ∃ p ∈ pairs, x ∈ p.1 ∧ x ∈ p.2) :
    pcost m (.join B C) A ≤ (pairs.map fun p => pcost m B p.1 + pcost m C p.2).sum :=
  Nat.sInf_le ⟨pairs, hsm, hcov, rfl⟩

/-- **Join rule for `pcost`:** for small `A₁, A₂`, `pcost (join B C) (A₁ ∩ A₂) ≤ pcost B A₁ + pcost C A₂`. -/
theorem pcost_join_rule {k W : Nat} {m : ℚ} {B C : Pattern k} {A₁ A₂ : CylPathset k W}
    (h1 : IsSmall m B.graph A₁) (h2 : IsSmall m C.graph A₂) :
    pcost m (.join B C) (A₁ ∩ A₂) ≤ pcost m B A₁ + pcost m C A₂ := by
  have h := pcost_join_le (B := B) (C := C) (A := A₁ ∩ A₂) [(A₁, A₂)]
    (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact ⟨h1, h2⟩)
    (fun x hx => ⟨(A₁, A₂), List.mem_singleton.mpr rfl,
      (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩)
  simpa using h

/-- **Monotonicity of `pcost`:** `A' ⊆ A → pcost m P A' ≤ pcost m P A`. -/
theorem pcost_mono {k W : Nat} (hW : 1 ≤ W) {m : ℚ} (hm1 : 1 ≤ m) (hmW : m ≤ W)
    (P : Pattern k) {A' A : CylPathset k W} (hsub : A' ⊆ A) :
    pcost m P A' ≤ pcost m P A := by
  cases P with
  | empty =>
      dsimp only [pcost]
      split_ifs with h1 h2
      · exact le_refl 1
      · exact absurd (h1.mono hsub) h2
      · exact Nat.zero_le _
      · exact le_refl 0
  | edge i => exact edgePairCount_mono i hsub
  | join B C =>
      obtain ⟨pairs, hsm, hcov, hcost⟩ := pcost_join_spec hW hm1 hmW B C A
      rw [← hcost]
      exact pcost_join_le pairs hsm (fun x hx => hcov x (hsub hx))

/-- **Sub-additivity of `pcost`:** `pcost m P (A ∪ B) ≤ pcost m P A + pcost m P B`. -/
theorem pcost_union_le {k W : Nat} (hW : 1 ≤ W) {m : ℚ} (hm1 : 1 ≤ m) (hmW : m ≤ W)
    (P : Pattern k) (A B : CylPathset k W) :
    pcost m P (A ∪ B) ≤ pcost m P A + pcost m P B := by
  cases P with
  | empty =>
      dsimp only [pcost]
      by_cases hA : A.Nonempty <;> by_cases hB : B.Nonempty
      · simp [hA, hB, hA.mono Finset.subset_union_left]
      · simp [hA, hB, hA.mono Finset.subset_union_left]
      · simp [hA, hB, hB.mono Finset.subset_union_right]
      · have hAB : ¬ (A ∪ B).Nonempty := by
          rintro ⟨x, hx⟩
          rcases Finset.mem_union.mp hx with hxA | hxB
          · exact hA ⟨x, hxA⟩
          · exact hB ⟨x, hxB⟩
        simp [hA, hB, hAB]
  | edge i => exact edgePairCount_union_le i A B
  | join L R =>
      obtain ⟨pA, hsmA, hcovA, hcA⟩ := pcost_join_spec hW hm1 hmW L R A
      obtain ⟨pB, hsmB, hcovB, hcB⟩ := pcost_join_spec hW hm1 hmW L R B
      have h := pcost_join_le (B := L) (C := R) (A := A ∪ B) (pA ++ pB)
        (fun p hp => by
          rcases List.mem_append.mp hp with h1 | h2
          · exact hsmA p h1
          · exact hsmB p h2)
        (fun x hx => by
          rcases Finset.mem_union.mp hx with hxA | hxB
          · obtain ⟨p, hp, h1, h2⟩ := hcovA x hxA
            exact ⟨p, List.mem_append_left _ hp, h1, h2⟩
          · obtain ⟨p, hp, h1, h2⟩ := hcovB x hxB
            exact ⟨p, List.mem_append_right _ hp, h1, h2⟩)
      rw [List.map_append, List.sum_append, hcA, hcB] at h
      exact h

/-- `pcost m P ∅ = 0`. -/
theorem pcost_empty_set {k W : Nat} (m : ℚ) (P : Pattern k) :
    pcost m P (∅ : CylPathset k W) = 0 := by
  cases P with
  | empty => simp [pcost]
  | edge i => exact edgePairCount_empty i
  | join B C =>
      apply Nat.eq_zero_of_le_zero
      have h := pcost_join_le (k := k) (W := W) (m := m) (B := B) (C := C)
        (A := (∅ : CylPathset k W)) []
        (fun _ hp => by cases hp) (fun _ hx => by simp at hx)
      simpa using h

/-- List-union sub-additivity for `pcost`. -/
theorem pcost_biUnion_le {k W : Nat} (hW : 1 ≤ W) {m : ℚ} (hm1 : 1 ≤ m) (hmW : m ≤ W)
    (P : Pattern k) {ι : Type*} (I : Finset ι) (F : ι → CylPathset k W) :
    pcost m P (I.biUnion F) ≤ ∑ i ∈ I, pcost m P (F i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [pcost_empty_set]
  | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact Nat.le_trans (pcost_union_le hW hm1 hmW P (F a) (s.biUnion F))
        (Nat.add_le_add_left ih _)

/-- **One-step projection lemma (Rossman Claim 10.1):**
`pcost B (proj B.verts X) ≤ pcost (join B C) X` and symmetrically for `C`. -/
theorem pcost_proj_left_le {k W : Nat} (hW : 1 ≤ W) {m : ℚ} (hm1 : 1 ≤ m) (hmW : m ≤ W)
    (B C : Pattern k) (X : CylPathset k W) :
    pcost m B (proj B.verts X) ≤ pcost m (.join B C) X := by
  obtain ⟨pairs, hsm, hcov, hcost⟩ := pcost_join_spec hW hm1 hmW B C X
  have hsub : proj B.verts X ⊆ (pairs.toFinset).biUnion Prod.fst := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_proj_iff.mp hx
    obtain ⟨p, hp, hp1, _⟩ := hcov y hy
    refine Finset.mem_biUnion.mpr ⟨p, List.mem_toFinset.mpr hp, ?_⟩
    exact ((hsm p hp).1.1 x y hxy).mpr hp1
  have hle : pcost m B (proj B.verts X) ≤
      (pairs.map fun p => pcost m B p.1).sum := by
    clear hcost
    induction pairs generalizing X with
    | nil =>
        have hX : proj B.verts X = ∅ := by
          ext x; simp only [Finset.notMem_empty, iff_false]
          intro hx; have := hsub hx; simp at this
        rw [hX, pcost_empty_set]; simp
    | cons p ps ih =>
        let X' := X.filter (fun y => ∃ q ∈ ps, y ∈ q.1 ∧ y ∈ q.2)
        have hcov' : ∀ y ∈ X', ∃ q ∈ ps, y ∈ q.1 ∧ y ∈ q.2 := fun y hy => (Finset.mem_filter.mp hy).2
        have hsub_u : proj B.verts X ⊆ p.1 ∪ proj B.verts X' := by
          intro x hx
          obtain ⟨y, hy, hxy⟩ := mem_proj_iff.mp hx
          obtain ⟨q, hq, hq1, hq2⟩ := hcov y hy
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact Finset.mem_union_left _ (((hsm q List.mem_cons_self).1.1 x y hxy).mpr hq1)
          · exact Finset.mem_union_right _
              (mem_proj_iff.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, q, hq', hq1, hq2⟩, hxy⟩)
        have h1 := pcost_mono hW hm1 hmW B hsub_u
        have h2 := pcost_union_le hW hm1 hmW B p.1 (proj B.verts X')
        have h3 := ih X' (fun q hq => hsm q (List.mem_cons_of_mem _ hq)) hcov' (by
          intro x hx
          obtain ⟨y, hy, hxy⟩ := mem_proj_iff.mp hx
          obtain ⟨q, hq, hq1, _⟩ := hcov' y hy
          exact Finset.mem_biUnion.mpr ⟨q, List.mem_toFinset.mpr hq,
            ((hsm q (List.mem_cons_of_mem _ hq)).1.1 x y hxy).mpr hq1⟩)
        simp only [List.map_cons, List.sum_cons]
        omega
  have hsum_le : (pairs.map fun p => pcost m B p.1).sum ≤
      (pairs.map fun p => pcost m B p.1 + pcost m C p.2).sum := by
    clear hsm hcov hcost hsub hle
    induction pairs with
    | nil => simp
    | cons p ps ih => simp only [List.map_cons, List.sum_cons]; omega
  omega

/-- Symmetric right-child projection lemma. -/
theorem pcost_proj_right_le {k W : Nat} (hW : 1 ≤ W) {m : ℚ} (hm1 : 1 ≤ m) (hmW : m ≤ W)
    (B C : Pattern k) (X : CylPathset k W) :
    pcost m C (proj C.verts X) ≤ pcost m (.join B C) X := by
  obtain ⟨pairs, hsm, hcov, hcost⟩ := pcost_join_spec hW hm1 hmW B C X
  have hle : pcost m C (proj C.verts X) ≤ (pairs.map fun p => pcost m C p.2).sum := by
    clear hcost
    induction pairs generalizing X with
    | nil =>
        have hX : proj C.verts X = ∅ := by
          ext x; simp only [Finset.notMem_empty, iff_false]
          intro hx; obtain ⟨y, hy, _⟩ := mem_proj_iff.mp hx
          obtain ⟨_, hp, _, _⟩ := hcov y hy; cases hp
        rw [hX, pcost_empty_set]; simp
    | cons p ps ih =>
        let X' := X.filter (fun y => ∃ q ∈ ps, y ∈ q.1 ∧ y ∈ q.2)
        have hcov' : ∀ y ∈ X', ∃ q ∈ ps, y ∈ q.1 ∧ y ∈ q.2 := fun y hy => (Finset.mem_filter.mp hy).2
        have hsub_u : proj C.verts X ⊆ p.2 ∪ proj C.verts X' := by
          intro x hx
          obtain ⟨y, hy, hxy⟩ := mem_proj_iff.mp hx
          obtain ⟨q, hq, hq1, hq2⟩ := hcov y hy
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact Finset.mem_union_left _ (((hsm q List.mem_cons_self).2.1 x y hxy).mpr hq2)
          · exact Finset.mem_union_right _
              (mem_proj_iff.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, q, hq', hq1, hq2⟩, hxy⟩)
        have h1 := pcost_mono hW hm1 hmW C hsub_u
        have h2 := pcost_union_le hW hm1 hmW C p.2 (proj C.verts X')
        have h3 := ih X' (fun q hq => hsm q (List.mem_cons_of_mem _ hq)) hcov'
        simp only [List.map_cons, List.sum_cons]
        omega
  have hsum_le : (pairs.map fun p => pcost m C p.2).sum ≤
      (pairs.map fun p => pcost m B p.1 + pcost m C p.2).sum := by
    clear hsm hcov hcost hle
    induction pairs with
    | nil => simp
    | cons p ps ih => simp only [List.map_cons, List.sum_cons]; omega
  omega

/-- **`pcost` decreases under projection to any sub-pattern (Rossman Lemma 10.2):**
If `A' ∈ A.subPatterns`, then `pcost m A' (proj A'.verts X) ≤ pcost m A X`. -/
theorem pcost_proj_le {k W : Nat} (hW : 1 ≤ W) {m : ℚ} (hm1 : 1 ≤ m) (hmW : m ≤ W)
    {A A' : Pattern k} (hsub : A' ∈ A.subPatterns) (X : CylPathset k W) :
    pcost m A' (proj A'.verts X) ≤ pcost m A X := by
  induction A generalizing X with
  | empty =>
      simp only [Pattern.subPatterns, List.mem_singleton] at hsub
      subst hsub
      dsimp only [pcost]
      split_ifs with h1 h2
      · exact le_refl 1
      · exfalso
        obtain ⟨x, hx⟩ := h1
        obtain ⟨y, hy, _⟩ := mem_proj_iff.mp hx
        exact h2 ⟨y, hy⟩
      · exact Nat.zero_le _
      · exact le_refl 0
  | edge i =>
      simp only [Pattern.subPatterns, List.mem_singleton] at hsub
      subst hsub
      have heq : edgePairCount i (proj (Pattern.edge i).verts X) = edgePairCount i X := by
        unfold edgePairCount
        congr 1
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_proj_iff]
        constructor
        · rintro ⟨x, ⟨y, hy, hxy⟩, h1, h2⟩
          refine ⟨y, hy, ?_, ?_⟩
          · rw [← h1]; exact (hxy i.castSucc (by simp [Pattern.verts, Pattern.graph])).symm
          · rw [← h2]; exact (hxy i.succ (by simp [Pattern.verts, Pattern.graph])).symm
        · rintro ⟨y, hy, h1, h2⟩
          exact ⟨y, ⟨y, hy, fun _ _ => rfl⟩, h1, h2⟩
      exact Nat.le_of_eq heq
  | join B C ihB ihC =>
      simp only [Pattern.subPatterns, List.mem_cons, List.mem_append] at hsub
      rcases hsub with rfl | hB | hC
      · obtain ⟨pairs, hsm, hcov, hcost⟩ := pcost_join_spec hW hm1 hmW B C X
        rw [← hcost]
        refine pcost_join_le pairs hsm fun x hx => ?_
        obtain ⟨y, hy, hxy⟩ := mem_proj_iff.mp hx
        obtain ⟨p, hp, hp1, hp2⟩ := hcov y hy
        refine ⟨p, hp, ?_, ?_⟩
        · exact ((hsm p hp).1.1 x y (fun v hv => hxy v (verts_mono Finset.subset_union_left hv))).mpr hp1
        · exact ((hsm p hp).2.1 x y (fun v hv => hxy v (verts_mono Finset.subset_union_right hv))).mpr hp2
      · have hverts : A'.verts ⊆ B.verts := verts_mono (Pattern.graph_subset_of_mem_subPatterns hB)
        calc pcost m A' (proj A'.verts X)
            = pcost m A' (proj A'.verts (proj B.verts X)) := by rw [proj_proj_of_subset hverts]
          _ ≤ pcost m B (proj B.verts X) := ihB hB (proj B.verts X)
          _ ≤ pcost m (.join B C) X := pcost_proj_left_le hW hm1 hmW B C X
      · have hverts : A'.verts ⊆ C.verts := verts_mono (Pattern.graph_subset_of_mem_subPatterns hC)
        calc pcost m A' (proj A'.verts X)
            = pcost m A' (proj A'.verts (proj C.verts X)) := by rw [proj_proj_of_subset hverts]
          _ ≤ pcost m C (proj C.verts X) := ihC hC (proj C.verts X)
          _ ≤ pcost m (.join B C) X := pcost_proj_right_le hW hm1 hmW B C X

/-- **`pcost` decreases under `A`-respecting fiber restriction (Rossman Lemma 10.3):**
If `S` is `A.graph`-respecting, then `pcost m (A.restrict S) (restrict S z X) ≤ pcost m A X`. -/
theorem pcost_restrict_le {k W : Nat} (hW : 1 ≤ W) {m : ℚ} (hm1 : 1 ≤ m) (hmW : m ≤ W)
    (A : Pattern k) {S : Finset (Fin (k + 1))} (hS : IsRespecting A.graph S)
    (z : PathTuple k W) (X : CylPathset k W) :
    pcost m (A.restrict S) (restrict S z X) ≤ pcost m A X := by
  induction A generalizing X with
  | empty =>
      dsimp only [Pattern.restrict, pcost]
      split_ifs with h1 h2
      · exact le_refl 1
      · exfalso
        obtain ⟨x, hx⟩ := h1
        exact h2 ⟨coordSwap S x z, mem_restrict_iff.mp hx⟩
      · exact Nat.zero_le _
      · exact le_refl 0
  | edge i =>
      dsimp only [Pattern.restrict]
      by_cases hi : i.castSucc ∈ S ∧ i.succ ∈ S
      · simp only [hi, ↓reduceIte, pcost]
        apply Finset.card_le_card
        intro p hp
        obtain ⟨_, x, hx, h1, h2⟩ := Finset.mem_filter.mp hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, coordSwap S x z, mem_restrict_iff.mp hx, ?_, ?_⟩
        · simp [coordSwap, hi.1, h1]
        · simp [coordSwap, hi.2, h2]
      · simp only [hi, ↓reduceIte, pcost]
        split_ifs with hne
        · obtain ⟨x, hx⟩ := hne
          let y := coordSwap S x z
          have hy : y ∈ X := mem_restrict_iff.mp hx
          exact Finset.card_pos.mpr
            ⟨(y i.castSucc, y i.succ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy, rfl, rfl⟩⟩
        · exact Nat.zero_le _
  | join B C ihB ihC =>
      have hSB : IsRespecting B.graph S := (isRespecting_union_iff.mp hS).1
      have hSC : IsRespecting C.graph S := (isRespecting_union_iff.mp hS).2
      obtain ⟨pairs, hsm, hcov, hcost⟩ := pcost_join_spec hW hm1 hmW B C X
      let pairs' := pairs.map fun p => (restrict S z p.1, restrict S z p.2)
      have hsm' : ∀ p ∈ pairs', IsSmall m (B.restrict S).graph p.1 ∧
          IsSmall m (C.restrict S).graph p.2 := by
        intro p hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        rw [Pattern.graph_restrict, Pattern.graph_restrict]
        exact ⟨isSmall_restrict hW (hsm q hq).1 hSB z, isSmall_restrict hW (hsm q hq).2 hSC z⟩
      have hcov' : ∀ x ∈ restrict S z X, ∃ p ∈ pairs', x ∈ p.1 ∧ x ∈ p.2 := by
        intro x hx
        obtain ⟨q, hq, h1, h2⟩ := hcov (coordSwap S x z) (mem_restrict_iff.mp hx)
        exact ⟨(restrict S z q.1, restrict S z q.2), List.mem_map.mpr ⟨q, hq, rfl⟩,
          mem_restrict_iff.mpr h1, mem_restrict_iff.mpr h2⟩
      have hle := pcost_join_le (B := B.restrict S) (C := C.restrict S) (A := restrict S z X)
        pairs' hsm' hcov'
      have hsum : (pairs'.map fun p => pcost m (B.restrict S) p.1 + pcost m (C.restrict S) p.2).sum ≤
          (pairs.map fun p => pcost m B p.1 + pcost m C p.2).sum := by
        dsimp only [pairs']
        rw [List.map_map]
        clear hsm hcov hcost hsm' hcov' hle
        induction pairs with
        | nil => simp
        | cons q qs ih =>
            simp only [List.map_cons, List.sum_cons, Function.comp]
            have h1 := ihB hSB q.1
            have h2 := ihC hSC q.2
            omega
      dsimp only [Pattern.restrict]
      omega

/-- **Unrestricted pathset complexity `chiStar m G A` (`χ_G(A)`, Rossman Def. 5.5):**
minimum sum of child costs over finite coverings of `A` by joins of `(m)`-small pathsets on
proper subgraphs `H, K ⊂ G` with `H ∪ K = G`. On `G = ∅`, a nonempty pathset costs `1` and `∅`
costs `0` (matching `pcost .empty`). -/
noncomputable def chiStar {k W : Nat} (m : ℚ) (G : PatternGraph k) (A : CylPathset k W) : Nat :=
  if G.card = 0 then
    if A.Nonempty then 1 else 0
  else if G.card = 1 then
    if hne : G.Nonempty then edgePairCount (G.min' hne) A else 0
  else
    sInf {cost : Nat | ∃ items : List (PatternGraph k × PatternGraph k × CylPathset k W × CylPathset k W),
      (∀ it ∈ items, it.1 ⊂ G ∧ it.2.1 ⊂ G ∧ it.1 ∪ it.2.1 = G ∧
        IsSmall m it.1 it.2.2.1 ∧ IsSmall m it.2.1 it.2.2.2) ∧
      (∀ x ∈ A, ∃ it ∈ items, x ∈ it.2.2.1 ∧ x ∈ it.2.2.2) ∧
      cost = (items.map fun it =>
        (if _h1 : it.1.card < G.card then chiStar m it.1 it.2.2.1 else 0) +
        (if _h2 : it.2.1.card < G.card then chiStar m it.2.1 it.2.2.2 else 0)).sum}
termination_by G.card

/-- `chiStar` on the empty pattern graph equals `1` if `A` is nonempty and `0` otherwise. -/
theorem chiStar_empty {k W : Nat} (m : ℚ) (A : CylPathset k W) :
    chiStar m (∅ : PatternGraph k) A = if A.Nonempty then 1 else 0 := by
  unfold chiStar; simp

/-- `chiStar` on a single-edge pattern graph `{i}` equals `edgePairCount i A`. -/
theorem chiStar_singleton {k W : Nat} (m : ℚ) (i : Fin k) (A : CylPathset k W) :
    chiStar m ({i} : PatternGraph k) A = edgePairCount i A := by
  unfold chiStar
  simp only [Finset.card_singleton, Nat.one_ne_zero, ↓reduceIte, Finset.singleton_nonempty,
    ↓reduceDIte, Finset.min'_singleton]

/-- Upper bound on `chiStar` for `G.card ≥ 2` from any valid small covering. -/
theorem chiStar_ge_two_le {k W : Nat} {m : ℚ} {G : PatternGraph k} (hG : 2 ≤ G.card)
    {A : CylPathset k W}
    (items : List (PatternGraph k × PatternGraph k × CylPathset k W × CylPathset k W))
    (hvalid : ∀ it ∈ items, it.1 ⊂ G ∧ it.2.1 ⊂ G ∧ it.1 ∪ it.2.1 = G ∧
      IsSmall m it.1 it.2.2.1 ∧ IsSmall m it.2.1 it.2.2.2)
    (hcov : ∀ x ∈ A, ∃ it ∈ items, x ∈ it.2.2.1 ∧ x ∈ it.2.2.2) :
    chiStar m G A ≤ (items.map fun it => chiStar m it.1 it.2.2.1 + chiStar m it.2.1 it.2.2.2).sum := by
  conv_lhs => unfold chiStar
  simp only [show G.card ≠ 0 by omega, show G.card ≠ 1 by omega, ↓reduceIte]
  have heq : (items.map fun it =>
      (if _h1 : it.1.card < G.card then chiStar m it.1 it.2.2.1 else 0) +
      (if _h2 : it.2.1.card < G.card then chiStar m it.2.1 it.2.2.2 else 0)) =
      (items.map fun it => chiStar m it.1 it.2.2.1 + chiStar m it.2.1 it.2.2.2) := by
    apply List.map_congr_left
    intro it hit
    have hv := hvalid it hit
    simp only [Finset.card_lt_card hv.1, Finset.card_lt_card hv.2.1, ↓reduceDIte]
  rw [← heq]
  exact Nat.sInf_le ⟨items, hvalid, hcov, rfl⟩

/-- For `2 ≤ G.card` and `1 ≤ m ≤ W`, `chiStar m G A` is attained by an explicit finite covering. -/
theorem chiStar_ge_two_spec {k W : Nat} (hW : 1 ≤ W) {m : ℚ} (hm1 : 1 ≤ m) (hmW : m ≤ W)
    {G : PatternGraph k} (hG : 2 ≤ G.card) (A : CylPathset k W) :
    ∃ items : List (PatternGraph k × PatternGraph k × CylPathset k W × CylPathset k W),
      (∀ it ∈ items, it.1 ⊂ G ∧ it.2.1 ⊂ G ∧ it.1 ∪ it.2.1 = G ∧
        IsSmall m it.1 it.2.2.1 ∧ IsSmall m it.2.1 it.2.2.2) ∧
      (∀ x ∈ A, ∃ it ∈ items, x ∈ it.2.2.1 ∧ x ∈ it.2.2.2) ∧
      (items.map fun it => chiStar m it.1 it.2.2.1 + chiStar m it.2.1 it.2.2.2).sum =
        chiStar m G A := by
  have hneG : G.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨e, he⟩ := hneG
  let H : PatternGraph k := {e}
  let K : PatternGraph k := G.erase e
  have hH : H ⊂ G := ⟨Finset.singleton_subset_iff.mpr he, fun hsub => by
    have := Finset.card_le_card hsub; simp [H] at this; omega⟩
  have hK : K ⊂ G := ⟨Finset.erase_subset e G, fun hsub =>
    (Finset.notMem_erase e G) (hsub he)⟩
  have hHK : H ∪ K = G := by
    ext i; simp only [H, K, Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
    by_cases hie : i = e
    · subst hie; simp [he]
    · simp [hie]
  let items0 := A.toList.map fun x => (H, K, cylPoint H.verts x, cylPoint K.verts x)
  let S : Set Nat := {cost : Nat | ∃ items : List (PatternGraph k × PatternGraph k × CylPathset k W × CylPathset k W),
      (∀ it ∈ items, it.1 ⊂ G ∧ it.2.1 ⊂ G ∧ it.1 ∪ it.2.1 = G ∧
        IsSmall m it.1 it.2.2.1 ∧ IsSmall m it.2.1 it.2.2.2) ∧
      (∀ x ∈ A, ∃ it ∈ items, x ∈ it.2.2.1 ∧ x ∈ it.2.2.2) ∧
      cost = (items.map fun it =>
        (if _h1 : it.1.card < G.card then chiStar m it.1 it.2.2.1 else 0) +
        (if _h2 : it.2.1.card < G.card then chiStar m it.2.1 it.2.2.2 else 0)).sum}
  have hne : S.Nonempty := by
    refine ⟨_, items0, ?_, ?_, rfl⟩
    · intro it hit
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hit
      exact ⟨hH, hK, hHK, isSmall_cylPoint hW hm1 hmW H x, isSmall_cylPoint hW hm1 hmW K x⟩
    · intro x hx
      refine ⟨(H, K, cylPoint H.verts x, cylPoint K.verts x),
        List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hx, rfl⟩,
        self_mem_cylPoint H.verts x, self_mem_cylPoint K.verts x⟩
  obtain ⟨items, hvalid, hcov, hcost⟩ := Nat.sInf_mem hne
  have heq : (items.map fun it =>
      (if _h1 : it.1.card < G.card then chiStar m it.1 it.2.2.1 else 0) +
      (if _h2 : it.2.1.card < G.card then chiStar m it.2.1 it.2.2.2 else 0)) =
      (items.map fun it => chiStar m it.1 it.2.2.1 + chiStar m it.2.1 it.2.2.2) := by
    apply List.map_congr_left
    intro it hit
    have hv := hvalid it hit
    simp only [Finset.card_lt_card hv.1, Finset.card_lt_card hv.2.1, ↓reduceDIte]
  refine ⟨items, hvalid, hcov, ?_⟩
  have hdef : chiStar m G A = sInf S := by
    conv_lhs => unfold chiStar
    simp only [show G.card ≠ 0 by omega, show G.card ≠ 1 by omega, ↓reduceIte]
    rfl
  rw [hdef, hcost, heq]

/-- Monotonicity of `chiStar`: `A' ⊆ A → chiStar m G A' ≤ chiStar m G A`. -/
theorem chiStar_mono {k W : Nat} (hW : 1 ≤ W) {m : ℚ} (hm1 : 1 ≤ m) (hmW : m ≤ W)
    (G : PatternGraph k) {A' A : CylPathset k W} (hsub : A' ⊆ A) :
    chiStar m G A' ≤ chiStar m G A := by
  by_cases h0 : G.card = 0
  · rw [Finset.card_eq_zero.mp h0, chiStar_empty, chiStar_empty]
    split_ifs with h1 h2
    · exact le_refl 1
    · exact absurd (h1.mono hsub) h2
    · exact Nat.zero_le _
    · exact le_refl 0
  · by_cases h1 : G.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
      rw [chiStar_singleton, chiStar_singleton]
      exact edgePairCount_mono i hsub
    · have hG : 2 ≤ G.card := by omega
      obtain ⟨items, hvalid, hcov, hcost⟩ := chiStar_ge_two_spec hW hm1 hmW hG A
      rw [← hcost]
      exact chiStar_ge_two_le hG items hvalid (fun x hx => hcov x (hsub hx))

/-- Sub-additivity of `chiStar`: `chiStar m G (A ∪ B) ≤ chiStar m G A + chiStar m G B`. -/
theorem chiStar_union_le {k W : Nat} (hW : 1 ≤ W) {m : ℚ} (hm1 : 1 ≤ m) (hmW : m ≤ W)
    (G : PatternGraph k) (A B : CylPathset k W) :
    chiStar m G (A ∪ B) ≤ chiStar m G A + chiStar m G B := by
  by_cases h0 : G.card = 0
  · rw [Finset.card_eq_zero.mp h0, chiStar_empty, chiStar_empty, chiStar_empty]
    by_cases hA : A.Nonempty <;> by_cases hB : B.Nonempty
    · simp [hA, hB, hA.mono Finset.subset_union_left]
    · simp [hA, hB, hA.mono Finset.subset_union_left]
    · simp [hA, hB, hB.mono Finset.subset_union_right]
    · have hAB : ¬ (A ∪ B).Nonempty := by
        rintro ⟨x, hx⟩
        rcases Finset.mem_union.mp hx with hxA | hxB
        · exact hA ⟨x, hxA⟩
        · exact hB ⟨x, hxB⟩
      simp [hA, hB, hAB]
  · by_cases h1 : G.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
      rw [chiStar_singleton, chiStar_singleton, chiStar_singleton]
      exact edgePairCount_union_le i A B
    · have hG : 2 ≤ G.card := by omega
      obtain ⟨itA, hvA, hcA, hA⟩ := chiStar_ge_two_spec hW hm1 hmW hG A
      obtain ⟨itB, hvB, hcB, hB⟩ := chiStar_ge_two_spec hW hm1 hmW hG B
      have h := chiStar_ge_two_le hG (itA ++ itB)
        (fun it hit => by
          rcases List.mem_append.mp hit with h1 | h2
          · exact hvA it h1
          · exact hvB it h2)
        (fun x hx => by
          rcases Finset.mem_union.mp hx with hxA | hxB
          · obtain ⟨it, hit, h1, h2⟩ := hcA x hxA
            exact ⟨it, List.mem_append_left _ hit, h1, h2⟩
          · obtain ⟨it, hit, h1, h2⟩ := hcB x hxB
            exact ⟨it, List.mem_append_right _ hit, h1, h2⟩)
      rw [List.map_append, List.sum_append, hA, hB] at h
      exact h

/-- `chiStar m G ∅ = 0`. -/
theorem chiStar_empty_set {k W : Nat} (m : ℚ) (G : PatternGraph k) :
    chiStar m G (∅ : CylPathset k W) = 0 := by
  by_cases h0 : G.card = 0
  · rw [Finset.card_eq_zero.mp h0, chiStar_empty]; simp
  · by_cases h1 : G.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
      rw [chiStar_singleton, edgePairCount_empty]
    · apply Nat.eq_zero_of_le_zero
      have h := chiStar_ge_two_le (k := k) (W := W) (m := m) (G := G)
        (A := (∅ : CylPathset k W)) (by omega) []
        (fun _ hi => by cases hi) (fun _ hx => by simp at hx)
      simpa using h

/-- Small-join rule for `chiStar` when `H, K ⊂ H ∪ K`:
`chiStar (H ∪ K) (A ∩ B) ≤ chiStar H A + chiStar K B`. -/
theorem chiStar_join_rule {k W : Nat} {m : ℚ} {H K : PatternGraph k}
    (hH : H ⊂ H ∪ K) (hK : K ⊂ H ∪ K) {A B : CylPathset k W}
    (hA : IsSmall m H A) (hB : IsSmall m K B) :
    chiStar m (H ∪ K) (A ∩ B) ≤ chiStar m H A + chiStar m K B := by
  have hG : 2 ≤ (H ∪ K).card := by
    by_contra hlt
    have hle1 : (H ∪ K).card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · have := Finset.card_lt_card hH; omega
    · have hH0 : H = ∅ := Finset.card_eq_zero.mp (by have := Finset.card_lt_card hH; omega)
      have hK0 : K = ∅ := Finset.card_eq_zero.mp (by have := Finset.card_lt_card hK; omega)
      rw [hH0, hK0, Finset.empty_union] at h1; simp at h1
  have h := chiStar_ge_two_le (m := m) (G := H ∪ K) (A := A ∩ B) hG [(H, K, A, B)]
    (fun it hit => by
      simp only [List.mem_singleton] at hit; subst hit
      exact ⟨hH, hK, rfl, hA, hB⟩)
    (fun x hx => ⟨(H, K, A, B), List.mem_singleton.mpr rfl,
      (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩)
  simpa using h

/-- **Strict-pattern decomposition (Rossman Lemma 9.3):**
Every `A : CylPathset k W` decomposes over `α ∈ strictPatterns G` into sub-pathsets `f α ⊆ A`
covering `A` such that `pcost m α (f α) ≤ chiStar m G A` for every `α`. -/
theorem exists_strict_pattern_decomp {k W : Nat} (hW : 1 ≤ W) {m : ℚ} (hm1 : 1 ≤ m) (hmW : m ≤ W)
    (G : PatternGraph k) (A : CylPathset k W) :
    ∃ f : Pattern k → CylPathset k W,
      (∀ α ∈ strictPatterns G, f α ⊆ A) ∧
      A ⊆ (strictPatterns G).biUnion f ∧
      (∀ α ∈ strictPatterns G, pcost m α (f α) ≤ chiStar m G A) := by
  classical
  by_cases h0 : G.card = 0
  · obtain rfl := Finset.card_eq_zero.mp h0
    refine ⟨fun _ => A, fun _ _ => Finset.Subset.rfl, ?_, fun α hα => ?_⟩
    · intro x hx
      refine Finset.mem_biUnion.mpr ⟨.empty, ?_, hx⟩
      unfold strictPatterns; simp
    · unfold strictPatterns at hα
      simp only [Finset.card_empty, ↓reduceIte, Finset.mem_singleton] at hα
      subst hα; simp [pcost, chiStar_empty]
  · by_cases h1 : G.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
      refine ⟨fun _ => A, fun _ _ => Finset.Subset.rfl, ?_, fun α hα => ?_⟩
      · intro x hx
        refine Finset.mem_biUnion.mpr ⟨.edge i, ?_, hx⟩
        unfold strictPatterns; simp
      · unfold strictPatterns at hα
        simp only [Finset.card_singleton, Nat.one_ne_zero, ↓reduceIte,
          Finset.image_singleton, Finset.mem_singleton] at hα
        subst hα; simp [pcost, chiStar_singleton]
    · have hG : 2 ≤ G.card := by omega
      obtain ⟨items, hvalid, hcov, hcost⟩ := chiStar_ge_two_spec hW hm1 hmW hG A
      have hIH : ∀ (it : PatternGraph k × PatternGraph k × CylPathset k W × CylPathset k W),
          it ∈ items →
          (∃ f1 : Pattern k → CylPathset k W,
            (∀ β ∈ strictPatterns it.1, f1 β ⊆ it.2.2.1) ∧
            it.2.2.1 ⊆ (strictPatterns it.1).biUnion f1 ∧
            (∀ β ∈ strictPatterns it.1, pcost m β (f1 β) ≤ chiStar m it.1 it.2.2.1)) ∧
          (∃ f2 : Pattern k → CylPathset k W,
            (∀ γ ∈ strictPatterns it.2.1, f2 γ ⊆ it.2.2.2) ∧
            it.2.2.2 ⊆ (strictPatterns it.2.1).biUnion f2 ∧
            (∀ γ ∈ strictPatterns it.2.1, pcost m γ (f2 γ) ≤ chiStar m it.2.1 it.2.2.2)) := by
        intro it hit
        have hv := hvalid it hit
        have _h1 : it.1.card < G.card := Finset.card_lt_card hv.1
        have _h2 : it.2.1.card < G.card := Finset.card_lt_card hv.2.1
        exact ⟨exists_strict_pattern_decomp hW hm1 hmW it.1 it.2.2.1,
          exists_strict_pattern_decomp hW hm1 hmW it.2.1 it.2.2.2⟩
      choose f1 hf1_sub hf1_cov hf1_cost using
        (fun (it : {it // it ∈ items}) => (hIH it.val it.property).1)
      choose f2 hf2_sub hf2_cov hf2_cost using
        (fun (it : {it // it ∈ items}) => (hIH it.val it.property).2)
      let f : Pattern k → CylPathset k W := fun α =>
        match α with
        | .join β γ =>
            A ∩ (items.attach.toFinset.filter (fun it =>
                it.val.1 = β.graph ∧ it.val.2.1 = γ.graph)).biUnion fun it =>
              proj β.verts (f1 it β) ∩ proj γ.verts (f2 it γ)
        | _ => ∅
      refine ⟨f, ?_, ?_, ?_⟩
      · intro α _
        cases α with
        | join β γ => exact Finset.inter_subset_left
        | _ => exact Finset.empty_subset A
      · intro x hx
        obtain ⟨it, hit, hx1, hx2⟩ := hcov x hx
        let it' : {it // it ∈ items} := ⟨it, hit⟩
        have hβx := hf1_cov it' hx1
        obtain ⟨β, hβ, hxβ⟩ := Finset.mem_biUnion.mp hβx
        have hγx := hf2_cov it' hx2
        obtain ⟨γ, hγ, hxγ⟩ := Finset.mem_biUnion.mp hγx
        have hv := hvalid it hit
        have hjoin : Pattern.join β γ ∈ strictPatterns G :=
          join_mem_strictPatterns hv.1 hv.2.1 hv.2.2.1 hβ hγ
        refine Finset.mem_biUnion.mpr ⟨.join β γ, hjoin, ?_⟩
        refine Finset.mem_inter.mpr ⟨hx, Finset.mem_biUnion.mpr ⟨it', ?_, ?_⟩⟩
        · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_attach _ _),
            (graph_eq_of_mem_strictPatterns _ _ hβ).symm,
            (graph_eq_of_mem_strictPatterns _ _ hγ).symm⟩
        · exact Finset.mem_inter.mpr ⟨subset_proj _ _ hxβ, subset_proj _ _ hxγ⟩
      · intro α hα
        cases α with
        | empty => simp [f, pcost_empty_set]
        | edge _ => simp [f, pcost_empty_set]
        | join β γ =>
            have hβmem : β ∈ strictPatterns β.graph ∧ γ ∈ strictPatterns γ.graph := by
              unfold strictPatterns at hα
              simp only [h0, h1, ↓reduceIte] at hα
              obtain ⟨H, _, hα1⟩ := Finset.mem_biUnion.mp hα
              obtain ⟨K, _, hα2⟩ := Finset.mem_biUnion.mp hα1
              split_ifs at hα2
              · obtain ⟨l, hl, hα3⟩ := Finset.mem_biUnion.mp hα2
                obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp hα3
                cases heq
                rw [graph_eq_of_mem_strictPatterns H β hl,
                  graph_eq_of_mem_strictPatterns K γ hr]
                exact ⟨hl, hr⟩
              · simp at hα2
              · simp at hα2
            let I := items.attach.toFinset.filter (fun it =>
              it.val.1 = β.graph ∧ it.val.2.1 = γ.graph)
            have hle1 : pcost m (.join β γ) (f (.join β γ)) ≤
                ∑ it ∈ I, (chiStar m it.val.1 it.val.2.2.1 + chiStar m it.val.2.1 it.val.2.2.2) := by
              refine Nat.le_trans (pcost_mono hW hm1 hmW (.join β γ) Finset.inter_subset_right) ?_
              refine Nat.le_trans (pcost_biUnion_le hW hm1 hmW (.join β γ) I _) ?_
              apply Finset.sum_le_sum
              intro it hit
              obtain ⟨_, h1eq, h2eq⟩ := Finset.mem_filter.mp hit
              have hv := hvalid it.val it.property
              have hβ' : β ∈ strictPatterns it.val.1 := h1eq ▸ hβmem.1
              have hγ' : γ ∈ strictPatterns it.val.2.1 := h2eq ▸ hβmem.2
              have hsm1 : IsSmall m β.graph (proj β.verts (f1 it β)) := by
                have hsub1 : proj β.verts (f1 it β) ⊆ it.val.2.2.1 := by
                  have hdep : DependsOn β.verts it.val.2.2.1 := by
                    have := hv.2.2.2.1.1; rwa [h1eq] at this
                  calc proj β.verts (f1 it β) ⊆ proj β.verts it.val.2.2.1 :=
                        proj_mono _ (hf1_sub it β hβ')
                    _ = it.val.2.2.1 := proj_eq_self_of_dependsOn hdep
                exact isSmall_mono hW (dependsOn_proj β.verts _) hsub1 (h1eq ▸ hv.2.2.2.1)
              have hsm2 : IsSmall m γ.graph (proj γ.verts (f2 it γ)) := by
                have hsub2 : proj γ.verts (f2 it γ) ⊆ it.val.2.2.2 := by
                  have hdep : DependsOn γ.verts it.val.2.2.2 := by
                    have := hv.2.2.2.2.1; rwa [h2eq] at this
                  calc proj γ.verts (f2 it γ) ⊆ proj γ.verts it.val.2.2.2 :=
                        proj_mono _ (hf2_sub it γ hγ')
                    _ = it.val.2.2.2 := proj_eq_self_of_dependsOn hdep
                exact isSmall_mono hW (dependsOn_proj γ.verts _) hsub2 (h2eq ▸ hv.2.2.2.2)
              have hj := pcost_join_rule hsm1 hsm2
              have hp1 : pcost m β (proj β.verts (f1 it β)) ≤ pcost m β (f1 it β) :=
                pcost_proj_le hW hm1 hmW (Pattern.self_mem_subPatterns β) (f1 it β)
              have hp2 : pcost m γ (proj γ.verts (f2 it γ)) ≤ pcost m γ (f2 it γ) :=
                pcost_proj_le hW hm1 hmW (Pattern.self_mem_subPatterns γ) (f2 it γ)
              have hc1 := hf1_cost it β hβ'
              have hc2 := hf2_cost it γ hγ'
              omega
            have hle2 : ∑ it ∈ I, (chiStar m it.val.1 it.val.2.2.1 +
                  chiStar m it.val.2.1 it.val.2.2.2) ≤
                (items.map fun it => chiStar m it.1 it.2.2.1 + chiStar m it.2.1 it.2.2.2).sum := by
              let g := fun it : PatternGraph k × PatternGraph k × CylPathset k W × CylPathset k W =>
                chiStar m it.1 it.2.2.1 + chiStar m it.2.1 it.2.2.2
              have htoFinset : ∀ {α : Type} [DecidableEq α] (l : List α) (f : α → Nat),
                  ∑ x ∈ l.toFinset, f x ≤ (l.map f).sum := by
                intro α _ l f
                induction l with
                | nil => simp
                | cons a t ih =>
                    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
                    by_cases ha : a ∈ t.toFinset
                    · rw [Finset.insert_eq_of_mem ha]; omega
                    · rw [Finset.sum_insert ha]; omega
              calc ∑ it ∈ I, g it.val
                  ≤ ∑ it ∈ items.attach.toFinset, g it.val :=
                    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
                _ ≤ (items.attach.map (fun it => g it.val)).sum :=
                    htoFinset items.attach (fun it => g it.val)
                _ = (items.map g).sum := by rw [List.map_attach_eq_pmap, List.pmap_eq_map]
            omega
termination_by G.card

/-- Every pattern graph `G` has at least one strict pattern. -/
theorem strictPatterns_nonempty {k : Nat} (G : PatternGraph k) :
    (strictPatterns G).Nonempty := by
  induction hn : G.card using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    by_cases h0 : G.card = 0
    · unfold strictPatterns; simp only [h0, ↓reduceIte]; exact Finset.singleton_nonempty _
    · by_cases h1 : G.card = 1
      · unfold strictPatterns; simp only [h0, h1, ↓reduceIte]
        exact (Finset.card_pos.mp (by omega)).image _
      · obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < G.card)
        let H : PatternGraph k := {e}
        let K : PatternGraph k := G.erase e
        have hH : H ⊂ G := ⟨Finset.singleton_subset_iff.mpr he, fun hsub => by
          have := Finset.card_le_card hsub; simp [H] at this; omega⟩
        have hK : K ⊂ G := ⟨Finset.erase_subset e G, fun hsub =>
          (Finset.notMem_erase e G) (hsub he)⟩
        have hHK : H ∪ K = G := by
          ext i; simp only [H, K, Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
          by_cases hie : i = e
          · subst hie; simp [he]
          · simp [hie]
        have hHlt : H.card < n := hn ▸ Finset.card_lt_card hH
        have hKlt : K.card < n := hn ▸ Finset.card_lt_card hK
        obtain ⟨l, hl⟩ := ih H.card hHlt H rfl
        obtain ⟨r, hr⟩ := ih K.card hKlt K rfl
        exact ⟨.join l r, join_mem_strictPatterns hH hK hHK hl hr⟩

/-- **Reduction from `chiStar` to `pcost` (Rossman Corollary 9.4):**
There exists a strict pattern `α ∈ strictPatterns G` and `A' ⊆ A` with
`pcost m α A' ≤ chiStar m G A` and `density A ≤ (strictPatterns G).card * density A'`. -/
theorem exists_strict_pattern_pcost_le {k W : Nat} (hW : 1 ≤ W) {m : ℚ} (hm1 : 1 ≤ m) (hmW : m ≤ W)
    (G : PatternGraph k) (A : CylPathset k W) :
    ∃ α ∈ strictPatterns G, ∃ A' ⊆ A,
      pcost m α A' ≤ chiStar m G A ∧
      density A ≤ ((strictPatterns G).card : ℚ) * density A' := by
  obtain ⟨f, hf_sub, hf_cov, hf_cost⟩ := exists_strict_pattern_decomp hW hm1 hmW G A
  have hne : (strictPatterns G).Nonempty := strictPatterns_nonempty G
  obtain ⟨α, hα, hmax⟩ := Finset.exists_mem_eq_sup' hne (fun β => density (f β))
  refine ⟨α, hα, f α, hf_sub α hα, hf_cost α hα, ?_⟩
  calc density A
      ≤ density ((strictPatterns G).biUnion f) := density_mono hf_cov
    _ ≤ ∑ β ∈ strictPatterns G, density (f β) := density_biUnion_le _ _
    _ ≤ ∑ _β ∈ strictPatterns G, density (f α) :=
        Finset.sum_le_sum fun β hβ => by rw [← hmax]; exact Finset.le_sup' (fun γ => density (f γ)) hβ
    _ = ((strictPatterns G).card : ℚ) * density (f α) := by simp

/-! ## Section 3: Rossman's Potential `Φ(A)` and `n^{Ω(log k)}` Lower Bound -/

/-- Auxiliary finite maximum of a list of reals with default `0`. -/
def listMaxReal : List ℝ → ℝ
  | [] => 0
  | [x] => x
  | x :: xs => max x (listMaxReal xs)

/-- Every element of a list is bounded above by `listMaxReal`. -/
theorem le_listMaxReal {x : ℝ} : ∀ {l : List ℝ}, x ∈ l → x ≤ listMaxReal l
  | [], h => by cases h
  | [y], h => by simp only [List.mem_singleton] at h; subst h; exact le_refl _
  | y :: z :: zs, h => by
      rcases List.mem_cons.mp h with rfl | h'
      · exact le_max_left _ _
      · exact le_trans (le_listMaxReal h') (le_max_right _ _)

/-- A nonempty list attains its `listMaxReal`. -/
theorem exists_mem_eq_listMaxReal : ∀ {l : List ℝ}, l ≠ [] → ∃ x ∈ l, x = listMaxReal l
  | [], h => absurd rfl h
  | [y], _ => ⟨y, List.mem_singleton.mpr rfl, rfl⟩
  | y :: z :: zs, _ => by
      obtain ⟨w, hw, heq⟩ := exists_mem_eq_listMaxReal (l := z :: zs) (List.cons_ne_nil _ _)
      dsimp only [listMaxReal]
      by_cases h : y ≤ listMaxReal (z :: zs)
      · exact ⟨w, List.mem_cons_of_mem _ hw, by rw [heq, max_eq_right h]⟩
      · exact ⟨y, List.mem_cons_self, by rw [max_eq_left (le_of_not_ge h)]⟩

/-- **Rossman's recursive potential `Φ(A)` (Definition 11.1):**
`Φ(empty) = 0`, `Φ(edge i) = 2`, and on `join l r`, the maximum over all sub-patterns
`l' ∈ l.subPatterns` and `r' ∈ r.subPatterns` of the four one-sided (`†`) and balanced (`‡`)
expressions. -/
noncomputable def phi {k : Nat} (A : Pattern k) : ℝ :=
  match hA : A with
  | .empty => 0
  | .edge _ => 2
  | .join l r =>
      let C := Pattern.join l r
      let vals : List ℝ :=
        l.subPatterns.attach.flatMap fun (l' : {x // x ∈ l.subPatterns}) =>
          r.subPatterns.attach.flatMap fun (r' : {x // x ∈ r.subPatterns}) =>
            have _hl : l'.val.size < A.size := by
              subst hA; have := Pattern.size_le_of_mem_subPatterns l'.property
              simp [Pattern.size]; omega
            have _hr : r'.val.size < A.size := by
              subst hA; have := Pattern.size_le_of_mem_subPatterns r'.property
              simp [Pattern.size]; omega
            have _hral : (r'.val.away l'.val.verts).size < A.size := by
              rw [Pattern.size_away]; exact _hr
            have _hlar : (l'.val.away r'.val.verts).size < A.size := by
              rw [Pattern.size_away]; exact _hl
            [ phi l'.val + ((r.away l'.val.verts).compCount : ℝ) +
                ((C.away (l'.val.verts ∪ r.verts)).compCount : ℝ),
              phi r'.val + ((l.away r'.val.verts).compCount : ℝ) +
                ((C.away (r'.val.verts ∪ l.verts)).compCount : ℝ),
              (phi l'.val + phi (r'.val.away l'.val.verts) + (C.compCount : ℝ) +
                ((C.away (l'.val.verts ∪ r'.val.verts)).compCount : ℝ)) / 2,
              (phi r'.val + phi (l'.val.away r'.val.verts) + (C.compCount : ℝ) +
                ((C.away (r'.val.verts ∪ l'.val.verts)).compCount : ℝ)) / 2 ]
      listMaxReal vals
termination_by A.size

/-- Explicit unfolding equation for `phi` on a join pattern. -/
theorem phi_join_eq {k : Nat} (l r : Pattern k) :
    phi (.join l r) = listMaxReal
      (l.subPatterns.flatMap fun l' =>
        r.subPatterns.flatMap fun r' =>
          [ phi l' + ((r.away l'.verts).compCount : ℝ) +
              (((Pattern.join l r).away (l'.verts ∪ r.verts)).compCount : ℝ),
            phi r' + ((l.away r'.verts).compCount : ℝ) +
              (((Pattern.join l r).away (r'.verts ∪ l.verts)).compCount : ℝ),
            (phi l' + phi (r'.away l'.verts) + ((Pattern.join l r).compCount : ℝ) +
              (((Pattern.join l r).away (l'.verts ∪ r'.verts)).compCount : ℝ)) / 2,
            (phi r' + phi (l'.away r'.verts) + ((Pattern.join l r).compCount : ℝ) +
              (((Pattern.join l r).away (r'.verts ∪ l'.verts)).compCount : ℝ)) / 2 ]) := by
  have hflat : ∀ {α β : Type} (xs : List α) (f : α → List β),
      (xs.attach.flatMap fun x => f x.val) = xs.flatMap f := by
    intro α β xs f
    induction xs with
    | nil => rfl
    | cons a t ih =>
        simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map, Function.comp_def]
        exact congrArg (f a ++ ·) ih
  conv_lhs => unfold phi
  dsimp only
  congr 1
  refine (hflat l.subPatterns (fun l' =>
    r.subPatterns.attach.flatMap fun r' =>
      [ phi l' + ((r.away l'.verts).compCount : ℝ) +
          (((Pattern.join l r).away (l'.verts ∪ r.verts)).compCount : ℝ),
        phi r'.val + ((l.away r'.val.verts).compCount : ℝ) +
          (((Pattern.join l r).away (r'.val.verts ∪ l.verts)).compCount : ℝ),
        (phi l' + phi (r'.val.away l'.verts) + ((Pattern.join l r).compCount : ℝ) +
          (((Pattern.join l r).away (l'.verts ∪ r'.val.verts)).compCount : ℝ)) / 2,
        (phi r'.val + phi (l'.away r'.val.verts) + ((Pattern.join l r).compCount : ℝ) +
          (((Pattern.join l r).away (r'.val.verts ∪ l'.verts)).compCount : ℝ)) / 2 ])).trans ?_
  apply List.flatMap_congr
  intro l' _
  exact hflat r.subPatterns (fun r' =>
    [ phi l' + ((r.away l'.verts).compCount : ℝ) +
        (((Pattern.join l r).away (l'.verts ∪ r.verts)).compCount : ℝ),
      phi r' + ((l.away r'.verts).compCount : ℝ) +
        (((Pattern.join l r).away (r'.verts ∪ l.verts)).compCount : ℝ),
      (phi l' + phi (r'.away l'.verts) + ((Pattern.join l r).compCount : ℝ) +
        (((Pattern.join l r).away (l'.verts ∪ r'.verts)).compCount : ℝ)) / 2,
      (phi r' + phi (l'.away r'.verts) + ((Pattern.join l r).compCount : ℝ) +
        (((Pattern.join l r).away (r'.verts ∪ l'.verts)).compCount : ℝ)) / 2 ])

/-- `phi .empty = 0`. -/
@[simp] theorem phi_empty {k : Nat} : phi (Pattern.empty : Pattern k) = 0 := by
  unfold phi; rfl

/-- `phi (.edge i) = 2`. -/
@[simp] theorem phi_edge {k : Nat} (i : Fin k) : phi (Pattern.edge i) = 2 := by
  unfold phi; rfl

/-- One-sided left inequality `(†)^C_{l', r}` for `phi`. -/
theorem phi_dag_left {k : Nat} (l r : Pattern k) {l' : Pattern k} (hl' : l' ∈ l.subPatterns) :
    phi l' + ((r.away l'.verts).compCount : ℝ) +
      (((Pattern.join l r).away (l'.verts ∪ r.verts)).compCount : ℝ) ≤ phi (.join l r) := by
  rw [phi_join_eq]
  apply le_listMaxReal
  exact List.mem_flatMap.mpr ⟨l', hl', List.mem_flatMap.mpr ⟨r, Pattern.self_mem_subPatterns r, by simp⟩⟩

/-- One-sided right inequality `(†)^C_{r', l}` for `phi`. -/
theorem phi_dag_right {k : Nat} (l r : Pattern k) {r' : Pattern k} (hr' : r' ∈ r.subPatterns) :
    phi r' + ((l.away r'.verts).compCount : ℝ) +
      (((Pattern.join l r).away (r'.verts ∪ l.verts)).compCount : ℝ) ≤ phi (.join l r) := by
  rw [phi_join_eq]
  apply le_listMaxReal
  exact List.mem_flatMap.mpr ⟨l, Pattern.self_mem_subPatterns l, List.mem_flatMap.mpr ⟨r', hr', by simp⟩⟩

/-- Balanced left inequality `(‡)^C_{l', r'}` for `phi`. -/
theorem phi_ddag_left {k : Nat} (l r : Pattern k) {l' r' : Pattern k}
    (hl' : l' ∈ l.subPatterns) (hr' : r' ∈ r.subPatterns) :
    (phi l' + phi (r'.away l'.verts) + ((Pattern.join l r).compCount : ℝ) +
      (((Pattern.join l r).away (l'.verts ∪ r'.verts)).compCount : ℝ)) / 2 ≤ phi (.join l r) := by
  rw [phi_join_eq]
  apply le_listMaxReal
  exact List.mem_flatMap.mpr ⟨l', hl', List.mem_flatMap.mpr ⟨r', hr', by simp⟩⟩

/-- Balanced right inequality `(‡)^C_{r', l'}` for `phi`. -/
theorem phi_ddag_right {k : Nat} (l r : Pattern k) {l' r' : Pattern k}
    (hl' : l' ∈ l.subPatterns) (hr' : r' ∈ r.subPatterns) :
    (phi r' + phi (l'.away r'.verts) + ((Pattern.join l r).compCount : ℝ) +
      (((Pattern.join l r).away (r'.verts ∪ l'.verts)).compCount : ℝ)) / 2 ≤ phi (.join l r) := by
  rw [phi_join_eq]
  apply le_listMaxReal
  exact List.mem_flatMap.mpr ⟨l', hl', List.mem_flatMap.mpr ⟨r', hr', by simp⟩⟩

/-- Tightness of `phi` on `join l r`: one of the four inequalities holds with equality for some
sub-patterns `l' ∈ l.subPatterns` and `r' ∈ r.subPatterns`. -/
theorem phi_join_tight {k : Nat} (l r : Pattern k) :
    ∃ l' ∈ l.subPatterns, ∃ r' ∈ r.subPatterns,
      phi (.join l r) =
        phi l' + ((r.away l'.verts).compCount : ℝ) +
          (((Pattern.join l r).away (l'.verts ∪ r.verts)).compCount : ℝ) ∨
      phi (.join l r) =
        phi r' + ((l.away r'.verts).compCount : ℝ) +
          (((Pattern.join l r).away (r'.verts ∪ l.verts)).compCount : ℝ) ∨
      phi (.join l r) =
        (phi l' + phi (r'.away l'.verts) + ((Pattern.join l r).compCount : ℝ) +
          (((Pattern.join l r).away (l'.verts ∪ r'.verts)).compCount : ℝ)) / 2 ∨
      phi (.join l r) =
        (phi r' + phi (l'.away r'.verts) + ((Pattern.join l r).compCount : ℝ) +
          (((Pattern.join l r).away (r'.verts ∪ l'.verts)).compCount : ℝ)) / 2 := by
  let vals : List ℝ :=
    l.subPatterns.flatMap fun l' =>
      r.subPatterns.flatMap fun r' =>
        [ phi l' + ((r.away l'.verts).compCount : ℝ) +
            (((Pattern.join l r).away (l'.verts ∪ r.verts)).compCount : ℝ),
          phi r' + ((l.away r'.verts).compCount : ℝ) +
            (((Pattern.join l r).away (r'.verts ∪ l.verts)).compCount : ℝ),
          (phi l' + phi (r'.away l'.verts) + ((Pattern.join l r).compCount : ℝ) +
            (((Pattern.join l r).away (l'.verts ∪ r'.verts)).compCount : ℝ)) / 2,
          (phi r' + phi (l'.away r'.verts) + ((Pattern.join l r).compCount : ℝ) +
            (((Pattern.join l r).away (r'.verts ∪ l'.verts)).compCount : ℝ)) / 2 ]
  have hne : vals ≠ [] := by
    intro h
    have hmem : phi l + ((r.away l.verts).compCount : ℝ) +
        (((Pattern.join l r).away (l.verts ∪ r.verts)).compCount : ℝ) ∈ vals :=
      List.mem_flatMap.mpr ⟨l, Pattern.self_mem_subPatterns l,
        List.mem_flatMap.mpr ⟨r, Pattern.self_mem_subPatterns r, by simp⟩⟩
    rw [h] at hmem; cases hmem
  obtain ⟨x, hx, hxeq⟩ := exists_mem_eq_listMaxReal hne
  have hphi : phi (.join l r) = x := by rw [phi_join_eq, ← hxeq]
  obtain ⟨l', hl', hx1⟩ := List.mem_flatMap.mp hx
  obtain ⟨r', hr', hx2⟩ := List.mem_flatMap.mp hx1
  refine ⟨l', hl', r', hr', ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2
  rw [hphi]
  rcases hx2 with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- `phi` is monotone under sub-patterns: `A' ∈ A.subPatterns → phi A' ≤ phi A`. -/
theorem phi_mono_subPattern {k : Nat} {A A' : Pattern k} (h : A' ∈ A.subPatterns) :
    phi A' ≤ phi A := by
  induction A with
  | empty => simp only [Pattern.subPatterns, List.mem_singleton] at h; subst h; exact le_refl _
  | edge _ => simp only [Pattern.subPatterns, List.mem_singleton] at h; subst h; exact le_refl _
  | join l r ihl ihr =>
      simp only [Pattern.subPatterns, List.mem_cons, List.mem_append] at h
      rcases h with rfl | hl | hr
      · exact le_refl _
      · have h1 := phi_dag_left l r hl
        have h2 : (0 : ℝ) ≤ ((r.away A'.verts).compCount : ℝ) +
            (((Pattern.join l r).away (A'.verts ∪ r.verts)).compCount : ℝ) := by positivity
        linarith
      · have h1 := phi_dag_right l r hr
        have h2 : (0 : ℝ) ≤ ((l.away A'.verts).compCount : ℝ) +
            (((Pattern.join l r).away (A'.verts ∪ l.verts)).compCount : ℝ) := by positivity
        linarith

/-- Every nonempty pattern has `2 ≤ phi A`. -/
theorem two_le_phi_of_nonempty {k : Nat} {A : Pattern k} (hA : A.graph.Nonempty) :
    2 ≤ phi A := by
  induction A with
  | empty => simp [Pattern.graph] at hA
  | edge i => simp
  | join l r ihl ihr =>
      obtain ⟨e, he⟩ := hA
      rcases Finset.mem_union.mp he with hl | hr
      · exact le_trans (ihl ⟨e, hl⟩) (phi_mono_subPattern (Pattern.left_mem_subPatterns l r))
      · exact le_trans (ihr ⟨e, hr⟩) (phi_mono_subPattern (Pattern.right_mem_subPatterns l r))

/-- Helper for Case `(†)` of Lemma 11.2. -/
private theorem pcost_join_dag_step {k W : Nat} (hW : 1 ≤ W) {m : ℚ} (hm1 : 1 ≤ m) (hmW : m ≤ W)
    {l r l' : Pattern k} (hl' : l' ∈ l.subPatterns)
    (hIH : ∀ X : CylPathset k W, (m : ℝ) ^ phi l' * (density X : ℝ) ≤ (pcost m l' X : ℝ))
    {A B : CylPathset k W} (hA : IsSmall m l.graph A) (hB : IsSmall m r.graph B) :
    (m : ℝ) ^ (phi l' + ((r.away l'.verts).compCount : ℝ) +
      (((Pattern.join l r).away (l'.verts ∪ r.verts)).compCount : ℝ)) *
      (density (A ∩ B) : ℝ) ≤ (pcost m l A : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show (0 : ℚ) < m by linarith)
  have hAB : IsSmall m (Pattern.join l r).graph (A ∩ B) := isSmall_inter hW hm1 hA hB
  have hsplit := density_inter_split hW l'.verts r.verts A B
  have hBproj : proj r.verts B = B := proj_eq_self_of_dependsOn hB.1
  rw [hBproj] at hsplit
  have hsub1 : awayVerts r.graph l'.verts ⊆ r.verts \ l'.verts := by
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hv).1,
      Finset.disjoint_left.mp (awayVerts_disjoint _ _) hv⟩
  have hmu1 : condDensity (r.verts \ l'.verts) B ≤
      m⁻¹ ^ (r.away l'.verts).compCount := by
    calc condDensity (r.verts \ l'.verts) B
        ≤ condDensity (awayVerts r.graph l'.verts) B := condDensity_anti hW hsub1 B
      _ ≤ m⁻¹ ^ (r.graph.restrict (awayVerts r.graph l'.verts)).compCount :=
          hB.2 _ (isRespecting_awayVerts r.graph l'.verts)
      _ = m⁻¹ ^ (r.away l'.verts).compCount := by
          simp [Pattern.compCount, Pattern.graph_away, PatternGraph.away]
  let C := Pattern.join l r
  have hsub2 : awayVerts C.graph (l'.verts ∪ r.verts) ⊆ (l'.verts ∪ r.verts)ᶜ := by
    intro v hv
    exact Finset.mem_compl.mpr (Finset.disjoint_left.mp (awayVerts_disjoint _ _) hv)
  have hmu2 : condDensity (l'.verts ∪ r.verts)ᶜ (A ∩ B) ≤
      m⁻¹ ^ (C.away (l'.verts ∪ r.verts)).compCount := by
    calc condDensity (l'.verts ∪ r.verts)ᶜ (A ∩ B)
        ≤ condDensity (awayVerts C.graph (l'.verts ∪ r.verts)) (A ∩ B) :=
          condDensity_anti hW hsub2 (A ∩ B)
      _ ≤ m⁻¹ ^ (C.graph.restrict (awayVerts C.graph (l'.verts ∪ r.verts))).compCount :=
          hAB.2 _ (isRespecting_awayVerts C.graph _)
      _ = m⁻¹ ^ (C.away (l'.verts ∪ r.verts)).compCount := by
          simp [Pattern.compCount, Pattern.graph_away, PatternGraph.away]
  have hdelta_q : density (A ∩ B) ≤
      projDensity l'.verts A * m⁻¹ ^ (r.away l'.verts).compCount *
        m⁻¹ ^ (C.away (l'.verts ∪ r.verts)).compCount := by
    calc density (A ∩ B)
        ≤ projDensity l'.verts A * condDensity (r.verts \ l'.verts) B *
            condDensity (l'.verts ∪ r.verts)ᶜ (A ∩ B) := hsplit
      _ ≤ projDensity l'.verts A * m⁻¹ ^ (r.away l'.verts).compCount *
            m⁻¹ ^ (C.away (l'.verts ∪ r.verts)).compCount := by
          apply mul_le_mul _ hmu2 (condDensity_nonneg _ _)
            (mul_nonneg (density_nonneg _) (pow_nonneg (inv_nonneg.mpr (by linarith)) _))
          exact mul_le_mul_of_nonneg_left hmu1 (density_nonneg _)
  have hdelta : (density (A ∩ B) : ℝ) ≤
      (density (proj l'.verts A) : ℝ) *
        ((m : ℝ) ^ (r.away l'.verts).compCount)⁻¹ *
        ((m : ℝ) ^ (C.away (l'.verts ∪ r.verts)).compCount)⁻¹ := by
    have h := (Rat.cast_le (K := ℝ)).mpr hdelta_q
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_inv, Rat.cast_pow, Rat.cast_inv,
      inv_pow, inv_pow] at h
    exact h
  have h1 : (m : ℝ) ^ (phi l' + ((r.away l'.verts).compCount : ℝ) +
      ((C.away (l'.verts ∪ r.verts)).compCount : ℝ)) * (density (A ∩ B) : ℝ) ≤
      (m : ℝ) ^ phi l' * (density (proj l'.verts A) : ℝ) := by
    rw [Real.rpow_add hm_pos, Real.rpow_add hm_pos, Real.rpow_natCast, Real.rpow_natCast]
    have hP_nn : 0 ≤ (m : ℝ) ^ phi l' := Real.rpow_nonneg hm_pos.le _
    have ha_nn : 0 ≤ (m : ℝ) ^ (r.away l'.verts).compCount := pow_nonneg hm_pos.le _
    have hb_nn : 0 ≤ (m : ℝ) ^ (C.away (l'.verts ∪ r.verts)).compCount := pow_nonneg hm_pos.le _
    have ha : (m : ℝ) ^ (r.away l'.verts).compCount ≠ 0 := pow_ne_zero _ (ne_of_gt hm_pos)
    have hb : (m : ℝ) ^ (C.away (l'.verts ∪ r.verts)).compCount ≠ 0 := pow_ne_zero _ (ne_of_gt hm_pos)
    calc (m : ℝ) ^ phi l' * (m : ℝ) ^ (r.away l'.verts).compCount *
          (m : ℝ) ^ (C.away (l'.verts ∪ r.verts)).compCount * (density (A ∩ B) : ℝ)
        ≤ (m : ℝ) ^ phi l' * (m : ℝ) ^ (r.away l'.verts).compCount *
            (m : ℝ) ^ (C.away (l'.verts ∪ r.verts)).compCount *
            ((density (proj l'.verts A) : ℝ) *
              ((m : ℝ) ^ (r.away l'.verts).compCount)⁻¹ *
              ((m : ℝ) ^ (C.away (l'.verts ∪ r.verts)).compCount)⁻¹) :=
          mul_le_mul_of_nonneg_left hdelta (mul_nonneg (mul_nonneg hP_nn ha_nn) hb_nn)
      _ = (m : ℝ) ^ phi l' * (density (proj l'.verts A) : ℝ) *
            ((m : ℝ) ^ (r.away l'.verts).compCount *
              ((m : ℝ) ^ (r.away l'.verts).compCount)⁻¹) *
            ((m : ℝ) ^ (C.away (l'.verts ∪ r.verts)).compCount *
              ((m : ℝ) ^ (C.away (l'.verts ∪ r.verts)).compCount)⁻¹) := by ring
      _ = (m : ℝ) ^ phi l' * (density (proj l'.verts A) : ℝ) := by
          rw [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, mul_one, mul_one]
  have h2 := hIH (proj l'.verts A)
  have h3 : (pcost m l' (proj l'.verts A) : ℝ) ≤ (pcost m l A : ℝ) := by
    exact_mod_cast pcost_proj_le hW hm1 hmW hl' A
  exact le_trans h1 (le_trans h2 h3)

/-- Helper for Case `(‡)` of Lemma 11.2 (AM-GM balanced induction). -/
private theorem pcost_join_ddag_step {k W : Nat} (hW : 1 ≤ W) {m : ℚ} (hm1 : 1 ≤ m) (hmW : m ≤ W)
    {l r l' r' : Pattern k} (hl' : l' ∈ l.subPatterns) (hr' : r' ∈ r.subPatterns)
    (hIH1 : ∀ X : CylPathset k W, (m : ℝ) ^ phi l' * (density X : ℝ) ≤ (pcost m l' X : ℝ))
    (hIH2 : ∀ X : CylPathset k W,
      (m : ℝ) ^ phi (r'.away l'.verts) * (density X : ℝ) ≤ (pcost m (r'.away l'.verts) X : ℝ))
    {A B : CylPathset k W} (hA : IsSmall m l.graph A) (hB : IsSmall m r.graph B) :
    (m : ℝ) ^ ((phi l' + phi (r'.away l'.verts) + ((Pattern.join l r).compCount : ℝ) +
      (((Pattern.join l r).away (l'.verts ∪ r'.verts)).compCount : ℝ)) / 2) *
      (density (A ∩ B) : ℝ) ≤ ((pcost m l A : ℝ) + (pcost m r B : ℝ)) / 2 := by
  let C := Pattern.join l r
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show (0 : ℚ) < m by linarith)
  have hAB : IsSmall m C.graph (A ∩ B) := isSmall_inter hW hm1 hA hB
  have hsplit := density_inter_split hW l'.verts r'.verts A B
  let S_ra := awayVerts r'.graph l'.verts
  have hsub1 : S_ra ⊆ r'.verts \ l'.verts := fun v hv =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hv).1,
      Finset.disjoint_left.mp (awayVerts_disjoint _ _) hv⟩
  obtain ⟨z, hz⟩ := exists_restrict_eq_condDensity hW S_ra (proj r'.verts B)
  have hmu1 : condDensity (r'.verts \ l'.verts) (proj r'.verts B) ≤
      density (restrict S_ra z (proj r'.verts B)) := by
    rw [hz]; exact condDensity_anti hW hsub1 _
  have hsub2 : awayVerts C.graph (l'.verts ∪ r'.verts) ⊆ (l'.verts ∪ r'.verts)ᶜ := fun v hv =>
    Finset.mem_compl.mpr (Finset.disjoint_left.mp (awayVerts_disjoint _ _) hv)
  have hmu2 : condDensity (l'.verts ∪ r'.verts)ᶜ (A ∩ B) ≤
      m⁻¹ ^ (C.away (l'.verts ∪ r'.verts)).compCount := by
    calc condDensity (l'.verts ∪ r'.verts)ᶜ (A ∩ B)
        ≤ condDensity (awayVerts C.graph (l'.verts ∪ r'.verts)) (A ∩ B) :=
          condDensity_anti hW hsub2 (A ∩ B)
      _ ≤ m⁻¹ ^ (C.graph.restrict (awayVerts C.graph (l'.verts ∪ r'.verts))).compCount :=
          hAB.2 _ (isRespecting_awayVerts C.graph _)
      _ = m⁻¹ ^ (C.away (l'.verts ∪ r'.verts)).compCount := by
          simp [Pattern.compCount, Pattern.graph_away, PatternGraph.away]
  have hdel_top : density (A ∩ B) ≤ m⁻¹ ^ C.compCount := isSmall_density_le hW hAB
  have hsq_q : density (A ∩ B) * density (A ∩ B) ≤
      m⁻¹ ^ C.compCount * m⁻¹ ^ (C.away (l'.verts ∪ r'.verts)).compCount *
        projDensity l'.verts A * density (restrict S_ra z (proj r'.verts B)) := by
    have hsplit' : density (A ∩ B) ≤
        projDensity l'.verts A * density (restrict S_ra z (proj r'.verts B)) *
          m⁻¹ ^ (C.away (l'.verts ∪ r'.verts)).compCount := by
      calc density (A ∩ B)
          ≤ projDensity l'.verts A * condDensity (r'.verts \ l'.verts) (proj r'.verts B) *
              condDensity (l'.verts ∪ r'.verts)ᶜ (A ∩ B) := hsplit
        _ ≤ projDensity l'.verts A * density (restrict S_ra z (proj r'.verts B)) *
              m⁻¹ ^ (C.away (l'.verts ∪ r'.verts)).compCount := by
            apply mul_le_mul _ hmu2 (condDensity_nonneg _ _)
              (mul_nonneg (density_nonneg _) (density_nonneg _))
            exact mul_le_mul_of_nonneg_left hmu1 (density_nonneg _)
    have hmul := mul_le_mul hdel_top hsplit' (density_nonneg _)
      (pow_nonneg (inv_nonneg.mpr (by linarith)) _)
    linarith
  have hsq_r : (density (A ∩ B) : ℝ) ^ 2 ≤
      ((m : ℝ) ^ C.compCount)⁻¹ * ((m : ℝ) ^ (C.away (l'.verts ∪ r'.verts)).compCount)⁻¹ *
        (density (proj l'.verts A) : ℝ) * (density (restrict S_ra z (proj r'.verts B)) : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hsq_q
    rw [sq]
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_mul, Rat.cast_mul,
      Rat.cast_pow, Rat.cast_inv, Rat.cast_pow, Rat.cast_inv, inv_pow, inv_pow] at h
    exact h
  have hAind : (m : ℝ) ^ phi l' * (density (proj l'.verts A) : ℝ) ≤ (pcost m l A : ℝ) := by
    have h1 := hIH1 (proj l'.verts A)
    have h2 : (pcost m l' (proj l'.verts A) : ℝ) ≤ (pcost m l A : ℝ) := by
      exact_mod_cast pcost_proj_le hW hm1 hmW hl' A
    linarith
  have hBind : (m : ℝ) ^ phi (r'.away l'.verts) *
      (density (restrict S_ra z (proj r'.verts B)) : ℝ) ≤ (pcost m r B : ℝ) := by
    have h1 := hIH2 (restrict S_ra z (proj r'.verts B))
    have h2 : pcost m (r'.away l'.verts) (restrict S_ra z (proj r'.verts B)) ≤
        pcost m r' (proj r'.verts B) :=
      pcost_restrict_le hW hm1 hmW r' (isRespecting_awayVerts r'.graph l'.verts) z (proj r'.verts B)
    have h3 : pcost m r' (proj r'.verts B) ≤ pcost m r B :=
      pcost_proj_le hW hm1 hmW hr' B
    have h23 : (pcost m (r'.away l'.verts) (restrict S_ra z (proj r'.verts B)) : ℝ) ≤
        (pcost m r B : ℝ) := by exact_mod_cast Nat.le_trans h2 h3
    linarith
  let LHS := (m : ℝ) ^ ((phi l' + phi (r'.away l'.verts) + (C.compCount : ℝ) +
      ((C.away (l'.verts ∪ r'.verts)).compCount : ℝ)) / 2) * (density (A ∩ B) : ℝ)
  have hLHS_nn : 0 ≤ LHS := mul_nonneg (Real.rpow_nonneg hm_pos.le _) (by exact_mod_cast density_nonneg _)
  have hLHS_sq : LHS ^ 2 ≤ (pcost m l A : ℝ) * (pcost m r B : ℝ) := by
    have hrpow_sq : ((m : ℝ) ^ ((phi l' + phi (r'.away l'.verts) + (C.compCount : ℝ) +
        ((C.away (l'.verts ∪ r'.verts)).compCount : ℝ)) / 2)) ^ 2 =
        (m : ℝ) ^ phi l' * (m : ℝ) ^ phi (r'.away l'.verts) *
          (m : ℝ) ^ C.compCount * (m : ℝ) ^ (C.away (l'.verts ∪ r'.verts)).compCount := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
      have hexp : (phi l' + phi (r'.away l'.verts) + (C.compCount : ℝ) +
          ((C.away (l'.verts ∪ r'.verts)).compCount : ℝ)) / 2 * (2 : Nat) =
          phi l' + phi (r'.away l'.verts) + (C.compCount : ℝ) +
          ((C.away (l'.verts ∪ r'.verts)).compCount : ℝ) := by norm_num
      rw [hexp, Real.rpow_add hm_pos, Real.rpow_add hm_pos, Real.rpow_add hm_pos,
        Real.rpow_natCast, Real.rpow_natCast]
    have hstep : LHS ^ 2 ≤
        ((m : ℝ) ^ phi l' * (density (proj l'.verts A) : ℝ)) *
          ((m : ℝ) ^ phi (r'.away l'.verts) * (density (restrict S_ra z (proj r'.verts B)) : ℝ)) := by
      dsimp only [LHS]
      rw [mul_pow, hrpow_sq]
      have hP1_nn : 0 ≤ (m : ℝ) ^ phi l' := Real.rpow_nonneg hm_pos.le _
      have hP2_nn : 0 ≤ (m : ℝ) ^ phi (r'.away l'.verts) := Real.rpow_nonneg hm_pos.le _
      have ha_nn : 0 ≤ (m : ℝ) ^ C.compCount := pow_nonneg hm_pos.le _
      have hb_nn : 0 ≤ (m : ℝ) ^ (C.away (l'.verts ∪ r'.verts)).compCount := pow_nonneg hm_pos.le _
      have ha : (m : ℝ) ^ C.compCount ≠ 0 := pow_ne_zero _ (ne_of_gt hm_pos)
      have hb : (m : ℝ) ^ (C.away (l'.verts ∪ r'.verts)).compCount ≠ 0 := pow_ne_zero _ (ne_of_gt hm_pos)
      calc (m : ℝ) ^ phi l' * (m : ℝ) ^ phi (r'.away l'.verts) *
            (m : ℝ) ^ C.compCount * (m : ℝ) ^ (C.away (l'.verts ∪ r'.verts)).compCount *
            (density (A ∩ B) : ℝ) ^ 2
          ≤ (m : ℝ) ^ phi l' * (m : ℝ) ^ phi (r'.away l'.verts) *
              (m : ℝ) ^ C.compCount * (m : ℝ) ^ (C.away (l'.verts ∪ r'.verts)).compCount *
              (((m : ℝ) ^ C.compCount)⁻¹ *
                ((m : ℝ) ^ (C.away (l'.verts ∪ r'.verts)).compCount)⁻¹ *
                (density (proj l'.verts A) : ℝ) *
                (density (restrict S_ra z (proj r'.verts B)) : ℝ)) :=
            mul_le_mul_of_nonneg_left hsq_r
              (mul_nonneg (mul_nonneg (mul_nonneg hP1_nn hP2_nn) ha_nn) hb_nn)
        _ = ((m : ℝ) ^ phi l' * (density (proj l'.verts A) : ℝ)) *
              ((m : ℝ) ^ phi (r'.away l'.verts) *
                (density (restrict S_ra z (proj r'.verts B)) : ℝ)) *
              ((m : ℝ) ^ C.compCount * ((m : ℝ) ^ C.compCount)⁻¹) *
              ((m : ℝ) ^ (C.away (l'.verts ∪ r'.verts)).compCount *
                ((m : ℝ) ^ (C.away (l'.verts ∪ r'.verts)).compCount)⁻¹) := by ring
        _ = ((m : ℝ) ^ phi l' * (density (proj l'.verts A) : ℝ)) *
              ((m : ℝ) ^ phi (r'.away l'.verts) *
                (density (restrict S_ra z (proj r'.verts B)) : ℝ)) := by
            rw [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, mul_one, mul_one]
    exact le_trans hstep (mul_le_mul hAind hBind
      (mul_nonneg (Real.rpow_nonneg hm_pos.le _) (by exact_mod_cast density_nonneg _))
      (Nat.cast_nonneg _))
  have hamgm : (pcost m l A : ℝ) * (pcost m r B : ℝ) ≤
      (((pcost m l A : ℝ) + (pcost m r B : ℝ)) / 2) ^ 2 := by
    nlinarith [sq_nonneg ((pcost m l A : ℝ) - (pcost m r B : ℝ))]
  have hsq_le : LHS ^ 2 ≤ (((pcost m l A : ℝ) + (pcost m r B : ℝ)) / 2) ^ 2 :=
    le_trans hLHS_sq hamgm
  have hRHS_nn : (0 : ℝ) ≤ ((pcost m l A : ℝ) + (pcost m r B : ℝ)) / 2 := by positivity
  nlinarith

/-- **Main potential lower bound for `pcost` (Rossman Lemma 11.2):**
For `1 ≤ m ≤ W`, every pattern `A` and pathset `X` satisfy `m ^ Φ(A) * δ(X) ≤ pcost m A X`. -/
theorem pcost_ge_rpow_phi_mul_density {k W : Nat} (hW : 1 ≤ W) {m : ℚ} (hm1 : 1 ≤ m) (hmW : m ≤ W)
    (A : Pattern k) (X : CylPathset k W) :
    (m : ℝ) ^ phi A * (density X : ℝ) ≤ (pcost m A X : ℝ) := by
  induction hn : A.size using Nat.strong_induction_on generalizing A X with
  | h n ih =>
    cases A with
    | empty =>
        simp only [phi_empty, Real.rpow_zero, one_mul, pcost]
        by_cases hX : X.Nonempty
        · simp only [hX, ↓reduceIte, Nat.cast_one]
          exact_mod_cast density_le_one hW X
        · have hXe : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hX
          subst hXe
          simp
    | edge i =>
        simp only [phi_edge, pcost]
        have h1 := sq_mul_density_le_edgePairCount hW i X
        have hmW' : (m : ℝ) ≤ (W : ℝ) := by exact_mod_cast hmW
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show (0 : ℚ) ≤ m by linarith)
        have h2 : (m : ℝ) ^ (2 : ℝ) = (m : ℝ) ^ (2 : Nat) := Real.rpow_natCast _ 2
        rw [h2]
        have h3 : (m : ℝ) ^ (2 : Nat) * (density X : ℝ) ≤ (W : ℝ) ^ (2 : Nat) * (density X : ℝ) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm0 hmW' 2)
            (by exact_mod_cast density_nonneg X)
        have h1r : (W : ℝ) ^ (2 : Nat) * (density X : ℝ) ≤ (edgePairCount i X : ℝ) := by
          exact_mod_cast h1
        linarith
    | join l r =>
        have hjoin : ∀ (A B : CylPathset k W), IsSmall m l.graph A → IsSmall m r.graph B →
            (m : ℝ) ^ phi (.join l r) * (density (A ∩ B) : ℝ) ≤
              (pcost m l A : ℝ) + (pcost m r B : ℝ) := by
          intro A B hA hB
          obtain ⟨l', hl', r', hr', htight⟩ := phi_join_tight l r
          have hl'_sz : l'.size < n := by
            rw [← hn]; have := Pattern.size_le_of_mem_subPatterns hl'; simp [Pattern.size]; omega
          have hr'_sz : r'.size < n := by
            rw [← hn]; have := Pattern.size_le_of_mem_subPatterns hr'; simp [Pattern.size]; omega
          have hC_comm_cc : (Pattern.join r l).compCount = (Pattern.join l r).compCount := by
            simp only [Pattern.compCount, Pattern.graph, Finset.union_comm]
          have hC_comm_away : ∀ T : Finset (Fin (k + 1)),
              ((Pattern.join r l).away T).compCount = ((Pattern.join l r).away T).compCount := by
            intro T
            simp only [Pattern.compCount, Pattern.graph_away, Pattern.graph, Finset.union_comm]
          rcases htight with h1 | h2 | h3 | h4
          · rw [h1]
            have hstep := pcost_join_dag_step hW hm1 hmW hl'
              (fun Y => ih l'.size hl'_sz l' Y rfl) hA hB
            have hnn : (0 : ℝ) ≤ (pcost m r B : ℝ) := Nat.cast_nonneg _
            linarith
          · rw [h2]
            have hstep := pcost_join_dag_step hW hm1 hmW hr'
              (fun Y => ih r'.size hr'_sz r' Y rfl) hB hA
            rw [Finset.inter_comm, hC_comm_away] at hstep
            have hnn : (0 : ℝ) ≤ (pcost m l A : ℝ) := Nat.cast_nonneg _
            linarith
          · rw [h3]
            have hral_sz : (r'.away l'.verts).size < n := by rw [Pattern.size_away]; exact hr'_sz
            have hstep := pcost_join_ddag_step hW hm1 hmW hl' hr'
              (fun Y => ih l'.size hl'_sz l' Y rfl)
              (fun Y => ih _ hral_sz (r'.away l'.verts) Y rfl) hA hB
            have hnn : (0 : ℝ) ≤ (pcost m l A : ℝ) + (pcost m r B : ℝ) := by positivity
            linarith
          · rw [h4]
            have hlar_sz : (l'.away r'.verts).size < n := by rw [Pattern.size_away]; exact hl'_sz
            have hstep := pcost_join_ddag_step hW hm1 hmW hr' hl'
              (fun Y => ih r'.size hr'_sz r' Y rfl)
              (fun Y => ih _ hlar_sz (l'.away r'.verts) Y rfl) hB hA
            rw [Finset.inter_comm, hC_comm_cc, hC_comm_away] at hstep
            have hnn : (0 : ℝ) ≤ (pcost m l A : ℝ) + (pcost m r B : ℝ) := by positivity
            linarith
        obtain ⟨pairs, hsm, hcov, hcost⟩ := pcost_join_spec hW hm1 hmW l r X
        have hXsub : X ⊆ (pairs.toFinset).biUnion (fun p => p.1 ∩ p.2) := by
          intro x hx
          obtain ⟨p, hp, h1, h2⟩ := hcov x hx
          exact Finset.mem_biUnion.mpr ⟨p, List.mem_toFinset.mpr hp, Finset.mem_inter.mpr ⟨h1, h2⟩⟩
        have hdel : density X ≤ (pairs.map fun p => density (p.1 ∩ p.2)).sum := by
          clear hcost
          induction pairs generalizing X with
          | nil =>
              have hX : X = ∅ := by
                ext x; simp only [Finset.notMem_empty, iff_false]
                intro hx; obtain ⟨_, hp, _, _⟩ := hcov x hx; cases hp
              rw [hX, density_empty]; simp
          | cons p ps ih =>
              let X' := X.filter (fun y => ∃ q ∈ ps, y ∈ q.1 ∧ y ∈ q.2)
              have hsub_u : X ⊆ (p.1 ∩ p.2) ∪ X' := by
                intro y hy
                obtain ⟨q, hq, h1, h2⟩ := hcov y hy
                rcases List.mem_cons.mp hq with rfl | hq'
                · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h1, h2⟩)
                · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, q, hq', h1, h2⟩)
              have h1 := density_mono hsub_u
              have h2 := density_union_le (p.1 ∩ p.2) X'
              have h3 := ih X' (fun q hq => hsm q (List.mem_cons_of_mem _ hq))
                (fun y hy => (Finset.mem_filter.mp hy).2)
                (fun y hy => by
                  obtain ⟨q, hq, h1, h2⟩ := (Finset.mem_filter.mp hy).2
                  exact Finset.mem_biUnion.mpr ⟨q, List.mem_toFinset.mpr hq,
                    Finset.mem_inter.mpr ⟨h1, h2⟩⟩)
              simp only [List.map_cons, List.sum_cons]
              exact le_trans h1 (le_trans h2 (add_le_add (le_refl _) h3))
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show (0 : ℚ) < m by linarith)
        have hsum_step : ∀ ps : List (CylPathset k W × CylPathset k W),
            (∀ p ∈ ps, IsSmall m l.graph p.1 ∧ IsSmall m r.graph p.2) →
            (m : ℝ) ^ phi (.join l r) * ((ps.map fun p => density (p.1 ∩ p.2)).sum : ℝ) ≤
              ((ps.map fun p => pcost m l p.1 + pcost m r p.2).sum : ℝ) := by
          intro ps hps
          induction ps with
          | nil => simp
          | cons p ps ih =>
              simp only [List.map_cons, List.sum_cons, Rat.cast_add, Nat.cast_add, mul_add]
              have h1 := hjoin p.1 p.2 (hps p List.mem_cons_self).1 (hps p List.mem_cons_self).2
              have h2 := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
              linarith
        have hdel_r : (density X : ℝ) ≤ ((pairs.map fun p => density (p.1 ∩ p.2)).sum : ℝ) := by
          exact_mod_cast hdel
        calc (m : ℝ) ^ phi (.join l r) * (density X : ℝ)
            ≤ (m : ℝ) ^ phi (.join l r) * ((pairs.map fun p => density (p.1 ∩ p.2)).sum : ℝ) :=
              mul_le_mul_of_nonneg_left hdel_r (Real.rpow_nonneg hm_pos.le _)
          _ ≤ ((pairs.map fun p => pcost m l p.1 + pcost m r p.2).sum : ℝ) := hsum_step pairs hsm
          _ = (pcost m (.join l r) X : ℝ) := by exact_mod_cast hcost

/-- For a `G`-respecting set `S`, `awayVerts (G.restrict S) (T ∩ S) = awayVerts (G.restrict S) T`. -/
theorem awayVerts_restrict_inter_eq {k : Nat} {G : PatternGraph k} {S : Finset (Fin (k + 1))}
    (hS : IsRespecting G S) (T : Finset (Fin (k + 1))) :
    awayVerts (G.restrict S) (T ∩ S) = awayVerts (G.restrict S) T := by
  ext u
  simp only [awayVerts, Finset.mem_filter, Finset.mem_inter]
  constructor
  · rintro ⟨hu, hno⟩
    refine ⟨hu, fun w hwT hpc => hno w ⟨hwT, ?_⟩ hpc⟩
    have hw := hpc.2.1
    rw [verts_restrict_of_respecting hS] at hw
    exact (Finset.mem_inter.mp hw).2
  · rintro ⟨hu, hno⟩
    exact ⟨hu, fun w hw hpc => hno w hw.1 hpc⟩

/-- For `P` and `Q` respecting `S`, `(P.restrict S).away (Q.restrict S).verts = (P.away Q.verts).restrict S`. -/
theorem Pattern.away_restrict_verts_comm {k : Nat} {P Q : Pattern k} {S : Finset (Fin (k + 1))}
    (hP : IsRespecting P.graph S) (hQ : IsRespecting Q.graph S) :
    (P.restrict S).away (Q.restrict S).verts = (P.away Q.verts).restrict S := by
  have hQv : (Q.restrict S).verts = Q.verts ∩ S := by
    simp only [Pattern.verts, Pattern.graph_restrict, verts_restrict_of_respecting hQ]
  calc (P.restrict S).away (Q.restrict S).verts
      = (P.restrict S).away (Q.verts ∩ S) := by rw [hQv]
    _ = (P.restrict S).away Q.verts := by
        unfold Pattern.away
        rw [Pattern.graph_restrict, awayVerts_restrict_inter_eq hP Q.verts]
    _ = (P.away Q.verts).restrict S := Pattern.away_restrict_comm hP Q.verts

/-- For `P, Q, R` respecting `S`, restricting away from `(Q.restrict S).verts ∪ (R.restrict S).verts`
commutes with `S`-restriction. -/
theorem Pattern.away_restrict_union_verts_comm {k : Nat} {P Q R : Pattern k}
    {S : Finset (Fin (k + 1))}
    (hP : IsRespecting P.graph S) (hQ : IsRespecting Q.graph S) (hR : IsRespecting R.graph S) :
    (P.restrict S).away ((Q.restrict S).verts ∪ (R.restrict S).verts) =
      (P.away (Q.verts ∪ R.verts)).restrict S := by
  have hv : (Q.restrict S).verts ∪ (R.restrict S).verts = (Q.verts ∪ R.verts) ∩ S := by
    simp only [Pattern.verts, Pattern.graph_restrict, verts_restrict_of_respecting hQ,
      verts_restrict_of_respecting hR, Finset.union_inter_distrib_right]
  calc (P.restrict S).away ((Q.restrict S).verts ∪ (R.restrict S).verts)
      = (P.restrict S).away ((Q.verts ∪ R.verts) ∩ S) := by rw [hv]
    _ = (P.restrict S).away (Q.verts ∪ R.verts) := by
        unfold Pattern.away
        rw [Pattern.graph_restrict, awayVerts_restrict_inter_eq hP (Q.verts ∪ R.verts)]
    _ = (P.away (Q.verts ∪ R.verts)).restrict S := Pattern.away_restrict_comm hP (Q.verts ∪ R.verts)

/-- Component-count three-way split restricted to `Sᶜ` for `C = join l r` and sub-patterns
`l' ⊆ C`, `r' ⊆ C` with `IsRespecting C.graph S`. -/
private theorem compCount_compl_three_way {k : Nat} {C P Q : Pattern k}
    {S : Finset (Fin (k + 1))} (hS : IsRespecting C.graph S)
    (hP : P.graph ⊆ C.graph) (hQ : Q.graph ⊆ C.graph) :
    (C.restrict Sᶜ).compCount ≤
      (P.restrict Sᶜ).compCount + ((Q.away P.verts).restrict Sᶜ).compCount +
        ((C.away (P.verts ∪ Q.verts)).restrict Sᶜ).compCount := by
  have hSc : IsRespecting C.graph Sᶜ := isRespecting_compl hS
  have hPSc : IsRespecting P.graph Sᶜ := isRespecting_of_subset hP hSc
  have hQSc : IsRespecting Q.graph Sᶜ := isRespecting_of_subset hQ hSc
  have h1 : (P.restrict Sᶜ).graph ⊆ (C.restrict Sᶜ).graph := by
    simp only [Pattern.graph_restrict]; exact Finset.filter_subset_filter _ hP
  have h2 : (Q.restrict Sᶜ).graph ⊆ (C.restrict Sᶜ).graph := by
    simp only [Pattern.graph_restrict]; exact Finset.filter_subset_filter _ hQ
  have h3 := compCount_le_three_way h1 h2
  have ha1 : ((Q.restrict Sᶜ).graph.away (P.restrict Sᶜ).graph.verts) =
      ((Q.away P.verts).restrict Sᶜ).graph := by
    have := congrArg Pattern.graph (Pattern.away_restrict_verts_comm hQSc hPSc)
    simpa [Pattern.verts, Pattern.graph_away] using this
  have ha2 : ((C.restrict Sᶜ).graph.away ((P.restrict Sᶜ).graph.verts ∪ (Q.restrict Sᶜ).graph.verts)) =
      ((C.away (P.verts ∪ Q.verts)).restrict Sᶜ).graph := by
    have := congrArg Pattern.graph (Pattern.away_restrict_union_verts_comm hSc hPSc hQSc)
    simpa [Pattern.verts, Pattern.graph_away] using this
  simp only [Pattern.compCount] at *
  rwa [ha1, ha2] at h3

/-- **Restriction monotonicity of `phi` (Rossman Lemma 11.3):**
For every pattern `A` and `A.graph`-respecting `S`, `Φ(A ↾ S) + c(A ↾ Sᶜ) ≤ Φ(A)`. -/
theorem phi_ge_restrict_add_compl {k : Nat} (A : Pattern k) {S : Finset (Fin (k + 1))}
    (hS : IsRespecting A.graph S) :
    phi (A.restrict S) + ((A.restrict Sᶜ).compCount : ℝ) ≤ phi A := by
  induction hn : A.size using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    cases A with
    | empty =>
        simp [Pattern.restrict, Pattern.compCount, Pattern.graph, PatternGraph.compCount,
          PatternGraph.verts, PatternGraph.rightEnds]
    | edge i =>
        by_cases h : i.castSucc ∈ S ∧ i.succ ∈ S
        · have h1 : (Pattern.edge i).restrict S = .edge i := by simp [Pattern.restrict, h]
          have h2 : (Pattern.edge i).restrict Sᶜ = .empty := by
            simp [Pattern.restrict, Finset.mem_compl, h.1]
          rw [h1, h2]
          simp [Pattern.compCount, Pattern.graph, PatternGraph.compCount, PatternGraph.verts,
            PatternGraph.rightEnds]
        · have h1 : (Pattern.edge i).restrict S = .empty := by simp [Pattern.restrict, h]
          have hnot1 : i.castSucc ∉ S := fun hc => h ⟨hc, (hS i (Finset.mem_singleton_self i)).mp hc⟩
          have hnot2 : i.succ ∉ S := fun hc => h ⟨(hS i (Finset.mem_singleton_self i)).mpr hc, hc⟩
          have h2 : (Pattern.edge i).restrict Sᶜ = .edge i := by
            simp [Pattern.restrict, Finset.mem_compl, hnot1, hnot2]
          rw [h1, h2]
          have hcc : (Pattern.edge i).compCount = 1 := by
            rw [Pattern.compCount, Pattern.graph, compCount_eq_card_leftEnds]
            have hle : ({i} : PatternGraph k).leftEnds = {i.castSucc} := by
              ext v
              simp only [PatternGraph.leftEnds, PatternGraph.verts, PatternGraph.rightEnds,
                Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_singleton, Finset.mem_image,
                Finset.mem_insert, exists_eq_left]
              constructor
              · rintro ⟨rfl | rfl, hne⟩
                · rfl
                · exact absurd rfl hne
              · rintro rfl
                exact ⟨Or.inl rfl, fun hEq => by
                  have := congrArg Fin.val hEq; simp at this⟩
            rw [hle, Finset.card_singleton]
          rw [phi_empty, phi_edge, hcc]; norm_num
    | join l r =>
        let C := Pattern.join l r
        have hSl : IsRespecting l.graph S := isRespecting_of_subset Finset.subset_union_left hS
        have hSr : IsRespecting r.graph S := isRespecting_of_subset Finset.subset_union_right hS
        have hC_res : C.restrict S = Pattern.join (l.restrict S) (r.restrict S) := rfl
        change phi (C.restrict S) + ((C.restrict Sᶜ).compCount : ℝ) ≤ phi C
        obtain ⟨u, hu, v, hv, htight⟩ := phi_join_tight (l.restrict S) (r.restrict S)
        rw [Pattern.subPatterns_restrict] at hu hv
        obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hu
        obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hv
        have hl'_sub : l'.graph ⊆ C.graph :=
          (Pattern.graph_subset_of_mem_subPatterns hl').trans Finset.subset_union_left
        have hr'_sub : r'.graph ⊆ C.graph :=
          (Pattern.graph_subset_of_mem_subPatterns hr').trans Finset.subset_union_right
        have hSl' : IsRespecting l'.graph S := isRespecting_of_subset hl'_sub hS
        have hSr' : IsRespecting r'.graph S := isRespecting_of_subset hr'_sub hS
        have hl'_sz : l'.size < n := by
          have := Pattern.size_le_of_mem_subPatterns hl'; simp [Pattern.size] at hn; omega
        have hr'_sz : r'.size < n := by
          have := Pattern.size_le_of_mem_subPatterns hr'; simp [Pattern.size] at hn; omega
        have hcc_split : ∀ P : Pattern k, IsRespecting P.graph S →
            (P.compCount : ℝ) = ((P.restrict S).compCount : ℝ) + ((P.restrict Sᶜ).compCount : ℝ) := by
          intro P hSP
          have := compCount_add_compl hSP
          simp only [Pattern.compCount, Pattern.graph_restrict]
          exact_mod_cast this
        have haway_resp : ∀ (P : Pattern k) (T : Finset (Fin (k + 1))),
            IsRespecting P.graph S → IsRespecting (P.away T).graph S := by
          intro P T hSP
          rw [Pattern.graph_away]
          exact isRespecting_of_subset (restrict_subset _ _) hSP
        rcases htight with h1 | h2 | h3 | h4
        · -- Case 1: `(†)` on `l', r`
          have hdag : phi l' + ((r.away l'.verts).compCount : ℝ) +
              ((C.away (l'.verts ∪ r.verts)).compCount : ℝ) ≤ phi C := phi_dag_left l r hl'
          have hih := ih l'.size hl'_sz l' hSl' rfl
          have ha1 := Pattern.away_restrict_verts_comm hSr hSl'
          have ha2 := Pattern.away_restrict_union_verts_comm hS hSl' hSr
          have hcc1 := hcc_split (r.away l'.verts) (haway_resp r l'.verts hSr)
          have hcc2 := hcc_split (C.away (l'.verts ∪ r.verts)) (haway_resp C _ hS)
          have h3w : ((C.restrict Sᶜ).compCount : ℝ) ≤
              ((l'.restrict Sᶜ).compCount : ℝ) +
              (((r.away l'.verts).restrict Sᶜ).compCount : ℝ) +
              (((C.away (l'.verts ∪ r.verts)).restrict Sᶜ).compCount : ℝ) := by
            exact_mod_cast compCount_compl_three_way hS hl'_sub Finset.subset_union_right
          rw [← hC_res, ha1, ha2] at h1
          linarith
        · -- Case 2: `(†)` on `r', l`
          have hdag : phi r' + ((l.away r'.verts).compCount : ℝ) +
              ((C.away (r'.verts ∪ l.verts)).compCount : ℝ) ≤ phi C := phi_dag_right l r hr'
          have hih := ih r'.size hr'_sz r' hSr' rfl
          have ha1 := Pattern.away_restrict_verts_comm hSl hSr'
          have ha2 := Pattern.away_restrict_union_verts_comm hS hSr' hSl
          have hcc1 := hcc_split (l.away r'.verts) (haway_resp l r'.verts hSl)
          have hcc2 := hcc_split (C.away (r'.verts ∪ l.verts)) (haway_resp C _ hS)
          have h3w : ((C.restrict Sᶜ).compCount : ℝ) ≤
              ((r'.restrict Sᶜ).compCount : ℝ) +
              (((l.away r'.verts).restrict Sᶜ).compCount : ℝ) +
              (((C.away (r'.verts ∪ l.verts)).restrict Sᶜ).compCount : ℝ) := by
            exact_mod_cast compCount_compl_three_way hS hr'_sub Finset.subset_union_left
          rw [← hC_res, ha1, ha2] at h2
          linarith
        · -- Case 3: `(‡)` on `l', r'`
          have hddag : (phi l' + phi (r'.away l'.verts) + (C.compCount : ℝ) +
              ((C.away (l'.verts ∪ r'.verts)).compCount : ℝ)) / 2 ≤ phi C :=
            phi_ddag_left l r hl' hr'
          have hih1 := ih l'.size hl'_sz l' hSl' rfl
          have hSra : IsRespecting (r'.away l'.verts).graph S := haway_resp r' l'.verts hSr'
          have hih2 := ih (r'.away l'.verts).size (by rw [Pattern.size_away]; exact hr'_sz)
            (r'.away l'.verts) hSra rfl
          have ha1 := Pattern.away_restrict_verts_comm hSr' hSl'
          have ha2 := Pattern.away_restrict_union_verts_comm hS hSl' hSr'
          have hccC := hcc_split C hS
          have hcc2 := hcc_split (C.away (l'.verts ∪ r'.verts)) (haway_resp C _ hS)
          have h3w : ((C.restrict Sᶜ).compCount : ℝ) ≤
              ((l'.restrict Sᶜ).compCount : ℝ) +
              (((r'.away l'.verts).restrict Sᶜ).compCount : ℝ) +
              (((C.away (l'.verts ∪ r'.verts)).restrict Sᶜ).compCount : ℝ) := by
            exact_mod_cast compCount_compl_three_way hS hl'_sub hr'_sub
          rw [← hC_res, ha1, ha2] at h3
          linarith
        · -- Case 4: `(‡)` on `r', l'`
          have hddag : (phi r' + phi (l'.away r'.verts) + (C.compCount : ℝ) +
              ((C.away (r'.verts ∪ l'.verts)).compCount : ℝ)) / 2 ≤ phi C :=
            phi_ddag_right l r hl' hr'
          have hih1 := ih r'.size hr'_sz r' hSr' rfl
          have hSla : IsRespecting (l'.away r'.verts).graph S := haway_resp l' r'.verts hSl'
          have hih2 := ih (l'.away r'.verts).size (by rw [Pattern.size_away]; exact hl'_sz)
            (l'.away r'.verts) hSla rfl
          have ha1 := Pattern.away_restrict_verts_comm hSl' hSr'
          have ha2 := Pattern.away_restrict_union_verts_comm hS hSr' hSl'
          have hccC := hcc_split C hS
          have hcc2 := hcc_split (C.away (r'.verts ∪ l'.verts)) (haway_resp C _ hS)
          have h3w : ((C.restrict Sᶜ).compCount : ℝ) ≤
              ((r'.restrict Sᶜ).compCount : ℝ) +
              (((l'.away r'.verts).restrict Sᶜ).compCount : ℝ) +
              (((C.away (r'.verts ∪ l'.verts)).restrict Sᶜ).compCount : ℝ) := by
            exact_mod_cast compCount_compl_three_way hS hr'_sub hl'_sub
          rw [← hC_res, ha1, ha2] at h4
          linarith

/-- Nonnegativity of `phi A` for every pattern `A`. -/
theorem phi_nonneg {k : Nat} (A : Pattern k) : 0 ≤ phi A := by
  induction A with
  | empty => simp
  | edge _ => simp
  | join l r ihl _ =>
      have h := phi_dag_left l r (Pattern.self_mem_subPatterns l)
      have hnn : (0 : ℝ) ≤ ((r.away l.verts).compCount : ℝ) +
          (((Pattern.join l r).away (l.verts ∪ r.verts)).compCount : ℝ) := by positivity
      linarith

/-- Reverse of a pattern graph under `i ↦ i.rev` on `Fin k`. -/
def revGraph {k : Nat} (G : PatternGraph k) : PatternGraph k :=
  G.image Fin.rev

/-- Reverse of a pattern under `i ↦ i.rev`. -/
def Pattern.rev {k : Nat} : Pattern k → Pattern k
  | .empty => .empty
  | .edge i => .edge i.rev
  | .join l r => .join l.rev r.rev

/-- `Pattern.rev` preserves `size`. -/
@[simp] theorem Pattern.size_rev {k : Nat} (A : Pattern k) : A.rev.size = A.size := by
  induction A with
  | empty => rfl
  | edge _ => rfl
  | join l r ihl ihr => simp [Pattern.rev, Pattern.size, ihl, ihr]

/-- Underlying graph of `A.rev` is `revGraph A.graph`. -/
@[simp] theorem Pattern.graph_rev {k : Nat} (A : Pattern k) : A.rev.graph = revGraph A.graph := by
  induction A with
  | empty => simp [Pattern.rev, Pattern.graph, revGraph]
  | edge i => simp [Pattern.rev, Pattern.graph, revGraph]
  | join l r ihl ihr =>
      simp [Pattern.rev, Pattern.graph, revGraph, ihl, ihr, Finset.image_union]

/-- `Fin.rev` maps endpoints of edge `i` to endpoints of `i.rev` (swapped). -/
private theorem rev_castSucc_eq {k : Nat} (i : Fin k) : i.castSucc.rev = i.rev.succ := by
  ext; simp [Fin.rev]; omega

private theorem rev_succ_eq {k : Nat} (i : Fin k) : i.succ.rev = i.rev.castSucc := by
  ext; simp [Fin.rev]

/-- Vertices of `revGraph G` are the `Fin.rev`-image of `G.verts`. -/
theorem verts_rev {k : Nat} (G : PatternGraph k) : (revGraph G).verts = G.verts.image Fin.rev := by
  ext v
  simp only [mem_verts_iff, Finset.mem_image, revGraph]
  constructor
  · rintro ⟨j, ⟨i, hi, rfl⟩, hj | hj⟩
    · refine ⟨i.succ, ⟨i, hi, Or.inr rfl⟩, ?_⟩
      rw [rev_succ_eq, hj]
    · refine ⟨i.castSucc, ⟨i, hi, Or.inl rfl⟩, ?_⟩
      rw [rev_castSucc_eq, hj]
  · rintro ⟨w, ⟨i, hi, rfl | rfl⟩, rfl⟩
    · exact ⟨i.rev, ⟨i, hi, rfl⟩, Or.inr (rev_castSucc_eq i)⟩
    · exact ⟨i.rev, ⟨i, hi, rfl⟩, Or.inl (rev_succ_eq i)⟩

/-- `revGraph` preserves cardinality. -/
@[simp] theorem card_rev {k : Nat} (G : PatternGraph k) : (revGraph G).card = G.card :=
  Finset.card_image_of_injective G Fin.rev_injective

/-- `revGraph` preserves `compCount`. -/
theorem compCount_rev {k : Nat} (G : PatternGraph k) : (revGraph G).compCount = G.compCount := by
  unfold PatternGraph.compCount
  rw [verts_rev, Finset.card_image_of_injective _ Fin.rev_injective, card_rev]

/-- `PathConnected` is invariant under `Fin.rev`. -/
theorem pathConnected_rev_iff {k : Nat} (G : PatternGraph k) (u v : Fin (k + 1)) :
    PathConnected (revGraph G) u.rev v.rev ↔ PathConnected G u v := by
  have himp : ∀ (H : PatternGraph k) (a b : Fin (k + 1)),
      PathConnected H a b → PathConnected (revGraph H) a.rev b.rev := by
    intro H a b h
    refine ⟨verts_rev H ▸ Finset.mem_image_of_mem _ h.1,
      verts_rev H ▸ Finset.mem_image_of_mem _ h.2.1, fun i hi1 hi2 => ?_⟩
    refine Finset.mem_image.mpr ⟨i.rev, h.2.2 i.rev ?_ ?_, Fin.rev_rev i⟩
    · simp only [Fin.rev] at hi1 hi2 ⊢; omega
    · simp only [Fin.rev] at hi1 hi2 ⊢; omega
  constructor
  · intro h
    have h2 := himp (revGraph G) u.rev v.rev h
    have hGrr : revGraph (revGraph G) = G := by
      simp [revGraph, Finset.image_image, Function.comp_def]
    rwa [hGrr, Fin.rev_rev, Fin.rev_rev] at h2
  · exact himp G u v

/-- `awayVerts` commutes with `Fin.rev`. -/
theorem awayVerts_rev {k : Nat} (G : PatternGraph k) (T : Finset (Fin (k + 1))) :
    awayVerts (revGraph G) (T.image Fin.rev) = (awayVerts G T).image Fin.rev := by
  ext v
  simp only [awayVerts, Finset.mem_filter, Finset.mem_image, verts_rev]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hno⟩
    refine ⟨u, ⟨hu, fun w hwT hpc => ?_⟩, rfl⟩
    exact hno w.rev ⟨w, hwT, rfl⟩ ((pathConnected_rev_iff G u w).mpr hpc)
  · rintro ⟨u, ⟨hu, hno⟩, rfl⟩
    refine ⟨⟨u, hu, rfl⟩, fun w ⟨w0, hw0, hweq⟩ hpc => ?_⟩
    subst hweq
    exact hno w0 hw0 ((pathConnected_rev_iff G u w0).mp hpc)

/-- `Pattern.restrict` commutes with `Pattern.rev`. -/
theorem Pattern.restrict_rev {k : Nat} (A : Pattern k) (S : Finset (Fin (k + 1))) :
    A.rev.restrict (S.image Fin.rev) = (A.restrict S).rev := by
  induction A with
  | empty => rfl
  | edge i =>
      have hmem_rev : ∀ x : Fin (k + 1), x.rev ∈ S.image Fin.rev ↔ x ∈ S := fun x =>
        Finset.mem_image.trans ⟨fun ⟨y, hy, h⟩ => Fin.rev_injective h ▸ hy, fun h => ⟨x, h, rfl⟩⟩
      have h1 : i.rev.castSucc ∈ S.image Fin.rev ↔ i.succ ∈ S := by
        rw [← rev_succ_eq]; exact hmem_rev i.succ
      have h2 : i.rev.succ ∈ S.image Fin.rev ↔ i.castSucc ∈ S := by
        rw [← rev_castSucc_eq]; exact hmem_rev i.castSucc
      simp only [Pattern.rev, Pattern.restrict, h1, h2]
      by_cases ha : i.castSucc ∈ S ∧ i.succ ∈ S
      · simp [ha, Pattern.rev]
      · have hna : ¬ (i.succ ∈ S ∧ i.castSucc ∈ S) := fun h => ha ⟨h.2, h.1⟩
        simp [ha, hna, Pattern.rev]
  | join l r ihl ihr => simp [Pattern.rev, Pattern.restrict, ihl, ihr]

/-- `Pattern.away` commutes with `Pattern.rev`. -/
theorem Pattern.away_rev {k : Nat} (A : Pattern k) (T : Finset (Fin (k + 1))) :
    A.rev.away (T.image Fin.rev) = (A.away T).rev := by
  unfold Pattern.away
  rw [Pattern.graph_rev, awayVerts_rev, Pattern.restrict_rev]

/-- `Pattern.subPatterns` commutes with `Pattern.rev`. -/
theorem Pattern.subPatterns_rev {k : Nat} (A : Pattern k) :
    A.rev.subPatterns = A.subPatterns.map Pattern.rev := by
  induction A with
  | empty => rfl
  | edge _ => rfl
  | join l r ihl ihr => simp [Pattern.rev, Pattern.subPatterns, ihl, ihr]

/-- `phi` is invariant under `Pattern.rev`. -/
theorem phi_rev {k : Nat} (A : Pattern k) : phi A.rev = phi A := by
  induction hn : A.size using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    cases A with
    | empty => simp [Pattern.rev]
    | edge i => simp [Pattern.rev]
    | join l r =>
        simp only [Pattern.rev]
        rw [phi_join_eq, phi_join_eq]
        congr 1
        rw [Pattern.subPatterns_rev, Pattern.subPatterns_rev, List.flatMap_map]
        apply List.flatMap_congr
        intro l' hl'
        rw [List.flatMap_map]
        apply List.flatMap_congr
        intro r' hr'
        have hl'_sz : l'.size < n := by
          have := Pattern.size_le_of_mem_subPatterns hl'; simp [Pattern.size] at hn; omega
        have hr'_sz : r'.size < n := by
          have := Pattern.size_le_of_mem_subPatterns hr'; simp [Pattern.size] at hn; omega
        have hv : ∀ P : Pattern k, P.rev.verts = P.verts.image Fin.rev := fun P => by
          simp only [Pattern.verts, Pattern.graph_rev, verts_rev]
        have hcc : ∀ P : Pattern k, P.rev.compCount = P.compCount := fun P => by
          simp only [Pattern.compCount, Pattern.graph_rev, compCount_rev]
        have hvu : ∀ P Q : Pattern k,
            P.rev.verts ∪ Q.rev.verts = (P.verts ∪ Q.verts).image Fin.rev := fun P Q => by
          rw [hv P, hv Q, Finset.image_union]
        have h1 : phi l'.rev = phi l' := ih l'.size hl'_sz l' rfl
        have h2 : phi r'.rev = phi r' := ih r'.size hr'_sz r' rfl
        have h3 : phi (r'.rev.away l'.rev.verts) = phi (r'.away l'.verts) := by
          rw [hv l', Pattern.away_rev]
          exact ih (r'.away l'.verts).size (by rw [Pattern.size_away]; exact hr'_sz) _ rfl
        have h4 : phi (l'.rev.away r'.rev.verts) = phi (l'.away r'.verts) := by
          rw [hv r', Pattern.away_rev]
          exact ih (l'.away r'.verts).size (by rw [Pattern.size_away]; exact hl'_sz) _ rfl
        have ha1 : (r.rev.away l'.rev.verts).compCount = (r.away l'.verts).compCount := by
          rw [hv l', Pattern.away_rev, hcc]
        have ha2 : (l.rev.away r'.rev.verts).compCount = (l.away r'.verts).compCount := by
          rw [hv r', Pattern.away_rev, hcc]
        have ha3 : ((l.rev.join r.rev).away (l'.rev.verts ∪ r.rev.verts)).compCount =
            ((l.join r).away (l'.verts ∪ r.verts)).compCount := by
          change ((Pattern.join l r).rev.away (l'.rev.verts ∪ r.rev.verts)).compCount = _
          rw [hvu l' r, Pattern.away_rev, hcc]
        have ha4 : ((l.rev.join r.rev).away (r'.rev.verts ∪ l.rev.verts)).compCount =
            ((l.join r).away (r'.verts ∪ l.verts)).compCount := by
          change ((Pattern.join l r).rev.away (r'.rev.verts ∪ l.rev.verts)).compCount = _
          rw [hvu r' l, Pattern.away_rev, hcc]
        have ha5 : ((l.rev.join r.rev).away (l'.rev.verts ∪ r'.rev.verts)).compCount =
            ((l.join r).away (l'.verts ∪ r'.verts)).compCount := by
          change ((Pattern.join l r).rev.away (l'.rev.verts ∪ r'.rev.verts)).compCount = _
          rw [hvu l' r', Pattern.away_rev, hcc]
        have ha6 : ((l.rev.join r.rev).away (r'.rev.verts ∪ l'.rev.verts)).compCount =
            ((l.join r).away (r'.verts ∪ l'.verts)).compCount := by
          change ((Pattern.join l r).rev.away (r'.rev.verts ∪ l'.rev.verts)).compCount = _
          rw [hvu r' l', Pattern.away_rev, hcc]
        have hccC : (l.rev.join r.rev).compCount = (l.join r).compCount := by
          change (Pattern.join l r).rev.compCount = _; exact hcc _
        rw [h1, h2, h3, h4, ha1, ha2, ha3, ha4, ha5, ha6, hccC]

/-- A connected pattern graph (`compCount = 1`) is a contiguous interval of edges `[a, a + |G|)`. -/
theorem connected_eq_interval {k : Nat} {G : PatternGraph k} (hc : G.compCount = 1) :
    ∃ a : Nat, a + G.card ≤ k ∧
      (∀ i : Fin k, i ∈ G ↔ a ≤ i.val ∧ i.val < a + G.card) ∧
      (∀ v : Fin (k + 1), v ∈ G.verts ↔ a ≤ v.val ∧ v.val ≤ a + G.card) := by
  have hc1 := hc
  rw [compCount_eq_card_leftEnds] at hc1
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc1
  have huL : u ∈ G.leftEnds := hu ▸ Finset.mem_singleton_self u
  have hne : G.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hc
    simp [PatternGraph.compCount, PatternGraph.verts, PatternGraph.rightEnds] at hc
  -- Every vertex in `G.verts` is `PathConnected` to `u`, hence `u.val ≤ v.val`.
  have hpc_all : ∀ v ∈ G.verts, PathConnected G u v := by
    intro v hv
    obtain ⟨u', hu'L, hu'P, _⟩ := exists_unique_leftEnd hv
    rw [hu, Finset.mem_singleton] at hu'L
    exact hu'L ▸ hu'P
  have hu_le : ∀ i ∈ G, u.val ≤ i.val := by
    intro i hi
    have hpc := hpc_all i.castSucc (mem_verts_iff.mpr ⟨i, hi, Or.inl rfl⟩)
    by_contra hlt
    have hlt' : i.val < u.val := by omega
    have hu_prev : ∃ j : Fin k, j ∈ G ∧ j.succ = u := by
      have hne_u : u.val ≠ 0 := by omega
      have hu_lt : u.val ≤ k := by have := u.isLt; omega
      let j : Fin k := ⟨u.val - 1, by omega⟩
      have hmin : min u.val i.castSucc.val ≤ j.val := by
        simp only [j, Fin.val_castSucc, Fin.val_mk]; omega
      have hmax : j.val < max u.val i.castSucc.val := by
        simp only [j, Fin.val_castSucc, Fin.val_mk]; omega
      refine ⟨j, hpc.2.2 j hmin hmax, ?_⟩
      ext; simp [j]; omega
    obtain ⟨j, hj, hju⟩ := hu_prev
    have hnotR := (Finset.mem_sdiff.mp huL).2
    exact hnotR (Finset.mem_image.mpr ⟨j, hj, hju⟩)
  -- `G` is convex in `Fin k` starting at `u.val`.
  have hconv : ∀ i : Fin k, i ∈ G → ∀ j : Fin k, u.val ≤ j.val → j.val ≤ i.val → j ∈ G := by
    intro i hi j hj1 hj2
    by_cases hji : j = i
    · exact hji ▸ hi
    · have hpc := hpc_all i.castSucc (mem_verts_iff.mpr ⟨i, hi, Or.inl rfl⟩)
      have hjlt : j.val < i.val := by
        have : j.val ≠ i.val := fun h => hji (Fin.ext h)
        omega
      exact hpc.2.2 j (by omega) (by simp; omega)
  let I : Finset (Fin k) := Finset.univ.filter (fun i => u.val ≤ i.val ∧ i.val < u.val + G.card)
  have hG_sub : ∀ i ∈ G, i.val < u.val + G.card := by
    intro i hi
    by_contra hge
    have hsub : (Finset.univ.filter (fun j : Fin k => u.val ≤ j.val ∧ j.val ≤ i.val)) ⊆ G := by
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      exact hconv i hi j hj'.1 hj'.2
    have hcard_le := Finset.card_le_card hsub
    have hcard_eq : (Finset.univ.filter (fun j : Fin k => u.val ≤ j.val ∧ j.val ≤ i.val)).card =
        i.val - u.val + 1 := by
      have hi_lt : i.val < k := i.isLt
      let f : Fin (i.val - u.val + 1) → Fin k := fun t => ⟨u.val + t.val, by omega⟩
      have hbij : (Finset.univ.filter (fun j : Fin k => u.val ≤ j.val ∧ j.val ≤ i.val)) =
          Finset.univ.image f := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro ⟨h1, h2⟩
          exact ⟨⟨j.val - u.val, by omega⟩, by ext; simp [f]; omega⟩
        · rintro ⟨t, rfl⟩; simp [f]; omega
      rw [hbij, Finset.card_image_of_injective _ (fun a b h => by
        have := congrArg Fin.val h; simp [f] at this; exact Fin.ext (by omega))]
      simp
    rw [hcard_eq] at hcard_le
    omega
  have hG_le_k : u.val + G.card ≤ k := by
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image G (fun i => i.val) hne
    have hum : u.val ≤ m.val := hu_le m hm
    have hm_lt : m.val < k := m.isLt
    have hsub : G ⊆ Finset.univ.filter (fun j : Fin k => u.val ≤ j.val ∧ j.val ≤ m.val) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_le j hj, hmax j hj⟩
    have hle := Finset.card_le_card hsub
    have hcard_eq : (Finset.univ.filter (fun j : Fin k => u.val ≤ j.val ∧ j.val ≤ m.val)).card =
        m.val - u.val + 1 := by
      let f : Fin (m.val - u.val + 1) → Fin k := fun t => ⟨u.val + t.val, by omega⟩
      have hbij : (Finset.univ.filter (fun j : Fin k => u.val ≤ j.val ∧ j.val ≤ m.val)) =
          Finset.univ.image f := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro ⟨h1, h2⟩
          exact ⟨⟨j.val - u.val, by omega⟩, by ext; simp [f]; omega⟩
        · rintro ⟨t, rfl⟩; simp [f]; omega
      rw [hbij, Finset.card_image_of_injective _ (fun a b h => by
        have := congrArg Fin.val h; simp [f] at this; exact Fin.ext (by omega))]
      simp
    rw [hcard_eq] at hle
    omega
  have hI_card : I.card = G.card := by
    let f : Fin G.card → Fin k := fun t => ⟨u.val + t.val, by omega⟩
    have hbij : I = Finset.univ.image f := by
      ext j
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨⟨j.val - u.val, by omega⟩, by ext; simp [f]; omega⟩
      · rintro ⟨t, rfl⟩; simp [f]
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => by
      have := congrArg Fin.val h; simp [f] at this; exact Fin.ext (by omega))]
    simp
  have hG_eq_I : G = I := Finset.eq_of_subset_of_card_le
    (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_le i hi, hG_sub i hi⟩)
    (by omega)
  have hG_mem : ∀ i : Fin k, i ∈ G ↔ u.val ≤ i.val ∧ i.val < u.val + G.card := by
    intro i
    have h1 : i ∈ G ↔ i ∈ I := by rw [hG_eq_I]
    rw [h1]
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨u.val, hG_le_k, hG_mem, fun v => ?_⟩
  rw [mem_verts_iff]
  constructor
  · rintro ⟨i, hi, rfl | rfl⟩
    · have hi' := (hG_mem i).mp hi; simp; omega
    · have hi' := (hG_mem i).mp hi; simp; omega
  · intro ⟨hv1, hv2⟩
    have hGpos : 0 < G.card := Finset.card_pos.mpr hne
    by_cases hlt : v.val < u.val + G.card
    · exact ⟨⟨v.val, by omega⟩, (hG_mem _).mpr ⟨hv1, hlt⟩, Or.inl (by ext; rfl)⟩
    · refine ⟨⟨v.val - 1, by omega⟩, (hG_mem _).mpr ⟨?_, ?_⟩, Or.inr (by ext; simp; omega)⟩
      · simp only [Fin.val_mk]; omega
      · simp only [Fin.val_mk]; omega

/-- Threshold-child finder: in any pattern `P` with `v ∈ P.verts` and `1 < T ≤ P.graph.card`,
there is a join sub-pattern `J ∈ P.subPatterns` whose children `B, sibB` (in either order)
satisfy `T ≤ J.graph.card`, `v ∈ B.verts`, and `B.graph.card < T`. -/
private theorem exists_threshold_child {k : Nat} (P : Pattern k) (v : Fin (k + 1)) (T : Nat)
    (hT : 1 < T) (hv : v ∈ P.verts) (hcard : T ≤ P.graph.card) :
    ∃ J B sibB : Pattern k, J ∈ P.subPatterns ∧
      (J = .join B sibB ∨ J = .join sibB B) ∧
      v ∈ B.verts ∧ B.graph.card < T ∧ T ≤ J.graph.card := by
  induction P with
  | empty => simp [Pattern.graph] at hcard; omega
  | edge i => simp [Pattern.graph] at hcard; omega
  | join l r ihl ihr =>
      have hv_lr : v ∈ l.verts ∨ v ∈ r.verts := by
        simpa [Pattern.verts, Pattern.graph, verts_union, Finset.mem_union] using hv
      rcases hv_lr with hvl | hvr
      · by_cases hl : l.graph.card < T
        · exact ⟨.join l r, l, r, Pattern.self_mem_subPatterns _, Or.inl rfl, hvl, hl, hcard⟩
        · obtain ⟨J, B, sibB, hJ, hord, hvB, hB, hJc⟩ := ihl hvl (by omega)
          exact ⟨J, B, sibB, Pattern.subPatterns_trans hJ (Pattern.left_mem_subPatterns l r),
            hord, hvB, hB, hJc⟩
      · by_cases hr : r.graph.card < T
        · exact ⟨.join l r, r, l, Pattern.self_mem_subPatterns _, Or.inr rfl, hvr, hr, hcard⟩
        · obtain ⟨J, B, sibB, hJ, hord, hvB, hB, hJc⟩ := ihr hvr (by omega)
          exact ⟨J, B, sibB, Pattern.subPatterns_trans hJ (Pattern.right_mem_subPatterns l r),
            hord, hvB, hB, hJc⟩

/-- Band sub-pattern finder: if `8 < L ≤ 4 * P.graph.card`, there is `D ∈ P.subPatterns`
with `L ≤ 8 * D.graph.card` and `4 * D.graph.card < L`. -/
private theorem exists_band_subPattern {k : Nat} (P : Pattern k) (L : Nat)
    (hL : 8 < L) (hcard : L ≤ 4 * P.graph.card) :
    ∃ D ∈ P.subPatterns, L ≤ 8 * D.graph.card ∧ 4 * D.graph.card < L := by
  induction P with
  | empty => simp [Pattern.graph] at hcard; omega
  | edge i => simp [Pattern.graph] at hcard; omega
  | join l r ihl ihr =>
      have hunion : (Pattern.join l r).graph.card ≤ l.graph.card + r.graph.card :=
        Finset.card_union_le l.graph r.graph
      by_cases hl : r.graph.card ≤ l.graph.card
      · have hge : L ≤ 8 * l.graph.card := by omega
        by_cases hlt : 4 * l.graph.card < L
        · exact ⟨l, Pattern.left_mem_subPatterns l r, hge, hlt⟩
        · obtain ⟨D, hD, h1, h2⟩ := ihl (by omega)
          exact ⟨D, Pattern.subPatterns_trans hD (Pattern.left_mem_subPatterns l r), h1, h2⟩
      · have hge : L ≤ 8 * r.graph.card := by omega
        by_cases hlt : 4 * r.graph.card < L
        · exact ⟨r, Pattern.right_mem_subPatterns l r, hge, hlt⟩
        · obtain ⟨D, hD, h1, h2⟩ := ihr (by omega)
          exact ⟨D, Pattern.subPatterns_trans hD (Pattern.right_mem_subPatterns l r), h1, h2⟩

/-- Least common ancestor of two sub-patterns with nonempty disjoint vertex sets. -/
private theorem exists_lca_of_disjoint_verts {k : Nat} (A P Q : Pattern k)
    (hP : P ∈ A.subPatterns) (hQ : Q ∈ A.subPatterns)
    (hPne : P.verts.Nonempty) (hQne : Q.verts.Nonempty)
    (hdisj : Disjoint P.verts Q.verts) :
    ∃ Yl Yr : Pattern k, Pattern.join Yl Yr ∈ A.subPatterns ∧
      ((P ∈ Yl.subPatterns ∧ Q ∈ Yr.subPatterns) ∨
       (P ∈ Yr.subPatterns ∧ Q ∈ Yl.subPatterns)) := by
  induction A with
  | empty =>
      simp only [Pattern.subPatterns, List.mem_singleton] at hP; subst hP
      simp [Pattern.verts, Pattern.graph, PatternGraph.verts] at hPne
  | edge i =>
      simp only [Pattern.subPatterns, List.mem_singleton] at hP hQ
      subst hP; subst hQ
      obtain ⟨v, hv⟩ := hPne
      exact absurd hv (Finset.disjoint_left.mp hdisj hv)
  | join l r ihl ihr =>
      have hPneA : P ≠ .join l r := by
        rintro rfl
        have hsub : Q.verts ⊆ (Pattern.join l r).verts :=
          verts_mono (Pattern.graph_subset_of_mem_subPatterns hQ)
        obtain ⟨v, hv⟩ := hQne
        exact Finset.disjoint_left.mp hdisj (hsub hv) hv
      have hQneA : Q ≠ .join l r := by
        rintro rfl
        have hsub : P.verts ⊆ (Pattern.join l r).verts :=
          verts_mono (Pattern.graph_subset_of_mem_subPatterns hP)
        obtain ⟨v, hv⟩ := hPne
        exact Finset.disjoint_left.mp hdisj hv (hsub hv)
      simp only [Pattern.subPatterns, List.mem_cons, List.mem_append, hPneA, hQneA,
        false_or] at hP hQ
      rcases hP with hPl | hPr <;> rcases hQ with hQl | hQr
      · obtain ⟨Yl, Yr, hY, hsep⟩ := ihl hPl hQl
        exact ⟨Yl, Yr, Pattern.subPatterns_trans hY (Pattern.left_mem_subPatterns l r), hsep⟩
      · exact ⟨l, r, Pattern.self_mem_subPatterns _, Or.inl ⟨hPl, hQr⟩⟩
      · exact ⟨l, r, Pattern.self_mem_subPatterns _, Or.inr ⟨hPr, hQl⟩⟩
      · obtain ⟨Yl, Yr, hY, hsep⟩ := ihr hPr hQr
        exact ⟨Yl, Yr, Pattern.subPatterns_trans hY (Pattern.right_mem_subPatterns l r), hsep⟩

/-- Helper for `logb 2`: for `L > 0` and `8 * x ≥ L`, `(1/6) * logb 2 x + 1/2 ≥ (1/6) * logb 2 L`. -/
private theorem sixth_logb2_ge_of_eight_mul {L x : Nat} (hL : 0 < L) (hx : L ≤ 8 * x) :
    (1 / 6 : ℝ) * Real.logb 2 (L : ℝ) ≤ (1 / 6 : ℝ) * Real.logb 2 (x : ℝ) + 1 / 2 := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hle : (L : ℝ) ≤ 8 * (x : ℝ) := by exact_mod_cast hx
  have hlog : Real.logb 2 (L : ℝ) ≤ Real.logb 2 (8 * (x : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num) hL_pos hle
  have h8 : Real.logb 2 (8 * (x : ℝ)) = 3 + Real.logb 2 (x : ℝ) := by
    rw [Real.logb_mul (by norm_num) (ne_of_gt hx_pos)]
    have h8eq : (8 : ℝ) = (2 : ℝ) ^ (3 : Nat) := by norm_num
    rw [h8eq, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    ring
  linarith

/-- Symmetric `phi_dag` bound when `J = .join X Y ∨ J = .join Y X` and `D ∈ Y.subPatterns`. -/
private theorem phi_dag_either {k : Nat} {J X Y D : Pattern k}
    (hord : J = .join X Y ∨ J = .join Y X) (hD : D ∈ Y.subPatterns) :
    phi D + ((X.away D.verts).compCount : ℝ) ≤ phi J := by
  rcases hord with rfl | rfl
  · have h := phi_dag_right X Y hD
    have hnn : (0 : ℝ) ≤ (((Pattern.join X Y).away (D.verts ∪ X.verts)).compCount : ℝ) := by
      positivity
    linarith
  · have h := phi_dag_left Y X hD
    have hnn : (0 : ℝ) ≤ (((Pattern.join Y X).away (D.verts ∪ X.verts)).compCount : ℝ) := by
      positivity
    linarith

/-- Cases 4 and 5 of Rossman Lemma 11.4 from the left endpoint `v_a` of connected `A`. -/
private theorem phi_case45_left {k : Nat} {A pB B sibB : Pattern k} {a L : Nat}
    (hL64 : 64 < L) (haL : a + L ≤ k)
    (hAedges : ∀ i : Fin k, i ∈ A.graph ↔ a ≤ i.val ∧ i.val < a + L)
    (hstar : ∀ A' ∈ A.subPatterns, L ≤ 8 * A'.graph.card → A'.compCount = 1)
    (hIH : ∀ A' ∈ A.subPatterns, A' ≠ A →
      (1 / 6 : ℝ) * Real.logb 2 (A'.longestPath : ℝ) + (A'.compCount : ℝ) ≤ phi A')
    (hpB_mem : pB ∈ A.subPatterns)
    (hpB_ord : pB = .join B sibB ∨ pB = .join sibB B)
    (hv0 : (⟨a, by omega⟩ : Fin (k + 1)) ∈ B.verts)
    (hB_lt : 8 * B.graph.card < L)
    (hpB_ge : L ≤ 2 * pB.graph.card) :
    (1 / 6 : ℝ) * Real.logb 2 (L : ℝ) + 1 ≤ phi A := by
  have hB_mem : B ∈ A.subPatterns := by
    rcases hpB_ord with rfl | rfl
    · exact Pattern.subPatterns_trans (Pattern.left_mem_subPatterns B sibB) hpB_mem
    · exact Pattern.subPatterns_trans (Pattern.right_mem_subPatterns sibB B) hpB_mem
  have hsibB_mem : sibB ∈ A.subPatterns := by
    rcases hpB_ord with rfl | rfl
    · exact Pattern.subPatterns_trans (Pattern.right_mem_subPatterns B sibB) hpB_mem
    · exact Pattern.subPatterns_trans (Pattern.left_mem_subPatterns sibB B) hpB_mem
  have hpB_union : pB.graph = B.graph ∪ sibB.graph := by
    rcases hpB_ord with rfl | rfl
    · rfl
    · exact Finset.union_comm _ _
  have hpB_sub : pB.graph ⊆ A.graph := Pattern.graph_subset_of_mem_subPatterns hpB_mem
  have hpB_conn : pB.compCount = 1 := hstar pB hpB_mem (by omega)
  obtain ⟨apB, hapB_le, hpB_edg, hpB_vrt⟩ := connected_eq_interval hpB_conn
  have hapB : apB = a := by
    have hv0_pB : (⟨a, by omega⟩ : Fin (k + 1)) ∈ pB.verts :=
      verts_mono (hpB_union ▸ Finset.subset_union_left) hv0
    have h1 := (hpB_vrt ⟨a, by omega⟩).mp hv0_pB
    have hge_a : ∀ i ∈ pB.graph, a ≤ i.val := fun i hi => ((hAedges i).mp (hpB_sub hi)).1
    have hapB_lt : apB < k := by omega
    have hmem : (⟨apB, hapB_lt⟩ : Fin k) ∈ pB.graph :=
      (hpB_edg ⟨apB, hapB_lt⟩).mpr ⟨le_refl _, by simp only [Fin.val_mk]; omega⟩
    have h2 := hge_a ⟨apB, hapB_lt⟩ hmem
    simp at h1 h2; omega
  rw [hapB] at hapB_le hpB_edg hpB_vrt
  -- Define `v_r`: rightmost vertex of the component of `v_a` in `B`.
  let v0 : Fin (k + 1) := ⟨a, by omega⟩
  let comp0 := B.verts.filter (fun w => PathConnected B.graph v0 w)
  have hcomp0_ne : comp0.Nonempty := ⟨v0, Finset.mem_filter.mpr ⟨hv0, pathConnected_refl hv0⟩⟩
  obtain ⟨vr, hvr_mem, hvr_max⟩ := Finset.exists_max_image comp0 (fun w => w.val) hcomp0_ne
  have hvr_B : vr ∈ B.verts := (Finset.mem_filter.mp hvr_mem).1
  have hvr_pc : PathConnected B.graph v0 vr := (Finset.mem_filter.mp hvr_mem).2
  have hvr_ge_a : a ≤ vr.val := by
    have := hvr_max v0 (Finset.mem_filter.mpr ⟨hv0, pathConnected_refl hv0⟩)
    simpa [v0] using this
  -- Every edge `[a, vr.val)` is in `B.graph`.
  have hB_left : ∀ i : Fin k, a ≤ i.val → i.val < vr.val → i ∈ B.graph := fun i h1 h2 =>
    hvr_pc.2.2 i (by simp [v0]; omega) (by simp [v0]; omega)
  -- `B` has at least one edge incident to `v0`, so `a < vr.val`.
  have ha_lt_vr : a < vr.val := by
    obtain ⟨e, heB, hev⟩ := mem_verts_iff.mp hv0
    have heA := (hAedges e).mp (hpB_sub (hpB_union ▸ Finset.mem_union_left _ heB))
    have he_eq : e.val = a := by
      rcases hev with h | h <;> (have := congrArg Fin.val h; simp [v0] at this; omega)
    have hnext_pc : PathConnected B.graph v0 e.succ := by
      have : v0 = e.castSucc := Fin.ext (by simp [v0, he_eq])
      rw [this]; exact pathConnected_edge heB
    have hnext_mem : e.succ ∈ comp0 :=
      Finset.mem_filter.mpr ⟨mem_verts_iff.mpr ⟨e, heB, Or.inr rfl⟩, hnext_pc⟩
    have := hvr_max e.succ hnext_mem
    simp [he_eq] at this; omega
  -- Define `v_t`: rightmost vertex of `sibB`.
  have hsibB_card : pB.graph.card - B.graph.card ≤ sibB.graph.card := by
    have := Finset.card_union_le B.graph sibB.graph; rw [← hpB_union] at this; omega
  have hsibB_ne : sibB.graph.Nonempty := Finset.card_pos.mp (by omega)
  have hsibB_vne : sibB.verts.Nonempty := by
    obtain ⟨e, he⟩ := hsibB_ne
    exact ⟨e.castSucc, mem_verts_iff.mpr ⟨e, he, Or.inl rfl⟩⟩
  obtain ⟨vt, hvt_sib, hvt_max⟩ := Finset.exists_max_image sibB.verts (fun w => w.val) hsibB_vne
  -- Key separation: `8 * (vt.val - vr.val) > 3 * L`.
  have htr_gap : 3 * L < 8 * (vt.val - vr.val) ∧ vr.val < vt.val := by
    have hB_left_card : vr.val - a ≤ B.graph.card := by
      let f : Fin (vr.val - a) → Fin k := fun j => ⟨a + j.val, by
        have := vr.isLt; have := (hpB_vrt vr).mp (verts_mono (hpB_union ▸ Finset.subset_union_left) hvr_B)
        omega⟩
      have hsub : Finset.univ.image f ⊆ B.graph := by
        intro e he
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
        exact hB_left _ (by simp [f]) (by simp [f]; omega)
      have := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (fun x y h => by
        have := congrArg Fin.val h; simp [f] at this; exact Fin.ext (by omega)),
        Finset.card_univ, Fintype.card_fin] at this
      exact this
    by_cases htm : a + pB.graph.card ≤ vt.val
    · constructor <;> omega
    · -- Every edge in `[vt.val, a + pB.graph.card)` is in `pB` and NOT in `sibB`, hence in `B`.
      have hB_right : ∀ i : Fin k, vt.val ≤ i.val → i.val < a + pB.graph.card → i ∈ B.graph := by
        intro i h1 h2
        have hipB : i ∈ pB.graph := (hpB_edg i).mpr ⟨by
          have := (hpB_vrt vt).mp (verts_mono (hpB_union ▸ Finset.subset_union_right) hvt_sib)
          omega, h2⟩
        rw [hpB_union, Finset.mem_union] at hipB
        rcases hipB with hiB | hisib
        · exact hiB
        · have hsucc_mem : i.succ ∈ sibB.verts := mem_verts_iff.mpr ⟨i, hisib, Or.inr rfl⟩
          have := hvt_max i.succ hsucc_mem
          simp at this; omega
      have hvt_ge_vr : vr.val ≤ vt.val := by
        by_contra hlt
        -- If `vt.val < vr.val`, every edge in `[a, a + pB.graph.card)` is in `B`, impossible!
        have hsub : pB.graph ⊆ B.graph := by
          intro i hi
          have hi' := (hpB_edg i).mp hi
          by_cases hlv : i.val < vr.val
          · exact hB_left i hi'.1 hlv
          · exact hB_right i (by omega) hi'.2
        have := Finset.card_le_card hsub
        omega
      -- Disjoint intervals `[a, vr.val)` and `[vt.val, a + pB.graph.card)` both sit in `B.graph`.
      let S1 := Finset.univ.filter (fun i : Fin k => a ≤ i.val ∧ i.val < vr.val)
      let S2 := Finset.univ.filter (fun i : Fin k => vt.val ≤ i.val ∧ i.val < a + pB.graph.card)
      have hS1_sub : S1 ⊆ B.graph := fun i hi =>
        hB_left i (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2
      have hS2_sub : S2 ⊆ B.graph := fun i hi =>
        hB_right i (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2
      have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun i h1 h2 => by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hcard_sum : S1.card + S2.card ≤ B.graph.card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card (Finset.union_subset hS1_sub hS2_sub)
      have hS1c : S1.card = vr.val - a := by
        let f : Fin (vr.val - a) → Fin k := fun j => ⟨a + j.val, by
          have := (hpB_vrt vr).mp (verts_mono (hpB_union ▸ Finset.subset_union_left) hvr_B); omega⟩
        have hbij : S1 = Finset.univ.image f := by
          ext i; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun ⟨h1, h2⟩ => ⟨⟨i.val - a, by omega⟩, Fin.ext (by simp [f]; omega)⟩,
            fun ⟨j, hj⟩ => by subst hj; simp [f]; omega⟩
        rw [hbij, Finset.card_image_of_injective _ (fun x y h => by
          have := congrArg Fin.val h; simp [f] at this; exact Fin.ext (by omega))]
        simp
      have hS2c : S2.card = a + pB.graph.card - vt.val := by
        let f : Fin (a + pB.graph.card - vt.val) → Fin k := fun j => ⟨vt.val + j.val, by omega⟩
        have hbij : S2 = Finset.univ.image f := by
          ext i; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun ⟨h1, h2⟩ => ⟨⟨i.val - vt.val, by omega⟩, Fin.ext (by simp [f]; omega)⟩,
            fun ⟨j, hj⟩ => by subst hj; simp [f]; omega⟩
        rw [hbij, Finset.card_image_of_injective _ (fun x y h => by
          have := congrArg Fin.val h; simp [f] at this; exact Fin.ext (by omega))]
        simp
      rw [hS1c, hS2c] at hcard_sum
      constructor <;> omega
  -- Helper: if `D ∈ sibB.subPatterns` has `L ≤ 8 * D.graph.card` and `vr ∉ D.verts`, then
  -- `(B.away D.verts).compCount ≥ 1`, yielding the goal via `(†)^{pB}_{D, B}`.
  have finish_via_B : ∀ D ∈ sibB.subPatterns, L ≤ 8 * D.graph.card → vr ∉ D.verts →
      (1 / 6 : ℝ) * Real.logb 2 (L : ℝ) + 1 ≤ phi A := by
    intro D hD_sib hD_ge hvr_not
    have hD_A : D ∈ A.subPatterns := Pattern.subPatterns_trans hD_sib hsibB_mem
    have hD_conn : D.compCount = 1 := hstar D hD_A hD_ge
    obtain ⟨aD, haD_le, hD_edg, hD_vrt⟩ := connected_eq_interval hD_conn
    -- `D.verts` is disjoint from `comp0`: if `w ∈ comp0 ∩ D.verts`, then `a ≤ w.val ≤ vr.val`,
    -- and since `vr ∉ D.verts`, `D` would lie in `[a, vr.val - 1]` of length `< L/8 ≤ D.card`.
    have hdisj_comp0 : ∀ w ∈ D.verts, ¬ PathConnected B.graph v0 w := by
      intro w hwD hpcw
      have hw_mem : w ∈ comp0 := Finset.mem_filter.mpr ⟨hpcw.2.1, hpcw⟩
      have hw_le : w.val ≤ vr.val := hvr_max w hw_mem
      have haD_lt : aD < k := by omega
      have haD_ge : a ≤ aD := by
        have he : (⟨aD, haD_lt⟩ : Fin k) ∈ D.graph :=
          (hD_edg ⟨aD, haD_lt⟩).mpr ⟨le_refl _, by simp only [Fin.val_mk]; omega⟩
        exact ((hAedges _).mp (Pattern.graph_subset_of_mem_subPatterns hD_A he)).1
      have hwD_b := (hD_vrt w).mp hwD
      have hvr_not_b := mt (hD_vrt vr).mpr hvr_not
      have hB_left_card : vr.val - a ≤ B.graph.card := by
        let f : Fin (vr.val - a) → Fin k := fun j => ⟨a + j.val, by
          have := (hpB_vrt vr).mp (verts_mono (hpB_union ▸ Finset.subset_union_left) hvr_B); omega⟩
        have hsub : Finset.univ.image f ⊆ B.graph := fun e he => by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
          exact hB_left _ (by simp [f]) (by simp [f]; omega)
        have := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ (fun x y h => by
          have := congrArg Fin.val h; simp [f] at this; exact Fin.ext (by omega)),
          Finset.card_univ, Fintype.card_fin] at this
        exact this
      omega
    have haway_ne : (B.away D.verts).graph.Nonempty := by
      have he0 : (⟨a, by omega⟩ : Fin k) ∈ B.graph := hB_left ⟨a, by omega⟩ (le_refl _) ha_lt_vr
      refine ⟨⟨a, by omega⟩, ?_⟩
      simp only [Pattern.graph_away, PatternGraph.away, PatternGraph.restrict, Finset.mem_filter]
      refine ⟨he0, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨hv0, fun w hwD hpc => hdisj_comp0 w hwD hpc⟩
      · refine Finset.mem_filter.mpr ⟨mem_verts_iff.mpr ⟨⟨a, by omega⟩, he0, Or.inr rfl⟩,
          fun w hwD hpc => hdisj_comp0 w hwD (pathConnected_trans (pathConnected_edge he0) hpc)⟩
    have hcc_away : 1 ≤ (B.away D.verts).compCount := compCount_pos_of_nonempty haway_ne
    have hD_ne_A : D ≠ A := by
      intro hEq
      have h1 := Pattern.size_le_of_mem_subPatterns hpB_mem
      have h2 := Pattern.size_le_of_mem_subPatterns hD_sib
      have h3 : sibB.size < pB.size := by
        rcases hpB_ord with rfl | rfl <;> (simp only [Pattern.size]; omega)
      rw [hEq] at h2; omega
    have h1 : phi pB ≤ phi A := phi_mono_subPattern hpB_mem
    have h2 : phi D + ((B.away D.verts).compCount : ℝ) ≤ phi pB := phi_dag_either hpB_ord hD_sib
    have h3 := hIH D hD_A hD_ne_A
    have hD_lp : D.longestPath = D.graph.card := longestPath_eq_card_of_compCount_one hD_conn
    rw [hD_lp, hD_conn] at h3
    have hlog := sixth_logb2_ge_of_eight_mul (by omega) hD_ge
    have hcc_r : (1 : ℝ) ≤ ((B.away D.verts).compCount : ℝ) := by exact_mod_cast hcc_away
    linarith
  -- Find `pC = {C, sibC} ∈ sibB.subPatterns` at `vt` with threshold `T = (L + 7) / 8`.
  let T : Nat := (L + 7) / 8
  have hT_gt1 : 1 < T := by dsimp only [T]; omega
  have hsibB_T : T ≤ sibB.graph.card := by dsimp only [T]; omega
  obtain ⟨pC, C, sibC, hpC_sib, hpC_ord, hvt_C, hC_ltT, hpC_geT⟩ :=
    exists_threshold_child sibB vt T hT_gt1 hvt_sib hsibB_T
  have hC_lt : 8 * C.graph.card < L := by dsimp only [T] at hC_ltT; omega
  have hpC_ge : L ≤ 8 * pC.graph.card := by dsimp only [T] at hpC_geT; omega
  have hpC_A : pC ∈ A.subPatterns := Pattern.subPatterns_trans hpC_sib hsibB_mem
  have hpC_conn : pC.compCount = 1 := hstar pC hpC_A hpC_ge
  obtain ⟨apC, _, _, hpC_vrt⟩ := connected_eq_interval hpC_conn
  -- Case 4: `8 * pC.graph.card < 3 * L`
  by_cases hcase4 : 8 * pC.graph.card < 3 * L
  · apply finish_via_B pC hpC_sib hpC_ge
    intro hvr_pC
    have h1 := (hpC_vrt vr).mp hvr_pC
    have hvt_pC : vt ∈ pC.verts := by
      have hsub : C.graph ⊆ pC.graph := by
        rcases hpC_ord with rfl | rfl
        · exact Finset.subset_union_left
        · exact Finset.subset_union_right
      exact verts_mono hsub hvt_C
    have h2 := (hpC_vrt vt).mp hvt_pC
    omega
  · -- Case 5: `3 * L ≤ 8 * pC.graph.card`
    have hpC_union : pC.graph = C.graph ∪ sibC.graph := by
      rcases hpC_ord with rfl | rfl
      · rfl
      · exact Finset.union_comm _ _
    have hsibC_sibB : sibC ∈ sibB.subPatterns := by
      rcases hpC_ord with rfl | rfl
      · exact Pattern.subPatterns_trans (Pattern.right_mem_subPatterns C sibC) hpC_sib
      · exact Pattern.subPatterns_trans (Pattern.left_mem_subPatterns sibC C) hpC_sib
    have hC_sub_sibB : C.graph ⊆ sibB.graph := by
      have hC_sib : C ∈ sibB.subPatterns := by
        rcases hpC_ord with rfl | rfl
        · exact Pattern.subPatterns_trans (Pattern.left_mem_subPatterns C sibC) hpC_sib
        · exact Pattern.subPatterns_trans (Pattern.right_mem_subPatterns sibC C) hpC_sib
      exact Pattern.graph_subset_of_mem_subPatterns hC_sib
    have hsibC_ge : L ≤ 4 * sibC.graph.card := by
      have := Finset.card_union_le C.graph sibC.graph
      rw [← hpC_union] at this
      omega
    -- Define `v_s`: leftmost vertex of the component of `v_t` in `C`.
    let compT := C.verts.filter (fun w => PathConnected C.graph vt w)
    have hcompT_ne : compT.Nonempty := ⟨vt, Finset.mem_filter.mpr ⟨hvt_C, pathConnected_refl hvt_C⟩⟩
    obtain ⟨vs, hvs_mem, hvs_min⟩ := Finset.exists_min_image compT (fun w => w.val) hcompT_ne
    have hvs_C : vs ∈ C.verts := (Finset.mem_filter.mp hvs_mem).1
    have hvs_pc : PathConnected C.graph vt vs := (Finset.mem_filter.mp hvs_mem).2
    have hvs_le_vt : vs.val ≤ vt.val := hvs_min vt (Finset.mem_filter.mpr ⟨hvt_C, pathConnected_refl hvt_C⟩)
    -- Every edge `[vs.val, vt.val)` is in `C.graph`, and `vs.val < vt.val`.
    have hC_seg : ∀ i : Fin k, vs.val ≤ i.val → i.val < vt.val → i ∈ C.graph := fun i h1 h2 =>
      (pathConnected_symm hvs_pc).2.2 i (by omega) (by omega)
    have hvs_lt_vt : vs.val < vt.val := by
      obtain ⟨e, heC, hev⟩ := mem_verts_iff.mp hvt_C
      have hle_vt : e.succ.val ≤ vt.val :=
        hvt_max e.succ (verts_mono hC_sub_sibB (mem_verts_iff.mpr ⟨e, heC, Or.inr rfl⟩))
      have he_eq : e.succ = vt := by
        rcases hev with h | h
        · have := congrArg Fin.val h; simp at this hle_vt; omega
        · exact h.symm
      have hprev_pc : PathConnected C.graph vt e.castSucc := by
        rw [← he_eq]; exact pathConnected_symm (pathConnected_edge heC)
      have hprev_mem : e.castSucc ∈ compT :=
        Finset.mem_filter.mpr ⟨mem_verts_iff.mpr ⟨e, heC, Or.inl rfl⟩, hprev_pc⟩
      have := hvs_min e.castSucc hprev_mem
      have h2 := congrArg Fin.val he_eq; simp at this h2; omega
    have hts_le_C : vt.val - vs.val ≤ C.graph.card := by
      let f : Fin (vt.val - vs.val) → Fin k := fun j => ⟨vs.val + j.val, by have := vt.isLt; omega⟩
      have hsub : Finset.univ.image f ⊆ C.graph := fun e he => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
        exact hC_seg _ (by simp [f]) (by simp [f]; omega)
      have := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (fun x y h => by
        have := congrArg Fin.val h; simp [f] at this; exact Fin.ext (by omega)),
        Finset.card_univ, Fintype.card_fin] at this
      exact this
    have hsr_gap : L < 4 * (vs.val - vr.val) ∧ vr.val < vs.val := by constructor <;> omega
    -- Find band sub-pattern `D ∈ sibC.subPatterns` with `L ≤ 8 * D.graph.card` and `4 * D.graph.card < L`.
    obtain ⟨D, hD_sibC, hD_ge, hD_lt⟩ := exists_band_subPattern sibC L (by omega) hsibC_ge
    have hD_sibB : D ∈ sibB.subPatterns := Pattern.subPatterns_trans hD_sibC hsibC_sibB
    have hD_A : D ∈ A.subPatterns := Pattern.subPatterns_trans hD_sibB hsibB_mem
    have hD_conn : D.compCount = 1 := hstar D hD_A hD_ge
    obtain ⟨aD, haD_le, _, hD_vrt⟩ := connected_eq_interval hD_conn
    by_cases hvr_not : vr ∉ D.verts
    · exact finish_via_B D hD_sibB hD_ge hvr_not
    · push Not at hvr_not
      -- Since `vr ∈ D.verts` and `D.card < L/4 < vs.val - vr.val`, we must have `vs ∉ D.verts`.
      have hvs_not : vs ∉ D.verts := by
        intro hvs_D
        have h1 := (hD_vrt vr).mp hvr_not
        have h2 := (hD_vrt vs).mp hvs_D
        omega
      -- Every vertex in `D.verts` has `w.val ≤ vt.val`, so `D` cannot fit inside `[vs.val + 1, vt.val]`
      -- (whose length is `< L/8 ≤ D.graph.card`); thus `D.verts` is disjoint from `compT`.
      have hdisj_compT : ∀ w ∈ D.verts, ¬ PathConnected C.graph vt w := by
        intro w hwD hpcw
        have hw_mem : w ∈ compT := Finset.mem_filter.mpr ⟨hpcw.2.1, hpcw⟩
        have hw_ge_vs : vs.val ≤ w.val := hvs_min w hw_mem
        have hD_sub_sibB : D.graph ⊆ sibB.graph := Pattern.graph_subset_of_mem_subPatterns hD_sibB
        have hD_max_vt : aD + D.graph.card ≤ vt.val := by
          have hv_end : (⟨aD + D.graph.card, by omega⟩ : Fin (k + 1)) ∈ D.verts :=
            (hD_vrt _).mpr ⟨by simp only [Fin.val_mk]; omega, le_refl _⟩
          have := hvt_max _ (verts_mono hD_sub_sibB hv_end)
          simpa using this
        have hwD_b := (hD_vrt w).mp hwD
        have hvs_not_b := mt (hD_vrt vs).mpr hvs_not
        omega
      have haway_ne : (C.away D.verts).graph.Nonempty := by
        let e0 : Fin k := ⟨vt.val - 1, by have := vt.isLt; omega⟩
        have he0 : e0 ∈ C.graph := hC_seg e0 (by simp only [e0, Fin.val_mk]; omega)
          (by simp only [e0, Fin.val_mk]; omega)
        refine ⟨e0, ?_⟩
        simp only [Pattern.graph_away, PatternGraph.away, PatternGraph.restrict, Finset.mem_filter]
        have he0_succ : e0.succ = vt := Fin.ext (by simp [e0]; omega)
        refine ⟨he0, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨mem_verts_iff.mpr ⟨e0, he0, Or.inl rfl⟩,
            fun w hwD hpc => hdisj_compT w hwD
              (pathConnected_trans (he0_succ ▸ pathConnected_symm (pathConnected_edge he0)) hpc)⟩
        · refine Finset.mem_filter.mpr ⟨he0_succ ▸ hvt_C,
            fun w hwD hpc => hdisj_compT w hwD (he0_succ ▸ hpc)⟩
      have hcc_away : 1 ≤ (C.away D.verts).compCount := compCount_pos_of_nonempty haway_ne
      have hD_ne_A : D ≠ A := by
        intro hEq
        have h1 := Pattern.size_le_of_mem_subPatterns hpC_A
        have h2 := Pattern.size_le_of_mem_subPatterns hD_sibC
        have h3 : sibC.size < pC.size := by
          rcases hpC_ord with rfl | rfl <;> (simp only [Pattern.size]; omega)
        rw [hEq] at h2; omega
      have h1 : phi pC ≤ phi A := phi_mono_subPattern hpC_A
      have h2 : phi D + ((C.away D.verts).compCount : ℝ) ≤ phi pC := phi_dag_either hpC_ord hD_sibC
      have h3 := hIH D hD_A hD_ne_A
      have hD_lp : D.longestPath = D.graph.card := longestPath_eq_card_of_compCount_one hD_conn
      rw [hD_lp, hD_conn] at h3
      have hlog := sixth_logb2_ge_of_eight_mul (by omega) hD_ge
      have hcc_r : (1 : ℝ) ≤ ((C.away D.verts).compCount : ℝ) := by exact_mod_cast hcc_away
      linarith

/-- Auxiliary real bound: `c - (1/6) * logb 2 c ≥ 3 / 2` for all real `c ≥ 2`. -/
private theorem real_sub_sixth_logb2_ge {c : ℝ} (hc : 2 ≤ c) :
    3 / 2 ≤ c - (1 / 6 : ℝ) * Real.logb 2 c := by
  have hc_pos : 0 < c := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    linarith
  have hlogc_le : Real.log c ≤ c - 1 := Real.log_le_sub_one_of_pos hc_pos
  have hlogc_nn : 0 ≤ Real.log c := Real.log_nonneg (by linarith)
  have hlogb_le : Real.logb 2 c ≤ 2 * (c - 1) := by
    rw [Real.logb, div_le_iff₀ hlog2_pos]
    nlinarith
  linarith

/-- **Potential lower bound (Rossman Lemma 11.4):**
For every pattern `A : Pattern k`, `(1 / 6) * log₂(ℓ(A)) + c(A) ≤ Φ(A)`. -/
theorem phi_ge_log_longestPath_add_compCount {k : Nat} (A : Pattern k) :
    (1 / 6 : ℝ) * Real.logb 2 (A.longestPath : ℝ) + (A.compCount : ℝ) ≤ phi A := by
  induction hm : A.graph.card + A.size using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    by_cases hne : A.graph.Nonempty
    · -- Case 1: `A` is disconnected (`2 ≤ A.compCount`).
      by_cases hdisc : 2 ≤ A.compCount
      · obtain ⟨S, hS, hScc, hSlp⟩ := exists_largest_comp hne
        have hcomp_split : A.compCount = (A.restrict S).compCount + (A.restrict Sᶜ).compCount := by
          simp only [Pattern.compCount, Pattern.graph_restrict]
          exact compCount_add_compl hS
        have hSc_cc_pos : 1 ≤ (A.restrict Sᶜ).compCount := by
          have h1 : (A.restrict S).compCount = 1 := by
            simp only [Pattern.compCount, Pattern.graph_restrict]; exact hScc
          omega
        have hSc_ne : (A.graph.restrict Sᶜ).Nonempty := by
          by_contra h
          have he : A.graph.restrict Sᶜ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
          have h0 : (A.restrict Sᶜ).compCount = 0 := by
            simp [Pattern.compCount, Pattern.graph_restrict, he, PatternGraph.compCount,
              PatternGraph.verts, PatternGraph.rightEnds]
          omega
        have hS_lt : (A.restrict S).graph.card < A.graph.card := by
          obtain ⟨e, he⟩ := hSc_ne
          have heA : e ∈ A.graph := restrict_subset A.graph Sᶜ he
          have henotS : e ∉ A.graph.restrict S := by
            intro hmem
            have h1 := (Finset.mem_filter.mp hmem).2.1
            have h2 := (Finset.mem_filter.mp he).2.1
            exact (Finset.mem_compl.mp h2) h1
          have hss : A.graph.restrict S ⊂ A.graph :=
            ⟨restrict_subset A.graph S, fun hsub => henotS (hsub heA)⟩
          simpa [Pattern.graph_restrict] using Finset.card_lt_card hss
        have hmeas : (A.restrict S).graph.card + (A.restrict S).size < n := by
          rw [Pattern.size_restrict]; omega
        have hih := ih _ hmeas (A.restrict S) rfl
        have hres := phi_ge_restrict_add_compl A hS
        have hlp_eq : (A.restrict S).longestPath = A.longestPath := by
          simp only [Pattern.longestPath, Pattern.graph_restrict]; exact hSlp
        rw [hlp_eq] at hih
        have hcc_r : (A.compCount : ℝ) =
            ((A.restrict S).compCount : ℝ) + ((A.restrict Sᶜ).compCount : ℝ) := by
          exact_mod_cast hcomp_split
        linarith
      · -- Now `A.compCount = 1`.
        have hcc1 : A.compCount = 1 := by
          have hpos : 0 < A.compCount := compCount_pos_of_nonempty hne
          omega
        have hlp_eq : A.longestPath = A.graph.card :=
          longestPath_eq_card_of_compCount_one hcc1
        set L : Nat := A.graph.card with hL_def
        rw [hlp_eq, hcc1, Nat.cast_one]
        -- Small `L ≤ 64`: since `2 ≤ phi A`, `(1/6) * log₂(L) + 1 ≤ 2 ≤ phi A`.
        by_cases hL64 : L ≤ 64
        · have h2 : 2 ≤ phi A := two_le_phi_of_nonempty hne
          have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (Finset.card_pos.mpr hne)
          have hlog : Real.logb 2 (L : ℝ) ≤ 6 := by
            calc Real.logb 2 (L : ℝ)
                ≤ Real.logb 2 (64 : ℝ) := Real.logb_le_logb_of_le (by norm_num) hL_pos (by exact_mod_cast hL64)
              _ = Real.logb 2 ((2 : ℝ) ^ (6 : Nat)) := by norm_num
              _ = 6 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
          linarith
        · push Not at hL64
          -- Helper IH for any proper sub-pattern `A' ∈ A.subPatterns` with `A' ≠ A`.
          have hIH_sub : ∀ A' ∈ A.subPatterns, A' ≠ A →
              (1 / 6 : ℝ) * Real.logb 2 (A'.longestPath : ℝ) + (A'.compCount : ℝ) ≤ phi A' := by
            intro A' hA' hneA
            have hcard_le : A'.graph.card ≤ A.graph.card :=
              Finset.card_le_card (Pattern.graph_subset_of_mem_subPatterns hA')
            have hsz_lt : A'.size < A.size := by
              cases A with
              | empty =>
                  simp only [Pattern.subPatterns, List.mem_singleton] at hA'
                  exact absurd hA' hneA
              | edge i =>
                  simp only [Pattern.subPatterns, List.mem_singleton] at hA'
                  exact absurd hA' hneA
              | join l r =>
                  simp only [Pattern.subPatterns, List.mem_cons, List.mem_append, hneA, false_or] at hA'
                  rcases hA' with hl | hr
                  · have := Pattern.size_le_of_mem_subPatterns hl; simp [Pattern.size]; omega
                  · have := Pattern.size_le_of_mem_subPatterns hr; simp [Pattern.size]; omega
            exact ih (A'.graph.card + A'.size) (by omega) A' rfl
          -- Case 2: there exists `A' ∈ A.subPatterns` with `8 * A'.graph.card ≥ L` and `2 ≤ A'.compCount`.
          by_cases hcase2 : ∃ A' ∈ A.subPatterns, L ≤ 8 * A'.graph.card ∧ 2 ≤ A'.compCount
          · obtain ⟨A', hA', hA'card, hA'cc⟩ := hcase2
            have hA'neA : A' ≠ A := by rintro rfl; omega
            have h1 : phi A' ≤ phi A := phi_mono_subPattern hA'
            have h2 := hIH_sub A' hA' hA'neA
            have hpig : A'.graph.card ≤ A'.compCount * A'.longestPath :=
              card_le_compCount_mul_longestPath A'.graph
            have hL_le : L ≤ 8 * A'.compCount * A'.longestPath := by
              have h8 : 8 * A'.graph.card ≤ 8 * (A'.compCount * A'.longestPath) :=
                Nat.mul_le_mul_left 8 hpig
              rw [← Nat.mul_assoc] at h8
              exact Nat.le_trans hA'card h8
            have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
            have hc_pos : (0 : ℝ) < (A'.compCount : ℝ) := by exact_mod_cast (show 0 < A'.compCount by omega)
            have hlp_pos : (0 : ℝ) < (A'.longestPath : ℝ) := by
              have : 0 < A'.longestPath := by
                by_contra h0; have : A'.longestPath = 0 := by omega
                rw [this, Nat.mul_zero] at hL_le; omega
              exact_mod_cast this
            have hlog_le : Real.logb 2 (L : ℝ) ≤
                3 + Real.logb 2 (A'.compCount : ℝ) + Real.logb 2 (A'.longestPath : ℝ) := by
              have hle_r : (L : ℝ) ≤ (8 : ℝ) * (A'.compCount : ℝ) * (A'.longestPath : ℝ) := by
                exact_mod_cast hL_le
              calc Real.logb 2 (L : ℝ)
                  ≤ Real.logb 2 ((8 : ℝ) * (A'.compCount : ℝ) * (A'.longestPath : ℝ)) :=
                    Real.logb_le_logb_of_le (by norm_num) hL_pos hle_r
                _ = Real.logb 2 ((8 : ℝ) * (A'.compCount : ℝ)) + Real.logb 2 (A'.longestPath : ℝ) :=
                    Real.logb_mul (by positivity) (ne_of_gt hlp_pos)
                _ = Real.logb 2 (8 : ℝ) + Real.logb 2 (A'.compCount : ℝ) +
                      Real.logb 2 (A'.longestPath : ℝ) := by
                    rw [Real.logb_mul (by norm_num) (ne_of_gt hc_pos)]
                _ = 3 + Real.logb 2 (A'.compCount : ℝ) + Real.logb 2 (A'.longestPath : ℝ) := by
                    have h8eq : (8 : ℝ) = (2 : ℝ) ^ (3 : Nat) := by norm_num
                    rw [h8eq, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring
            have hcb := real_sub_sixth_logb2_ge (c := (A'.compCount : ℝ)) (by exact_mod_cast hA'cc)
            linarith
          · push Not at hcase2
            have hstar : ∀ A' ∈ A.subPatterns, L ≤ 8 * A'.graph.card → A'.compCount = 1 := by
              intro A' hA' hcard
              have hlt := hcase2 A' hA' hcard
              have hne' : A'.graph.Nonempty := Finset.card_pos.mp (by omega)
              have hpos : 0 < A'.compCount := compCount_pos_of_nonempty hne'
              omega
            -- `A.graph` is a contiguous interval `[a, a + L)`.
            obtain ⟨a, haL, hAedges, hAverts⟩ := connected_eq_interval hcc1
            rw [← hL_def] at haL hAedges hAverts
            let T : Nat := (L + 7) / 8
            have hT_gt1 : 1 < T := by dsimp only [T]; omega
            have hA_geT : T ≤ A.graph.card := by dsimp only [T]; omega
            let vL : Fin (k + 1) := ⟨a, by omega⟩
            let vR : Fin (k + 1) := ⟨a + L, by omega⟩
            have hvL_mem : vL ∈ A.verts :=
              (hAverts vL).mpr ⟨le_refl _, by simp only [vL, Fin.val_mk]; omega⟩
            have hvR_mem : vR ∈ A.verts :=
              (hAverts vR).mpr ⟨by simp only [vR, Fin.val_mk]; omega, le_refl _⟩
            obtain ⟨pB, B, sibB, hpB_mem, hpB_ord, hvL_B, hB_ltT, hpB_geT⟩ :=
              exists_threshold_child A vL T hT_gt1 hvL_mem hA_geT
            obtain ⟨pZ, Z, sibZ, hpZ_mem, hpZ_ord, hvR_Z, hZ_ltT, hpZ_geT⟩ :=
              exists_threshold_child A vR T hT_gt1 hvR_mem hA_geT
            have hB_lt : 8 * B.graph.card < L := by dsimp only [T] at hB_ltT; omega
            have hpB_ge : L ≤ 8 * pB.graph.card := by dsimp only [T] at hpB_geT; omega
            have hZ_lt : 8 * Z.graph.card < L := by dsimp only [T] at hZ_ltT; omega
            have hpZ_ge : L ≤ 8 * pZ.graph.card := by dsimp only [T] at hpZ_geT; omega
            -- Case 3: both `pB` and `pZ` have `< L / 2` edges (`(‡)` tight case).
            by_cases hcase3 : 2 * pB.graph.card < L ∧ 2 * pZ.graph.card < L
            · have hpB_conn : pB.compCount = 1 := hstar pB hpB_mem hpB_ge
              have hpZ_conn : pZ.compCount = 1 := hstar pZ hpZ_mem hpZ_ge
              obtain ⟨aB, haB_le, hpB_edg, hpB_vrt⟩ := connected_eq_interval hpB_conn
              obtain ⟨aZ, haZ_le, hpZ_edg, hpZ_vrt⟩ := connected_eq_interval hpZ_conn
              have hvL_pB : vL ∈ pB.verts := by
                have hsub : B.graph ⊆ pB.graph := by
                  rcases hpB_ord with rfl | rfl
                  · exact Finset.subset_union_left
                  · exact Finset.subset_union_right
                exact verts_mono hsub hvL_B
              have hvR_pZ : vR ∈ pZ.verts := by
                have hsub : Z.graph ⊆ pZ.graph := by
                  rcases hpZ_ord with rfl | rfl
                  · exact Finset.subset_union_left
                  · exact Finset.subset_union_right
                exact verts_mono hsub hvR_Z
              have haB_eq : aB = a := by
                have h1 := (hpB_vrt vL).mp hvL_pB
                have haB_lt : aB < k := by omega
                have h2 : a ≤ aB := by
                  have he : (⟨aB, haB_lt⟩ : Fin k) ∈ pB.graph :=
                    (hpB_edg ⟨aB, haB_lt⟩).mpr ⟨le_refl _, by simp only [Fin.val_mk]; omega⟩
                  exact ((hAedges _).mp (Pattern.graph_subset_of_mem_subPatterns hpB_mem he)).1
                simp [vL] at h1; omega
              have haZ_eq : aZ + pZ.graph.card = a + L := by
                have h1 := (hpZ_vrt vR).mp hvR_pZ
                have h2 : aZ + pZ.graph.card ≤ a + L := by
                  have he_lt : aZ + pZ.graph.card - 1 < k := by omega
                  have he : (⟨aZ + pZ.graph.card - 1, he_lt⟩ : Fin k) ∈ pZ.graph :=
                    (hpZ_edg ⟨aZ + pZ.graph.card - 1, he_lt⟩).mpr
                      ⟨by simp only [Fin.val_mk]; omega, by simp only [Fin.val_mk]; omega⟩
                  have := ((hAedges _).mp (Pattern.graph_subset_of_mem_subPatterns hpZ_mem he)).2
                  simp at this; omega
                simp [vR] at h1; omega
              have hdisj : Disjoint pB.verts pZ.verts := Finset.disjoint_left.mpr fun w h1 h2 => by
                have hb1 := (hpB_vrt w).mp h1
                have hb2 := (hpZ_vrt w).mp h2
                omega
              obtain ⟨Yl, Yr, hY_mem, hY_sep⟩ := exists_lca_of_disjoint_verts A pB pZ
                hpB_mem hpZ_mem ⟨vL, hvL_pB⟩ ⟨vR, hvR_pZ⟩ hdisj
              have hpB_neA : pB ≠ A := by rintro rfl; omega
              have hpZ_neA : pZ ≠ A := by rintro rfl; omega
              have hihB := hIH_sub pB hpB_mem hpB_neA
              have hihZ := hIH_sub pZ hpZ_mem hpZ_neA
              simp only [Pattern.longestPath, longestPath_eq_card_of_compCount_one hpB_conn,
                hpB_conn, Nat.cast_one] at hihB
              simp only [Pattern.longestPath, longestPath_eq_card_of_compCount_one hpZ_conn,
                hpZ_conn, Nat.cast_one] at hihZ
              have hlogB := sixth_logb2_ge_of_eight_mul (by omega) hpB_ge
              have hlogZ := sixth_logb2_ge_of_eight_mul (by omega) hpZ_ge
              have hY_ne : (Pattern.join Yl Yr).graph.Nonempty := by
                have hsub : pB.graph ⊆ (Pattern.join Yl Yr).graph := by
                  rcases hY_sep with ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact (Pattern.graph_subset_of_mem_subPatterns h1).trans Finset.subset_union_left
                  · exact (Pattern.graph_subset_of_mem_subPatterns h1).trans Finset.subset_union_right
                exact (Finset.card_pos.mp (by omega : 0 < pB.graph.card)).mono hsub
              have hY_cc : (1 : ℝ) ≤ ((Pattern.join Yl Yr).compCount : ℝ) := by
                exact_mod_cast compCount_pos_of_nonempty hY_ne
              have hY_le : phi (.join Yl Yr) ≤ phi A := phi_mono_subPattern hY_mem
              have hZ_away : pZ.away pB.verts = pZ := by
                unfold Pattern.away
                apply Pattern.restrict_eq_self_of_verts_subset
                intro u hu
                exact Finset.mem_filter.mpr ⟨hu, fun w hw hpc =>
                  Finset.disjoint_left.mp hdisj hw hpc.2.1⟩
              rcases hY_sep with ⟨hBl, hZr⟩ | ⟨hBr, hZl⟩
              · have hdd := phi_ddag_left Yl Yr hBl hZr
                rw [hZ_away] at hdd
                have hnn : (0 : ℝ) ≤
                    (((Pattern.join Yl Yr).away (pB.verts ∪ pZ.verts)).compCount : ℝ) := by positivity
                linarith
              · have hdd := phi_ddag_right Yl Yr hZl hBr
                rw [hZ_away] at hdd
                have hnn : (0 : ℝ) ≤
                    (((Pattern.join Yl Yr).away (pB.verts ∪ pZ.verts)).compCount : ℝ) := by positivity
                linarith
            · -- Either `2 * pB.graph.card ≥ L` (left) or `2 * pZ.graph.card ≥ L` (right via `Pattern.rev`).
              by_cases hleft : L ≤ 2 * pB.graph.card
              · exact phi_case45_left hL64 haL hAedges hstar hIH_sub
                  hpB_mem hpB_ord hvL_B hB_lt hleft
              · have hright : L ≤ 2 * pZ.graph.card := by omega
                rw [← phi_rev A]
                have hArev_edges : ∀ i : Fin k, i ∈ A.rev.graph ↔
                    (k - (a + L)) ≤ i.val ∧ i.val < (k - (a + L)) + L := by
                  intro i
                  simp only [Pattern.graph_rev, revGraph, Finset.mem_image]
                  constructor
                  · rintro ⟨j, hj, rfl⟩
                    have := (hAedges j).mp hj; simp [Fin.rev]; omega
                  · intro ⟨h1, h2⟩
                    refine ⟨i.rev, (hAedges i.rev).mpr ?_, Fin.rev_rev i⟩
                    simp [Fin.rev]
                    omega
                have hstar_rev : ∀ A' ∈ A.rev.subPatterns, L ≤ 8 * A'.graph.card → A'.compCount = 1 := by
                  intro A' hA' hcard
                  rw [Pattern.subPatterns_rev] at hA'
                  obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hA'
                  simp only [Pattern.compCount, Pattern.graph_rev, compCount_rev, card_rev] at hcard ⊢
                  exact hstar Q hQ hcard
                have hIH_rev : ∀ A' ∈ A.rev.subPatterns, A' ≠ A.rev →
                    (1 / 6 : ℝ) * Real.logb 2 (A'.longestPath : ℝ) + (A'.compCount : ℝ) ≤ phi A' := by
                  intro A' hA' hneR
                  rw [Pattern.subPatterns_rev] at hA'
                  obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hA'
                  have hQneA : Q ≠ A := fun h => hneR (h ▸ rfl)
                  have hcard_le : Q.rev.graph.card ≤ A.graph.card := by
                    simp only [Pattern.graph_rev, card_rev]
                    exact Finset.card_le_card (Pattern.graph_subset_of_mem_subPatterns hQ)
                  have hsz_lt : Q.rev.size < A.size := by
                    rw [Pattern.size_rev]
                    cases A with
                    | empty => simp only [Pattern.subPatterns, List.mem_singleton] at hQ; exact absurd hQ hQneA
                    | edge _ => simp only [Pattern.subPatterns, List.mem_singleton] at hQ; exact absurd hQ hQneA
                    | join l r =>
                        simp only [Pattern.subPatterns, List.mem_cons, List.mem_append, hQneA, false_or] at hQ
                        rcases hQ with hl | hr
                        · have := Pattern.size_le_of_mem_subPatterns hl; simp [Pattern.size]; omega
                        · have := Pattern.size_le_of_mem_subPatterns hr; simp [Pattern.size]; omega
                  exact ih (Q.rev.graph.card + Q.rev.size) (by omega) Q.rev rfl
                have hpZ_rev_mem : pZ.rev ∈ A.rev.subPatterns :=
                  Pattern.subPatterns_rev A ▸ List.mem_map_of_mem hpZ_mem
                have hpZ_rev_ord : pZ.rev = .join Z.rev sibZ.rev ∨ pZ.rev = .join sibZ.rev Z.rev := by
                  rcases hpZ_ord with h | h
                  · exact Or.inl (by rw [h]; rfl)
                  · exact Or.inr (by rw [h]; rfl)
                have hv0_Zrev : (⟨k - (a + L), by omega⟩ : Fin (k + 1)) ∈ Z.rev.verts := by
                  have hv_eq : (⟨k - (a + L), by omega⟩ : Fin (k + 1)) = vR.rev := by
                    ext; simp [vR, Fin.rev]
                  rw [hv_eq, Pattern.verts, Pattern.graph_rev, verts_rev]
                  exact Finset.mem_image_of_mem _ hvR_Z
                have hZ_rev_lt : 8 * Z.rev.graph.card < L := by
                  simp only [Pattern.graph_rev, card_rev]; exact hZ_lt
                have hpZ_rev_ge : L ≤ 2 * pZ.rev.graph.card := by
                  simp only [Pattern.graph_rev, card_rev]; exact hright
                exact phi_case45_left hL64 (by omega) hArev_edges hstar_rev hIH_rev
                  hpZ_rev_mem hpZ_rev_ord hv0_Zrev hZ_rev_lt hpZ_rev_ge
    · have hemp : A.graph = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hlp0 : A.longestPath = 0 := by
        simp [Pattern.longestPath, hemp, PatternGraph.longestPath, PatternGraph.leftEnds,
          PatternGraph.verts]
      have hcc0 : A.compCount = 0 := by
        simp [Pattern.compCount, hemp, PatternGraph.compCount, PatternGraph.verts,
          PatternGraph.rightEnds]
      rw [hlp0, hcc0]
      simp [phi_nonneg A]

/-- **Rossman's Pathset Complexity Lower Bound (STOC 2014 / SICOMP 2018 Theorem 5.4):**
For `1 ≤ k`, `1 ≤ W`, `1 ≤ m ≤ W`, and any pathset `A : CylPathset k W`:
`m ^ ((1 / 6) * log₂ k + 1) * δ(A) ≤ 2 ^ (4 * 2 ^ k) * χ_{P_k}(A)`. -/
theorem chiStar_full_lb {k W : Nat} (hk : 1 ≤ k) (hW : 1 ≤ W) {m : ℚ}
    (hm1 : 1 ≤ m) (hmW : m ≤ W) (A : CylPathset k W) :
    (m : ℝ) ^ ((1 / 6 : ℝ) * Real.logb 2 (k : ℝ) + 1) * (density A : ℝ) ≤
      ((2 ^ (4 * 2 ^ k) : Nat) : ℝ) * (chiStar m (PatternGraph.full k) A : ℝ) := by
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  obtain ⟨α, hα_mem, A', _, hpcost_le, hden_le⟩ :=
    exists_strict_pattern_pcost_le hW hm1 hmW (PatternGraph.full k) A
  have hα_graph : α.graph = PatternGraph.full k :=
    graph_eq_of_mem_strictPatterns (PatternGraph.full k) α hα_mem
  have hphi_lb : (1 / 6 : ℝ) * Real.logb 2 (k : ℝ) + 1 ≤ phi α := by
    have h := phi_ge_log_longestPath_add_compCount α
    have hlp : α.longestPath = k := by
      simp only [Pattern.longestPath, hα_graph]; exact longestPath_full hk
    have hcc : α.compCount = 1 := by
      simp only [Pattern.compCount, hα_graph]; exact compCount_full hk
    rw [hlp, hcc] at h
    simpa using h
  have hrpow_le : (m : ℝ) ^ ((1 / 6 : ℝ) * Real.logb 2 (k : ℝ) + 1) ≤ (m : ℝ) ^ phi α :=
    Real.rpow_le_rpow_of_exponent_le hm_ge1 hphi_lb
  have hpcost_r := pcost_ge_rpow_phi_mul_density hW hm1 hmW α A'
  have hcard_le : (strictPatterns (PatternGraph.full k)).card ≤ 2 ^ (4 * 2 ^ k) := by
    have h := card_strictPatterns_le_two_pow (PatternGraph.full k)
    have hc : (PatternGraph.full k).card = k := by simp [PatternGraph.full]
    rwa [hc] at h
  have hden_r : (density A : ℝ) ≤ ((2 ^ (4 * 2 ^ k) : Nat) : ℝ) * (density A' : ℝ) := by
    have h1 : (density A : ℝ) ≤ ((strictPatterns (PatternGraph.full k)).card : ℝ) * (density A' : ℝ) := by
      exact_mod_cast hden_le
    have h2 : ((strictPatterns (PatternGraph.full k)).card : ℝ) ≤ ((2 ^ (4 * 2 ^ k) : Nat) : ℝ) := by
      exact_mod_cast hcard_le
    have hnn : (0 : ℝ) ≤ (density A' : ℝ) := by exact_mod_cast density_nonneg A'
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 hnn)
  have hpcost_chi : (pcost m α A' : ℝ) ≤ (chiStar m (PatternGraph.full k) A : ℝ) := by
    exact_mod_cast hpcost_le
  have hpow_nn : 0 ≤ (m : ℝ) ^ ((1 / 6 : ℝ) * Real.logb 2 (k : ℝ) + 1) :=
    Real.rpow_nonneg hm_pos.le _
  have h2pow_nn : (0 : ℝ) ≤ ((2 ^ (4 * 2 ^ k) : Nat) : ℝ) := by positivity
  calc (m : ℝ) ^ ((1 / 6 : ℝ) * Real.logb 2 (k : ℝ) + 1) * (density A : ℝ)
      ≤ (m : ℝ) ^ ((1 / 6 : ℝ) * Real.logb 2 (k : ℝ) + 1) *
          (((2 ^ (4 * 2 ^ k) : Nat) : ℝ) * (density A' : ℝ)) :=
        mul_le_mul_of_nonneg_left hden_r hpow_nn
    _ = ((2 ^ (4 * 2 ^ k) : Nat) : ℝ) *
          ((m : ℝ) ^ ((1 / 6 : ℝ) * Real.logb 2 (k : ℝ) + 1) * (density A' : ℝ)) := by ring
    _ ≤ ((2 ^ (4 * 2 ^ k) : Nat) : ℝ) * ((m : ℝ) ^ phi α * (density A' : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hrpow_le (by exact_mod_cast density_nonneg A')) h2pow_nn
    _ ≤ ((2 ^ (4 * 2 ^ k) : Nat) : ℝ) * (pcost m α A' : ℝ) :=
        mul_le_mul_of_nonneg_left hpcost_r h2pow_nn
    _ ≤ ((2 ^ (4 * 2 ^ k) : Nat) : ℝ) * (chiStar m (PatternGraph.full k) A : ℝ) :=
        mul_le_mul_of_nonneg_left hpcost_chi h2pow_nn

/-! ## Section 4: Concrete `L = 3, W = 2` 10-Leaf Savitch Formula Witness -/

open PNP.MonotoneKWAndRazborovBarrier (MonoFormula)
open PNP.SemiMonotoneKRWComposition (monoLeafSize)
open PNP.TreeCPDensityCore (XDom YDom)
open PNP.STConnMonotoneKWGameCore
open PNP.RossmanPathsetFormulaMeasureCore

/-- Explicit `10`-leaf Savitch monotone formula on `N = 6` vertices (`L = 3, W = 2`):
`⋁_{u ∈ {1, 2}} (e(0, u) ∧ ⋁_{v ∈ {3, 4}} (e(u, v) ∧ e(v, 5)))`. -/
def savitchL3W2 : MonoFormula (6 * 6) :=
  .or
    (.and (.var (stEdgeIdx 6 ⟨0, by decide⟩ ⟨1, by decide⟩))
      (.or
        (.and (.var (stEdgeIdx 6 ⟨1, by decide⟩ ⟨3, by decide⟩))
              (.var (stEdgeIdx 6 ⟨3, by decide⟩ ⟨5, by decide⟩)))
        (.and (.var (stEdgeIdx 6 ⟨1, by decide⟩ ⟨4, by decide⟩))
              (.var (stEdgeIdx 6 ⟨4, by decide⟩ ⟨5, by decide⟩)))))
    (.and (.var (stEdgeIdx 6 ⟨0, by decide⟩ ⟨2, by decide⟩))
      (.or
        (.and (.var (stEdgeIdx 6 ⟨2, by decide⟩ ⟨3, by decide⟩))
              (.var (stEdgeIdx 6 ⟨3, by decide⟩ ⟨5, by decide⟩)))
        (.and (.var (stEdgeIdx 6 ⟨2, by decide⟩ ⟨4, by decide⟩))
              (.var (stEdgeIdx 6 ⟨4, by decide⟩ ⟨5, by decide⟩)))))

/-- Exact leaf count of `savitchL3W2` is `10`. -/
theorem savitchL3W2_leafSize : monoLeafSize savitchL3W2 = 10 := by
  decide

/-- Exact domain sizes for `L = 3, W = 2`: `4` layered paths (`XDom 2 2`) and `16` cuts (`YDom 2 2`). -/
theorem l3w2_domain_cards :
    Fintype.card (XDom 2 2) = 4 ∧ Fintype.card (YDom 2 2) = 16 := by
  constructor
  · simp [XDom]
  · simp [YDom]

/-- `savitchL3W2` separates all `4` paths of `L = 3, W = 2` from all `16` cuts, certifying
`pathCutComplexity ≤ 10`. -/
theorem savitchL3W2_separates :
    Separates (L := 3) (W := 2) (N := 6) (by decide : layeredNumVerts 3 2 ≤ 6)
      savitchL3W2 Set.univ Set.univ := by
  constructor
  · intro x _
    have h0 := (x ⟨0, by decide⟩).isLt
    have h1 := (x ⟨1, by decide⟩).isLt
    have hx0 : x ⟨0, by decide⟩ = ⟨0, by decide⟩ ∨ x ⟨0, by decide⟩ = ⟨1, by decide⟩ := by
      cases h : x ⟨0, by decide⟩ with | mk v hv => interval_cases v <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hx1 : x ⟨1, by decide⟩ = ⟨0, by decide⟩ ∨ x ⟨1, by decide⟩ = ⟨1, by decide⟩ := by
      cases h : x ⟨1, by decide⟩ with | mk v hv => interval_cases v <;> [exact Or.inl rfl; exact Or.inr rfl]
    -- Helper: each of the 3 path edges evaluates to `true` under `pathToGeneralAssign`.
    have hedge : ∀ i : Fin 3,
        pathToGeneralAssign (L := 3) (W := 2) (N := 6) (by decide) x
          (stEdgeIdx 6 (pathVert (L := 3) (W := 2) (N := 6) (by decide) x i.val)
            (pathVert (L := 3) (W := 2) (N := 6) (by decide) x (i.val + 1))) = true := fun i =>
      List.any_eq_true.mpr ⟨i, List.mem_finRange i, decide_eq_true rfl⟩
    have hv0 : pathVert (L := 3) (W := 2) (N := 6) (by decide) x 0 = ⟨0, by decide⟩ := rfl
    have hv3 : pathVert (L := 3) (W := 2) (N := 6) (by decide) x 3 = ⟨5, by decide⟩ := rfl
    have hv1 : pathVert (L := 3) (W := 2) (N := 6) (by decide) x 1 =
        ⟨1 + (x ⟨0, by decide⟩).val, by omega⟩ := rfl
    have hv2 : pathVert (L := 3) (W := 2) (N := 6) (by decide) x 2 =
        ⟨3 + (x ⟨1, by decide⟩).val, by omega⟩ := rfl
    rcases hx0 with hx0 | hx0 <;> rcases hx1 with hx1 | hx1
    · have e0 := hedge ⟨0, by decide⟩; have e1 := hedge ⟨1, by decide⟩; have e2 := hedge ⟨2, by decide⟩
      simp only [hv0, hv1, hv2, hv3, hx0, hx1] at e0 e1 e2
      simp only [savitchL3W2, MonoFormula.eval, e0, e1, e2, Bool.and_true, Bool.true_or]
    · have e0 := hedge ⟨0, by decide⟩; have e1 := hedge ⟨1, by decide⟩; have e2 := hedge ⟨2, by decide⟩
      simp only [hv0, hv1, hv2, hv3, hx0, hx1] at e0 e1 e2
      simp only [savitchL3W2, MonoFormula.eval, e0, e1, e2, Bool.and_true, Bool.or_true, Bool.true_or]
    · have e0 := hedge ⟨0, by decide⟩; have e1 := hedge ⟨1, by decide⟩; have e2 := hedge ⟨2, by decide⟩
      simp only [hv0, hv1, hv2, hv3, hx0, hx1] at e0 e1 e2
      simp only [savitchL3W2, MonoFormula.eval, e0, e1, e2, Bool.and_true, Bool.true_or, Bool.or_true]
    · have e0 := hedge ⟨0, by decide⟩; have e1 := hedge ⟨1, by decide⟩; have e2 := hedge ⟨2, by decide⟩
      simp only [hv0, hv1, hv2, hv3, hx0, hx1] at e0 e1 e2
      simp only [savitchL3W2, MonoFormula.eval, e0, e1, e2, Bool.and_true, Bool.or_true]
  · intro y _
    have hcut : ∀ u v : Fin 6,
        cutToDirGeneralAssign (L := 3) (W := 2) (N := 6) (by decide) y (stEdgeIdx 6 u v) =
          !(vertColor (L := 3) (W := 2) (N := 6) (by decide) y u == false &&
            vertColor (L := 3) (W := 2) (N := 6) (by decide) y v == true) := fun u v => by
      simp only [cutToDirGeneralAssign, stEdgeSrc_stEdgeIdx (by decide : 0 < 6),
        stEdgeDst_stEdgeIdx (by decide : 0 < 6)]
      cases vertColor (L := 3) (W := 2) (N := 6) (by decide) y u <;>
      cases vertColor (L := 3) (W := 2) (N := 6) (by decide) y v <;> rfl
    have hc0 : vertColor (L := 3) (W := 2) (N := 6) (by decide) y ⟨0, by decide⟩ = false :=
      vertColor_source (by decide) y
    have hc5 : vertColor (L := 3) (W := 2) (N := 6) (by decide) y ⟨5, by decide⟩ = true :=
      vertColor_sink (by decide) y
    simp only [savitchL3W2, MonoFormula.eval, hcut, hc0, hc5]
    cases vertColor (L := 3) (W := 2) (N := 6) (by decide) y ⟨1, by decide⟩ <;>
    cases vertColor (L := 3) (W := 2) (N := 6) (by decide) y ⟨2, by decide⟩ <;>
    cases vertColor (L := 3) (W := 2) (N := 6) (by decide) y ⟨3, by decide⟩ <;>
    cases vertColor (L := 3) (W := 2) (N := 6) (by decide) y ⟨4, by decide⟩ <;>
    rfl

/-- Concrete `L = 3, W = 2` upper bound: `pathCutComplexity ≤ 10`. -/
theorem l3w2_pathCutComplexity_le_ten :
    pathCutComplexity (L := 3) (W := 2) (N := 6) (by decide : layeredNumVerts 3 2 ≤ 6)
      Set.univ Set.univ ≤ 10 := by
  rw [← savitchL3W2_leafSize]
  exact pathCutComplexity_le savitchL3W2_separates

end PNP.RossmanPathsetPotentialLBCore
