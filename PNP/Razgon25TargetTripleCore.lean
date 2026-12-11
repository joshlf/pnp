/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PartialMatchingWidthCore
import PNP.GraphBranchWidthAndTreeWidthCore
import PNP.SolutionCountingDecisionTreeCore
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Target Triples and Balanced/Imbalanced Permutation Combinatorics (`Razgon '25` §2.2, §3, §4)

Formalizes the graph family `T[h, k] = T[h] □ P_k`, treewidth bound (`Proposition 2`),
height stratification, `TargetTriple` (`Definition 13`), top-down/bottom-up permutation duality
(`Lemma 13`), `(U, h₀)`-path independence combinatorics (`Lemmas 14–18`, `Theorem 19` with
repaired `k ≤ |π₀ ∩ V_{>h₀}(h, k, t)|` invariant, `c(h₁, height(t))`, and `h₁ + 4 * ⌊...⌋`
fallback), and target-triple extraction (`Lemmas 20–21`, `Lemma 8`) from Igor Razgon,
*Decision DNNFs with imbalanced conjunction cannot efficiently represent CNFs of bounded width*
(`https://arxiv.org/abs/2505.16012`).
-/

set_option autoImplicit false

namespace PNP.Razgon25TargetTripleCore

open scoped BigOperators
open PNP.FiniteSearch
open PNP.GraphBranchWidthAndTreeWidthCore
open PNP.PartialMatchingWidthCore
open PNP.SolutionCountingDecisionTreeCore

/-! ## Section 1: Graph Family `T[h, k]`, Treewidth (`Prop 2`), & Triangle-Freeness -/

/-- Cartesian product `T[h, k] = completeTernary h □ pathGraph k` over `ternSize h * k` vertices. -/
@[reducible] def thGraph (k h : Nat) : SGraph :=
  ternProd (completeTernary h) (pathGraph k)

/-- Vertex count of `thGraph k h` is `ternSize h * k`. -/
theorem thGraph_numV (k h : Nat) : (thGraph k h).numV = ternSize h * k := rfl

private theorem thGraph_adj_pack_left {k h : Nat} (hk : 0 < k)
    (u : Fin (ternSize h)) {i₁ i₂ : Fin k} (hadj : (pathGraph k).adj i₁ i₂ = true) :
    (thGraph k h).adj (packVert (ternSize h) k u i₁) (packVert (ternSize h) k u i₂) = true := by
  rw [ternProd_adj_pack (T := completeTernary h) (H := pathGraph k) hk, decide_eq_true rfl,
    Bool.true_and, hadj, Bool.true_or]

private theorem thGraph_adj_pack_right {k h : Nat} (hk : 0 < k)
    {u₁ u₂ : Fin (ternSize h)} (i : Fin k) (hadj : ternAdj h u₁ u₂ = true) :
    (thGraph k h).adj (packVert (ternSize h) k u₁ i) (packVert (ternSize h) k u₂ i) = true := by
  rw [ternProd_adj_pack (T := completeTernary h) (H := pathGraph k) hk]
  have h1 : (completeTernary h).adj u₁ u₂ = true := hadj
  rw [decide_eq_true rfl, Bool.true_and, h1, Bool.or_true]

/-- `thGraph k h` has maximum degree at most `6` (`4` from `T[h]` plus `2` from `P_k`). -/
theorem thGraph_maxDeg_le_six (k h : Nat) : (thGraph k h).HasMaxDeg 6 :=
  ternProd_hasMaxDeg (completeTernary_deg_bounds h).2 (pathGraph_hasMaxDeg k)

/-- Every vertex of `thGraph k h` has degree at least `1` whenever `2 ≤ k` (no isolated vertices). -/
theorem thGraph_deg_pos {k h : Nat} (hk : 2 ≤ k) (v : Fin (thGraph k h).numV) :
    0 < (thGraph k h).deg v := by
  have hkpos : 0 < k := by omega
  let u := vertFst hkpos v
  let i := vertSnd hkpos v
  have hi : i.1 < k := i.isLt
  let j : Fin k := if hlt : i.1 + 1 < k then ⟨i.1 + 1, hlt⟩ else ⟨i.1 - 1, by omega⟩
  have hadjP : (pathGraph k).adj i j = true := by
    dsimp only [pathGraph, j]
    split_ifs with hlt
    · simp
    · simp only [decide_eq_true_eq]; right; omega
  let w := packVert (ternSize h) k u j
  have hadj : (thGraph k h).adj v w = true := by
    rw [← packVert_vertFst_vertSnd hkpos v]
    exact thGraph_adj_pack_left hkpos u hadjP
  exact Finset.card_pos.mpr ⟨w, (thGraph k h).mem_neighbors.mpr hadj⟩

/-- **Proposition 2 (`prop2_thGraph_treeWidth_le`):** For `1 ≤ k`, `thGraph k h` has treewidth at
most `2 * k - 1`, witnessed explicitly via `buildTHBagTree h k h id []`. -/
theorem prop2_thGraph_treeWidth_le {k h : Nat} (hk : 1 ≤ k) :
    HasTreeWidth (thGraph k h).toHypergraph (2 * k - 1) := by
  let G := thGraph k h
  have hkpos : 0 < (pathGraph k).numV := hk
  let td : TreeDecomp G.toHypergraph := {
    root := buildTHBagTree h k h id []
    vert_covered := fun v => (buildTHBagTree_hasVert_iff hkpos h id [] v).mpr (Or.inr ⟨vertFst hkpos v, rfl⟩)
    edge_covered := fun e => by
      have hm_e := (SGraph.mem_edgePairs_iff (G := G)).mp (List.getElem_mem e.isLt)
      let p0 := G.edgePairs[e.1]'e.isLt
      have hadj0 : G.adj p0.1 p0.2 = true := hm_e.2
      rw [← packVert_vertFst_vertSnd hkpos p0.1, ← packVert_vertFst_vertSnd hkpos p0.2,
        ternProd_adj_pack (T := completeTernary h) (H := pathGraph k) hkpos] at hadj0
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hadj0
      have hinc : ∀ v : Fin (ternSize h * k), G.toHypergraph.inc e v = true →
          vertFst hkpos v = vertFst hkpos p0.1 ∨ vertFst hkpos v = vertFst hkpos p0.2 := fun v hv => by
        rw [SGraph.toHypergraph_inc_iff] at hv
        change p0.1 = v ∨ p0.2 = v at hv
        rcases hv with rfl | rfl <;> simp
      have hadj_fst : vertFst hkpos p0.1 = vertFst hkpos p0.2 ∨
          ternAdj h (vertFst hkpos p0.1) (vertFst hkpos p0.2) = true :=
        hadj0.elim (fun h1 => Or.inl h1.1) (fun h2 => Or.inr h2.2)
      exact buildTHBagTree_covers_copy_pair hkpos h id [] (vertFst hkpos p0.1) (vertFst hkpos p0.2)
        e hinc hadj_fst
    running_intersection := fun v =>
      buildTHBagTree_localRI hkpos h id Function.injective_id [] (fun _ h => by cases h) v
  }
  refine ⟨td, ?_⟩
  have hmax : td.root.maxBagCard ≤ 2 * k := buildTHBagTree_maxBagCard_le h k h id [] (by simp)
  dsimp only [TreeDecomp.width]
  omega

/-- Proper 2-coloring of `completeTernary h` by depth parity (`false` at the root). -/
def ternParity : (h : Nat) → Fin (ternSize h) → Bool
  | 0, _ => false
  | h + 1, u =>
      if _ : u.1 = 0 then false
      else
        let j := (u.1 - 1) % ternSize h
        if hj : j < ternSize h then !(ternParity h ⟨j, hj⟩) else false

private theorem ternParity_root (h : Nat) : ternParity h ⟨0, ternSize_pos h⟩ = false := by
  cases h <;> simp [ternParity]

private theorem ternParity_subEmbed (h : Nat) (c : Fin 3) (j : Fin (ternSize h)) :
    ternParity (h + 1) (ternSubEmbed h c j) = !(ternParity h j) := by
  dsimp only [ternParity, ternSubEmbed]
  have hne : 1 + c.1 * ternSize h + j.1 ≠ 0 := by omega
  have hm : (1 + c.1 * ternSize h + j.1 - 1) % ternSize h = j.1 := by
    rw [show 1 + c.1 * ternSize h + j.1 - 1 = j.1 + ternSize h * c.1 by ring_nf; omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  simp only [hne, ↓reduceDIte, hm, j.isLt]

private theorem ternAdj_parity_ne : ∀ (h : Nat) (u v : Fin (ternSize h)),
    ternAdj h u v = true → ternParity h u ≠ ternParity h v
  | 0, _, _, hadj => by cases hadj
  | h + 1, u, v, hadj => by
      by_cases hu0 : u.1 = 0
      · have heq : u = ⟨0, ternSize_pos (h + 1)⟩ := Fin.ext hu0
        subst heq; obtain ⟨c, rfl⟩ := (ternAdj_root_iff h v).mp hadj
        rw [ternParity_root, ternParity_subEmbed, ternParity_root]; decide
      · by_cases hv0 : v.1 = 0
        · have heq : v = ⟨0, ternSize_pos (h + 1)⟩ := Fin.ext hv0
          subst heq; rw [ternAdj_symm] at hadj
          obtain ⟨c, rfl⟩ := (ternAdj_root_iff h u).mp hadj
          rw [ternParity_root, ternParity_subEmbed, ternParity_root]; decide
        · obtain ⟨cu, ju, rfl⟩ := ternSubEmbed_cover hu0
          obtain ⟨cv, jv, rfl⟩ := ternSubEmbed_cover hv0
          by_cases hcc : cu = cv
          · subst hcc; rw [ternAdj_subEmbed] at hadj
            rw [ternParity_subEmbed, ternParity_subEmbed]
            exact fun heq => ternAdj_parity_ne h ju jv hadj (Bool.not_inj heq)
          · rw [ternAdj_subEmbed_ne hcc] at hadj; cases hadj

/-- Proper 2-coloring of `thGraph k h` (`ternParity ⊕ (index % 2)`). -/
def thParity {k h : Nat} (hk : 0 < k) (w : Fin (thGraph k h).numV) : Bool :=
  xor (ternParity h (vertFst hk w)) (decide ((vertSnd hk w).1 % 2 = 1))

/-- Every edge of `thGraph k h` connects vertices of opposite `thParity` colors. -/
theorem thGraph_bipartite {k h : Nat} (hk : 0 < k) {u v : Fin (thGraph k h).numV}
    (hadj : (thGraph k h).adj u v = true) : thParity hk u ≠ thParity hk v := by
  rw [← packVert_vertFst_vertSnd hk u, ← packVert_vertFst_vertSnd hk v,
    ternProd_adj_pack (T := completeTernary h) (H := pathGraph k) hk] at hadj
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hadj
  dsimp only [thParity]
  rw [← packVert_vertFst_vertSnd hk u, ← packVert_vertFst_vertSnd hk v]
  simp only [vertFst_packVert, vertSnd_packVert]
  rcases hadj with ⟨hu, hp⟩ | ⟨hi, ht⟩
  · rw [hu]
    have hne : decide ((vertSnd hk u).1 % 2 = 1) ≠ decide ((vertSnd hk v).1 % 2 = 1) := by
      rcases hp with h1 | h1 <;> intro h <;> simp only [decide_eq_decide] at h <;> omega
    cases ternParity h (vertFst hk v) <;> simp [hne]
  · rw [hi]
    have hne := ternAdj_parity_ne h _ _ ht
    cases decide ((vertSnd hk v).1 % 2 = 1) <;> simp [hne]

/-- `thGraph k h` is triangle-free. -/
theorem thGraph_triangle_free {k h : Nat} {u v w : Fin (thGraph k h).numV}
    (huv : (thGraph k h).adj u v = true) (hvw : (thGraph k h).adj v w = true) :
    (thGraph k h).adj u w = false := by
  by_cases hk : 0 < k
  · by_contra huw
    have huw' : (thGraph k h).adj u w = true := Bool.eq_true_of_not_eq_false huw
    have c1 := thGraph_bipartite hk huv
    have c2 := thGraph_bipartite hk hvw
    have c3 := thGraph_bipartite hk huw'
    cases h1 : thParity hk u <;> cases h2 : thParity hk v <;> cases h3 : thParity hk w <;> simp_all
  · exact Fin.elim0 ⟨u.1, by have hlt := u.isLt; change u.1 < ternSize h * k at hlt; nlinarith⟩

/-! ## Section 2: Height Stratification, Subtrees `ternDesc`, & Tree Walks -/

/-- Height of vertex `t` in `completeTernary h`: `0` at leaves, `h` at root `0`. -/
def ternHeight : {h : Nat} → Fin (ternSize h) → Nat
  | 0, _ => 0
  | h + 1, u =>
      if _ : u.1 = 0 then h + 1
      else
        let j := (u.1 - 1) % ternSize h
        if hj : j < ternSize h then ternHeight ⟨j, hj⟩ else 0

/-- Root `0` has height `h` in `completeTernary h`. -/
@[simp] theorem ternHeight_root (h : Nat) : ternHeight ⟨0, ternSize_pos h⟩ = h := by
  cases h <;> simp [ternHeight]

/-- Embedding into child subtree `c` preserves height. -/
@[simp] theorem ternHeight_subEmbed {h : Nat} (c : Fin 3) (j : Fin (ternSize h)) :
    ternHeight (ternSubEmbed h c j) = ternHeight j := by
  dsimp only [ternHeight, ternSubEmbed]
  have hne : 1 + c.1 * ternSize h + j.1 ≠ 0 := by omega
  have hm : (1 + c.1 * ternSize h + j.1 - 1) % ternSize h = j.1 := by
    rw [show 1 + c.1 * ternSize h + j.1 - 1 = j.1 + ternSize h * c.1 by ring_nf; omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  simp only [hne, ↓reduceDIte, hm, j.isLt]

/-- Every vertex of `completeTernary h` has height at most `h`. -/
theorem ternHeight_le : ∀ {h : Nat} (t : Fin (ternSize h)), ternHeight t ≤ h
  | 0, _ => by simp [ternHeight]
  | h + 1, t => by
      by_cases ht0 : t.1 = 0
      · have heq : t = ⟨0, ternSize_pos (h + 1)⟩ := Fin.ext ht0
        rw [heq, ternHeight_root]
      · obtain ⟨c, j, rfl⟩ := ternSubEmbed_cover ht0
        rw [ternHeight_subEmbed]; exact Nat.le_succ_of_le (ternHeight_le j)

/-- A vertex in `completeTernary h` has height `h` iff it is root `0`. -/
theorem ternHeight_eq_self_iff : ∀ {h : Nat} (t : Fin (ternSize h)), ternHeight t = h ↔ t.1 = 0
  | 0, t => by have := t.isLt; dsimp [ternSize] at this; simp [ternHeight]; omega
  | h + 1, t => by
      by_cases ht0 : t.1 = 0
      · have heq : t = ⟨0, ternSize_pos (h + 1)⟩ := Fin.ext ht0
        rw [heq, ternHeight_root]; simp
      · obtain ⟨c, j, rfl⟩ := ternSubEmbed_cover ht0
        rw [ternHeight_subEmbed]
        have hlt := ternHeight_le j
        dsimp only [ternSubEmbed]; constructor <;> intro hh <;> omega

/-- Parent of a non-root vertex has height exactly `ternHeight t + 1`. -/
theorem ternHeight_parent : ∀ {h : Nat} (t : Fin (ternSize h)) (ht : t.1 ≠ 0),
    ternHeight (ternParent t ht) = ternHeight t + 1
  | 0, t, ht => False.elim (ht (by have := t.isLt; dsimp [ternSize] at this; omega))
  | h + 1, t, ht => by
      obtain ⟨c, j, rfl⟩ := ternSubEmbed_cover ht
      rw [ternParent_subEmbed, ternHeight_subEmbed]
      by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceDIte, ternHeight_root]
        have heq : j = ⟨0, ternSize_pos h⟩ := Fin.ext hj0
        rw [heq, ternHeight_root]
      · simp only [hj0, ↓reduceDIte, ternHeight_subEmbed]; exact ternHeight_parent j hj0

/-- In `completeTernary h`, `u` and `v` are adjacent iff one is the `ternParent` of the other. -/
theorem ternAdj_eq_parent_iff : ∀ {h : Nat} (u v : Fin (ternSize h)),
    ternAdj h u v = true ↔
      (∃ hu : u.1 ≠ 0, v = ternParent u hu) ∨ (∃ hv : v.1 ≠ 0, u = ternParent v hv)
  | 0, u, v => by
      have hu : u.1 = 0 := by have := u.isLt; dsimp [ternSize] at this; omega
      have hv : v.1 = 0 := by have := v.isLt; dsimp [ternSize] at this; omega
      simp [ternAdj, hu, hv]
  | h + 1, u, v => by
      constructor
      · intro hadj
        by_cases hu0 : u.1 = 0
        · have heq : u = ⟨0, ternSize_pos (h + 1)⟩ := Fin.ext hu0
          subst heq; obtain ⟨c, rfl⟩ := (ternAdj_root_iff h v).mp hadj
          right; have hv0 : (ternSubEmbed h c ⟨0, ternSize_pos h⟩).1 ≠ 0 := by dsimp [ternSubEmbed]; omega
          refine ⟨hv0, ?_⟩; rw [ternParent_subEmbed]; simp
        · by_cases hv0 : v.1 = 0
          · have heq : v = ⟨0, ternSize_pos (h + 1)⟩ := Fin.ext hv0
            subst heq; rw [ternAdj_symm] at hadj
            obtain ⟨c, rfl⟩ := (ternAdj_root_iff h u).mp hadj
            left; refine ⟨hu0, ?_⟩; rw [ternParent_subEmbed]; simp
          · obtain ⟨cu, ju, rfl⟩ := ternSubEmbed_cover hu0
            obtain ⟨cv, jv, rfl⟩ := ternSubEmbed_cover hv0
            by_cases hcc : cu = cv
            · subst hcc; rw [ternAdj_subEmbed] at hadj
              rcases (ternAdj_eq_parent_iff ju jv).mp hadj with ⟨hju, rfl⟩ | ⟨hjv, rfl⟩
              · left; refine ⟨hu0, ?_⟩; rw [ternParent_subEmbed]; simp [hju]
              · right; refine ⟨hv0, ?_⟩; rw [ternParent_subEmbed]; simp [hjv]
            · rw [ternAdj_subEmbed_ne hcc] at hadj; cases hadj
      · rintro (⟨hu0, rfl⟩ | ⟨hv0, rfl⟩)
        · exact (ternParent_spec u hu0).2
        · rw [ternAdj_symm]; exact (ternParent_spec v hv0).2

/-- Height of any neighbor of `u` in `completeTernary h` is `ternHeight u ± 1`. -/
theorem ternAdj_height_diff {h : Nat} {u v : Fin (ternSize h)} (hadj : ternAdj h u v = true) :
    ternHeight u = ternHeight v + 1 ∨ ternHeight v = ternHeight u + 1 := by
  rcases (ternAdj_eq_parent_iff u v).mp hadj with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
  · exact Or.inr (ternHeight_parent u hu)
  · exact Or.inl (ternHeight_parent v hv)

/-- If `ternAdj h u v = true` and `ternHeight u ≤ ternHeight v`, then `v = ternParent u`. -/
theorem ternAdj_parent_of_height_le {h : Nat} {u v : Fin (ternSize h)}
    (hadj : ternAdj h u v = true) (hle : ternHeight u ≤ ternHeight v) :
    ∃ hu : u.1 ≠ 0, v = ternParent u hu := by
  rcases (ternAdj_eq_parent_iff u v).mp hadj with h1 | ⟨hv, rfl⟩
  · exact h1
  · have := ternHeight_parent v hv; omega

/-- Tree coordinate (`bagVert`), path coordinate (`idxVert`), and vertex height in `thGraph k h`. -/
def bagVert {k h : Nat} (hk : 0 < k) (w : Fin (thGraph k h).numV) : Fin (ternSize h) :=
  vertFst hk w

/-- Path coordinate of a vertex in `thGraph k h`. -/
def idxVert {k h : Nat} (hk : 0 < k) (w : Fin (thGraph k h).numV) : Fin k :=
  vertSnd hk w

/-- Height of a vertex in `thGraph k h`. -/
def vertHeight {k h : Nat} (hk : 0 < k) (w : Fin (thGraph k h).numV) : Nat :=
  ternHeight (bagVert hk w)

/-- Adjacent vertices in `thGraph k h` differ in `vertHeight` by at most `1`, in `idxVert` by at
most `1`, and satisfy `bagVert u = bagVert v ∨ ternAdj h (bagVert u) (bagVert v) = true`. -/
theorem thGraph_adj_coords {k h : Nat} (hk : 0 < k) {u v : Fin (thGraph k h).numV}
    (hadj : (thGraph k h).adj u v = true) :
    (bagVert hk u = bagVert hk v ∨ ternAdj h (bagVert hk u) (bagVert hk v) = true) ∧
    (vertHeight hk u ≤ vertHeight hk v + 1 ∧ vertHeight hk v ≤ vertHeight hk u + 1) ∧
    ((idxVert hk u).1 ≤ (idxVert hk v).1 + 1 ∧ (idxVert hk v).1 ≤ (idxVert hk u).1 + 1) := by
  rw [← packVert_vertFst_vertSnd hk u, ← packVert_vertFst_vertSnd hk v,
    ternProd_adj_pack (T := completeTernary h) (H := pathGraph k) hk] at hadj
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hadj
  dsimp only [bagVert, idxVert, vertHeight]
  rcases hadj with ⟨hu, hp⟩ | ⟨hi, ht⟩
  · refine ⟨Or.inl hu, ?_, ?_⟩
    · rw [hu]; omega
    · rcases hp with h1 | h1 <;> omega
  · refine ⟨Or.inr ht, ?_, by rw [hi]; omega⟩
    rcases ternAdj_height_diff ht with h1 | h1 <;> omega

/-- Descendant set `V(h, t)` of vertex `t` in `completeTernary h`. -/
def ternDesc : {h : Nat} → Fin (ternSize h) → Finset (Fin (ternSize h))
  | 0, _ => Finset.univ
  | h + 1, t =>
      if _ : t.1 = 0 then Finset.univ
      else
        let c := (t.1 - 1) / ternSize h
        let j := (t.1 - 1) % ternSize h
        if hc : c < 3 then
          if hj : j < ternSize h then (ternDesc ⟨j, hj⟩).image (ternSubEmbed h ⟨c, hc⟩)
          else Finset.univ
        else Finset.univ

/-- `ternDesc` at root `0` is `Finset.univ`. -/
@[simp] theorem ternDesc_root (h : Nat) : ternDesc ⟨0, ternSize_pos h⟩ = Finset.univ := by
  cases h <;> simp [ternDesc]

/-- `ternDesc` of an embedded child vertex `ternSubEmbed h c j`. -/
@[simp] theorem ternDesc_subEmbed {h : Nat} (c : Fin 3) (j : Fin (ternSize h)) :
    ternDesc (ternSubEmbed h c j) = (ternDesc j).image (ternSubEmbed h c) := by
  dsimp only [ternDesc, ternSubEmbed]
  have hne : 1 + c.1 * ternSize h + j.1 ≠ 0 := by omega
  have hd : (1 + c.1 * ternSize h + j.1 - 1) / ternSize h = c.1 := by
    rw [show 1 + c.1 * ternSize h + j.1 - 1 = j.1 + ternSize h * c.1 by ring_nf; omega,
      Nat.add_mul_div_left _ _ (ternSize_pos h), Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  have hm : (1 + c.1 * ternSize h + j.1 - 1) % ternSize h = j.1 := by
    rw [show 1 + c.1 * ternSize h + j.1 - 1 = j.1 + ternSize h * c.1 by ring_nf; omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  simp only [hne, ↓reduceDIte, hd, hm, c.isLt, j.isLt]

/-- Every vertex belongs to its own descendant set. -/
theorem self_mem_ternDesc : ∀ {h : Nat} (t : Fin (ternSize h)), t ∈ ternDesc t
  | 0, t => Finset.mem_univ t
  | h + 1, t => by
      by_cases ht0 : t.1 = 0
      · have heq : t = ⟨0, ternSize_pos (h + 1)⟩ := Fin.ext ht0
        rw [heq, ternDesc_root]; exact Finset.mem_univ _
      · obtain ⟨c, j, rfl⟩ := ternSubEmbed_cover ht0
        rw [ternDesc_subEmbed]; exact Finset.mem_image_of_mem _ (self_mem_ternDesc j)

/-- Any descendant `u ∈ ternDesc t` has `ternHeight u ≤ ternHeight t`, with equality iff `u = t`. -/
theorem ternDesc_height_le_and_eq : ∀ {h : Nat} {t u : Fin (ternSize h)},
    u ∈ ternDesc t → ternHeight u ≤ ternHeight t ∧ (ternHeight u = ternHeight t ↔ u = t)
  | 0, t, u, _ => by
      have ht : t.1 = 0 := by have := t.isLt; dsimp [ternSize] at this; omega
      have hu : u.1 = 0 := by have := u.isLt; dsimp [ternSize] at this; omega
      have heq : u = t := Fin.ext (hu.trans ht.symm)
      subst heq; exact ⟨le_rfl, by simp⟩
  | h + 1, t, u, hu => by
      by_cases ht0 : t.1 = 0
      · have heq : t = ⟨0, ternSize_pos (h + 1)⟩ := Fin.ext ht0
        subst heq; rw [ternHeight_root]
        refine ⟨ternHeight_le u, ?_⟩
        rw [ternHeight_eq_self_iff]
        exact ⟨fun hu0 => Fin.ext hu0, fun he => by rw [he]⟩
      · obtain ⟨c, j, rfl⟩ := ternSubEmbed_cover ht0
        rw [ternDesc_subEmbed, Finset.mem_image] at hu
        obtain ⟨u', hu', rfl⟩ := hu
        rw [ternHeight_subEmbed, ternHeight_subEmbed]
        obtain ⟨hle, heq⟩ := ternDesc_height_le_and_eq hu'
        exact ⟨hle, heq.trans ⟨fun h0 => congrArg _ h0, fun h0 => ternSubEmbed_inj h c h0⟩⟩

/-- Transitivity of `ternDesc`: `a ∈ ternDesc b → ternDesc a ⊆ ternDesc b`. -/
theorem ternDesc_subset_of_mem : ∀ {h : Nat} {a b : Fin (ternSize h)},
    a ∈ ternDesc b → ternDesc a ⊆ ternDesc b
  | 0, _, _, _ => fun _ _ => Finset.mem_univ _
  | h + 1, a, b, hab => by
      by_cases hb0 : b.1 = 0
      · have heq : b = ⟨0, ternSize_pos (h + 1)⟩ := Fin.ext hb0
        rw [heq, ternDesc_root]; intro _ _; exact Finset.mem_univ _
      · obtain ⟨cb, jb, rfl⟩ := ternSubEmbed_cover hb0
        rw [ternDesc_subEmbed, Finset.mem_image] at hab
        obtain ⟨a', ha', rfl⟩ := hab
        rw [ternDesc_subEmbed, ternDesc_subEmbed]
        exact Finset.image_subset_image (ternDesc_subset_of_mem ha')

/-- Distinct vertices at the same height have disjoint descendant subtrees. -/
theorem ternDesc_disjoint_of_same_height {h : Nat} {t₁ t₂ : Fin (ternSize h)}
    (hh : ternHeight t₁ = ternHeight t₂) (hne : t₁ ≠ t₂) :
    Disjoint (ternDesc t₁) (ternDesc t₂) := by
  induction h with
  | zero =>
      have : t₁ = t₂ := Fin.ext (by have := t₁.isLt; have := t₂.isLt; dsimp [ternSize] at *; omega)
      exact False.elim (hne this)
  | succ h ih =>
      by_cases h1 : t₁.1 = 0
      · have heq1 : t₁ = ⟨0, ternSize_pos (h + 1)⟩ := Fin.ext h1
        subst heq1; rw [ternHeight_root, eq_comm, ternHeight_eq_self_iff] at hh
        exact False.elim (hne (Fin.ext hh.symm))
      · by_cases h2 : t₂.1 = 0
        · have heq2 : t₂ = ⟨0, ternSize_pos (h + 1)⟩ := Fin.ext h2
          subst heq2; rw [ternHeight_root, ternHeight_eq_self_iff] at hh
          exact False.elim (hne (Fin.ext hh))
        · obtain ⟨c₁, j₁, rfl⟩ := ternSubEmbed_cover h1
          obtain ⟨c₂, j₂, rfl⟩ := ternSubEmbed_cover h2
          rw [ternDesc_subEmbed, ternDesc_subEmbed, Finset.disjoint_left]
          intro x hx1 hx2
          obtain ⟨y₁, hy1, rfl⟩ := Finset.mem_image.mp hx1
          obtain ⟨y₂, hy2, heq⟩ := Finset.mem_image.mp hx2
          by_cases hcc : c₁ = c₂
          · subst hcc
            rw [ternHeight_subEmbed, ternHeight_subEmbed] at hh
            have hy := ternSubEmbed_inj h c₁ heq; subst hy
            exact Finset.disjoint_left.mp (ih hh fun e => hne (congrArg _ e)) hy1 hy2
          · exact ternSubEmbed_disjoint hcc y₁ y₂ heq.symm

/-- Every non-root vertex belongs to the descendant set of its parent. -/
theorem self_mem_ternDesc_parent : ∀ {h : Nat} (u : Fin (ternSize h)) (hu : u.1 ≠ 0),
    u ∈ ternDesc (ternParent u hu)
  | 0, u, hu => False.elim (hu (by have := u.isLt; dsimp [ternSize] at this; omega))
  | h + 1, u, hu => by
      obtain ⟨c, j, rfl⟩ := ternSubEmbed_cover hu
      rw [ternParent_subEmbed]
      split_ifs with hj0
      · rw [ternDesc_root]; exact Finset.mem_univ _
      · rw [ternDesc_subEmbed]; exact Finset.mem_image_of_mem _ (self_mem_ternDesc_parent j hj0)

/-- If `u ∈ ternDesc t` and `u ≠ t`, then `u ≠ 0` and `ternParent u ∈ ternDesc t`. -/
theorem ternDesc_parent_mem : ∀ {h : Nat} {t u : Fin (ternSize h)},
    u ∈ ternDesc t → u ≠ t → ∃ hu : u.1 ≠ 0, ternParent u hu ∈ ternDesc t
  | 0, t, u, _, hne => by
      have : u = t := Fin.ext (by have := u.isLt; have := t.isLt; dsimp [ternSize] at *; omega)
      exact False.elim (hne this)
  | h + 1, t, u, hu, hne => by
      by_cases ht0 : t.1 = 0
      · have heq : t = ⟨0, ternSize_pos (h + 1)⟩ := Fin.ext ht0
        subst heq; have hu0 : u.1 ≠ 0 := fun h0 => hne (Fin.ext h0)
        exact ⟨hu0, by rw [ternDesc_root]; exact Finset.mem_univ _⟩
      · obtain ⟨c, j, rfl⟩ := ternSubEmbed_cover ht0
        rw [ternDesc_subEmbed, Finset.mem_image] at hu
        obtain ⟨u', hu', rfl⟩ := hu
        have hu0 : (ternSubEmbed h c u').1 ≠ 0 := by dsimp [ternSubEmbed]; omega
        obtain ⟨hu'0, hp'⟩ := ternDesc_parent_mem hu' (fun e => hne (congrArg _ e))
        refine ⟨hu0, ?_⟩
        rw [ternDesc_subEmbed, ternParent_subEmbed]
        simp only [hu'0, ↓reduceDIte]
        exact Finset.mem_image_of_mem _ hp'

/-- Any neighbor of `u ∈ ternDesc t` (`u ≠ t`) in `completeTernary h` also lies in `ternDesc t`. -/
theorem ternDesc_boundary {h : Nat} {t u v : Fin (ternSize h)}
    (hu : u ∈ ternDesc t) (hne : u ≠ t) (hadj : ternAdj h u v = true) :
    v ∈ ternDesc t := by
  rcases (ternAdj_eq_parent_iff u v).mp hadj with ⟨_, rfl⟩ | ⟨hv0, rfl⟩
  · exact (ternDesc_parent_mem hu hne).2
  · exact ternDesc_subset_of_mem hu (self_mem_ternDesc_parent v hv0)

/-- Cardinality of `ternDesc t` is `ternSize (ternHeight t)`. -/
theorem ternDesc_card : ∀ {h : Nat} (t : Fin (ternSize h)),
    (ternDesc t).card = ternSize (ternHeight t)
  | 0, t => by
      have ht0 : ternHeight t = 0 := Nat.eq_zero_of_le_zero (ternHeight_le t)
      rw [ht0, ternDesc, Finset.card_univ, Fintype.card_fin]
  | h + 1, t => by
      by_cases ht0 : t.1 = 0
      · have heq : t = ⟨0, ternSize_pos (h + 1)⟩ := Fin.ext ht0
        subst heq; simp [ternDesc_root, ternHeight_root]
      · obtain ⟨c, j, rfl⟩ := ternSubEmbed_cover ht0
        rw [ternDesc_subEmbed, ternHeight_subEmbed, Finset.card_image_of_injective _ (ternSubEmbed_inj h c)]
        exact ternDesc_card j

/-- Number of descendants of `t` at height `a ≤ ternHeight t` is `3 ^ (ternHeight t - a)`. -/
theorem ternDesc_level_card : ∀ {h : Nat} (t : Fin (ternSize h)) {a : Nat},
    a ≤ ternHeight t → ((ternDesc t).filter fun u => ternHeight u = a).card = 3 ^ (ternHeight t - a)
  | 0, t, a, ha => by
      have ht0 : ternHeight t = 0 := Nat.eq_zero_of_le_zero (ternHeight_le t)
      have ha0 : a = 0 := by omega
      subst ha0
      rw [ht0, Nat.sub_self, Nat.pow_zero, ternDesc]
      have huniv : (Finset.univ.filter fun u : Fin (ternSize 0) => ternHeight u = 0) = Finset.univ := by
        ext u; simp [Nat.eq_zero_of_le_zero (ternHeight_le u)]
      rw [huniv, Finset.card_univ, Fintype.card_fin]; rfl
  | h + 1, t, a, ha => by
      by_cases ht0 : t.1 = 0
      · have heq : t = ⟨0, ternSize_pos (h + 1)⟩ := Fin.ext ht0
        subst heq; rw [ternHeight_root] at ha ⊢; rw [ternDesc_root]
        by_cases ha_top : a = h + 1
        · subst ha_top
          have hsub : (Finset.univ.filter fun u : Fin (ternSize (h + 1)) => ternHeight u = h + 1) =
              {⟨0, ternSize_pos (h + 1)⟩} := by
            ext u; simp [ternHeight_eq_self_iff, Fin.ext_iff]
          rw [hsub, Finset.card_singleton]; simp
        · have ha_le : a ≤ h := by omega
          have hpart : (Finset.univ.filter fun u : Fin (ternSize (h + 1)) => ternHeight u = a) =
              (Finset.univ : Finset (Fin 3)).biUnion fun c =>
                ((ternDesc ⟨0, ternSize_pos h⟩).filter fun j => ternHeight j = a).image
                  (ternSubEmbed h c) := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
              Finset.mem_image, ternDesc_root]
            constructor
            · intro hu
              have hu0 : u.1 ≠ 0 := fun h0 => by
                rw [show u = ⟨0, ternSize_pos (h + 1)⟩ from Fin.ext h0, ternHeight_root] at hu; omega
              obtain ⟨c, j, rfl⟩ := ternSubEmbed_cover hu0
              rw [ternHeight_subEmbed] at hu
              exact ⟨c, j, hu, rfl⟩
            · rintro ⟨c, j, hj, rfl⟩; rwa [ternHeight_subEmbed]
          rw [hpart, Finset.card_biUnion]
          · have hsum : ∀ c : Fin 3, (((ternDesc ⟨0, ternSize_pos h⟩).filter fun j =>
                ternHeight j = a).image (ternSubEmbed h c)).card = 3 ^ (h - a) := fun c => by
              rw [Finset.card_image_of_injective _ (ternSubEmbed_inj h c)]
              have hrec := ternDesc_level_card ⟨0, ternSize_pos h⟩ (a := a) (by rw [ternHeight_root]; exact ha_le)
              rwa [ternHeight_root] at hrec
            have hsum_nat : (∑ c : Fin 3, (((ternDesc ⟨0, ternSize_pos h⟩).filter fun j =>
                ternHeight j = a).image (ternSubEmbed h c)).card) = 3 * 3 ^ (h - a) := by
              calc (∑ c : Fin 3, (((ternDesc ⟨0, ternSize_pos h⟩).filter fun j =>
                    ternHeight j = a).image (ternSubEmbed h c)).card)
                  = ∑ _c : Fin 3, 3 ^ (h - a) := Finset.sum_congr rfl fun c _ => hsum c
                _ = (Finset.univ : Finset (Fin 3)).card * 3 ^ (h - a) := Finset.sum_const_nat fun _ _ => rfl
                _ = 3 * 3 ^ (h - a) := by rw [Finset.card_univ, Fintype.card_fin]
            rw [hsum_nat, show h + 1 - a = (h - a) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
          · intro c₁ _ c₂ _ hne
            simp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hx1
            obtain ⟨j₂, _, heq⟩ := Finset.mem_image.mp hx2
            exact ternSubEmbed_disjoint hne j₁ j₂ heq.symm
      · obtain ⟨c, j, rfl⟩ := ternSubEmbed_cover ht0
        rw [ternHeight_subEmbed] at ha ⊢; rw [ternDesc_subEmbed]
        have heq : ((ternDesc j).image (ternSubEmbed h c)).filter (fun u => ternHeight u = a) =
            ((ternDesc j).filter fun j' => ternHeight j' = a).image (ternSubEmbed h c) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_image]
          exact ⟨fun ⟨⟨j', hj', heq⟩, ha'⟩ => ⟨j', ⟨hj', by rw [← heq, ternHeight_subEmbed] at ha'; exact ha'⟩, heq⟩,
            fun ⟨j', ⟨hj', ha'⟩, heq⟩ => ⟨⟨j', hj', heq⟩, by rw [← heq, ternHeight_subEmbed]; exact ha'⟩⟩
        rw [heq, Finset.card_image_of_injective _ (ternSubEmbed_inj h c)]
        exact ternDesc_level_card j ha

/-- `ternDesc t` is connected in `completeTernary h`. -/
theorem ternDesc_isConnectedOn {h : Nat} (t : Fin (ternSize h)) :
    (completeTernary h).IsConnectedOn (ternDesc t) := by
  have hwalk : ∀ (d : Nat) (u : Fin (ternSize h)), u ∈ ternDesc t → ternHeight t - ternHeight u ≤ d →
      Nonempty ((completeTernary h).WalkIn (ternDesc t) u t) := by
    intro d; induction d with
    | zero =>
        intro u hu hd
        have hut := (ternDesc_height_le_and_eq hu).2.mp (by have := (ternDesc_height_le_and_eq hu).1; omega)
        subst hut; exact ⟨.nil _ (self_mem_ternDesc _)⟩
    | succ d ih =>
        intro u hu hd
        by_cases hut : u = t
        · subst hut; exact ⟨.nil _ (self_mem_ternDesc _)⟩
        · obtain ⟨hu0, hp_mem⟩ := ternDesc_parent_mem hu hut
          have hp_h := ternHeight_parent u hu0
          have hle := (ternDesc_height_le_and_eq hu).1
          obtain ⟨w⟩ := ih (ternParent u hu0) hp_mem (by omega)
          exact ⟨.cons hu (ternParent_spec u hu0).2 w⟩
  refine ⟨⟨t, self_mem_ternDesc t⟩, fun u hu v hv => ?_⟩
  obtain ⟨wu⟩ := hwalk (ternHeight t) u hu (Nat.sub_le _ _)
  obtain ⟨wv⟩ := hwalk (ternHeight t) v hv (Nat.sub_le _ _)
  exact ⟨wu.append wv.reverse⟩

/-- Removing one strict descendant subtree `ternDesc c` from `ternDesc t` leaves a connected set. -/
theorem ternDesc_sdiff_isConnectedOn {h : Nat} {t c : Fin (ternSize h)}
    (hc : c ∈ ternDesc t) (hlt : ternHeight c < ternHeight t) :
    (completeTernary h).IsConnectedOn (ternDesc t \ ternDesc c) := by
  have ht_mem : t ∈ ternDesc t \ ternDesc c := by
    refine Finset.mem_sdiff.mpr ⟨self_mem_ternDesc t, fun htc => ?_⟩
    have := (ternDesc_height_le_and_eq htc).1; omega
  have hwalk : ∀ (d : Nat) (u : Fin (ternSize h)), u ∈ ternDesc t \ ternDesc c →
      ternHeight t - ternHeight u ≤ d →
      Nonempty ((completeTernary h).WalkIn (ternDesc t \ ternDesc c) u t) := by
    intro d; induction d with
    | zero =>
        intro u hu hd
        have hle := (ternDesc_height_le_and_eq (Finset.mem_sdiff.mp hu).1).1
        have hut := (ternDesc_height_le_and_eq (Finset.mem_sdiff.mp hu).1).2.mp (by omega)
        subst hut; exact ⟨.nil _ ht_mem⟩
    | succ d ih =>
        intro u hu hd
        rw [Finset.mem_sdiff] at hu
        by_cases hut : u = t
        · subst hut; exact ⟨.nil _ ht_mem⟩
        · obtain ⟨hu0, hp_mem⟩ := ternDesc_parent_mem hu.1 hut
          have hp_nc : ternParent u hu0 ∉ ternDesc c := by
            intro hpc
            by_cases hpc_eq : ternParent u hu0 = c
            · exact hu.2 (hpc_eq ▸ self_mem_ternDesc_parent u hu0)
            · exact hu.2 (ternDesc_boundary hpc hpc_eq (by rw [ternAdj_symm]; exact (ternParent_spec u hu0).2))
          have hp_h := ternHeight_parent u hu0
          have hle := (ternDesc_height_le_and_eq hu.1).1
          obtain ⟨w⟩ := ih (ternParent u hu0) (Finset.mem_sdiff.mpr ⟨hp_mem, hp_nc⟩) (by omega)
          exact ⟨.cons (Finset.mem_sdiff.mpr hu) (ternParent_spec u hu0).2 w⟩
  refine ⟨⟨t, ht_mem⟩, fun u hu v hv => ?_⟩
  obtain ⟨wu⟩ := hwalk (ternHeight t) u hu (Nat.sub_le _ _)
  obtain ⟨wv⟩ := hwalk (ternHeight t) v hv (Nat.sub_le _ _)
  exact ⟨wu.append wv.reverse⟩

/-- Vertex list of a `SGraph.WalkIn`. -/
def walkVerts {G : SGraph} {S : Finset (Fin G.numV)} :
    {u v : Fin G.numV} → G.WalkIn S u v → List (Fin G.numV)
  | _, _, .nil u _ => [u]
  | u, _, .cons _ _ rest => u :: walkVerts rest

private theorem walkVerts_mem_S {G : SGraph} {S : Finset (Fin G.numV)} :
    ∀ {u v : Fin G.numV} (w : G.WalkIn S u v) {x : Fin G.numV}, x ∈ walkVerts w → x ∈ S
  | _, _, .nil _ hu, _, hx => by simp [walkVerts] at hx; exact hx ▸ hu
  | _, _, .cons hu _ rest, _, hx => by
      simp only [walkVerts, List.mem_cons] at hx
      exact hx.elim (fun h => h ▸ hu) (walkVerts_mem_S rest)

private theorem walkVerts_adj {G : SGraph} {S : Finset (Fin G.numV)} :
    ∀ {u v : Fin G.numV} (w : G.WalkIn S u v) (i : Nat) (hi : i + 1 < (walkVerts w).length),
      G.adj ((walkVerts w).get ⟨i, Nat.lt_of_succ_lt hi⟩) ((walkVerts w).get ⟨i + 1, hi⟩) = true
  | _, _, .nil _ _, i, hi => by simp [walkVerts] at hi
  | u, _, .cons _ hadj rest, i, hi => by
      cases i with
      | zero => cases rest <;> exact hadj
      | succ i => exact walkVerts_adj rest i (by simpa [walkVerts] using hi)

private theorem walkVerts_endpoints {G : SGraph} {S : Finset (Fin G.numV)} :
    ∀ {u v : Fin G.numV} (w : G.WalkIn S u v),
      ∃ hne : walkVerts w ≠ [], (walkVerts w).head hne = u ∧ (walkVerts w).getLast hne = v
  | _, _, .nil _ _ => ⟨List.cons_ne_nil _ _, rfl, rfl⟩
  | _, _, .cons _ _ rest => by
      obtain ⟨hne, _, hlast⟩ := walkVerts_endpoints rest
      refine ⟨List.cons_ne_nil _ _, rfl, ?_⟩
      simpa [walkVerts, List.getLast_cons hne] using hlast

private def walkDropFrom {G : SGraph} {S : Finset (Fin G.numV)} (x : Fin G.numV) :
    {u v : Fin G.numV} → (w : G.WalkIn S u v) → x ∈ walkVerts w → G.WalkIn S x v
  | u, _, .nil _ hu, hx => by simp only [walkVerts, List.mem_singleton] at hx; subst hx; exact .nil x hu
  | u, _, .cons hu hadj rest, hx =>
      if hxu : x = u then hxu ▸ .cons hu hadj rest
      else walkDropFrom x rest (by
        simp only [walkVerts, List.mem_cons] at hx
        exact hx.elim (fun h => False.elim (hxu h)) id)

private def walkEraseLoops {G : SGraph} {S : Finset (Fin G.numV)} :
    {u v : Fin G.numV} → G.WalkIn S u v → G.WalkIn S u v
  | _, _, .nil u hu => .nil u hu
  | u, _, .cons hu hadj rest =>
      let r' := walkEraseLoops rest
      if h : u ∈ walkVerts r' then walkDropFrom u r' h else .cons hu hadj r'

private theorem walkDropFrom_nodup {G : SGraph} {S : Finset (Fin G.numV)} {x : Fin G.numV} :
    ∀ {u v : Fin G.numV} (w : G.WalkIn S u v) (hx : x ∈ walkVerts w),
      (walkVerts w).Nodup → (walkVerts (walkDropFrom x w hx)).Nodup
  | _, _, .nil _ _, hx, hnd => by
      simp only [walkVerts, List.mem_singleton] at hx; subst hx; exact hnd
  | u, _, .cons hu hadj rest, hx, hnd => by
      dsimp only [walkDropFrom]
      split_ifs with hxu
      · subst hxu; exact hnd
      · simp only [walkVerts, List.nodup_cons] at hnd
        exact walkDropFrom_nodup rest _ hnd.2

private theorem walkEraseLoops_nodup {G : SGraph} {S : Finset (Fin G.numV)} :
    ∀ {u v : Fin G.numV} (w : G.WalkIn S u v), (walkVerts (walkEraseLoops w)).Nodup
  | _, _, .nil _ _ => List.nodup_singleton _
  | u, _, .cons hu hadj rest => by
      dsimp only [walkEraseLoops]
      split_ifs with h
      · exact walkDropFrom_nodup (walkEraseLoops rest) h (walkEraseLoops_nodup rest)
      · exact List.nodup_cons.mpr ⟨h, walkEraseLoops_nodup rest⟩

/-- Every `Nodup` walk in `completeTernary h` from `t₁` (`height > h₀`) to `t₀` (`height = h₀`)
stays strictly above `h₀` at every vertex except `t₀`. -/
theorem ternWalk_nodup_above_h0 {h h₀ : Nat} {U₀ : Finset (Fin (ternSize h))}
    {t₁ t₀ : Fin (ternSize h)} (w : (completeTernary h).WalkIn U₀ t₁ t₀)
    (hnd : (walkVerts w).Nodup) (ht1 : h₀ < ternHeight t₁) (ht0 : ternHeight t₀ = h₀) :
    ∀ x ∈ (walkVerts w).dropLast, h₀ < ternHeight x := by
  by_contra hbad
  push Not at hbad
  let ws := walkVerts w
  have hnd' : ws.Nodup := hnd
  let S := ws.dropLast.toFinset
  have hSne : S.Nonempty := by obtain ⟨x, hx, _⟩ := hbad; exact ⟨x, List.mem_toFinset.mpr hx⟩
  obtain ⟨x, hxS, hmin⟩ := S.exists_min_image ternHeight hSne
  have hx_drop : x ∈ ws.dropLast := List.mem_toFinset.mp hxS
  obtain ⟨x', hx'_drop, hx'_le⟩ := hbad
  have hx_le : ternHeight x ≤ h₀ := le_trans (hmin x' (List.mem_toFinset.mpr hx'_drop)) hx'_le
  obtain ⟨hne, hhead, hlast⟩ := walkVerts_endpoints w
  have hne' : ws ≠ [] := hne
  have hlen : 2 ≤ ws.length := by
    have hdl : ws.dropLast.length = ws.length - 1 := List.length_dropLast
    have hpos : 0 < ws.dropLast.length := List.length_pos_of_mem hx_drop
    omega
  obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hx_drop
  have hi_dl : i < ws.length - 1 := by simpa [List.length_dropLast] using hi_lt
  have hx_eq : ws[i]'(by omega) = x := by
    calc ws[i]'(by omega) = ws.dropLast[i]'hi_lt := (List.getElem_dropLast hi_lt).symm
      _ = x := hi_eq
  rw [← hx_eq] at hx_le
  have hi_pos : 0 < i := by
    by_contra h0
    have hi0 : i = 0 := by omega
    subst hi0
    have hhd_eq : ws[0] = t₁ := by rw [← List.head_eq_getElem hne']; exact hhead
    rw [hhd_eq] at hx_le; omega
  let prev := ws[i - 1]
  let cur := ws[i]
  let next := ws[i + 1]
  have hadj1 : ternAdj h prev cur = true := by
    have hi_w1 : i - 1 + 1 < (walkVerts w).length := by dsimp only [ws] at hi_dl; omega
    have h0 := walkVerts_adj w (i - 1) hi_w1
    simp only [List.get_eq_getElem] at h0
    have heq : ws[i - 1 + 1]'hi_w1 = cur := by dsimp only [cur]; congr 1; omega
    change ternAdj h prev (ws[i - 1 + 1]'hi_w1) = true at h0
    rwa [heq] at h0
  have hadj2 : ternAdj h cur next = true := by
    have hi_w2 : i + 1 < (walkVerts w).length := by dsimp only [ws] at hi_dl; omega
    have h0 := walkVerts_adj w i hi_w2
    simpa only [List.get_eq_getElem, cur, next] using h0
  have hcur_min : ∀ z ∈ S, ternHeight cur ≤ ternHeight z := by
    intro z hz
    change ternHeight (ws[i]'(by omega)) ≤ ternHeight z
    rw [hx_eq]; exact hmin z hz
  have hp_ge : ternHeight cur ≤ ternHeight prev := by
    apply hcur_min prev
    rw [List.mem_toFinset, List.mem_iff_getElem]
    exact ⟨i - 1, by rw [List.length_dropLast]; omega, by simp [prev, List.getElem_dropLast]⟩
  have hn_ge : ternHeight cur ≤ ternHeight next := by
    by_cases hlast_i : i + 1 = ws.length - 1
    · have hnxt_eq : next = t₀ := by
        have h1 : next = ws.getLast hne' := by
          rw [List.getLast_eq_getElem hne']; dsimp only [next]; congr 1
        exact h1.trans hlast
      rw [hnxt_eq, ht0]; exact hx_le
    · apply hcur_min next
      rw [List.mem_toFinset, List.mem_iff_getElem]
      exact ⟨i + 1, by rw [List.length_dropLast]; omega, by simp [next, List.getElem_dropLast]⟩
  obtain ⟨_, hp_eq⟩ := ternAdj_parent_of_height_le (by rw [ternAdj_symm]; exact hadj1) hp_ge
  obtain ⟨_, hn_eq⟩ := ternAdj_parent_of_height_le hadj2 hn_ge
  have hpn : prev = next := hp_eq.trans hn_eq.symm
  have hidx_eq := (List.nodup_iff_injective_getElem.mp hnd')
    (a₁ := ⟨i - 1, by omega⟩) (a₂ := ⟨i + 1, by omega⟩) hpn
  have h1 : i - 1 = i + 1 := congrArg Fin.val hidx_eq
  omega

/-- Extract a simple (`Nodup`) walk in `completeTernary h` inside connected `U₀` whose every
non-terminal vertex has height `> h₀`. -/
theorem exists_above_h0_ternWalk {h h₀ : Nat} {U₀ : Finset (Fin (ternSize h))}
    (hconn : (completeTernary h).IsConnectedOn U₀) {t₁ t₀ : Fin (ternSize h)}
    (ht1U : t₁ ∈ U₀) (ht0U : t₀ ∈ U₀) (ht1 : h₀ < ternHeight t₁) (ht0 : ternHeight t₀ = h₀) :
    ∃ w : (completeTernary h).WalkIn U₀ t₁ t₀,
      ∀ x ∈ (walkVerts w).dropLast, h₀ < ternHeight x := by
  obtain ⟨w0⟩ := hconn.2 t₁ ht1U t₀ ht0U
  let w := walkEraseLoops w0
  exact ⟨w, ternWalk_nodup_above_h0 w (walkEraseLoops_nodup w0) ht1 ht0⟩

/-! ## Section 3: Subsets `V(h, k, t)`, `S_a(h, k, t)`, `TD`/`BU` & `Lemma 13` -/

/-- Lift a tree subset `A ⊆ Fin (ternSize h)` to `Fin (thGraph k h).numV` (`A × [k]`). -/
def liftVerts (k h : Nat) (A : Finset (Fin (ternSize h))) : Finset (Fin (thGraph k h).numV) :=
  prodFinset (completeTernary h) (pathGraph k) A

/-- Subtree vertex set `V(h, k, t) = ternDesc t × [k]`. -/
def subVerts (k h : Nat) (t : Fin (ternSize h)) : Finset (Fin (thGraph k h).numV) :=
  liftVerts k h (ternDesc t)

/-- Level-`a` descendants `V_a(h, t)` in `completeTernary h`. -/
def levelTrees (h a : Nat) (t : Fin (ternSize h)) : Finset (Fin (ternSize h)) :=
  (ternDesc t).filter fun u => ternHeight u = a

/-- Level-`>a` vertices `V_{>a}(h, k, t)` in `V(h, k, t)`. -/
def gtLevelVerts (k h a : Nat) (t : Fin (ternSize h)) : Finset (Fin (thGraph k h).numV) :=
  liftVerts k h ((ternDesc t).filter fun u => a < ternHeight u)

/-- Membership in `liftVerts`. -/
theorem mem_liftVerts {k h : Nat} (hk : 0 < k) {A : Finset (Fin (ternSize h))}
    {w : Fin (thGraph k h).numV} :
    w ∈ liftVerts k h A ↔ bagVert hk w ∈ A := by
  dsimp only [liftVerts, bagVert]
  rw [mem_prodFinset]
  exact ⟨fun ⟨u, hu, _, h⟩ => h ▸ by simpa [vertFst_packVert] using hu,
    fun hw => ⟨vertFst hk w, hw, vertSnd hk w, (packVert_vertFst_vertSnd hk w).symm⟩⟩

/-- Membership in `subVerts`. -/
theorem mem_subVerts {k h : Nat} (hk : 0 < k) {t : Fin (ternSize h)}
    {w : Fin (thGraph k h).numV} :
    w ∈ subVerts k h t ↔ bagVert hk w ∈ ternDesc t :=
  mem_liftVerts hk

/-- Membership in `gtLevelVerts`. -/
theorem mem_gtLevelVerts {k h a : Nat} (hk : 0 < k) {t : Fin (ternSize h)}
    {w : Fin (thGraph k h).numV} :
    w ∈ gtLevelVerts k h a t ↔ bagVert hk w ∈ ternDesc t ∧ a < vertHeight hk w := by
  dsimp only [gtLevelVerts, vertHeight]
  rw [mem_liftVerts hk, Finset.mem_filter]

/-- `gtLevelVerts k h a t` contains at least `k` vertices whenever `a < ternHeight t`. -/
theorem gtLevelVerts_card_ge {k h a : Nat} (hk : 0 < k) {t : Fin (ternSize h)}
    (ha : a < ternHeight t) : k ≤ (gtLevelVerts k h a t).card := by
  have hsub : liftVerts k h {t} ⊆ gtLevelVerts k h a t := by
    intro w hw
    rw [mem_liftVerts hk, Finset.mem_singleton] at hw
    rw [mem_gtLevelVerts hk]
    refine ⟨hw ▸ self_mem_ternDesc t, ?_⟩
    change a < ternHeight (bagVert hk w)
    rw [hw]; exact ha
  have hc : (liftVerts k h {t}).card = k := by
    dsimp only [liftVerts]
    rw [prodFinset_card (T := completeTernary h) (H := pathGraph k) hk, Finset.card_singleton, Nat.one_mul]
  calc k = (liftVerts k h {t}).card := hc.symm
    _ ≤ (gtLevelVerts k h a t).card := Finset.card_le_card hsub

/-- **Top-Down (`(h₀, h₁)-td`) Permutation (`Def 15`):** For every `t ∈ V_{h₁}(h)`, the shortest
prefix `π₀` of `π` containing at least `k` vertices of `V_{>h₀}(h, k, t)` leaves at least one
`t' ∈ V_{h₀}(h, t)` disjoint from `π₀`. -/
def IsTDPerm (k h h₀ h₁ : Nat) (π : List (Fin (thGraph k h).numV)) : Prop :=
  ∀ t : Fin (ternSize h), ternHeight t = h₁ →
    ∃ m ≤ π.length,
      k ≤ ((π.take m).toFinset ∩ gtLevelVerts k h h₀ t).card ∧
      (∀ m' < m, ((π.take m').toFinset ∩ gtLevelVerts k h h₀ t).card < k) ∧
      ∃ t' ∈ levelTrees h h₀ t, Disjoint (π.take m).toFinset (subVerts k h t')

/-- **Bottom-Up (`(h₀, h₂)-bu`) Permutation (`Def 16`):** There exists `t ∈ V_{h₂}(h)` and a
prefix `π₀` of `π` intersecting every `V(h, k, t')` (`t' ∈ V_{h₀}(h, t)`) while disjoint from
`V_{>h₀}(h, k, t)`. -/
def IsBUPerm (k h h₀ h₂ : Nat) (π : List (Fin (thGraph k h).numV)) : Prop :=
  ∃ t : Fin (ternSize h), ternHeight t = h₂ ∧
    ∃ m ≤ π.length,
      (∀ t' ∈ levelTrees h h₀ t, ((π.take m).toFinset ∩ subVerts k h t').Nonempty) ∧
      Disjoint (π.take m).toFinset (gtLevelVerts k h h₀ t)

/-- **Lemma 13 (`lemma13_td_or_bu`):** For `1 ≤ k`, `h₀ + Nat.clog 3 k < h₁ ≤ h`, any permutation
`π` of `V(h, k)` that is not `(h₀, h₁)-td` is `(h₀, h₁ - Nat.clog 3 k)-bu`. -/
theorem lemma13_td_or_bu {k h h₀ h₁ : Nat} (hk : 1 ≤ k) (hgap : h₀ + Nat.clog 3 k < h₁)
    (_hh1 : h₁ ≤ h) {π : List (Fin (thGraph k h).numV)} (hperm : IsPermList Finset.univ π)
    (hntd : ¬ IsTDPerm k h h₀ h₁ π) :
    IsBUPerm k h h₀ (h₁ - Nat.clog 3 k) π := by
  let h₂ := h₁ - Nat.clog 3 k
  have hh02 : h₀ < h₂ := by omega
  have hh21 : h₂ ≤ h₁ := Nat.sub_le _ _
  dsimp only [IsTDPerm] at hntd; push Not at hntd
  obtain ⟨t₀, ht0_h, hfail⟩ := hntd
  let P := fun m => k ≤ ((π.take m).toFinset ∩ gtLevelVerts k h h₀ t₀).card
  have hex : ∃ m ≤ π.length, P m := by
    refine ⟨π.length, le_rfl, ?_⟩
    have htake : (π.take π.length).toFinset = Finset.univ := by
      ext x; simp [List.take_of_length_le le_rfl, hperm.2 x]
    dsimp only [P]; rw [htake, Finset.univ_inter]
    exact gtLevelVerts_card_ge hk (by omega)
  classical
  let m := Nat.find hex
  have hm_spec : m ≤ π.length ∧ P m := Nat.find_spec hex
  have hm_min : ∀ m' < m, ((π.take m').toFinset ∩ gtLevelVerts k h h₀ t₀).card < k := by
    intro m' hm'; by_contra hge
    exact Nat.find_min hex hm' ⟨le_trans (Nat.le_of_lt hm') hm_spec.1, by omega⟩
  have hfail_m := hfail m hm_spec.1 hm_spec.2 hm_min
  have hm_pos : 0 < m := by
    by_contra hm0; have he0 : m = 0 := by omega
    have hcard := hm_spec.2
    dsimp only [P] at hcard; rw [he0, List.take_zero] at hcard; simp at hcard; omega
  let x := π[m - 1]'(by omega)
  have htake_eq : π.take m = π.take (m - 1) ++ [x] := by
    have hm1 : (m - 1) + 1 = m := by omega
    conv_lhs => rw [← hm1]
    exact List.take_succ_eq_append_getElem (by omega)
  have hx_gt : x ∈ gtLevelVerts k h h₀ t₀ := by
    by_contra hnx
    have hprev : ((π.take (m - 1)).toFinset ∩ gtLevelVerts k h h₀ t₀) =
        ((π.take m).toFinset ∩ gtLevelVerts k h h₀ t₀) := by
      ext z; rw [htake_eq]
      simp only [Finset.mem_inter, List.toFinset_append, Finset.mem_union, List.mem_toFinset,
        List.mem_singleton]
      exact ⟨fun ⟨hz1, hz2⟩ => ⟨Or.inl hz1, hz2⟩,
        fun ⟨hz1, hz2⟩ => hz1.elim (fun h1 => ⟨h1, hz2⟩) (fun h1 => False.elim (hnx (h1 ▸ hz2)))⟩
    have hlt := hm_min (m - 1) (by omega); rw [hprev] at hlt
    exact absurd hm_spec.2 (Nat.not_le_of_gt hlt)
  have hprev_lt : ((π.take (m - 1)).toFinset ∩ gtLevelVerts k h h₀ t₀).card < k := hm_min (m - 1) (by omega)
  have hx_not_sub : ∀ t'' ∈ levelTrees h h₀ t₀, x ∉ subVerts k h t'' := by
    intro t'' ht'' hx_sub
    rw [mem_gtLevelVerts hk] at hx_gt; rw [mem_subVerts hk] at hx_sub
    rw [levelTrees, Finset.mem_filter] at ht''
    have h1 := (ternDesc_height_le_and_eq hx_sub).1
    have hx_gt2 : h₀ < ternHeight (bagVert hk x) := hx_gt.2
    rw [ht''.2] at h1; omega
  have hinter_prev : ∀ t'' ∈ levelTrees h h₀ t₀,
      ((π.take (m - 1)).toFinset ∩ subVerts k h t'').Nonempty := by
    intro t'' ht''
    have hne : ((π.take m).toFinset ∩ subVerts k h t'').Nonempty :=
      Finset.not_disjoint_iff_nonempty_inter.mp (hfail_m t'' ht'')
    obtain ⟨z, hz⟩ := hne
    simp only [Finset.mem_inter, htake_eq, List.toFinset_append, Finset.mem_union, List.mem_toFinset,
      List.mem_singleton] at hz
    rcases hz with ⟨hz1 | rfl, hz2⟩
    · exact ⟨z, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hz1, hz2⟩⟩
    · exact False.elim (hx_not_sub t'' ht'' hz2)
  have hex_t1 : ∃ t₁ ∈ levelTrees h h₂ t₀,
      Disjoint (π.take (m - 1)).toFinset (gtLevelVerts k h h₀ t₁) := by
    by_contra hall; push Not at hall
    have hne_each : ∀ t₁ ∈ levelTrees h h₂ t₀,
        ((π.take (m - 1)).toFinset ∩ gtLevelVerts k h h₀ t₁).Nonempty := fun t₁ ht₁ =>
      Finset.not_disjoint_iff_nonempty_inter.mp (hall t₁ ht₁)
    have hdisj_fam : Set.PairwiseDisjoint ↑(levelTrees h h₂ t₀)
        (fun t₁ => (π.take (m - 1)).toFinset ∩ gtLevelVerts k h h₀ t₁) := by
      intro a ha b hb hne
      rw [levelTrees, Finset.mem_coe, Finset.mem_filter] at ha hb
      have hd := ternDesc_disjoint_of_same_height (ha.2.trans hb.2.symm) hne
      simp only [Function.onFun]; rw [Finset.disjoint_left]
      intro z hz1 hz2; rw [Finset.mem_inter, mem_gtLevelVerts hk] at hz1 hz2
      exact Finset.disjoint_left.mp hd hz1.2.1 hz2.2.1
    have hsub_u : (levelTrees h h₂ t₀).biUnion
        (fun t₁ => (π.take (m - 1)).toFinset ∩ gtLevelVerts k h h₀ t₁) ⊆
        (π.take (m - 1)).toFinset ∩ gtLevelVerts k h h₀ t₀ := by
      intro z hz; rw [Finset.mem_biUnion] at hz; obtain ⟨t₁, ht₁, hz1⟩ := hz
      rw [levelTrees, Finset.mem_filter] at ht₁; rw [Finset.mem_inter, mem_gtLevelVerts hk] at hz1 ⊢
      exact ⟨hz1.1, ternDesc_subset_of_mem ht₁.1 hz1.2.1, hz1.2.2⟩
    have hcard_ge : (levelTrees h h₂ t₀).card ≤
        ((π.take (m - 1)).toFinset ∩ gtLevelVerts k h h₀ t₀).card := by
      calc (levelTrees h h₂ t₀).card
          = ∑ _t₁ ∈ levelTrees h h₂ t₀, 1 := by simp
        _ ≤ ∑ t₁ ∈ levelTrees h h₂ t₀,
              ((π.take (m - 1)).toFinset ∩ gtLevelVerts k h h₀ t₁).card :=
            Finset.sum_le_sum fun t₁ ht₁ => Finset.card_pos.mpr (hne_each t₁ ht₁)
        _ = ((levelTrees h h₂ t₀).biUnion
              (fun t₁ => (π.take (m - 1)).toFinset ∩ gtLevelVerts k h h₀ t₁)).card :=
            (Finset.card_biUnion hdisj_fam).symm
        _ ≤ ((π.take (m - 1)).toFinset ∩ gtLevelVerts k h h₀ t₀).card :=
            Finset.card_le_card hsub_u
    have hlev_card : (levelTrees h h₂ t₀).card = 3 ^ (h₁ - h₂) := by
      simpa [levelTrees, ht0_h] using ternDesc_level_card t₀ (by rw [ht0_h]; exact hh21)
    have hpow_ge : k ≤ 3 ^ (h₁ - h₂) := le_trans (Nat.le_pow_clog (by decide) k)
      (Nat.pow_le_pow_right (by decide) (by dsimp [h₂]; omega))
    omega
  obtain ⟨t₁, ht1_mem, ht1_disj⟩ := hex_t1
  rw [levelTrees, Finset.mem_filter] at ht1_mem
  refine ⟨t₁, ht1_mem.2, m - 1, by omega, fun t'' ht'' => ?_, ht1_disj⟩
  rw [levelTrees, Finset.mem_filter] at ht''
  exact hinter_prev t'' (Finset.mem_filter.mpr ⟨ternDesc_subset_of_mem ht1_mem.1 ht''.1, ht''.2⟩)

/-! ## Section 4: `(U, h₀)`-Paths & Top-Down Combinatorial Engine (`Lemmas 14–18`, `Theorem 19`) -/

/-- A `(U, h₀)`-path in `thGraph k h`: path `verts` ending at height `h₀` (`last`), with all
earlier vertices strictly above `h₀`, `(V(P) ∪ anchor(P)) ∩ U = ∅`, `first(P)` adjacent to `U`,
and `V(P) \ {first(P)}` not adjacent to `U`. -/
structure Uh0Path (k h h₀ : Nat) (U : Finset (Fin (thGraph k h).numV)) where
  verts : List (Fin (thGraph k h).numV)
  nonempty : verts ≠ []
  isWalk : ∀ (i : Nat) (hi : i + 1 < verts.length),
    (thGraph k h).adj (verts[i]'(by omega)) (verts[i + 1]'hi) = true
  above_h0 : ∀ hk : 0 < k, ∀ v ∈ verts.dropLast, h₀ < vertHeight hk v
  last_h0 : ∀ hk : 0 < k, vertHeight hk (verts.getLast nonempty) = h₀
  disjoint_U : ∀ hk : 0 < k,
    Disjoint (verts.toFinset ∪ subVerts k h (bagVert hk (verts.getLast nonempty))) U
  first_adj_U : ∃ u ∈ U, (thGraph k h).adj (verts.head nonempty) u = true
  tail_not_adj_U : ∀ v ∈ verts.tail, ∀ u ∈ U, (thGraph k h).adj v u = false

/-- First vertex of a `Uh0Path`. -/
def Uh0Path.first {k h h₀ : Nat} {U : Finset (Fin (thGraph k h).numV)} (P : Uh0Path k h h₀ U) :
    Fin (thGraph k h).numV :=
  P.verts.head P.nonempty

/-- Last vertex of a `Uh0Path`. -/
def Uh0Path.last {k h h₀ : Nat} {U : Finset (Fin (thGraph k h).numV)} (P : Uh0Path k h h₀ U) :
    Fin (thGraph k h).numV :=
  P.verts.getLast P.nonempty

/-- Vertex set of `P`. -/
def Uh0Path.vertSet {k h h₀ : Nat} {U : Finset (Fin (thGraph k h).numV)} (P : Uh0Path k h h₀ U) :
    Finset (Fin (thGraph k h).numV) :=
  P.verts.toFinset

/-- An independent family of `(U, h₀)`-paths (`Def 17`). -/
def IsIndepPaths {k h h₀ : Nat} {U : Finset (Fin (thGraph k h).numV)}
    (ps : List (Uh0Path k h h₀ U)) : Prop :=
  (ps.map Uh0Path.first).Nodup ∧
  (∀ P ∈ ps, ∀ Q ∈ ps, (thGraph k h).adj P.first Q.first = false) ∧
  (∀ P ∈ ps, ∀ Q ∈ ps, ∀ u ∈ U, ∀ v ∈ U,
    (thGraph k h).adj P.first u = true → (thGraph k h).adj Q.first v = true →
    (thGraph k h).adj u v = false) ∧
  (∀ P ∈ ps, ∀ Q ∈ ps, ∀ u ∈ U,
    (thGraph k h).adj P.first u = true → (thGraph k h).adj Q.first u = true → P.first = Q.first)

/-- Unified helper: from any walk `vs` ending at `(t₀, j) ∈ subVerts k h t₀` (`t₀ ∈ V_{h₀}`,
`subVerts k h t₀` disjoint from `U`) whose head is in `U` or adjacent to `U`, take the suffix after
the last vertex in `U` and then from the last vertex adjacent to `U`, producing a `Uh0Path`. -/
private theorem build_uh0Path_from_walk {k h h₀ : Nat} (hk : 0 < k)
    {U : Finset (Fin (thGraph k h).numV)} {t₀ : Fin (ternSize h)} (ht0 : ternHeight t₀ = h₀)
    (hSdisj : Disjoint (subVerts k h t₀) U) (j : Fin k)
    (vs : List (Fin (thGraph k h).numV)) (hne : vs ≠ [])
    (hwalk : ∀ (i : Nat) (hi : i + 1 < vs.length),
      (thGraph k h).adj (vs[i]'(by omega)) (vs[i + 1]'hi) = true)
    (hlast : vs.getLast hne = packVert (ternSize h) k t₀ j)
    (habove : ∀ v ∈ vs.dropLast, h₀ < vertHeight hk v)
    (hhd_adj : vs.head hne ∈ U ∨ ∃ u ∈ U, (thGraph k h).adj (vs.head hne) u = true) :
    ∃ P : Uh0Path k h h₀ U, P.verts ⊆ vs := by
  classical
  have hlast_nin : vs.getLast hne ∉ U := fun hm =>
    Finset.disjoint_left.mp hSdisj ((mem_subVerts hk).mpr (by
      rw [hlast]; simpa [bagVert] using self_mem_ternDesc t₀)) hm
  let goodIdx : Finset Nat := (Finset.range vs.length).filter fun idx =>
    if hi : idx < vs.length then
      (∀ r, idx ≤ r → (hr : r < vs.length) → vs[r]'hr ∉ U) ∧
      ∃ u ∈ U, (thGraph k h).adj (vs[idx]'hi) u = true
    else False
  have hgood_ne : goodIdx.Nonempty := by
    by_cases hexU : ∃ idx : Nat, ∃ hi : idx < vs.length, vs[idx]'hi ∈ U
    · let inU := (Finset.range vs.length).filter fun idx =>
        if hi : idx < vs.length then vs[idx]'hi ∈ U else False
      have hinU_ne : inU.Nonempty := by
        obtain ⟨idx, hi, hin⟩ := hexU
        exact ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, by
          change (if _ : idx < vs.length then _ else False); simp only [hi, ↓reduceDIte]; exact hin⟩⟩
      let r0 := inU.max' hinU_ne
      have hr0_mem := Finset.mem_filter.mp (Finset.max'_mem inU hinU_ne)
      have hr0_lt : r0 < vs.length := Finset.mem_range.mp hr0_mem.1
      have hr0_in : vs[r0]'hr0_lt ∈ U := by
        have h2 := hr0_mem.2
        change (if _ : r0 < vs.length then _ else False) at h2
        simp only [hr0_lt, ↓reduceDIte] at h2
        exact h2
      have hr0_next : r0 + 1 < vs.length := by
        by_contra hge
        have hlast_r : r0 = vs.length - 1 := by omega
        have heq : vs[r0]'hr0_lt = vs.getLast hne := by
          rw [List.getLast_eq_getElem hne]; congr 1
        exact hlast_nin (heq ▸ hr0_in)
      refine ⟨r0 + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr0_next, ?_⟩⟩
      change (if _ : r0 + 1 < vs.length then _ else False)
      simp only [hr0_next, ↓reduceDIte]
      refine ⟨fun r hr1 hr => fun hrU => ?_, vs[r0]'hr0_lt, hr0_in,
        show (thGraph k h).adj (vs[r0 + 1]'hr0_next) (vs[r0]'hr0_lt) = true from by
          rw [(thGraph k h).symm]; exact hwalk r0 hr0_next⟩
      have hle := Finset.le_max' inU r (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr,
        by change (if _ : r < vs.length then _ else False); simp only [hr, ↓reduceDIte]; exact hrU⟩)
      omega
    · obtain ⟨u, hu, hadj⟩ := hhd_adj.resolve_left (fun hm =>
        hexU ⟨0, List.length_pos_of_ne_nil hne, by simpa [List.head_eq_getElem] using hm⟩)
      refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (List.length_pos_of_ne_nil hne), ?_⟩⟩
      change (if _ : 0 < vs.length then _ else False)
      simp only [List.length_pos_of_ne_nil hne, ↓reduceDIte]
      exact ⟨fun r _ hr hm => hexU ⟨r, hr, hm⟩, u, hu,
        by simpa [List.head_eq_getElem] using hadj⟩
  let m := goodIdx.max' hgood_ne
  have hm_mem := Finset.mem_filter.mp (Finset.max'_mem goodIdx hgood_ne)
  have hm_lt : m < vs.length := Finset.mem_range.mp hm_mem.1
  have hm_spec : (∀ r, m ≤ r → (hr : r < vs.length) → vs[r]'hr ∉ U) ∧
      ∃ u ∈ U, (thGraph k h).adj (vs[m]'hm_lt) u = true := by
    have h2 := hm_mem.2
    change (if _ : m < vs.length then _ else False) at h2
    simp only [hm_lt, ↓reduceDIte] at h2
    exact h2
  let suf := vs.drop m
  have hsuf_len : suf.length = vs.length - m := List.length_drop
  have hsuf_ne : suf ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hsuf_last : suf.getLast hsuf_ne = vs.getLast hne := by
    rw [List.getLast_eq_getElem hsuf_ne, List.getLast_eq_getElem hne]
    simp only [suf, List.getElem_drop, hsuf_len]; congr 1; omega
  have hsuf_head : suf.head hsuf_ne = vs[m]'hm_lt := by simp [suf, List.head_drop]
  refine ⟨{
    verts := suf
    nonempty := hsuf_ne
    isWalk := fun i hi => by
      have hi' : m + i + 1 < vs.length := by rw [hsuf_len] at hi; omega
      simpa [suf, List.getElem_drop, Nat.add_assoc] using hwalk (m + i) hi'
    above_h0 := fun hk' v hv => by
      apply habove v
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hv
      rw [List.length_dropLast, hsuf_len] at hr
      rw [List.mem_iff_getElem]
      exact ⟨m + r, by rw [List.length_dropLast]; omega, by simp [suf, List.getElem_drop]⟩
    last_h0 := fun hk' => by
      rw [hsuf_last, hlast]
      change ternHeight (bagVert hk' (packVert (ternSize h) k t₀ j)) = h₀
      simpa [bagVert] using ht0
    disjoint_U := fun hk' => by
      rw [Finset.disjoint_union_left]
      refine ⟨Finset.disjoint_left.mpr fun v hv hvU => ?_, ?_⟩
      · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hv)
        have hmr : m + r < vs.length := by rw [hsuf_len] at hr; omega
        exact hm_spec.1 (m + r) (by omega) hmr (by simpa [suf, List.getElem_drop] using hvU)
      · rw [hsuf_last, hlast]
        have heq_bag : bagVert hk' (packVert (ternSize h) k t₀ j) = t₀ := vertFst_packVert hk' t₀ j
        rw [heq_bag]; exact hSdisj
    first_adj_U := by rw [hsuf_head]; exact hm_spec.2
    tail_not_adj_U := fun v hv u hu => by
      by_contra hbad
      have hadj := Bool.eq_true_of_not_eq_false hbad
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hv
      have hr' : m + (r + 1) < vs.length := by
        rw [List.length_tail, hsuf_len] at hr; omega
      have hv_eq : suf.tail[r] = vs[m + (r + 1)]'hr' := by
        simp only [suf, List.getElem_tail, List.getElem_drop]
      rw [hv_eq] at hadj
      have hin : m + (r + 1) ∈ goodIdx := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr', ?_⟩
        change (if _ : m + (r + 1) < vs.length then _ else False)
        simp only [hr', ↓reduceDIte]
        exact ⟨fun r' hr1 hr'' => hm_spec.1 r' (by omega) hr'', u, hu, hadj⟩
      have hle := Finset.le_max' goodIdx _ hin
      dsimp only [m] at hle; omega
  }, fun v hv => List.mem_of_mem_drop hv⟩

/-- **Lemma 14 (`lemma14_indep_index1`):** Given a connected `U₀ ⊆ V(h)`, `W₀ = U₀ × [k]`,
`S = V(h, k, t₀) ⊆ W₀` (`t₀ ∈ V_{h₀}(h)`, `S ∩ U = ∅`), and `(t₁, i) ∈ W₀ ∩ V_{>h₀}` with
`(t₁, i) ∈ U` or adjacent to `U`, there is a `(U, h₀)`-path `P` with `V(P) ⊆ W₀ ∩ (V(h) × {i})`. -/
theorem lemma14_indep_index1 {k h h₀ : Nat} (hk : 0 < k)
    {U : Finset (Fin (thGraph k h).numV)} {U₀ : Finset (Fin (ternSize h))}
    (hconn : (completeTernary h).IsConnectedOn U₀)
    {t₀ : Fin (ternSize h)} (ht0_h : ternHeight t₀ = h₀) (ht0U : t₀ ∈ U₀)
    (hSdisj : Disjoint (subVerts k h t₀) U)
    {t₁ : Fin (ternSize h)} (ht1U : t₁ ∈ U₀) (ht1_h : h₀ < ternHeight t₁) (i : Fin k)
    (hseed : packVert (ternSize h) k t₁ i ∈ U ∨
      ∃ u ∈ U, (thGraph k h).adj (packVert (ternSize h) k t₁ i) u = true) :
    ∃ P : Uh0Path k h h₀ U, P.vertSet ⊆ liftVerts k h U₀ ∧
      ∀ v ∈ P.vertSet, idxVert hk v = i := by
  obtain ⟨w, hw_above⟩ := exists_above_h0_ternWalk hconn ht1U ht0U ht1_h ht0_h
  let ws := walkVerts w
  obtain ⟨hne_w, hhead_w, hlast_w⟩ := walkVerts_endpoints w
  have hne_w' : ws ≠ [] := hne_w
  let vs := ws.map (fun t => packVert (ternSize h) k t i)
  have hvs_ne : vs ≠ [] := by simp [vs, hne_w']
  have hvs_walk : ∀ (r : Nat) (hr : r + 1 < vs.length),
      (thGraph k h).adj (vs[r]'(by omega)) (vs[r + 1]'hr) = true := fun r hr => by
    simp only [vs, List.getElem_map]
    exact thGraph_adj_pack_right hk i (walkVerts_adj w r (by simpa [vs] using hr))
  have hvs_above : ∀ v ∈ vs.dropLast, h₀ < vertHeight hk v := fun v hv => by
    obtain ⟨r, hr_dl, rfl⟩ := List.mem_iff_getElem.mp hv
    have hr := hr_dl
    rw [List.length_dropLast] at hr
    have hr' : r < ws.length - 1 := by simpa [vs] using hr
    have hvw : ws[r]'(by omega) ∈ ws.dropLast := by
      rw [List.mem_iff_getElem]; exact ⟨r, by rw [List.length_dropLast]; exact hr', by simp [List.getElem_dropLast]⟩
    rw [List.getElem_dropLast hr_dl]
    dsimp only [vs]; rw [List.getElem_map]
    change h₀ < ternHeight (bagVert hk _); simpa [bagVert] using hw_above _ hvw
  have hvs_last : vs.getLast hvs_ne = packVert (ternSize h) k t₀ i := by
    have hlw : ws.getLast hne_w' = t₀ := hlast_w
    simp [vs, List.getLast_map, hlw]
  have hvs_hd : vs.head hvs_ne ∈ U ∨ ∃ u ∈ U, (thGraph k h).adj (vs.head hvs_ne) u = true := by
    have hhw : ws.head hne_w' = t₁ := hhead_w
    simpa [vs, List.head_map, hhw] using hseed
  obtain ⟨P, hP_sub⟩ := build_uh0Path_from_walk hk ht0_h hSdisj i vs hvs_ne hvs_walk
    hvs_last hvs_above hvs_hd
  refine ⟨P, fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp (hP_sub (List.mem_toFinset.mp hv))
    exact (mem_liftVerts hk).mpr (by simpa [bagVert] using walkVerts_mem_S w ht')
  · obtain ⟨t', _, rfl⟩ := List.mem_map.mp (hP_sub (List.mem_toFinset.mp hv))
    exact vertSnd_packVert hk t' i

/-- Greedy 1D spacing on `Fin k`: extract `I₀ ⊆ I` with pairwise distance `≥ 4` and `I.card ≤ 7 * I₀.card`. -/
theorem greedy_index_spacing {k : Nat} (I : Finset (Fin k)) :
    ∃ I₀ ⊆ I, (∀ a ∈ I₀, ∀ b ∈ I₀, a ≠ b → 4 ≤ (if a.1 < b.1 then b.1 - a.1 else a.1 - b.1)) ∧
      I.card ≤ 7 * I₀.card := by
  classical
  have haux : ∀ (n : Nat) (A : Finset (Fin k)), A.card ≤ n →
      ∃ I₀ ⊆ A, (∀ a ∈ I₀, ∀ b ∈ I₀, a ≠ b → 4 ≤ (if a.1 < b.1 then b.1 - a.1 else a.1 - b.1)) ∧
        A.card ≤ 7 * I₀.card := by
    intro n; induction n with
    | zero =>
        intro A hA; have he : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hA)
        subst he
        exact ⟨∅, Finset.Subset.refl _, fun _ h => False.elim (Finset.notMem_empty _ h), by simp⟩
    | succ n ih =>
        intro A hA
        by_cases hne : A.Nonempty
        · obtain ⟨a, ha⟩ := hne
          let ball := A.filter fun b => (if a.1 < b.1 then b.1 - a.1 else a.1 - b.1) ≤ 3
          let A' := A \ ball
          have ha_ball : a ∈ ball := Finset.mem_filter.mpr ⟨ha, by simp⟩
          have hball_card : ball.card ≤ 7 := by
            have hsub : ball.image Fin.val ⊆ Finset.Icc (a.1 - 3) (a.1 + 3) := by
              intro m hm; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hm
              have hb' := (Finset.mem_filter.mp hb).2
              rw [Finset.mem_Icc]; split_ifs at hb' <;> omega
            have h1 := Nat.le_trans (Finset.card_le_card hsub) (le_of_eq (Nat.card_Icc (a.1 - 3) (a.1 + 3)))
            rw [Finset.card_image_of_injective ball Fin.val_injective] at h1
            omega
          have hcard_lt : A'.card < A.card := Finset.card_lt_card
            ⟨Finset.sdiff_subset, fun hsub => Finset.notMem_sdiff_of_mem_right ha_ball (hsub ha)⟩
          obtain ⟨I', hI'sub, hI'sp, hI'card⟩ := ih A' (by omega)
          refine ⟨insert a I', Finset.insert_subset_iff.mpr ⟨ha, hI'sub.trans Finset.sdiff_subset⟩, ?_, ?_⟩
          · intro x hx y hy hxy
            rcases Finset.mem_insert.mp hx with rfl | hx' <;>
              rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact False.elim (hxy rfl)
            · have hnb := (Finset.mem_sdiff.mp (hI'sub hy')).2
              by_contra hlt; exact hnb (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hI'sub hy')).1, by omega⟩)
            · have hnb := (Finset.mem_sdiff.mp (hI'sub hx')).2
              by_contra hlt; apply hnb (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hI'sub hx')).1, ?_⟩)
              split_ifs at hlt ⊢ <;> omega
            · exact hI'sp x hx' y hy' hxy
          · have ha_nin : a ∉ I' := fun hm => (Finset.mem_sdiff.mp (hI'sub hm)).2 ha_ball
            rw [Finset.card_insert_of_notMem ha_nin, Nat.mul_add, Nat.mul_one]
            have hA_eq : A'.card + ball.card = A.card := by
              have htmp := Finset.card_sdiff_add_card_inter A ball
              rwa [Finset.inter_eq_right.mpr (Finset.filter_subset _ A)] at htmp
            omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
          exact ⟨∅, Finset.Subset.refl _, fun _ h => False.elim (Finset.notMem_empty _ h), by simp⟩
  exact haux I.card I le_rfl

/-- Walk of length `≤ 3` in `completeTernary h` between `u` and `v`. -/
def ReachLe3 (h : Nat) (u v : Fin (ternSize h)) : Prop :=
  u = v ∨ ternAdj h u v = true ∨
  (∃ z, ternAdj h u z = true ∧ ternAdj h z v = true) ∨
  (∃ z₁ z₂, ternAdj h u z₁ = true ∧ ternAdj h z₁ z₂ = true ∧ ternAdj h z₂ v = true)

instance (h : Nat) (u v : Fin (ternSize h)) : Decidable (ReachLe3 h u v) := by
  unfold ReachLe3
  infer_instance

/-- Project any `≤ 3`-step walk in `thGraph k h` down to `ReachLe3 h` on `bagVert` coordinates. -/
private theorem reachLe3_of_thGraph_step3 {k h : Nat} (hk : 0 < k) {u v : Fin (thGraph k h).numV}
    (hstep : (thGraph k h).adj u v = true ∨
      (∃ z, (thGraph k h).adj u z = true ∧ (thGraph k h).adj z v = true) ∨
      (∃ z₁ z₂, (thGraph k h).adj u z₁ = true ∧ (thGraph k h).adj z₁ z₂ = true ∧
        (thGraph k h).adj z₂ v = true)) :
    ReachLe3 h (bagVert hk u) (bagVert hk v) := by
  rcases hstep with huv | ⟨z, huz, hzv⟩ | ⟨z₁, z₂, huz1, hz12, hz2v⟩
  · rcases (thGraph_adj_coords hk huv).1 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  · rcases (thGraph_adj_coords hk huz).1 with h1 | h1 <;>
      rcases (thGraph_adj_coords hk hzv).1 with h2 | h2
    · exact Or.inl (h1.trans h2)
    · exact Or.inr (Or.inl (by rw [h1]; exact h2))
    · exact Or.inr (Or.inl (by rw [← h2]; exact h1))
    · exact Or.inr (Or.inr (Or.inl ⟨bagVert hk z, h1, h2⟩))
  · rcases (thGraph_adj_coords hk huz1).1 with h1 | h1 <;>
      rcases (thGraph_adj_coords hk hz12).1 with h2 | h2 <;>
      rcases (thGraph_adj_coords hk hz2v).1 with h3 | h3
    · exact Or.inl (h1.trans (h2.trans h3))
    · exact Or.inr (Or.inl (by rw [h1, h2]; exact h3))
    · exact Or.inr (Or.inl (by rw [h1, ← h3]; exact h2))
    · exact Or.inr (Or.inr (Or.inl ⟨bagVert hk z₂, by rw [h1]; exact h2, h3⟩))
    · exact Or.inr (Or.inl (by rw [← h3, ← h2]; exact h1))
    · exact Or.inr (Or.inr (Or.inl ⟨bagVert hk z₁, h1, by rw [h2]; exact h3⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨bagVert hk z₁, h1, by rw [← h3]; exact h2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨bagVert hk z₁, bagVert hk z₂, h1, h2, h3⟩))

private theorem indepPaths_of_dist4_aux {k h h₀ : Nat} {U : Finset (Fin (thGraph k h).numV)}
    (ps : List (Uh0Path k h h₀ U)) (hnod : (ps.map Uh0Path.first).Nodup)
    (hdist4 : ∀ P ∈ ps, ∀ Q ∈ ps, P.first ≠ Q.first →
      ¬ ((thGraph k h).adj P.first Q.first = true ∨
        (∃ z, (thGraph k h).adj P.first z = true ∧ (thGraph k h).adj z Q.first = true) ∨
        (∃ z₁ z₂, (thGraph k h).adj P.first z₁ = true ∧ (thGraph k h).adj z₁ z₂ = true ∧
          (thGraph k h).adj z₂ Q.first = true))) :
    IsIndepPaths ps := by
  refine ⟨hnod, ?_, ?_, ?_⟩
  · intro P hP Q hQ
    by_cases heq : P.first = Q.first
    · rw [heq]; exact (thGraph k h).loopless _
    · exact Bool.eq_false_of_not_eq_true fun h => hdist4 P hP Q hQ heq (Or.inl h)
  · intro P hP Q hQ u _ v _ hPu hQv
    by_cases heq : P.first = Q.first
    · rw [heq] at hPu; exact thGraph_triangle_free (by rw [(thGraph k h).symm]; exact hPu) hQv
    · by_contra huv
      exact hdist4 P hP Q hQ heq (Or.inr (Or.inr ⟨u, v, hPu, Bool.eq_true_of_not_eq_false huv,
        by rw [(thGraph k h).symm]; exact hQv⟩))
  · intro P hP Q hQ u _ hPu hQu
    by_contra hne
    exact hdist4 P hP Q hQ hne (Or.inr (Or.inl ⟨u, hPu, by rw [(thGraph k h).symm]; exact hQu⟩))

private theorem idx_dist_le_three {k h : Nat} (hk : 0 < k) {u v : Fin (thGraph k h).numV}
    (hstep : (thGraph k h).adj u v = true ∨
      (∃ z, (thGraph k h).adj u z = true ∧ (thGraph k h).adj z v = true) ∨
      (∃ z₁ z₂, (thGraph k h).adj u z₁ = true ∧ (thGraph k h).adj z₁ z₂ = true ∧
        (thGraph k h).adj z₂ v = true)) :
    (if (idxVert hk u).1 < (idxVert hk v).1 then (idxVert hk v).1 - (idxVert hk u).1
      else (idxVert hk u).1 - (idxVert hk v).1) ≤ 3 := by
  rcases hstep with huv | ⟨z, huz, hzv⟩ | ⟨z₁, z₂, huz1, hz12, hz2v⟩
  · have := (thGraph_adj_coords hk huv).2.2; split_ifs <;> omega
  · have := (thGraph_adj_coords hk huz).2.2; have := (thGraph_adj_coords hk hzv).2.2; split_ifs <;> omega
  · have := (thGraph_adj_coords hk huz1).2.2; have := (thGraph_adj_coords hk hz12).2.2
    have := (thGraph_adj_coords hk hz2v).2.2; split_ifs <;> omega

/-- **Lemma 15 (`lemma15_indep_index2`):** Given `U₀` connected, `S ∈ S_{h₀}(h, k)` inside
`W₀ = U₀ × [k]` disjoint from `U`, and `I`, there exists an independent family `ps` of
`(U, h₀)`-paths inside `W₀` with `I.card ≤ 7 * ps.length`. -/
theorem lemma15_indep_index2 {k h h₀ : Nat} (hk : 0 < k)
    {U : Finset (Fin (thGraph k h).numV)} {U₀ : Finset (Fin (ternSize h))}
    (hconn : (completeTernary h).IsConnectedOn U₀)
    {t₀ : Fin (ternSize h)} (ht0_h : ternHeight t₀ = h₀) (ht0U : t₀ ∈ U₀)
    (hSdisj : Disjoint (subVerts k h t₀) U)
    (I : Finset (Fin k))
    (hI : ∀ i ∈ I, ∃ t₁ ∈ U₀, h₀ < ternHeight t₁ ∧
      (packVert (ternSize h) k t₁ i ∈ U ∨
        ∃ u ∈ U, (thGraph k h).adj (packVert (ternSize h) k t₁ i) u = true)) :
    ∃ ps : List (Uh0Path k h h₀ U), IsIndepPaths ps ∧
      (∀ P ∈ ps, P.vertSet ⊆ liftVerts k h U₀) ∧ I.card ≤ 7 * ps.length := by
  classical
  obtain ⟨I₀, hI₀_sub, hI₀_sp, hI₀_card⟩ := greedy_index_spacing I
  have hP_each : ∀ i : Fin k, i ∈ I₀ →
      ∃ P : Uh0Path k h h₀ U, P.vertSet ⊆ liftVerts k h U₀ ∧ ∀ v ∈ P.vertSet, idxVert hk v = i := by
    intro i hi; obtain ⟨t₁, ht1U, ht1_h, hseed⟩ := hI i (hI₀_sub hi)
    exact lemma14_indep_index1 hk hconn ht0_h ht0U hSdisj ht1U ht1_h i hseed
  let ps : List (Uh0Path k h h₀ U) :=
    I₀.toList.attach.map fun ⟨i, hi⟩ => Classical.choose (hP_each i (Finset.mem_toList.mp hi))
  have hps_spec : ∀ (P : Uh0Path k h h₀ U), P ∈ ps →
      ∃ i ∈ I₀, P.vertSet ⊆ liftVerts k h U₀ ∧ ∀ v ∈ P.vertSet, idxVert hk v = i := by
    intro P hP; obtain ⟨⟨i, hi⟩, _, rfl⟩ := List.mem_map.mp hP
    exact ⟨i, Finset.mem_toList.mp hi, Classical.choose_spec (hP_each i (Finset.mem_toList.mp hi))⟩
  have hnod : (ps.map Uh0Path.first).Nodup := by
    have hinj : ∀ a ∈ I₀.toList.attach, ∀ b ∈ I₀.toList.attach,
        (Classical.choose (hP_each a.1 (Finset.mem_toList.mp a.2))).first =
        (Classical.choose (hP_each b.1 (Finset.mem_toList.mp b.2))).first → a = b := by
      intro a _ b _ heq
      let Pa := Classical.choose (hP_each a.1 (Finset.mem_toList.mp a.2))
      let Pb := Classical.choose (hP_each b.1 (Finset.mem_toList.mp b.2))
      have ha := (Classical.choose_spec (hP_each a.1 (Finset.mem_toList.mp a.2))).2 Pa.first
        (List.mem_toFinset.mpr (List.head_mem Pa.nonempty))
      have hb := (Classical.choose_spec (hP_each b.1 (Finset.mem_toList.mp b.2))).2 Pb.first
        (List.mem_toFinset.mpr (List.head_mem Pb.nonempty))
      exact Subtype.ext (ha.symm.trans (congrArg (idxVert hk) heq |>.trans hb))
    rw [List.map_map]; exact List.Nodup.map_on hinj (List.nodup_attach.mpr I₀.nodup_toList)
  refine ⟨ps, indepPaths_of_dist4_aux ps hnod fun P hP Q hQ hne hstep => ?_,
    fun P hP => (hps_spec P hP).choose_spec.2.1, ?_⟩
  · obtain ⟨i, hi, _, hPi⟩ := hps_spec P hP
    obtain ⟨j, hj, _, hQj⟩ := hps_spec Q hQ
    have hp1 := hPi P.first (List.mem_toFinset.mpr (List.head_mem _))
    have hq1 := hQj Q.first (List.mem_toFinset.mpr (List.head_mem _))
    have hij_ne : i ≠ j := fun he => by
      have : idxVert hk P.first = idxVert hk Q.first := hp1.trans (he.trans hq1.symm)
      obtain ⟨⟨i', hi'⟩, _, rfl⟩ := List.mem_map.mp hP
      obtain ⟨⟨j', hj'⟩, _, rfl⟩ := List.mem_map.mp hQ
      let Pi' := Classical.choose (hP_each i' (Finset.mem_toList.mp hi'))
      let Pj' := Classical.choose (hP_each j' (Finset.mem_toList.mp hj'))
      have h1 : i' = j' := by
        have ha := (Classical.choose_spec (hP_each i' (Finset.mem_toList.mp hi'))).2 Pi'.first
          (List.mem_toFinset.mpr (List.head_mem Pi'.nonempty))
        have hb := (Classical.choose_spec (hP_each j' (Finset.mem_toList.mp hj'))).2 Pj'.first
          (List.mem_toFinset.mpr (List.head_mem Pj'.nonempty))
        exact ha.symm.trans (this.trans hb)
      subst h1; exact hne rfl
    have hd4 := hI₀_sp i hi j hj hij_ne
    have hd3 := idx_dist_le_three hk hstep
    rw [hp1, hq1] at hd3; omega
  · rw [show ps.length = I₀.card by simp [ps, Finset.length_toList]]; exact hI₀_card

/-- Ball of radius `≤ 3` around `t` inside `completeTernary h` has cardinality at most `65`. -/
theorem ternBall3_card_le {h : Nat} (t : Fin (ternSize h)) :
    (Finset.univ.filter fun u : Fin (ternSize h) => ReachLe3 h t u).card ≤ 65 := by
  classical
  have hdeg := (completeTernary_deg_bounds h).2
  let B0 : Finset (Fin (ternSize h)) := {t}
  let B1 : Finset (Fin (ternSize h)) := (completeTernary h).neighbors t
  let B2 : Finset (Fin (ternSize h)) := B1.biUnion fun v => ((completeTernary h).neighbors v).erase t
  let B3 : Finset (Fin (ternSize h)) := B2.biUnion fun w => (completeTernary h).neighbors w
  have hsub : (Finset.univ.filter fun u => ReachLe3 h t u) ⊆ B0 ∪ B1 ∪ B2 ∪ B3 := by
    intro u hu
    rcases (Finset.mem_filter.mp hu).2 with rfl | h1 | ⟨z, htz, hzu⟩ | ⟨z₁, z₂, htz1, hz12, hz2u⟩
    · simp [B0]
    · simp [B1, (completeTernary h).mem_neighbors.mpr h1]
    · by_cases hut : u = t
      · simp [B0, hut]
      · simp only [Finset.mem_union]; left; right
        exact Finset.mem_biUnion.mpr ⟨z, (completeTernary h).mem_neighbors.mpr htz,
          Finset.mem_erase.mpr ⟨hut, (completeTernary h).mem_neighbors.mpr hzu⟩⟩
    · by_cases hz2t : z₂ = t
      · simp only [Finset.mem_union]; left; left; right
        exact (completeTernary h).mem_neighbors.mpr (hz2t ▸ hz2u)
      · simp only [Finset.mem_union]; right
        exact Finset.mem_biUnion.mpr ⟨z₂, Finset.mem_biUnion.mpr ⟨z₁,
          (completeTernary h).mem_neighbors.mpr htz1,
          Finset.mem_erase.mpr ⟨hz2t, (completeTernary h).mem_neighbors.mpr hz12⟩⟩,
          (completeTernary h).mem_neighbors.mpr hz2u⟩
  have c0 : B0.card ≤ 1 := by simp [B0]
  have c1 : B1.card ≤ 4 := hdeg t
  have c2 : B2.card ≤ 12 := by
    refine Nat.le_trans Finset.card_biUnion_le ?_
    have hsum : ∑ v ∈ B1, (((completeTernary h).neighbors v).erase t).card ≤ ∑ _v ∈ B1, 3 := by
      refine Finset.sum_le_sum fun v hv => ?_
      have htv : t ∈ (completeTernary h).neighbors v := (completeTernary h).mem_neighbors.mpr
        (by rw [(completeTernary h).symm]; exact (completeTernary h).mem_neighbors.mp hv)
      have hdv := hdeg v; have := Finset.card_erase_add_one htv; dsimp only [SGraph.deg] at hdv; omega
    have hsum_nat : (∑ _v ∈ B1, 3) = B1.card * 3 := Finset.sum_const_nat fun _ _ => rfl
    omega
  have c3 : B3.card ≤ 48 := by
    refine Nat.le_trans Finset.card_biUnion_le ?_
    have hsum : ∑ w ∈ B2, ((completeTernary h).neighbors w).card ≤ ∑ _w ∈ B2, 4 :=
      Finset.sum_le_sum fun w _ => hdeg w
    have hsum_nat : (∑ _w ∈ B2, 4) = B2.card * 4 := Finset.sum_const_nat fun _ _ => rfl
    omega
  have htot := Nat.le_trans (Finset.card_le_card hsub)
    (Nat.le_trans (Finset.card_union_le _ _) (Nat.add_le_add
      (Nat.le_trans (Finset.card_union_le _ _) (Nat.add_le_add
        (Nat.le_trans (Finset.card_union_le _ _) (Nat.add_le_add c0 c1)) c2)) c3))
  omega

/-- Greedy 3-ball independent extraction on `completeTernary h`: `B.card ≤ 65 * B₀.card`. -/
theorem greedy_tern_spacing {h : Nat} (B : Finset (Fin (ternSize h))) :
    ∃ B₀ ⊆ B, (∀ t₁ ∈ B₀, ∀ t₂ ∈ B₀, t₁ ≠ t₂ → ¬ ReachLe3 h t₁ t₂) ∧
      B.card ≤ 65 * B₀.card := by
  classical
  have haux : ∀ (n : Nat) (A : Finset (Fin (ternSize h))), A.card ≤ n →
      ∃ B₀ ⊆ A, (∀ t₁ ∈ B₀, ∀ t₂ ∈ B₀, t₁ ≠ t₂ → ¬ ReachLe3 h t₁ t₂) ∧
        A.card ≤ 65 * B₀.card := by
    intro n; induction n with
    | zero =>
        intro A hA; have he : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hA)
        subst he
        exact ⟨∅, Finset.Subset.refl _, fun _ h => False.elim (Finset.notMem_empty _ h), by simp⟩
    | succ n ih =>
        intro A hA
        by_cases hne : A.Nonempty
        · obtain ⟨t, ht⟩ := hne
          let ball := A.filter fun u => ReachLe3 h t u
          let A' := A \ ball
          have ht_ball : t ∈ ball := Finset.mem_filter.mpr ⟨ht, Or.inl rfl⟩
          have hball_card : ball.card ≤ 65 := Nat.le_trans
            (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)))
            (ternBall3_card_le t)
          have hcard_lt : A'.card < A.card := Finset.card_lt_card
            ⟨Finset.sdiff_subset, fun hsub => Finset.notMem_sdiff_of_mem_right ht_ball (hsub ht)⟩
          obtain ⟨B', hB'sub, hB'sp, hB'card⟩ := ih A' (by omega)
          have hreach_symm : ∀ a b : Fin (ternSize h), ReachLe3 h a b → ReachLe3 h b a := by
            intro a b hr
            rcases hr with rfl | h1 | ⟨z, h1, h2⟩ | ⟨z₁, z₂, h1, h2, h3⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (by rw [ternAdj_symm]; exact h1))
            · exact Or.inr (Or.inr (Or.inl ⟨z, by rw [ternAdj_symm]; exact h2, by rw [ternAdj_symm]; exact h1⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨z₂, z₁, by rw [ternAdj_symm]; exact h3,
                by rw [ternAdj_symm]; exact h2, by rw [ternAdj_symm]; exact h1⟩))
          refine ⟨insert t B', Finset.insert_subset_iff.mpr ⟨ht, hB'sub.trans Finset.sdiff_subset⟩, ?_, ?_⟩
          · intro x hx y hy hxy hr
            rcases Finset.mem_insert.mp hx with hx_eq | hx' <;>
              rcases Finset.mem_insert.mp hy with hy_eq | hy'
            · exact hxy (hx_eq.trans hy_eq.symm)
            · rw [hx_eq] at hr
              exact (Finset.mem_sdiff.mp (hB'sub hy')).2
                (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hB'sub hy')).1, hr⟩)
            · rw [hy_eq] at hr
              exact (Finset.mem_sdiff.mp (hB'sub hx')).2
                (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hB'sub hx')).1, hreach_symm x t hr⟩)
            · exact hB'sp x hx' y hy' hxy hr
          · have ht_nin : t ∉ B' := fun hm => (Finset.mem_sdiff.mp (hB'sub hm)).2 ht_ball
            rw [Finset.card_insert_of_notMem ht_nin, Nat.mul_add, Nat.mul_one]
            have hA_eq : A'.card + ball.card = A.card := by
              have htmp := Finset.card_sdiff_add_card_inter A ball
              rwa [Finset.inter_eq_right.mpr (Finset.filter_subset _ A)] at htmp
            omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
          exact ⟨∅, Finset.Subset.refl _, fun _ h => False.elim (Finset.notMem_empty _ h), by simp⟩
  exact haux B.card B le_rfl

/-- **Lemma 16 (`lemma16_indep_bag1`):** Under `j ∉ I`, `|j - a| ≥ 2` (`∀ a ∈ I`), and no
`U`-adjacent vertex in `(U₀ ∩ V_{>h₀}) × {j}`, there exists a `(U, h₀)`-path `P` inside `W₀`
whose `first(P)` lies in `t₁ × [k]`. -/
theorem lemma16_indep_bag1 {k h h₀ : Nat} (hk : 0 < k)
    {U : Finset (Fin (thGraph k h).numV)} {U₀ : Finset (Fin (ternSize h))}
    (hconn : (completeTernary h).IsConnectedOn U₀)
    {t₀ : Fin (ternSize h)} (ht0_h : ternHeight t₀ = h₀) (ht0U : t₀ ∈ U₀)
    (hSdisj : Disjoint (subVerts k h t₀) U)
    (I : Finset (Fin k))
    (hI_eq : ∀ t' ∈ U₀, h₀ < ternHeight t' → ∀ a : Fin k,
      packVert (ternSize h) k t' a ∈ U → a ∈ I)
    {j : Fin k} (hj_nI : j ∉ I)
    (hj_nobad : ∀ t' ∈ U₀, h₀ < ternHeight t' →
      ∀ u ∈ U, (thGraph k h).adj (packVert (ternSize h) k t' j) u = false)
    {t₁ : Fin (ternSize h)} (ht1U : t₁ ∈ U₀) (ht1_h : h₀ < ternHeight t₁)
    {i : Fin k} (ht1iU : packVert (ternSize h) k t₁ i ∈ U)
    (_hi_closest : ∀ a : Fin k, packVert (ternSize h) k t₁ a ∈ U →
      (if i.1 < j.1 then j.1 - i.1 else i.1 - j.1) ≤
        (if a.1 < j.1 then j.1 - a.1 else a.1 - j.1)) :
    ∃ P : Uh0Path k h h₀ U, P.vertSet ⊆ liftVerts k h U₀ ∧ bagVert hk P.first = t₁ := by
  have hiI : i ∈ I := hI_eq t₁ ht1U ht1_h i ht1iU
  have hij_ne : i ≠ j := fun he => hj_nI (he ▸ hiI)
  obtain ⟨w, hw_above⟩ := exists_above_h0_ternWalk hconn ht1U ht0U ht1_h ht0_h
  let ws := walkVerts w
  obtain ⟨hne_w, hhead_w, hlast_w⟩ := walkVerts_endpoints w
  have hne_w' : ws ≠ [] := hne_w
  let horIdx : List (Fin k) :=
    if hij : i.1 < j.1 then
      (List.finRange (j.1 - i.1 + 1)).map fun d => ⟨i.1 + d.1, by have := d.isLt; omega⟩
    else
      (List.finRange (i.1 - j.1 + 1)).map fun d => ⟨i.1 - d.1, by have := d.isLt; omega⟩
  let horVerts := horIdx.map fun a => packVert (ternSize h) k t₁ a
  let verVerts := ws.tail.map fun t' => packVert (ternSize h) k t' j
  let vs := horVerts ++ verVerts
  have hhor_ne : horVerts ≠ [] := by
    dsimp only [horVerts, horIdx]
    split_ifs <;> exact List.ne_nil_of_length_pos (by simp)
  have hvs_ne : vs ≠ [] := List.append_ne_nil_of_left_ne_nil hhor_ne _
  have hhor_head : horVerts.head hhor_ne = packVert (ternSize h) k t₁ i := by
    dsimp only [horVerts, horIdx]
    split_ifs <;> ·
      rw [List.head_map, List.head_map, List.head_eq_getElem, List.getElem_finRange]
      simp
  have hhor_last : horVerts.getLast hhor_ne = packVert (ternSize h) k t₁ j := by
    dsimp only [horVerts, horIdx]
    split_ifs with hij
    · rw [List.getLast_map, List.getLast_map, List.getLast_eq_getElem]
      simp only [List.length_finRange, List.getElem_finRange, Fin.val_cast]
      congr 1; ext; dsimp only; omega
    · have : j.1 < i.1 := by have : i.1 ≠ j.1 := fun e => hij_ne (Fin.ext e); omega
      rw [List.getLast_map, List.getLast_map, List.getLast_eq_getElem]
      simp only [List.length_finRange, List.getElem_finRange, Fin.val_cast]
      congr 1; ext; dsimp only; omega
  have hw_len2 : 2 ≤ ws.length := by
    by_contra h1
    have h1' : ws.length = 1 := by have := List.length_pos_of_ne_nil hne_w'; omega
    have hhl : ws.head hne_w' = ws.getLast hne_w' := by
      rw [List.head_eq_getElem hne_w', List.getLast_eq_getElem hne_w']; congr 1; omega
    have hhw : ws.head hne_w' = t₁ := hhead_w
    have hlw : ws.getLast hne_w' = t₀ := hlast_w
    rw [hhw, hlw] at hhl; rw [hhl, ht0_h] at ht1_h; omega
  have htw_ne : ws.tail ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
  have hver_ne : verVerts ≠ [] :=
    List.ne_nil_of_length_pos (by dsimp only [verVerts]; rw [List.length_map]; exact List.length_pos_of_ne_nil htw_ne)
  have hvs_last : vs.getLast hvs_ne = packVert (ternSize h) k t₀ j := by
    rw [List.getLast_append_of_ne_nil _ hver_ne]
    simp only [verVerts, List.getLast_map, List.getLast_tail htw_ne]
    exact congrArg (fun x => packVert (ternSize h) k x j) hlast_w
  have hvs_walk : ∀ (r : Nat) (hr : r + 1 < vs.length),
      (thGraph k h).adj (vs[r]'(by omega)) (vs[r + 1]'hr) = true := by
    have hhor_adj : ∀ (r : Nat) (hr : r + 1 < horVerts.length),
        (thGraph k h).adj (horVerts[r]'(by omega)) (horVerts[r + 1]'hr) = true := fun r hr => by
      by_cases hij : i.1 < j.1
      · simp only [horVerts, horIdx, dite_eq_left hij, List.length_map, List.length_finRange] at hr
        simp only [horVerts, horIdx, dite_eq_left hij, List.getElem_map, List.getElem_finRange, Fin.val_cast]
        let a₁ : Fin k := ⟨i.1 + r, by omega⟩
        let a₂ : Fin k := ⟨i.1 + (r + 1), by omega⟩
        have hadj_a : (pathGraph k).adj a₁ a₂ = true := by
          dsimp only [pathGraph]; rw [decide_eq_true_eq]; left; dsimp only [a₁, a₂]; omega
        exact thGraph_adj_pack_left hk t₁ hadj_a
      · simp only [horVerts, horIdx, dite_eq_right hij, List.length_map, List.length_finRange] at hr
        simp only [horVerts, horIdx, dite_eq_right hij, List.getElem_map, List.getElem_finRange, Fin.val_cast]
        let a₁ : Fin k := ⟨i.1 - r, by omega⟩
        let a₂ : Fin k := ⟨i.1 - (r + 1), by omega⟩
        have hadj_a : (pathGraph k).adj a₁ a₂ = true := by
          dsimp only [pathGraph]; rw [decide_eq_true_eq]; right; dsimp only [a₁, a₂]; omega
        exact thGraph_adj_pack_left hk t₁ hadj_a
    have hver_adj : ∀ (r : Nat) (hr : r + 1 < verVerts.length),
        (thGraph k h).adj (verVerts[r]'(by omega)) (verVerts[r + 1]'hr) = true := fun r hr => by
      have hr' : r + 1 + 1 < ws.length := by
        have := hr; simp only [verVerts, List.length_map, List.length_tail] at this; omega
      simp only [verVerts, List.getElem_map, List.getElem_tail]
      exact thGraph_adj_pack_right hk j (walkVerts_adj w (r + 1) hr')
    intro r hr
    by_cases hr_hor : r + 1 < horVerts.length
    · dsimp only [vs]
      rw [List.getElem_append_left (by omega : r < horVerts.length), List.getElem_append_left hr_hor]
      exact hhor_adj r hr_hor
    · by_cases hr_bd : r + 1 = horVerts.length
      · have hleft : vs[r]'(by omega) = horVerts.getLast hhor_ne := by
          dsimp only [vs]
          rw [List.getElem_append_left (by omega : r < horVerts.length), List.getLast_eq_getElem hhor_ne]
          congr 1; omega
        have hright : vs[r + 1]'hr = verVerts.head hver_ne := by
          dsimp only [vs]
          rw [List.getElem_append_right (by omega), List.head_eq_getElem hver_ne]; congr 1; omega
        rw [hleft, hright, hhor_last]
        have hver_hd : verVerts.head hver_ne = packVert (ternSize h) k (ws.tail.head htw_ne) j := by
          simp [verVerts]
        have hadj_w : ternAdj h t₁ (ws.tail.head htw_ne) = true := by
          have hw_len_w : 2 ≤ (walkVerts w).length := hw_len2
          have hhd0 := walkVerts_adj w 0 hw_len_w
          have h0_eq : ws.get ⟨0, Nat.lt_of_succ_lt hw_len2⟩ = t₁ := by
            simpa [List.get_eq_getElem, ← List.head_eq_getElem hne_w'] using hhead_w
          have h1_eq : ws.get ⟨1, hw_len2⟩ = ws.tail.head htw_ne := by
            rw [List.head_eq_getElem htw_ne]; simp [List.get_eq_getElem, List.getElem_tail]
          have hhd0' : ternAdj h (ws.get ⟨0, Nat.lt_of_succ_lt hw_len2⟩) (ws.get ⟨1, hw_len2⟩) = true := hhd0
          rwa [h0_eq, h1_eq] at hhd0'
        rw [hver_hd]
        exact thGraph_adj_pack_right hk j hadj_w
      · have hr_ge : horVerts.length ≤ r := by omega
        have hr_v : r - horVerts.length + 1 < verVerts.length := by
          have := hr; simp only [vs, List.length_append] at this; omega
        dsimp only [vs]
        rw [List.getElem_append_right hr_ge, List.getElem_append_right (by omega : horVerts.length ≤ r + 1)]
        simpa [Nat.sub_add_comm hr_ge] using hver_adj (r - horVerts.length) hr_v
  have hver_not_adj : ∀ v ∈ verVerts, ∀ u ∈ U, (thGraph k h).adj v u = false := by
    intro v hv u hu
    obtain ⟨t', ht'mem, rfl⟩ := List.mem_map.mp hv
    have ht'w : t' ∈ ws := List.mem_of_mem_tail ht'mem
    by_cases hlast' : t' = t₀
    · subst t'
      by_contra hbad; have hadj := Bool.eq_true_of_not_eq_false hbad
      have hco := (thGraph_adj_coords hk hadj).1; simp only [bagVert, vertFst_packVert] at hco
      rcases hco with heq_bag | hadj_t
      · exact Finset.disjoint_left.mp hSdisj ((mem_subVerts hk).mpr (heq_bag ▸ self_mem_ternDesc t₀)) hu
      · rcases (ternAdj_eq_parent_iff t₀ (bagVert hk u)).mp hadj_t with ⟨ht0_ne, hpar⟩ | ⟨hu0_ne, hpar⟩
        · let prev := ws[ws.length - 2]'(by omega)
          have hprev_dl : prev ∈ ws.dropLast := by
            rw [List.mem_iff_getElem]
            exact ⟨ws.length - 2, by rw [List.length_dropLast]; omega, by simp [prev, List.getElem_dropLast]⟩
          have hprev_h := hw_above prev hprev_dl
          have hw_len_w : ws.length - 2 + 1 < (walkVerts w).length := by
            change ws.length - 2 + 1 < ws.length; omega
          have hadj_p := walkVerts_adj w (ws.length - 2) hw_len_w
          have hp0_eq : ws.get ⟨ws.length - 2, Nat.lt_of_succ_lt hw_len_w⟩ = prev := rfl
          have hp1_eq : ws.get ⟨ws.length - 2 + 1, hw_len_w⟩ = t₀ := by
            have h1 : ws.get ⟨ws.length - 2 + 1, hw_len_w⟩ = ws[ws.length - 1]'(by omega) := by
              simp only [List.get_eq_getElem]; congr 1; omega
            have h2 : ws[ws.length - 1]'(by omega) = ws.getLast hne_w' :=
              (List.getLast_eq_getElem hne_w').symm
            exact h1.trans (h2.trans hlast_w)
          have hadj_p' : ternAdj h prev t₀ = true := by
            have hraw : ternAdj h (ws.get ⟨ws.length - 2, Nat.lt_of_succ_lt hw_len_w⟩)
                (ws.get ⟨ws.length - 2 + 1, hw_len_w⟩) = true := hadj_p
            rwa [hp0_eq, hp1_eq] at hraw
          obtain ⟨_, hp_eq⟩ := ternAdj_parent_of_height_le (by rw [ternAdj_symm]; exact hadj_p') (by omega)
          have hpar_U0 : ternParent t₀ ht0_ne ∈ U₀ := by
            simpa [hp_eq] using walkVerts_mem_S w (List.mem_of_mem_dropLast hprev_dl)
          have hvsnd : vertSnd hk u = j := by
            have hadj2 := hadj
            rw [← packVert_vertFst_vertSnd hk u,
              ternProd_adj_pack (T := completeTernary h) (H := pathGraph k) hk] at hadj2
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hadj2
            rcases hadj2 with ⟨hbt, _⟩ | ⟨hij, _⟩
            · rw [← hbt] at hadj_t; exact False.elim (by rw [ternAdj_loopless] at hadj_t; cases hadj_t)
            · exact hij.symm
          have hpar' : vertFst hk u = ternParent t₀ ht0_ne := hpar
          have hu_eq : u = packVert (ternSize h) k (ternParent t₀ ht0_ne) j := by
            rw [← packVert_vertFst_vertSnd hk u, hpar', hvsnd]
          rw [hu_eq] at hu
          exact hj_nI (hI_eq _ hpar_U0 (by rw [ternHeight_parent t₀ ht0_ne, ht0_h]; omega) j hu)
        · exact Finset.disjoint_left.mp hSdisj
            ((mem_subVerts hk).mpr (hpar ▸ self_mem_ternDesc_parent (bagVert hk u) hu0_ne)) hu
    · have ht'_dl : t' ∈ ws.dropLast := by
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ht'w
        have hne_end : idx < ws.length - 1 := by
          by_contra hge
          have hidx_last : idx = ws.length - 1 := by omega
          have hget_last : ws[idx] = t₀ := by
            calc ws[idx] = ws[ws.length - 1]'(by omega) := by congr 1
              _ = ws.getLast hne_w' := (List.getLast_eq_getElem hne_w').symm
              _ = t₀ := hlast_w
          exact hlast' hget_last
        rw [List.mem_iff_getElem]
        exact ⟨idx, by rw [List.length_dropLast]; exact hne_end, by simp [List.getElem_dropLast]⟩
      exact hj_nobad t' (walkVerts_mem_S w ht'w) (hw_above t' ht'_dl) u hu
  have hvs_above : ∀ v ∈ vs.dropLast, h₀ < vertHeight hk v := by
    intro v hv; obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hv
    rw [List.getElem_dropLast hr]
    rw [List.length_dropLast] at hr
    by_cases h1 : r < horVerts.length
    · dsimp only [vs]; rw [List.getElem_append_left h1]
      obtain ⟨a, _, heq⟩ := List.mem_map.mp (List.getElem_mem h1)
      rw [← heq]; change h₀ < ternHeight (bagVert hk _); simpa [bagVert] using ht1_h
    · dsimp only [vs]; rw [List.getElem_append_right (by omega : horVerts.length ≤ r)]
      have hr_v : r - horVerts.length < verVerts.length - 1 := by
        have := hr; simp only [vs, List.length_append] at this; omega
      have hvw : ws[r - horVerts.length + 1]'(by
          simp only [verVerts, List.length_map, List.length_tail] at hr_v; omega) ∈ ws.dropLast := by
        rw [List.mem_iff_getElem]; exact ⟨r - horVerts.length + 1,
          by rw [List.length_dropLast]; simp only [verVerts, List.length_map, List.length_tail] at hr_v; omega,
          by simp [List.getElem_dropLast]⟩
      simp only [verVerts, List.getElem_map, List.getElem_tail]
      change h₀ < ternHeight (bagVert hk _); simpa [bagVert] using hw_above _ hvw
  obtain ⟨P, hP_sub⟩ := build_uh0Path_from_walk hk ht0_h hSdisj j vs hvs_ne hvs_walk
    hvs_last hvs_above (Or.inl (by rw [List.head_append_of_ne_nil hhor_ne, hhor_head]; exact ht1iU))
  refine ⟨P, fun v hv => ?_, ?_⟩
  · rcases List.mem_append.mp (hP_sub (List.mem_toFinset.mp hv)) with hhv | hvv
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hhv
      exact (mem_liftVerts hk).mpr (by simpa [bagVert] using ht1U)
    · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hvv
      exact (mem_liftVerts hk).mpr (by simpa [bagVert] using walkVerts_mem_S w (List.mem_of_mem_tail ht'))
  · obtain ⟨u, hu, hadj⟩ := P.first_adj_U
    rcases List.mem_append.mp (hP_sub (List.head_mem P.nonempty)) with hhv | hvv
    · obtain ⟨a, _, heq⟩ := List.mem_map.mp hhv
      dsimp only [Uh0Path.first]; rw [← heq]; exact vertFst_packVert hk t₁ a
    · have hadj' : (thGraph k h).adj P.first u = true := hadj
      exact False.elim (by have := hver_not_adj P.first hvv u hu; rw [hadj'] at this; cases this)

/-- Arithmetic helper: for `k ≥ 256`, `7 * (Nat.sqrt k + 1) ≤ k - 4 * Nat.sqrt k`. -/
theorem k_ge_256_spacing_margin {k : Nat} (hk : 256 ≤ k) :
    7 * (Nat.sqrt k + 1) ≤ k - 4 * Nat.sqrt k := by
  let s := Nat.sqrt k
  have hs16 : 16 ≤ s := by change 16 ≤ Nat.sqrt k; rw [Nat.le_sqrt]; omega
  have hs_sq : s * s ≤ k := Nat.sqrt_le k
  have h1 : 7 * (s + 1) + 4 * s ≤ s * s := by nlinarith
  change 7 * (s + 1) ≤ k - 4 * s
  omega

/-- **Lemma 17 (`lemma17_indep_bag2`):** For `k ≥ 256`, `|I| ≤ Nat.sqrt k`, `B = Bags(...)`,
there is an independent family `ps` of `(U, h₀)`-paths inside `W₀` with
`min B.card (Nat.sqrt k) ≤ 65 * ps.length`. -/
theorem lemma17_indep_bag2 {k h h₀ : Nat} (hk256 : 256 ≤ k)
    {U : Finset (Fin (thGraph k h).numV)} {U₀ : Finset (Fin (ternSize h))}
    (hconn : (completeTernary h).IsConnectedOn U₀)
    {t₀ : Fin (ternSize h)} (ht0_h : ternHeight t₀ = h₀) (ht0U : t₀ ∈ U₀)
    (hSdisj : Disjoint (subVerts k h t₀) U)
    (I : Finset (Fin k))
    (hI_eq : ∀ t' ∈ U₀, h₀ < ternHeight t' → ∀ a : Fin k,
      packVert (ternSize h) k t' a ∈ U → a ∈ I)
    (hI_le : I.card ≤ Nat.sqrt k)
    (B : Finset (Fin (ternSize h)))
    (hB : ∀ t₁ ∈ B, t₁ ∈ U₀ ∧ h₀ < ternHeight t₁ ∧ ∃ i : Fin k, packVert (ternSize h) k t₁ i ∈ U) :
    ∃ ps : List (Uh0Path k h h₀ U), IsIndepPaths ps ∧
      (∀ P ∈ ps, P.vertSet ⊆ liftVerts k h U₀) ∧
      min B.card (Nat.sqrt k) ≤ 65 * ps.length := by
  classical
  have hkpos : 0 < k := by omega
  let badCols : Finset (Fin k) := Finset.univ.filter fun j =>
    j ∉ I ∧ ∃ t' ∈ U₀, h₀ < ternHeight t' ∧ ∃ u ∈ U, (thGraph k h).adj (packVert (ternSize h) k t' j) u = true
  by_cases hbad_big : Nat.sqrt k ≤ badCols.card
  · have hI_bad : ∀ j ∈ badCols, ∃ t₁ ∈ U₀, h₀ < ternHeight t₁ ∧
        (packVert (ternSize h) k t₁ j ∈ U ∨
          ∃ u ∈ U, (thGraph k h).adj (packVert (ternSize h) k t₁ j) u = true) := fun j hj => by
      obtain ⟨_, t', ht'U, ht'h, u, hu, hadj⟩ := (Finset.mem_filter.mp hj).2
      exact ⟨t', ht'U, ht'h, Or.inr ⟨u, hu, hadj⟩⟩
    obtain ⟨ps, hps_ind, hps_sub, hps_len⟩ :=
      lemma15_indep_index2 hkpos hconn ht0_h ht0U hSdisj badCols hI_bad
    exact ⟨ps, hps_ind, hps_sub, by have := min_le_right B.card (Nat.sqrt k); omega⟩
  · obtain ⟨B₀, hB₀_sub, hB₀_sp, hB₀_card⟩ := greedy_tern_spacing B
    let m := min B₀.card (Nat.sqrt k)
    let B₁ := B₀.toList.take m
    have hB₁_len : B₁.length = m := List.length_take_of_le (by rw [Finset.length_toList]; exact min_le_left _ _)
    let availCols : Finset (Fin k) := Finset.univ.filter fun j =>
      j ∉ badCols ∧ ∀ a ∈ I, 2 ≤ (if j.1 < a.1 then a.1 - j.1 else j.1 - a.1)
    have havail_card : k - 4 * Nat.sqrt k ≤ availCols.card := by
      let rem1 : Finset (Fin k) := I.biUnion fun a =>
        Finset.univ.filter fun j : Fin k => (if j.1 < a.1 then a.1 - j.1 else j.1 - a.1) ≤ 1
      have hrem1_card : rem1.card ≤ 3 * I.card := by
        refine Nat.le_trans Finset.card_biUnion_le ?_
        have hsum : ∑ a ∈ I, (Finset.univ.filter fun j : Fin k =>
            (if j.1 < a.1 then a.1 - j.1 else j.1 - a.1) ≤ 1).card ≤ ∑ _a ∈ I, 3 := by
          refine Finset.sum_le_sum fun a _ => ?_
          have hsub : (Finset.univ.filter fun j : Fin k =>
              (if j.1 < a.1 then a.1 - j.1 else j.1 - a.1) ≤ 1).image Fin.val ⊆
              Finset.Icc (a.1 - 1) (a.1 + 1) := by
            intro v hv; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
            have hj' := (Finset.mem_filter.mp hj).2; rw [Finset.mem_Icc]; split_ifs at hj' <;> omega
          have h1 := Nat.le_trans (Finset.card_le_card hsub) (le_of_eq (Nat.card_Icc (a.1 - 1) (a.1 + 1)))
          rw [Finset.card_image_of_injective _ Fin.val_injective] at h1; omega
        have hsum_nat : (∑ _a ∈ I, 3) = I.card * 3 := Finset.sum_const_nat fun _ _ => rfl
        omega
      have hsub_compl : (Finset.univ \ (rem1 ∪ badCols)) ⊆ availCols := by
        intro j hj; rw [Finset.mem_sdiff, Finset.mem_union] at hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hjb => hj.2 (Or.inr hjb), fun a ha => ?_⟩
        by_contra hlt
        exact hj.2 (Or.inl (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩))
      have hcard_sdiff : k ≤ (Finset.univ \ (rem1 ∪ badCols)).card + (rem1 ∪ badCols).card := by
        have htmp := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin k)) (rem1 ∪ badCols)
        rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at htmp
        omega
      have hbad_lt : badCols.card < Nat.sqrt k := Nat.lt_of_not_le hbad_big
      have hru : (rem1 ∪ badCols).card ≤ 4 * Nat.sqrt k := Nat.le_trans (Finset.card_union_le _ _) (by omega)
      exact Nat.le_trans (by omega) (Finset.card_le_card hsub_compl)
    obtain ⟨I₁, hI₁_sub, _, hI₁_card⟩ := greedy_index_spacing availCols
    have hI₁_ge : B₁.length ≤ I₁.card := by
      have h7 := k_ge_256_spacing_margin hk256
      have hm_le : B₁.length ≤ Nat.sqrt k := by rw [hB₁_len]; exact min_le_right _ _
      omega
    let cols := I₁.toList
    have hB₁_le_cols : B₁.length ≤ cols.length := by rwa [Finset.length_toList]
    have hP_each : ∀ (r : Nat) (hr : r < B₁.length),
        ∃ P : Uh0Path k h h₀ U, P.vertSet ⊆ liftVerts k h U₀ ∧ bagVert hkpos P.first = B₁[r] := by
      intro r hr
      let t₁ := B₁[r]; let j := cols[r]'(lt_of_lt_of_le hr hB₁_le_cols)
      obtain ⟨ht1U, ht1_h, i₀, hi0U⟩ :=
        hB t₁ (hB₀_sub (Finset.mem_toList.mp (List.mem_of_mem_take (List.getElem_mem hr))))
      have hj_av : j ∉ badCols ∧ ∀ a ∈ I, 2 ≤ (if j.1 < a.1 then a.1 - j.1 else j.1 - a.1) :=
        (Finset.mem_filter.mp (hI₁_sub
          (Finset.mem_toList.mp (List.getElem_mem (lt_of_lt_of_le hr hB₁_le_cols))))).2
      have hj_nI : j ∉ I := fun hjI => by have := hj_av.2 j hjI; simp at this
      have hj_nobad : ∀ t' ∈ U₀, h₀ < ternHeight t' →
          ∀ u ∈ U, (thGraph k h).adj (packVert (ternSize h) k t' j) u = false := by
        intro t' ht'U ht'h u hu; by_contra hbad
        exact hj_av.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_nI, t', ht'U, ht'h, u, hu,
          Bool.eq_true_of_not_eq_false hbad⟩)
      let cands := Finset.univ.filter fun a : Fin k => packVert (ternSize h) k t₁ a ∈ U
      obtain ⟨i, hi_mem, hi_min⟩ := cands.exists_min_image
        (fun a => if a.1 < j.1 then j.1 - a.1 else a.1 - j.1)
        ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0U⟩⟩
      exact lemma16_indep_bag1 hkpos hconn ht0_h ht0U hSdisj I hI_eq hj_nI hj_nobad
        ht1U ht1_h (Finset.mem_filter.mp hi_mem).2 fun a ha =>
          hi_min a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
    let ps : List (Uh0Path k h h₀ U) :=
      (List.finRange B₁.length).map fun r => Classical.choose (hP_each r.1 r.2)
    have hbag_first : ∀ r : Fin B₁.length, bagVert hkpos (ps[r.1]'(by simp [ps])).first = B₁[r.1] :=
      fun r => by
        simp only [ps, List.getElem_map, List.getElem_finRange]
        exact (Classical.choose_spec (hP_each r.1 r.2)).2
    have hnod_ps : (ps.map Uh0Path.first).Nodup := by
      have hB₁_nd : B₁.Nodup := B₀.nodup_toList.take
      rw [List.nodup_iff_injective_getElem]
      intro a b heq
      have ha : a.1 < B₁.length := by simpa [ps] using a.isLt
      have hb : b.1 < B₁.length := by simpa [ps] using b.isLt
      have h1 : (ps[a.1]'(by simp [ps]; exact ha)).first = (ps[b.1]'(by simp [ps]; exact hb)).first := by
        simpa [ps] using heq
      have h2 := congrArg (bagVert hkpos) h1
      rw [hbag_first ⟨a.1, ha⟩, hbag_first ⟨b.1, hb⟩] at h2
      have hinj : (⟨a.1, ha⟩ : Fin B₁.length) = ⟨b.1, hb⟩ :=
        (List.nodup_iff_injective_getElem.mp hB₁_nd) h2
      exact Fin.ext (congrArg (@Fin.val B₁.length) hinj)
    refine ⟨ps, indepPaths_of_dist4_aux ps hnod_ps fun P hP Q hQ hne hstep => ?_,
      fun P hP => by obtain ⟨r, _, rfl⟩ := List.mem_map.mp hP; exact (Classical.choose_spec (hP_each r.1 r.2)).1, ?_⟩
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hP
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hQ
      have haB : B₁[a.1] ∈ B₀ := Finset.mem_toList.mp (List.mem_of_mem_take (List.getElem_mem a.2))
      have hbB : B₁[b.1] ∈ B₀ := Finset.mem_toList.mp (List.mem_of_mem_take (List.getElem_mem b.2))
      have hab_ne : B₁[a.1] ≠ B₁[b.1] := fun heq => hne (by
        have hB₁_nd : B₁.Nodup := B₀.nodup_toList.take
        have hinj : (⟨a.1, a.2⟩ : Fin B₁.length) = ⟨b.1, b.2⟩ :=
          (List.nodup_iff_injective_getElem.mp hB₁_nd) heq
        have hba : a = b := Fin.ext (congrArg (@Fin.val B₁.length) hinj)
        subst hba; rfl)
      have hP_bag : bagVert hkpos (Classical.choose (hP_each a.1 a.2)).first = B₁[a.1] :=
        (Classical.choose_spec (hP_each a.1 a.2)).2
      have hQ_bag : bagVert hkpos (Classical.choose (hP_each b.1 b.2)).first = B₁[b.1] :=
        (Classical.choose_spec (hP_each b.1 b.2)).2
      exact hB₀_sp B₁[a.1] haB B₁[b.1] hbB hab_ne
        (hP_bag ▸ hQ_bag ▸ reachLe3_of_thGraph_step3 hkpos hstep)
    · rw [show ps.length = m by simp [ps, hB₁_len]]
      by_cases hle : B₀.card ≤ Nat.sqrt k
      · dsimp only [m]; rw [min_eq_left hle]; exact le_trans (min_le_left _ _) hB₀_card
      · dsimp only [m]; rw [min_eq_right (Nat.le_of_not_le hle)]
        exact le_trans (min_le_right _ _) (Nat.le_mul_of_pos_left _ (by omega))

/-- **Lemma 18 (`lemma18_indep_set0`):** For `k ≥ 256`, `U₀` connected, `S = subVerts k h t₀ ⊆ W₀`
disjoint from `U` (`t₀ ∈ V_{h₀}`), if `k ≤ |U ∩ W₀ ∩ V_{>h₀}|`, then there exists an independent
family `ps` of `(U, h₀)`-paths inside `W₀` with `Nat.sqrt k ≤ 65 * ps.length`. -/
theorem lemma18_indep_set0 {k h h₀ : Nat} (hk256 : 256 ≤ k)
    {U : Finset (Fin (thGraph k h).numV)} {U₀ : Finset (Fin (ternSize h))}
    (hconn : (completeTernary h).IsConnectedOn U₀)
    {t₀ : Fin (ternSize h)} (ht0_h : ternHeight t₀ = h₀) (ht0U : t₀ ∈ U₀)
    (hSdisj : Disjoint (subVerts k h t₀) U)
    (hk_in : k ≤ (U ∩ (liftVerts k h U₀ ∩ Finset.univ.filter fun w =>
      h₀ < vertHeight (by omega : 0 < k) w)).card) :
    ∃ ps : List (Uh0Path k h h₀ U), IsIndepPaths ps ∧
      (∀ P ∈ ps, P.vertSet ⊆ liftVerts k h U₀) ∧ Nat.sqrt k ≤ 65 * ps.length := by
  classical
  have hkpos : 0 < k := by omega
  let W₁ := U ∩ (liftVerts k h U₀ ∩ Finset.univ.filter fun w => h₀ < vertHeight hkpos w)
  let I : Finset (Fin k) := W₁.image (idxVert hkpos)
  let B : Finset (Fin (ternSize h)) := W₁.image (bagVert hkpos)
  have hI_spec : ∀ i ∈ I, ∃ t₁ ∈ U₀, h₀ < ternHeight t₁ ∧
      (packVert (ternSize h) k t₁ i ∈ U ∨
        ∃ u ∈ U, (thGraph k h).adj (packVert (ternSize h) k t₁ i) u = true) := by
    intro i hi; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hi
    simp only [W₁, Finset.mem_inter, mem_liftVerts hkpos, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact ⟨bagVert hkpos w, hw.2.1, hw.2.2, Or.inl (by simpa [bagVert, idxVert, packVert_vertFst_vertSnd] using hw.1)⟩
  by_cases hI_big : Nat.sqrt k ≤ I.card
  · obtain ⟨ps, hps_ind, hps_sub, hps_len⟩ := lemma15_indep_index2 hkpos hconn ht0_h ht0U hSdisj I hI_spec
    exact ⟨ps, hps_ind, hps_sub, by omega⟩
  · have hI_lt : I.card < Nat.sqrt k := Nat.lt_of_not_le hI_big
    have hW₁_sub : W₁ ⊆ (B ×ˢ I).image (fun p => packVert (ternSize h) k p.1 p.2) := fun w hw =>
      Finset.mem_image.mpr ⟨(bagVert hkpos w, idxVert hkpos w),
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hw, Finset.mem_image_of_mem _ hw⟩,
        packVert_vertFst_vertSnd hkpos w⟩
    have hW₁_le : W₁.card ≤ B.card * I.card := Nat.le_trans (Finset.card_le_card hW₁_sub)
      (Nat.le_trans Finset.card_image_le (by rw [Finset.card_product]))
    have hk_W1 : k ≤ W₁.card := hk_in
    have hB_ge : Nat.sqrt k ≤ B.card := by have := Nat.sqrt_le k; nlinarith
    have hI_eq : ∀ t' ∈ U₀, h₀ < ternHeight t' → ∀ a : Fin k,
        packVert (ternSize h) k t' a ∈ U → a ∈ I := fun t' ht'U ht'h a ha =>
      Finset.mem_image.mpr ⟨packVert (ternSize h) k t' a, Finset.mem_inter.mpr ⟨ha,
        Finset.mem_inter.mpr ⟨(mem_liftVerts hkpos).mpr (by simpa [bagVert] using ht'U),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [vertHeight, bagVert] using ht'h⟩⟩⟩,
        vertSnd_packVert hkpos t' a⟩
    have hB_spec : ∀ t₁ ∈ B, t₁ ∈ U₀ ∧ h₀ < ternHeight t₁ ∧ ∃ i : Fin k, packVert (ternSize h) k t₁ i ∈ U := by
      intro t₁ ht₁; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ht₁
      simp only [W₁, Finset.mem_inter, mem_liftVerts hkpos, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨hw.2.1, hw.2.2, idxVert hkpos w, by simpa [bagVert, idxVert, packVert_vertFst_vertSnd] using hw.1⟩
    obtain ⟨ps, hps_ind, hps_sub, hps_len⟩ :=
      lemma17_indep_bag2 hk256 hconn ht0_h ht0U hSdisj I hI_eq (Nat.le_of_lt hI_lt) B hB_spec
    exact ⟨ps, hps_ind, hps_sub, by rw [min_eq_right hB_ge] at hps_len; exact hps_len⟩

private theorem ternDesc_not_reach3_outside {h : Nat} {t_c t₂ u v : Fin (ternSize h)}
    (ht2_sub : t₂ ∈ ternDesc t_c) (hgap : ternHeight t₂ + 3 ≤ ternHeight t_c)
    (hu : u ∈ ternDesc t₂) (hreach : ReachLe3 h u v) : v ∈ ternDesc t_c := by
  have hstep : ∀ {x y : Fin (ternSize h)}, x ∈ ternDesc t_c →
      ternHeight x + 1 ≤ ternHeight t_c → ternAdj h x y = true → y ∈ ternDesc t_c := fun {x y} hx hlt hadj =>
    ternDesc_boundary hx (fun he => by rw [he] at hlt; omega) hadj
  have hu_c : u ∈ ternDesc t_c := ternDesc_subset_of_mem ht2_sub hu
  have hu_h : ternHeight u ≤ ternHeight t₂ := (ternDesc_height_le_and_eq hu).1
  rcases hreach with rfl | h1 | ⟨z, h1, h2⟩ | ⟨z₁, z₂, h1, h2, h3⟩
  · exact hu_c
  · exact hstep hu_c (by omega) h1
  · have hz_c := hstep hu_c (by omega) h1
    have hz_h : ternHeight z ≤ ternHeight t₂ + 1 := by
      rcases ternAdj_height_diff h1 with e | e <;> omega
    exact hstep hz_c (by omega) h2
  · have hz1_c := hstep hu_c (by omega) h1
    have hz1_h : ternHeight z₁ ≤ ternHeight t₂ + 1 := by
      rcases ternAdj_height_diff h1 with e | e <;> omega
    have hz2_c := hstep hz1_c (by omega) h2
    have hz2_h : ternHeight z₂ ≤ ternHeight t₂ + 2 := by
      rcases ternAdj_height_diff h2 with e | e <;> omega
    exact hstep hz2_c (by omega) h3

/-- **Theorem 19 (`theorem19_main_topdown_comb`, Repaired):** Let `256 ≤ k`, `0 < h₀ < h₁ ≤ h`, and
let `π` be a `(h₀, h₁)-td` permutation of `V(h, k)`. For every `t ∈ V_{≥h₁}(h)`, there exists a
prefix `π₀` of `π`, an independent family `ps` of `(π₀, h₀)`-paths inside `V(h, k, t)` with
`65 * ps.length ≥ ((ternHeight t - h₁) / 4 + 1) * Nat.sqrt k`, an empty `t' ∈ V_{h₀}(h, t)`, and
`k ≤ |π₀ ∩ V_{>h₀}(h, k, t)|` (repaired 3rd invariant). -/
theorem theorem19_main_topdown_comb {k h h₀ h₁ : Nat} (hk256 : 256 ≤ k)
    (hh0 : 0 < h₀) (hh01 : h₀ < h₁) (_hh1 : h₁ ≤ h)
    {π : List (Fin (thGraph k h).numV)} (_hperm : IsPermList Finset.univ π)
    (htd : IsTDPerm k h h₀ h₁ π) :
    ∀ (d : Nat) (t : Fin (ternSize h)), ternHeight t ≤ h₁ + d → h₁ ≤ ternHeight t →
      ∃ m ≤ π.length,
        (∃ ps : List (Uh0Path k h h₀ (π.take m).toFinset), IsIndepPaths ps ∧
          (∀ P ∈ ps, P.vertSet ⊆ subVerts k h t) ∧
          ((ternHeight t - h₁) / 4 + 1) * Nat.sqrt k ≤ 65 * ps.length) ∧
        (∃ t' ∈ levelTrees h h₀ t, Disjoint (π.take m).toFinset (subVerts k h t')) ∧
        k ≤ ((π.take m).toFinset ∩ gtLevelVerts k h h₀ t).card := by
  have hkpos : 0 < k := by omega
  intro d; induction d using Nat.strong_induction_on with
  | h d ih =>
      intro t ht_le ht_ge
      by_cases hbase : ternHeight t = h₁
      · obtain ⟨m, hm, hk_gt, _, t', ht', hdisj⟩ := htd t hbase
        have hgt_sub : (π.take m).toFinset ∩ gtLevelVerts k h h₀ t ⊆
            (π.take m).toFinset ∩ (subVerts k h t ∩ Finset.univ.filter fun w => h₀ < vertHeight hkpos w) := by
          intro w hw; rw [Finset.mem_inter, mem_gtLevelVerts hkpos] at hw
          exact Finset.mem_inter.mpr ⟨hw.1, Finset.mem_inter.mpr
            ⟨(mem_subVerts hkpos).mpr hw.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.2.2⟩⟩⟩
        rw [levelTrees, Finset.mem_filter] at ht'
        obtain ⟨ps, hps_ind, hps_sub, hps_len⟩ :=
          lemma18_indep_set0 hk256 (ternDesc_isConnectedOn t) ht'.2 ht'.1 hdisj.symm
            (le_trans hk_gt (Finset.card_le_card hgt_sub))
        refine ⟨m, hm, ⟨ps, hps_ind, hps_sub, ?_⟩, ⟨t', Finset.mem_filter.mpr ht', hdisj⟩, hk_gt⟩
        rw [hbase, Nat.sub_self]; simpa using hps_len
      · by_cases hmod : (ternHeight t - h₁) % 4 = 0
        · have hht_ge4 : h₁ + 4 ≤ ternHeight t := by omega
          have hLc_card : (levelTrees h (ternHeight t - 1) t).card = 3 := by
            have := ternDesc_level_card t (a := ternHeight t - 1) (by omega)
            rw [show ternHeight t - (ternHeight t - 1) = 1 by omega] at this; exact this
          obtain ⟨tc1, L1, htc1_nL1, hLc1, hL1_card⟩ := Finset.card_eq_succ.mp hLc_card
          obtain ⟨tc2, L2, htc2_nL2, hL12, hL2_card⟩ := Finset.card_eq_succ.mp hL1_card
          obtain ⟨tc3, L3, _, hL23, hL3_card⟩ := Finset.card_eq_succ.mp hL2_card
          have hmem : ∀ tc ∈ ({tc1, tc2, tc3} : Finset (Fin (ternSize h))),
              tc ∈ ternDesc t ∧ ternHeight tc + 1 = ternHeight t := by
            intro tc htc
            have hL3e : L3 = ∅ := Finset.card_eq_zero.mp hL3_card
            have htc' : tc ∈ levelTrees h (ternHeight t - 1) t := by
              rw [← hLc1, ← hL12, ← hL23, hL3e]; simpa [Finset.mem_insert] using htc
            have hf := Finset.mem_filter.mp htc'
            exact ⟨hf.1, by omega⟩
          obtain ⟨htc1, hht1⟩ := hmem tc1 (by simp)
          obtain ⟨htc2, hht2⟩ := hmem tc2 (by simp)
          obtain ⟨htc3, hht3⟩ := hmem tc3 (by simp)
          have hne12 : tc1 ≠ tc2 := fun e => htc1_nL1 (hL12 ▸ e ▸ Finset.mem_insert_self _ _)
          have hne13 : tc1 ≠ tc3 := fun e =>
            htc1_nL1 (hL12 ▸ hL23 ▸ e ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          have hne23 : tc2 ≠ tc3 := fun e => htc2_nL2 (hL23 ▸ e ▸ Finset.mem_insert_self _ _)
          have pick_desc4 : ∀ tc : Fin (ternSize h), ternHeight tc + 1 = ternHeight t →
              ∃ td ∈ ternDesc tc, ternHeight td = ternHeight t - 4 := fun tc htc => by
            have hne : ((ternDesc tc).filter fun u => ternHeight u = ternHeight t - 4).Nonempty := by
              rw [← Finset.card_pos, ternDesc_level_card tc (by omega)]; exact Nat.pow_pos (by decide)
            obtain ⟨td, htd⟩ := hne; exact ⟨td, (Finset.mem_filter.mp htd).1, (Finset.mem_filter.mp htd).2⟩
          obtain ⟨t1, ht1_desc, ht1_h⟩ := pick_desc4 tc1 hht1
          obtain ⟨t2, ht2_desc, ht2_h⟩ := pick_desc4 tc2 hht2
          obtain ⟨t3, ht3_desc, ht3_h⟩ := pick_desc4 tc3 hht3
          have hd4 : ternHeight t - 4 ≤ h₁ + (d - 4) := by omega
          obtain ⟨m1, hm1, ⟨ps1, hps1_ind, hps1_sub, hps1_len⟩, ⟨s1, hs1, hdisj1⟩, hk1⟩ :=
            ih (d - 4) (by omega) t1 (by rw [ht1_h]; exact hd4) (by omega)
          obtain ⟨m2, hm2, ⟨ps2, hps2_ind, hps2_sub, hps2_len⟩, ⟨s2, hs2, hdisj2⟩, hk2⟩ :=
            ih (d - 4) (by omega) t2 (by rw [ht2_h]; exact hd4) (by omega)
          obtain ⟨m3, hm3, ⟨ps3, hps3_ind, hps3_sub, hps3_len⟩, ⟨s3, hs3, hdisj3⟩, hk3⟩ :=
            ih (d - 4) (by omega) t3 (by rw [ht3_h]; exact hd4) (by omega)
          have merge_step : ∀ (tca tcb tcc ta tb tc : Fin (ternSize h)),
              Disjoint (ternDesc tca) (ternDesc tcb) → Disjoint (ternDesc tcb) (ternDesc tcc) →
              ta ∈ ternDesc tca → tb ∈ ternDesc tcb → tc ∈ ternDesc tcc →
              tca ∈ ternDesc t → tcb ∈ ternDesc t → tcc ∈ ternDesc t →
              ternHeight tca + 1 = ternHeight t → ternHeight tcb + 1 = ternHeight t →
              ternHeight tb = ternHeight t - 4 →
              ∀ {ma mb mc : Nat}, ma ≤ mb → mb ≤ mc → mb ≤ π.length →
              k ≤ ((π.take ma).toFinset ∩ gtLevelVerts k h h₀ ta).card →
              ∀ (psb : List (Uh0Path k h h₀ (π.take mb).toFinset)), IsIndepPaths psb →
              (∀ P ∈ psb, P.vertSet ⊆ subVerts k h tb) →
              ((ternHeight tb - h₁) / 4 + 1) * Nat.sqrt k ≤ 65 * psb.length →
              ∀ (sc : Fin (ternSize h)), sc ∈ levelTrees h h₀ tc →
              Disjoint (π.take mc).toFinset (subVerts k h sc) →
              ∃ m ≤ π.length,
                (∃ ps : List (Uh0Path k h h₀ (π.take m).toFinset), IsIndepPaths ps ∧
                  (∀ P ∈ ps, P.vertSet ⊆ subVerts k h t) ∧
                  ((ternHeight t - h₁) / 4 + 1) * Nat.sqrt k ≤ 65 * ps.length) ∧
                (∃ t' ∈ levelTrees h h₀ t, Disjoint (π.take m).toFinset (subVerts k h t')) ∧
                k ≤ ((π.take m).toFinset ∩ gtLevelVerts k h h₀ t).card := by
            intro tca tcb tcc ta tb tc hdab hdbc hta_c htb_c htc_c htca htcb htcc htca_h htcb_h
              htb_h ma mb mc hmab hmbc hmb hk_a psb hpsb_ind hpsb_sub hpsb_len sc hsc hdisj_c
            let U₀ := ternDesc t \ ternDesc tcb
            have hsc_mem := Finset.mem_filter.mp hsc
            have hsc_U0 : sc ∈ U₀ := Finset.mem_sdiff.mpr ⟨ternDesc_subset_of_mem htcc
              (ternDesc_subset_of_mem htc_c hsc_mem.1), fun hm =>
                Finset.disjoint_left.mp hdbc hm (ternDesc_subset_of_mem htc_c hsc_mem.1)⟩
            have htake_sub : ∀ {a b : Nat}, a ≤ b → (π.take a).toFinset ⊆ (π.take b).toFinset := by
              intro a b hab x hx; rw [List.mem_toFinset, List.mem_iff_getElem] at hx ⊢
              obtain ⟨idx, hidx, rfl⟩ := hx; rw [List.length_take] at hidx
              exact ⟨idx, by rw [List.length_take]; omega, by simp⟩
            have hdisj_sc_b : Disjoint (π.take mb).toFinset (subVerts k h sc) :=
              Finset.disjoint_of_subset_left (htake_sub hmbc) hdisj_c
            have hta_U0 : ternDesc ta ⊆ U₀ := fun x hx =>
              Finset.mem_sdiff.mpr ⟨ternDesc_subset_of_mem htca (ternDesc_subset_of_mem hta_c hx),
                fun hm => Finset.disjoint_left.mp hdab (ternDesc_subset_of_mem hta_c hx) hm⟩
            have hgt_sub : (π.take ma).toFinset ∩ gtLevelVerts k h h₀ ta ⊆
                (π.take mb).toFinset ∩ (liftVerts k h U₀ ∩ Finset.univ.filter fun w => h₀ < vertHeight hkpos w) := by
              intro w hw; rw [Finset.mem_inter, mem_gtLevelVerts hkpos] at hw
              exact Finset.mem_inter.mpr ⟨htake_sub hmab hw.1, Finset.mem_inter.mpr
                ⟨(mem_liftVerts hkpos).mpr (hta_U0 hw.2.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.2.2⟩⟩⟩
            obtain ⟨ps', hps'_ind, hps'_sub, hps'_len⟩ := lemma18_indep_set0 hk256
              (ternDesc_sdiff_isConnectedOn htcb (by omega)) hsc_mem.2 hsc_U0 hdisj_sc_b.symm
              (le_trans hk_a (Finset.card_le_card hgt_sub))
            let ps := psb ++ ps'
            have hno_PQ : ∀ P ∈ psb, ∀ Q ∈ ps',
                ¬ ((thGraph k h).adj P.first Q.first = true ∨
                  (∃ z, (thGraph k h).adj P.first z = true ∧ (thGraph k h).adj z Q.first = true) ∨
                  (∃ z₁ z₂, (thGraph k h).adj P.first z₁ = true ∧ (thGraph k h).adj z₁ z₂ = true ∧
                    (thGraph k h).adj z₂ Q.first = true)) := fun P hP Q hQ hstep =>
              (Finset.mem_sdiff.mp ((mem_liftVerts hkpos).mp
                (hps'_sub Q hQ (List.mem_toFinset.mpr (List.head_mem Q.nonempty))))).2
                (ternDesc_not_reach3_outside htb_c (by omega)
                  ((mem_subVerts hkpos).mp (hpsb_sub P hP (List.mem_toFinset.mpr (List.head_mem P.nonempty))))
                  (reachLe3_of_thGraph_step3 hkpos hstep))
            have hno_QP : ∀ Q ∈ ps', ∀ P ∈ psb,
                ¬ ((thGraph k h).adj Q.first P.first = true ∨
                  (∃ z, (thGraph k h).adj Q.first z = true ∧ (thGraph k h).adj z P.first = true) ∨
                  (∃ z₁ z₂, (thGraph k h).adj Q.first z₁ = true ∧ (thGraph k h).adj z₁ z₂ = true ∧
                    (thGraph k h).adj z₂ P.first = true)) := fun Q hQ P hP hstep =>
              hno_PQ P hP Q hQ (by
                rcases hstep with huv | ⟨z, huz, hzv⟩ | ⟨z₁, z₂, h1, h2, h3⟩
                · exact Or.inl (by rw [(thGraph k h).symm]; exact huv)
                · exact Or.inr (Or.inl ⟨z, by rw [(thGraph k h).symm]; exact hzv,
                    by rw [(thGraph k h).symm]; exact huz⟩)
                · exact Or.inr (Or.inr ⟨z₂, z₁, by rw [(thGraph k h).symm]; exact h3,
                    by rw [(thGraph k h).symm]; exact h2, by rw [(thGraph k h).symm]; exact h1⟩))
            have hps_nod : (ps.map Uh0Path.first).Nodup := by
              rw [List.map_append, List.nodup_append]
              refine ⟨hpsb_ind.1, hps'_ind.1, fun x hx y hy heq => ?_⟩
              obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hx; obtain ⟨Q, hQ, heq2⟩ := List.mem_map.mp hy
              have hP_c := ternDesc_subset_of_mem htb_c
                ((mem_subVerts hkpos).mp (hpsb_sub P hP (List.mem_toFinset.mpr (List.head_mem P.nonempty))))
              have hQ_U0 := (mem_liftVerts hkpos).mp
                (hps'_sub Q hQ (List.mem_toFinset.mpr (List.head_mem Q.nonempty)))
              exact (Finset.mem_sdiff.mp hQ_U0).2 (congrArg (bagVert hkpos) (heq2.trans heq.symm) ▸ hP_c)
            have hps_ind : IsIndepPaths ps := ⟨hps_nod,
              fun P hP Q hQ => by
                rcases List.mem_append.mp hP with hP1 | hP2 <;> rcases List.mem_append.mp hQ with hQ1 | hQ2
                · exact hpsb_ind.2.1 P hP1 Q hQ1
                · by_contra hbad; exact hno_PQ P hP1 Q hQ2 (Or.inl (Bool.eq_true_of_not_eq_false hbad))
                · by_contra hbad; exact hno_QP P hP2 Q hQ1 (Or.inl (Bool.eq_true_of_not_eq_false hbad))
                · exact hps'_ind.2.1 P hP2 Q hQ2,
              fun P hP Q hQ u hu v hv hPu hQv => by
                rcases List.mem_append.mp hP with hP1 | hP2 <;> rcases List.mem_append.mp hQ with hQ1 | hQ2
                · exact hpsb_ind.2.2.1 P hP1 Q hQ1 u hu v hv hPu hQv
                · by_contra hbad; exact hno_PQ P hP1 Q hQ2 (Or.inr (Or.inr
                    ⟨u, v, hPu, Bool.eq_true_of_not_eq_false hbad, by rw [(thGraph k h).symm]; exact hQv⟩))
                · by_contra hbad; exact hno_QP P hP2 Q hQ1 (Or.inr (Or.inr
                    ⟨u, v, hPu, Bool.eq_true_of_not_eq_false hbad, by rw [(thGraph k h).symm]; exact hQv⟩))
                · exact hps'_ind.2.2.1 P hP2 Q hQ2 u hu v hv hPu hQv,
              fun P hP Q hQ u hu hPu hQu => by
                rcases List.mem_append.mp hP with hP1 | hP2 <;> rcases List.mem_append.mp hQ with hQ1 | hQ2
                · exact hpsb_ind.2.2.2 P hP1 Q hQ1 u hu hPu hQu
                · exact False.elim (hno_PQ P hP1 Q hQ2
                    (Or.inr (Or.inl ⟨u, hPu, by rw [(thGraph k h).symm]; exact hQu⟩)))
                · exact False.elim (hno_QP P hP2 Q hQ1
                    (Or.inr (Or.inl ⟨u, hPu, by rw [(thGraph k h).symm]; exact hQu⟩)))
                · exact hps'_ind.2.2.2 P hP2 Q hQ2 u hu hPu hQu⟩
            refine ⟨mb, hmb, ⟨ps, hps_ind, fun P hP w hw => ?_, ?_⟩,
              ⟨sc, Finset.mem_filter.mpr ⟨ternDesc_subset_of_mem htcc
                (ternDesc_subset_of_mem htc_c hsc_mem.1), hsc_mem.2⟩, hdisj_sc_b⟩,
              le_trans hk_a (Finset.card_le_card fun w hw => by
                rw [Finset.mem_inter, mem_gtLevelVerts hkpos] at hw ⊢
                exact ⟨htake_sub hmab hw.1, ternDesc_subset_of_mem htca
                  (ternDesc_subset_of_mem hta_c hw.2.1), hw.2.2⟩)⟩
            · rcases List.mem_append.mp hP with hP1 | hP2
              · exact (mem_subVerts hkpos).mpr (ternDesc_subset_of_mem htcb
                  (ternDesc_subset_of_mem htb_c ((mem_subVerts hkpos).mp (hpsb_sub P hP1 hw))))
              · exact (mem_subVerts hkpos).mpr (Finset.mem_sdiff.mp ((mem_liftVerts hkpos).mp (hps'_sub P hP2 hw))).1
            · have hlen_eq : ps.length = psb.length + ps'.length := List.length_append
              have hdiv_eq : (ternHeight t - h₁) / 4 = (ternHeight tb - h₁) / 4 + 1 := by
                have : ternHeight tb - h₁ = (ternHeight t - h₁) - 4 := by omega
                rw [this]; omega
              calc ((ternHeight t - h₁) / 4 + 1) * Nat.sqrt k
                  = ((ternHeight tb - h₁) / 4 + 1) * Nat.sqrt k + Nat.sqrt k := by
                    rw [hdiv_eq]; ring
                _ ≤ 65 * psb.length + 65 * ps'.length := Nat.add_le_add hpsb_len hps'_len
                _ = 65 * ps.length := by rw [hlen_eq, Nat.mul_add]
          have hd12 := ternDesc_disjoint_of_same_height (by omega) hne12
          have hd13 := ternDesc_disjoint_of_same_height (by omega) hne13
          have hd23 := ternDesc_disjoint_of_same_height (by omega) hne23
          by_cases h12 : m1 ≤ m2 <;> by_cases h23 : m2 ≤ m3 <;> by_cases h13 : m1 ≤ m3
          · exact merge_step tc1 tc2 tc3 t1 t2 t3 hd12 hd23 ht1_desc ht2_desc ht3_desc htc1 htc2 htc3
              hht1 hht2 ht2_h h12 h23 hm2 hk1 ps2 hps2_ind hps2_sub hps2_len s3 hs3 hdisj3
          · omega
          · exact merge_step tc1 tc3 tc2 t1 t3 t2 hd13 hd23.symm ht1_desc ht3_desc ht2_desc htc1 htc3 htc2
              hht1 hht3 ht3_h h13 (by omega) hm3 hk1 ps3 hps3_ind hps3_sub hps3_len s2 hs2 hdisj2
          · exact merge_step tc3 tc1 tc2 t3 t1 t2 hd13.symm hd12 ht3_desc ht1_desc ht2_desc htc3 htc1 htc2
              hht3 hht1 ht1_h (by omega) h12 hm1 hk3 ps1 hps1_ind hps1_sub hps1_len s2 hs2 hdisj2
          · exact merge_step tc2 tc1 tc3 t2 t1 t3 hd12.symm hd13 ht2_desc ht1_desc ht3_desc htc2 htc1 htc3
              hht2 hht1 ht1_h (by omega) h13 hm1 hk2 ps1 hps1_ind hps1_sub hps1_len s3 hs3 hdisj3
          · exact merge_step tc2 tc3 tc1 t2 t3 t1 hd23 hd13.symm ht2_desc ht3_desc ht1_desc htc2 htc3 htc1
              hht2 hht3 ht3_h h23 (by omega) hm3 hk2 ps3 hps3_ind hps3_sub hps3_len s1 hs1 hdisj1
          · omega
          · exact merge_step tc3 tc2 tc1 t3 t2 t1 hd23.symm hd12.symm ht3_desc ht2_desc ht1_desc htc3 htc2 htc1
              hht3 hht2 ht2_h (by omega) (by omega) hm2 hk3 ps2 hps2_ind hps2_sub hps2_len s1 hs1 hdisj1
        · let r := (ternHeight t - h₁) % 4
          have hr_pos : 0 < r := Nat.pos_of_ne_zero hmod
          have hr_lt : r < 4 := Nat.mod_lt _ (by decide)
          let h0' := h₁ + 4 * ((ternHeight t - h₁) / 4)
          have hh0'_lt : h0' < ternHeight t := by dsimp [h0', r] at hr_pos ⊢; omega
          have hne0' : ((ternDesc t).filter fun u => ternHeight u = h0').Nonempty := by
            rw [← Finset.card_pos, ternDesc_level_card t (le_of_lt hh0'_lt)]; exact Nat.pow_pos (by decide)
          obtain ⟨t₀, ht0_mem⟩ := hne0'; rw [Finset.mem_filter] at ht0_mem
          have hd_sub : ternHeight t₀ ≤ h₁ + (d - r) := by
            have := Nat.div_add_mod (ternHeight t - h₁) 4; rw [ht0_mem.2]; dsimp [h0']; omega
          obtain ⟨m, hm, ⟨ps, hps_ind, hps_sub, hps_len⟩, ⟨s, hs, hdisj⟩, hk_in⟩ :=
            ih (d - r) (by omega) t₀ hd_sub (by rw [ht0_mem.2]; exact Nat.le_add_right _ _)
          have hdiv_eq : (ternHeight t₀ - h₁) / 4 = (ternHeight t - h₁) / 4 := by
            rw [ht0_mem.2]; dsimp [h0']; rw [Nat.add_sub_cancel_left]
            exact Nat.mul_div_cancel_left ((ternHeight t - h₁) / 4) (by decide : 0 < 4)
          refine ⟨m, hm, ⟨ps, hps_ind, fun P hP w hw => (mem_subVerts hkpos).mpr
            (ternDesc_subset_of_mem ht0_mem.1 ((mem_subVerts hkpos).mp (hps_sub P hP hw))), hdiv_eq ▸ hps_len⟩,
            ⟨s, ?_, hdisj⟩, le_trans hk_in (Finset.card_le_card
              (Finset.inter_subset_inter Finset.Subset.rfl fun w hw => by
                rw [mem_gtLevelVerts hkpos] at hw ⊢; exact ⟨ternDesc_subset_of_mem ht0_mem.1 hw.1, hw.2⟩))⟩
          rw [levelTrees, Finset.mem_filter] at hs ⊢; exact ⟨ternDesc_subset_of_mem ht0_mem.1 hs.1, hs.2⟩

/-! ## Section 5: Target Triples (`Def 13`), Extraction (`Lemmas 20–21`), & `Lemma 8` -/

/-- **Definition 13 (`TargetTriple`):** `(W, U₀, U₁)` is a target triple in `G` with threshold `thresh`. -/
def TargetTriple (G : SGraph) (thresh : Nat) (W U₀ U₁ : Finset (Fin G.numV)) : Prop :=
  Disjoint W U₀ ∧ Disjoint W U₁ ∧ Disjoint U₀ U₁ ∧
  (∀ v ∈ U₁, ∃ C ⊆ U₁, v ∈ C ∧ G.IsConnectedOn C ∧ thresh < C.card) ∧
  (∀ u ∈ U₀, (∃ v ∈ U₁, G.adj u v = true) ∧ (∃ w ∈ W, G.adj u w = true)) ∧
  (∀ v ∈ U₁, ∀ w ∈ W, G.adj v w = false) ∧
  (∀ u₁ ∈ U₀, ∀ u₂ ∈ U₀, G.adj u₁ u₂ = false) ∧
  (∀ u₁ ∈ U₀, ∀ u₂ ∈ U₀, ∀ w₁ ∈ W, ∀ w₂ ∈ W,
    G.adj u₁ w₁ = true → G.adj u₂ w₂ = true → G.adj w₁ w₂ = false) ∧
  (∀ w ∈ W, ∀ u₁ ∈ U₀, ∀ u₂ ∈ U₀,
    G.adj u₁ w = true → G.adj u₂ w = true → u₁ = u₂)

/-- Monotonicity of `TargetTriple` in the size threshold. -/
theorem TargetTriple.mono {G : SGraph} {t₁ t₂ : Nat} {W U₀ U₁ : Finset (Fin G.numV)}
    (hle : t₁ ≤ t₂) (ht : TargetTriple G t₂ W U₀ U₁) : TargetTriple G t₁ W U₀ U₁ :=
  ⟨ht.1, ht.2.1, ht.2.2.1,
    fun v hv => let ⟨C, hC, hvC, hconn, hlt⟩ := ht.2.2.2.1 v hv; ⟨C, hC, hvC, hconn, lt_of_le_of_lt hle hlt⟩,
    ht.2.2.2.2⟩

/-- Direct descendant at height `ternHeight t - 1` is adjacent to `t` in `completeTernary h`. -/
theorem ternAdj_of_child {h : Nat} {t c : Fin (ternSize h)}
    (hc : c ∈ ternDesc t) (hh : ternHeight c + 1 = ternHeight t) :
    ternAdj h t c = true := by
  have hne : c ≠ t := fun e => by rw [e] at hh; omega
  obtain ⟨hc0, hp⟩ := ternDesc_parent_mem hc hne
  have hpeq := (ternDesc_height_le_and_eq hp).2.mp (by rw [ternHeight_parent c hc0]; omega)
  rw [← hpeq, ternAdj_symm]; exact (ternParent_spec c hc0).2

private def liftTernWalk {k h : Nat} (hk : 1 ≤ k) {A : Finset (Fin (ternSize h))} :
    {a b : Fin (ternSize h)} → (completeTernary h).WalkIn A a b → (i : Fin k) →
      (thGraph k h).WalkIn (liftVerts k h A) (packVert (ternSize h) k a i) (packVert (ternSize h) k b i)
  | _, _, .nil x hx, i => .nil _ ((mem_liftVerts hk).mpr (by simpa [bagVert] using hx))
  | _, _, .cons hx hadj rest, i =>
      .cons ((mem_liftVerts hk).mpr (by simpa [bagVert] using hx))
        (thGraph_adj_pack_right hk i hadj) (liftTernWalk hk rest i)

private def liftPathWalk {k h : Nat} (hk : 1 ≤ k) {A : Finset (Fin (ternSize h))} :
    {i j : Fin k} → (pathGraph k).WalkIn Finset.univ i j → (b : Fin (ternSize h)) → b ∈ A →
      (thGraph k h).WalkIn (liftVerts k h A) (packVert (ternSize h) k b i) (packVert (ternSize h) k b j)
  | _, _, .nil _ _, b, hb => .nil _ ((mem_liftVerts hk).mpr (by simpa [bagVert] using hb))
  | _, _, .cons _ hadj rest, b, hb =>
      .cons ((mem_liftVerts hk).mpr (by simpa [bagVert] using hb))
        (thGraph_adj_pack_left hk b hadj) (liftPathWalk hk rest b hb)

/-- Lifting connectedness of `A ⊆ V(h)` to `liftVerts k h A ⊆ V(h, k)` whenever `1 ≤ k`. -/
theorem liftVerts_isConnectedOn {k h : Nat} (hk : 1 ≤ k) {A : Finset (Fin (ternSize h))}
    (hconn : (completeTernary h).IsConnectedOn A) :
    (thGraph k h).IsConnectedOn (liftVerts k h A) := by
  obtain ⟨⟨t₀, ht0⟩, hwalkT⟩ := hconn
  refine ⟨⟨packVert (ternSize h) k t₀ ⟨0, hk⟩, (mem_liftVerts hk).mpr (by simpa [bagVert] using ht0)⟩, ?_⟩
  intro u hu v hv; rw [mem_liftVerts hk] at hu hv
  have wt := liftTernWalk hk (Classical.choice (hwalkT _ hu _ hv)) (idxVert hk u)
  have wp := liftPathWalk hk (Classical.choice ((pathGraph_isConnected hk).2 (idxVert hk u)
    (Finset.mem_univ _) (idxVert hk v) (Finset.mem_univ _))) (bagVert hk v) hv
  rw [← packVert_vertFst_vertSnd hk u, ← packVert_vertFst_vertSnd hk v]
  exact ⟨wt.append wp⟩

/-- **Lemma 20 (`lemma20_triple_topdown`):** Converts an independent family `ps` of `(U, h₀)`-paths
into a `TargetTriple (thGraph k h) thresh U U₀ U₁` of rank `ps.length`. -/
theorem lemma20_triple_topdown {k h h₀ thresh : Nat} (hk : 1 ≤ k) (hh0 : 0 < h₀)
    (hthresh : thresh < ternSize (h₀ - 1) * k)
    {U : Finset (Fin (thGraph k h).numV)} {ps : List (Uh0Path k h h₀ U)}
    (hind : IsIndepPaths ps) :
    ∃ U₀ U₁ : Finset (Fin (thGraph k h).numV),
      TargetTriple (thGraph k h) thresh U U₀ U₁ ∧ U₀.card = ps.length := by
  classical
  have hchild_ex : ∀ P : Uh0Path k h h₀ U, ∃ c ∈ ternDesc (bagVert hk P.last), ternHeight c = h₀ - 1 := fun P => by
    have ht0 : ternHeight (bagVert hk P.last) = h₀ := P.last_h0 hk
    have hne : ((ternDesc (bagVert hk P.last)).filter fun u => ternHeight u = h₀ - 1).Nonempty := by
      rw [← Finset.card_pos, ternDesc_level_card (bagVert hk P.last) (by omega)]; exact Nat.pow_pos (by decide)
    obtain ⟨c, hc⟩ := hne; exact ⟨c, (Finset.mem_filter.mp hc).1, (Finset.mem_filter.mp hc).2⟩
  let childOf (P : Uh0Path k h h₀ U) := Classical.choose (hchild_ex P)
  have hchild_spec (P : Uh0Path k h h₀ U) := Classical.choose_spec (hchild_ex P)
  let U1Of (P : Uh0Path k h h₀ U) : Finset (Fin (thGraph k h).numV) :=
    P.verts.tail.toFinset ∪ subVerts k h (childOf P)
  let U₀ : Finset (Fin (thGraph k h).numV) := (ps.map Uh0Path.first).toFinset
  let U₁ : Finset (Fin (thGraph k h).numV) := ps.toFinset.biUnion U1Of
  have hfirst_h : ∀ P : Uh0Path k h h₀ U, h₀ ≤ vertHeight hk P.first := fun P => by
    cases hlen : P.verts.length with
    | zero => exact False.elim (P.nonempty (List.length_eq_zero_iff.mp hlen))
    | succ m => cases m with
      | zero =>
          have hfl : P.first = P.last := by
            dsimp [Uh0Path.first, Uh0Path.last]; rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
          rw [hfl]; exact le_of_eq (P.last_h0 hk).symm
      | succ m' => exact Nat.le_of_lt (P.above_h0 hk P.first (by
          rw [List.mem_iff_getElem]
          exact ⟨0, by rw [List.length_dropLast]; omega, by simp [Uh0Path.first, List.head_eq_getElem]⟩))
  have hU1Of_conn : ∀ P : Uh0Path k h h₀ U, (thGraph k h).IsConnectedOn (U1Of P) := fun P => by
    have hsub_conn := liftVerts_isConnectedOn hk (ternDesc_isConnectedOn (childOf P))
    let wChild := packVert (ternSize h) k (childOf P) (idxVert hk P.last)
    have hwC_mem : wChild ∈ subVerts k h (childOf P) := by
      rw [mem_subVerts hk]; dsimp only [wChild, bagVert]; rw [vertFst_packVert]
      exact self_mem_ternDesc (childOf P)
    have hlast_h0 : ternHeight (vertFst hk P.last) = h₀ := P.last_h0 hk
    have hadj_LC : (thGraph k h).adj P.last wChild = true := by
      rw [← packVert_vertFst_vertSnd hk P.last]
      exact thGraph_adj_pack_right hk (idxVert hk P.last)
        (ternAdj_of_child (hchild_spec P).1 (by rw [hlast_h0, (hchild_spec P).2]; omega))
    have lift_sub : ∀ {a b}, (thGraph k h).WalkIn (subVerts k h (childOf P)) a b →
        (thGraph k h).WalkIn (U1Of P) a b := by
      intro a b w; induction w with
      | nil x hx => exact .nil x (Finset.mem_union_right _ hx)
      | cons hx hadj rest ih => exact .cons (Finset.mem_union_right _ hx) hadj ih
    have htail_walk : ∀ (k0 : Nat) (r : Nat) (hr : r < P.verts.tail.length),
        r + k0 = P.verts.tail.length - 1 →
        Nonempty ((thGraph k h).WalkIn (U1Of P) (P.verts.tail[r]'hr) P.last) := by
      intro k0; induction k0 with
      | zero =>
          intro r hr hsum
          have hne_t : P.verts.tail ≠ [] := List.ne_nil_of_length_pos (by omega)
          have heq : P.verts.tail[r]'hr = P.last := by
            dsimp [Uh0Path.last]
            rw [← List.getLast_tail hne_t, List.getLast_eq_getElem hne_t]; congr 1
          rw [heq]
          exact ⟨.nil _ (Finset.mem_union_left _
            (List.mem_toFinset.mpr (by rw [← heq]; exact List.getElem_mem hr)))⟩
      | succ k0 ih =>
          intro r hr hsum; have hr1 : r + 1 < P.verts.tail.length := by omega
          obtain ⟨rest⟩ := ih (r + 1) hr1 (by omega)
          exact ⟨.cons (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.getElem_mem hr)))
            (by simpa [List.getElem_tail, Nat.add_assoc] using P.isWalk (r + 1) (by simp at hr1; omega)) rest⟩
    have htoC : ∀ x ∈ U1Of P, Nonempty ((thGraph k h).WalkIn (U1Of P) x wChild) := by
      intro x hx; rcases Finset.mem_union.mp hx with hx1 | hx2
      · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx1)
        obtain ⟨wt⟩ := htail_walk (P.verts.tail.length - 1 - r) r hr (by omega)
        have hne_t : P.verts.tail ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hlast_mem : P.last ∈ U1Of P := Finset.mem_union_left _ (List.mem_toFinset.mpr (by
          dsimp [Uh0Path.last]; rw [← List.getLast_tail hne_t]; exact List.getLast_mem hne_t))
        exact ⟨wt.append (.cons hlast_mem hadj_LC (.nil _ (Finset.mem_union_right _ hwC_mem)))⟩
      · exact ⟨lift_sub (Classical.choice (hsub_conn.2 x hx2 wChild hwC_mem))⟩
    refine ⟨⟨wChild, Finset.mem_union_right _ hwC_mem⟩, fun u hu v hv => ?_⟩
    exact ⟨(Classical.choice (htoC u hu)).append (Classical.choice (htoC v hv)).reverse⟩
  refine ⟨U₀, U₁, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.disjoint_left]; intro x hxU hxU0
    obtain ⟨P, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hxU0)
    exact Finset.disjoint_left.mp (P.disjoint_U hk)
      (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.head_mem P.nonempty))) hxU
  · rw [Finset.disjoint_left]; intro x hxU hxU1
    obtain ⟨P, _, hxP⟩ := Finset.mem_biUnion.mp hxU1
    rcases Finset.mem_union.mp hxP with hx_tail | hx_sub
    · exact Finset.disjoint_left.mp (P.disjoint_U hk)
        (Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_of_mem_tail (List.mem_toFinset.mp hx_tail)))) hxU
    · exact Finset.disjoint_left.mp (P.disjoint_U hk)
        (Finset.mem_union_right _ ((mem_subVerts hk).mpr (ternDesc_subset_of_mem (hchild_spec P).1
          ((mem_subVerts hk).mp hx_sub)))) hxU
  · rw [Finset.disjoint_left]; intro x hxU0 hxU1
    obtain ⟨P, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hxU0)
    obtain ⟨Q, _, hxQ⟩ := Finset.mem_biUnion.mp hxU1
    rcases Finset.mem_union.mp hxQ with hx_tail | hx_sub
    · obtain ⟨u, hu, hadj⟩ := P.first_adj_U
      have hadj' : (thGraph k h).adj P.first u = true := hadj
      have := Q.tail_not_adj_U P.first (List.mem_toFinset.mp hx_tail) u hu; rw [hadj'] at this; cases this
    · have h1 := hfirst_h P; have h2 := (ternDesc_height_le_and_eq ((mem_subVerts hk).mp hx_sub)).1
      rw [(hchild_spec Q).2] at h2; change h₀ ≤ ternHeight (bagVert hk P.first) at h1
      change ternHeight (bagVert hk P.first) ≤ h₀ - 1 at h2; omega
  · intro v hv; obtain ⟨P, hP, hvP⟩ := Finset.mem_biUnion.mp hv
    refine ⟨U1Of P, Finset.subset_biUnion_of_mem U1Of hP, hvP, hU1Of_conn P, ?_⟩
    have hcard_sub : (subVerts k h (childOf P)).card = ternSize (h₀ - 1) * k := by
      dsimp [subVerts, liftVerts]
      rw [prodFinset_card (T := completeTernary h) (H := pathGraph k) hk, ternDesc_card, (hchild_spec P).2]
    have hle_sub := Finset.card_le_card (Finset.subset_union_right (s₁ := P.verts.tail.toFinset)
      (s₂ := subVerts k h (childOf P)))
    change (subVerts k h (childOf P)).card ≤ (U1Of P).card at hle_sub
    rw [hcard_sub] at hle_sub; omega
  · intro u hu; obtain ⟨P, hP, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    refine ⟨?_, P.first_adj_U⟩
    cases hlen : P.verts.length with
    | zero => exact False.elim (P.nonempty (List.length_eq_zero_iff.mp hlen))
    | succ m => cases m with
      | zero =>
          have hfl : P.first = P.last := by
            dsimp [Uh0Path.first, Uh0Path.last]; rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
          refine ⟨packVert (ternSize h) k (childOf P) (idxVert hk P.last),
            Finset.mem_biUnion.mpr ⟨P, List.mem_toFinset.mpr hP, Finset.mem_union_right _
              ((mem_subVerts hk).mpr (by simpa [bagVert] using self_mem_ternDesc (childOf P)))⟩, ?_⟩
          have hlast_h0 : ternHeight (bagVert hk P.last) = h₀ := P.last_h0 hk
          rw [hfl]
          conv_lhs => lhs; rw [← packVert_vertFst_vertSnd hk P.last]
          change (thGraph k h).adj (packVert (ternSize h) k (bagVert hk P.last) (idxVert hk P.last)) _ = true
          exact thGraph_adj_pack_right hk (idxVert hk P.last)
            (ternAdj_of_child (hchild_spec P).1 (by rw [hlast_h0, (hchild_spec P).2]; omega))
      | succ m' =>
          refine ⟨P.verts[1]'(by omega), Finset.mem_biUnion.mpr ⟨P, List.mem_toFinset.mpr hP,
            Finset.mem_union_left _ (List.mem_toFinset.mpr (by
              rw [List.mem_iff_getElem]; exact ⟨0, by simp; omega, by simp [List.getElem_tail]⟩))⟩,
            by simpa [Uh0Path.first, List.head_eq_getElem] using P.isWalk 0 (by omega)⟩
  · intro v hv w hw; obtain ⟨P, _, hvP⟩ := Finset.mem_biUnion.mp hv
    rcases Finset.mem_union.mp hvP with hv_tail | hv_sub
    · exact P.tail_not_adj_U v (List.mem_toFinset.mp hv_tail) w hw
    · by_contra hbad; have hadj := Bool.eq_true_of_not_eq_false hbad
      have hbv := (mem_subVerts hk).mp hv_sub
      have hlast_h0 : ternHeight (bagVert hk P.last) = h₀ := P.last_h0 hk
      have hne_t0 : bagVert hk v ≠ bagVert hk P.last := fun he => by
        have h1 := (ternDesc_height_le_and_eq hbv).1; rw [he, hlast_h0, (hchild_spec P).2] at h1; omega
      have hbv_t0 := ternDesc_subset_of_mem (hchild_spec P).1 hbv
      have hbw_t0 : bagVert hk w ∈ ternDesc (bagVert hk P.last) := by
        rcases (thGraph_adj_coords hk hadj).1 with heq | hadj_t
        · exact heq ▸ hbv_t0
        · exact ternDesc_boundary hbv_t0 hne_t0 hadj_t
      exact Finset.disjoint_left.mp (P.disjoint_U hk) (Finset.mem_union_right _ ((mem_subVerts hk).mpr hbw_t0)) hw
  · intro u₁ hu₁ u₂ hu₂
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu₁)
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu₂)
    exact hind.2.1 P hP Q hQ
  · intro u₁ hu₁ u₂ hu₂ w₁ hw₁ w₂ hw₂ h1 h2
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu₁)
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu₂)
    exact hind.2.2.1 P hP Q hQ w₁ hw₁ w₂ hw₂ h1 h2
  · intro w hw u₁ hu₁ u₂ hu₂ h1 h2
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu₁)
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu₂)
    exact hind.2.2.2 P hP Q hQ w hw h1 h2
  · rw [List.toFinset_card_of_nodup hind.1, List.length_map]

/-- Helper: every strict descendant `u ∈ ternDesc t` (`ternHeight u < ternHeight t`) lies under
some direct child `c ∈ levelTrees h (ternHeight t - 1) t`. -/
theorem exists_child_ancestor_of_desc {h : Nat} {t u : Fin (ternSize h)}
    (hu : u ∈ ternDesc t) (hlt : ternHeight u < ternHeight t) :
    ∃ c ∈ levelTrees h (ternHeight t - 1) t, u ∈ ternDesc c := by
  induction h with
  | zero => have := ternHeight_le t; omega
  | succ h ih =>
      by_cases ht0 : t.1 = 0
      · have heq : t = ⟨0, ternSize_pos (h + 1)⟩ := Fin.ext ht0
        subst heq; rw [ternHeight_root] at hlt ⊢
        have hu0 : u.1 ≠ 0 := fun h0 => by
          rw [show u = ⟨0, ternSize_pos (h + 1)⟩ from Fin.ext h0, ternHeight_root] at hlt; omega
        obtain ⟨c, j, rfl⟩ := ternSubEmbed_cover hu0
        refine ⟨ternSubEmbed h c ⟨0, ternSize_pos h⟩, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
        · rw [ternDesc_root]; exact Finset.mem_univ _
        · simp [ternHeight_subEmbed]
        · rw [ternDesc_subEmbed, ternDesc_root]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · obtain ⟨ct, jt, rfl⟩ := ternSubEmbed_cover ht0
        rw [ternDesc_subEmbed, Finset.mem_image] at hu; obtain ⟨u', hu', rfl⟩ := hu
        rw [ternHeight_subEmbed, ternHeight_subEmbed] at hlt
        obtain ⟨c', hc', hu'c⟩ := ih hu' hlt; rw [levelTrees, Finset.mem_filter] at hc'
        exact ⟨ternSubEmbed h ct c', Finset.mem_filter.mpr
          ⟨by rw [ternDesc_subEmbed]; exact Finset.mem_image_of_mem _ hc'.1,
            by rw [ternHeight_subEmbed, ternHeight_subEmbed]; exact hc'.2⟩,
          by rw [ternDesc_subEmbed]; exact Finset.mem_image_of_mem _ hu'c⟩

/-- **Easy-on-`t` Subset (`Def 21`):** `U` is easy on `t ∈ V_{h₁}(h)` when `U ∩ V_{>h₀}(h, k, t) = ∅`
and there is a unique `freeRoot ∈ V_{h₀+1}(h, t)` whose subtree `V(h, k, freeRoot)` is disjoint from `U`. -/
def IsEasyOn (k h h₀ : Nat) (t : Fin (ternSize h)) (U : Finset (Fin (thGraph k h).numV)) : Prop :=
  Disjoint U (gtLevelVerts k h h₀ t) ∧
  ∃ freeRoot ∈ levelTrees h (h₀ + 1) t,
    Disjoint U (subVerts k h freeRoot) ∧
    ∀ s ∈ levelTrees h (h₀ + 1) t, s ≠ freeRoot → (U ∩ subVerts k h s).Nonempty

private def upwardPath {h : Nat} : (d : Nat) → (u : Fin (ternSize h)) →
    ternHeight u + d ≤ h → List (Fin (ternSize h))
  | 0, u, _ => [u]
  | d + 1, u, hle =>
      have hu0 : u.1 ≠ 0 := fun h0 => by have := (ternHeight_eq_self_iff u).mpr h0; omega
      u :: upwardPath d (ternParent u hu0) (by rw [ternHeight_parent u hu0]; omega)

private theorem upwardPath_len {h : Nat} : ∀ (d : Nat) (u : Fin (ternSize h)) (hle : ternHeight u + d ≤ h),
    (upwardPath d u hle).length = d + 1
  | 0, _, _ => rfl
  | d + 1, u, hle => by simp [upwardPath, upwardPath_len d]

private theorem upwardPath_head {h : Nat} (d : Nat) (u : Fin (ternSize h)) (hle : ternHeight u + d ≤ h) :
    (upwardPath d u hle).head (by cases d <;> simp [upwardPath]) = u := by
  cases d <;> rfl

private theorem upwardPath_last {h : Nat} : ∀ (d : Nat) (u : Fin (ternSize h))
    (hle : ternHeight u + d ≤ h) (t : Fin (ternSize h)),
    u ∈ ternDesc t → ternHeight t = ternHeight u + d →
    (upwardPath d u hle).getLast (by cases d <;> simp [upwardPath]) = t
  | 0, u, _, t, hu, ht => by
      dsimp [upwardPath]; exact (ternDesc_height_le_and_eq hu).2.mp (by omega)
  | d + 1, u, hle, t, hu, ht => by
      have hu0 : u.1 ≠ 0 := fun h0 => by have := (ternHeight_eq_self_iff u).mpr h0; omega
      have hrec := upwardPath_last d (ternParent u hu0) (by rw [ternHeight_parent u hu0]; omega) t
        (ternDesc_parent_mem hu (fun e => by rw [e] at ht; omega)).2 (by rw [ternHeight_parent u hu0]; omega)
      have hne_rec : upwardPath d (ternParent u hu0) (by rw [ternHeight_parent u hu0]; omega) ≠ [] := by
        cases d <;> simp [upwardPath]
      change (u :: upwardPath d (ternParent u hu0) (by rw [ternHeight_parent u hu0]; omega)).getLast _ = t
      rw [List.getLast_cons hne_rec]; exact hrec

private theorem upwardPath_mem_spec {h : Nat} : ∀ (d : Nat) (u : Fin (ternSize h))
    (hle : ternHeight u + d ≤ h) {x : Fin (ternSize h)},
    x ∈ upwardPath d u hle → ternHeight u ≤ ternHeight x ∧ u ∈ ternDesc x
  | 0, u, _, x, hx => by simp [upwardPath] at hx; subst hx; exact ⟨le_rfl, self_mem_ternDesc _⟩
  | d + 1, u, hle, x, hx => by
      simp only [upwardPath, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ⟨le_rfl, self_mem_ternDesc _⟩
      · have hu0 : u.1 ≠ 0 := fun h0 => by have := (ternHeight_eq_self_iff u).mpr h0; omega
        obtain ⟨hh, hd⟩ := upwardPath_mem_spec d (ternParent u hu0) _ hx'
        rw [ternHeight_parent u hu0] at hh
        exact ⟨by omega, ternDesc_subset_of_mem hd (self_mem_ternDesc_parent u hu0)⟩

private theorem upwardPath_mem_desc {h : Nat} : ∀ (d : Nat) (u : Fin (ternSize h))
    (hle : ternHeight u + d ≤ h) (t : Fin (ternSize h)),
    u ∈ ternDesc t → ternHeight t = ternHeight u + d → ∀ z ∈ upwardPath d u hle, z ∈ ternDesc t
  | 0, u, _, t, hu, _, z, hz => by simp [upwardPath] at hz; exact hz ▸ hu
  | d + 1, u, hle, t, hu, ht, z, hz => by
      simp only [upwardPath, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact hu
      · have hu0 : u.1 ≠ 0 := fun h0 => by have := (ternHeight_eq_self_iff u).mpr h0; omega
        exact upwardPath_mem_desc d _ _ t (ternDesc_parent_mem hu (fun e => by rw [e] at ht; omega)).2
          (by rw [ternHeight_parent u hu0]; omega) z hz'

private theorem upwardPath_adj {h : Nat} : ∀ (d : Nat) (u : Fin (ternSize h))
    (hle : ternHeight u + d ≤ h) (i : Nat) (hi : i + 1 < (upwardPath d u hle).length),
    ternAdj h ((upwardPath d u hle).get ⟨i, Nat.lt_of_succ_lt hi⟩) ((upwardPath d u hle).get ⟨i + 1, hi⟩) = true
  | 0, _, _, i, hi => by simp [upwardPath] at hi
  | d + 1, u, hle, i, hi => by
      cases i with
      | zero =>
          have hu0 : u.1 ≠ 0 := fun h0 => by have := (ternHeight_eq_self_iff u).mpr h0; omega
          cases d <;> exact (ternParent_spec u hu0).2
      | succ i' => exact upwardPath_adj d _ _ i' (by simpa [upwardPath] using hi)

private theorem upwardPath_getElem_height {h : Nat} : ∀ (d : Nat) (u : Fin (ternSize h))
    (hle : ternHeight u + d ≤ h) (i : Nat) (hi : i < (upwardPath d u hle).length),
    ternHeight ((upwardPath d u hle).get ⟨i, hi⟩) = ternHeight u + i
  | 0, u, _, i, hi => by
      simp only [upwardPath, List.length_singleton] at hi
      have : i = 0 := by omega
      subst this; simp [upwardPath]
  | d + 1, u, hle, i, hi => by
      cases i with
      | zero => simp [upwardPath]
      | succ i' =>
          have hu0 : u.1 ≠ 0 := fun h0 => by have := (ternHeight_eq_self_iff u).mpr h0; omega
          have hi' : i' < (upwardPath d (ternParent u hu0) (by rw [ternHeight_parent u hu0]; omega)).length := by
            simpa [upwardPath] using hi
          have hrec := upwardPath_getElem_height d (ternParent u hu0)
            (by rw [ternHeight_parent u hu0]; omega) i' hi'
          have hpar_h : ternHeight (ternParent u hu0) = ternHeight u + 1 := ternHeight_parent u hu0
          let xs := u :: upwardPath d (ternParent u hu0) (by rw [hpar_h]; omega)
          change ternHeight (xs[i' + 1]'(by simpa [upwardPath, xs] using hi)) = ternHeight u + (i' + 1)
          rw [List.getElem_cons_succ]
          simp only [List.get_eq_getElem] at hrec
          rw [hrec, hpar_h]; ring

private theorem liftUpwardPath_connected {k h : Nat} (hk : 0 < k) (d : Nat)
    (u : Fin (ternSize h)) (hle : ternHeight u + d ≤ h) (j : Fin k) :
    let vs := (upwardPath d u hle).map (fun t => packVert (ternSize h) k t j)
    (thGraph k h).IsConnectedOn vs.toFinset := by
  intro vs
  have hne : vs ≠ [] := by simp [vs]; cases d <;> simp [upwardPath]
  have hstep : ∀ (r : Nat) (hr : r < vs.length),
      Nonempty ((thGraph k h).WalkIn vs.toFinset (vs[0]'(List.length_pos_of_ne_nil hne)) (vs[r]'hr)) := by
    intro r; induction r with
    | zero => intro hr; exact ⟨.nil _ (List.mem_toFinset.mpr (List.getElem_mem hr))⟩
    | succ r ih =>
        intro hr; obtain ⟨w⟩ := ih (by omega)
        have hadj : (thGraph k h).adj (vs[r]'(by omega)) (vs[r + 1]'hr) = true := by
          simp only [vs, List.getElem_map]
          exact thGraph_adj_pack_right hk j (upwardPath_adj d u hle r (by simpa [vs] using hr))
        exact ⟨w.append (.cons (List.mem_toFinset.mpr (List.getElem_mem (by omega))) hadj
          (.nil _ (List.mem_toFinset.mpr (List.getElem_mem hr))))⟩
  refine ⟨⟨vs.head hne, List.mem_toFinset.mpr (List.head_mem hne)⟩, fun x hx y hy => ?_⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
  obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hy)
  exact ⟨(Classical.choice (hstep a ha)).reverse.append (Classical.choice (hstep b hb))⟩

/-- Distinct same-height subtrees have disjoint and non-adjacent `subVerts`. -/
private theorem subVerts_not_adj_ne {k h : Nat} (hk : 0 < k) {s₁ s₂ : Fin (ternSize h)}
    (hh : ternHeight s₁ = ternHeight s₂) (hne : s₁ ≠ s₂)
    {x y : Fin (thGraph k h).numV} (hx : x ∈ subVerts k h s₁) (hy : y ∈ subVerts k h s₂) :
    x ≠ y ∧ (thGraph k h).adj x y = false := by
  have hbx := (mem_subVerts hk).mp hx; have hby := (mem_subVerts hk).mp hy
  have hdisj := ternDesc_disjoint_of_same_height hh hne
  refine ⟨fun he => Finset.disjoint_left.mp hdisj hbx (he ▸ hby), ?_⟩
  by_contra hbad; have hadj := Bool.eq_true_of_not_eq_false hbad
  rcases (thGraph_adj_coords hk hadj).1 with heq | hadj_t
  · exact Finset.disjoint_left.mp hdisj hbx (heq ▸ hby)
  · by_cases hx1 : bagVert hk x = s₁
    · by_cases hy2 : bagVert hk y = s₂
      · rw [hx1, hy2] at hadj_t; rcases ternAdj_height_diff hadj_t with h1 | h1 <;> omega
      · exact Finset.disjoint_left.mp hdisj hbx
          (ternDesc_boundary hby hy2 (by rw [ternAdj_symm]; exact hadj_t))
    · exact Finset.disjoint_left.mp hdisj (ternDesc_boundary hbx hx1 hadj_t) hby

private theorem upwardPath_tail_head {h d : Nat} (u : Fin (ternSize h))
    (hle : ternHeight u + d ≤ h) (hd : 1 ≤ d) (hne) :
    have hu0 : u.1 ≠ 0 := fun h0 => by have := (ternHeight_eq_self_iff u).mpr h0; omega
    (upwardPath d u hle).tail.head hne = ternParent u hu0 := by
  cases d with
  | zero => omega
  | succ d' => simp [upwardPath, upwardPath_head]

private theorem ternDesc_ancestor_chain : ∀ {h : Nat} {w a b : Fin (ternSize h)},
    w ∈ ternDesc a → w ∈ ternDesc b → ternHeight a ≤ ternHeight b → a ∈ ternDesc b
  | 0, _, _, _, _, _, _ => Finset.mem_univ _
  | h + 1, w, a, b, hwa, hwb, hle => by
      by_cases hb0 : b.1 = 0
      · have heqb : b = ⟨0, ternSize_pos (h + 1)⟩ := Fin.ext hb0
        rw [heqb, ternDesc_root]; exact Finset.mem_univ _
      · obtain ⟨cb, jb, rfl⟩ := ternSubEmbed_cover hb0
        rw [ternDesc_subEmbed, Finset.mem_image] at hwb
        obtain ⟨w', hw', rfl⟩ := hwb
        have ha0 : a.1 ≠ 0 := fun h0 => by
          have hha := (ternHeight_eq_self_iff a).mpr h0
          rw [ternHeight_subEmbed] at hle; have := ternHeight_le jb; omega
        obtain ⟨ca, ja, rfl⟩ := ternSubEmbed_cover ha0
        rw [ternDesc_subEmbed, Finset.mem_image] at hwa
        obtain ⟨w'', hw'', heq⟩ := hwa
        have hval : 1 + ca.1 * ternSize h + w''.1 = 1 + cb.1 * ternSize h + w'.1 :=
          congrArg Fin.val heq
        have hca : ca = cb := Fin.ext (by
          have h1 : ca.1 = 0 ∨ ca.1 = 1 ∨ ca.1 = 2 := by omega
          have h2 : cb.1 = 0 ∨ cb.1 = 1 ∨ cb.1 = 2 := by omega
          rcases h1 with ha1 | ha1 | ha1 <;> rcases h2 with hb1 | hb1 | hb1 <;>
            simp [ha1, hb1] at hval <;> omega)
        subst hca
        have hw_eq : w'' = w' := ternSubEmbed_inj h ca heq
        subst hw_eq
        rw [ternDesc_subEmbed]
        exact Finset.mem_image_of_mem _ (ternDesc_ancestor_chain hw'' hw' (by simpa using hle))

/-- **Lemma 21 (`lemma21_triple_bottomup`):** Let `1 ≤ k`, `h₀ + 4 ≤ h₁ ≤ h`, `thresh < ternSize (h₀ + 1) * k`,
`t ∈ V_{h₁}(h)`, and `IsEasyOn k h h₀ t U`. Then there exist `U₀, U₁` disjoint from `U` such that
`TargetTriple (thGraph k h) thresh U U₀ U₁` and `U₀.card = 3 ^ (h₁ - h₀ - 2) - 1`. -/
theorem lemma21_triple_bottomup {k h h₀ h₁ thresh : Nat} (hk : 1 ≤ k)
    (hgap : h₀ + 4 ≤ h₁) (hh1 : h₁ ≤ h)
    (hthresh : thresh < ternSize (h₀ + 1) * k)
    {t : Fin (ternSize h)} (ht : ternHeight t = h₁)
    {U : Finset (Fin (thGraph k h).numV)} (heasy : IsEasyOn k h h₀ t U) :
    ∃ U₀ U₁ : Finset (Fin (thGraph k h).numV),
      TargetTriple (thGraph k h) thresh U U₀ U₁ ∧ U₀.card = 3 ^ (h₁ - h₀ - 2) - 1 := by
  classical
  obtain ⟨hU_gt, freeRoot, hfree_mem, hfree_disj, hloaded_ne⟩ := heasy
  rw [levelTrees, Finset.mem_filter] at hfree_mem
  obtain ⟨rootU, hrootU_mem, hfree_in_rootU⟩ :=
    exists_child_ancestor_of_desc hfree_mem.1 (by rw [ht, hfree_mem.2]; omega)
  rw [levelTrees, Finset.mem_filter] at hrootU_mem
  have hrootU_h : ternHeight rootU = h₁ - 1 := by rw [ht] at hrootU_mem; exact hrootU_mem.2
  let Loaded := (levelTrees h (h₀ + 1) rootU).erase freeRoot
  have hfree_in_lev : freeRoot ∈ levelTrees h (h₀ + 1) rootU :=
    Finset.mem_filter.mpr ⟨hfree_in_rootU, hfree_mem.2⟩
  have hLoaded_card : Loaded.card = 3 ^ (h₁ - h₀ - 2) - 1 := by
    rw [Finset.card_erase_of_mem hfree_in_lev, levelTrees, ternDesc_level_card rootU (by omega), hrootU_h]
    congr 1; congr 1; omega
  have hLoaded_ne : ∀ s ∈ Loaded, (U ∩ subVerts k h s).Nonempty := fun s hs => by
    have hsm := Finset.mem_erase.mp hs; have hsl := Finset.mem_filter.mp hsm.2
    exact hloaded_ne s (Finset.mem_filter.mpr ⟨ternDesc_subset_of_mem hrootU_mem.1 hsl.1, hsl.2⟩) hsm.1
  let wOf (s : Fin (ternSize h)) (hs : s ∈ Loaded) : Fin (thGraph k h).numV :=
    Classical.choose ((U ∩ subVerts k h s).exists_max_image (vertHeight hk) (hLoaded_ne s hs))
  have hwOf_spec (s : Fin (ternSize h)) (hs : s ∈ Loaded) :=
    Classical.choose_spec ((U ∩ subVerts k h s).exists_max_image (vertHeight hk) (hLoaded_ne s hs))
  have hwOf_h_le (s : Fin (ternSize h)) (hs : s ∈ Loaded) : vertHeight hk (wOf s hs) ≤ h₀ := by
    have hw := (hwOf_spec s hs).1; rw [Finset.mem_inter, mem_subVerts hk] at hw
    have hs_mem := (Finset.mem_filter.mp (Finset.mem_erase.mp hs).2).1
    by_contra hgt
    have hgt' : h₀ < vertHeight hk (wOf s hs) := Nat.lt_of_not_le hgt
    exact Finset.disjoint_left.mp hU_gt hw.1 ((mem_gtLevelVerts hk).mpr
      ⟨ternDesc_subset_of_mem hrootU_mem.1 (ternDesc_subset_of_mem hs_mem hw.2), hgt'⟩)
  have hlen_ge : ∀ s (hs : s ∈ Loaded), vertHeight hk (wOf s hs) + (h₁ - 1 - vertHeight hk (wOf s hs)) ≤ h :=
    fun s hs => by have := hwOf_h_le s hs; omega
  let pathVerts (s : Fin (ternSize h)) (hs : s ∈ Loaded) : List (Fin (thGraph k h).numV) :=
    (upwardPath (h₁ - 1 - vertHeight hk (wOf s hs)) (bagVert hk (wOf s hs)) (hlen_ge s hs)).tail.map
      (fun b => packVert (ternSize h) k b (idxVert hk (wOf s hs)))
  have hpath_len : ∀ s (hs : s ∈ Loaded), 3 ≤ (pathVerts s hs).length := fun s hs => by
    have := hwOf_h_le s hs
    have hup_len := upwardPath_len (h₁ - 1 - vertHeight hk (wOf s hs)) (bagVert hk (wOf s hs)) (hlen_ge s hs)
    dsimp only [pathVerts]
    rw [List.length_map, List.length_tail, hup_len]; omega
  have hpath_ne : ∀ s (hs : s ∈ Loaded), pathVerts s hs ≠ [] := fun s hs =>
    List.ne_nil_of_length_pos (by have := hpath_len s hs; omega)
  let firstOf (s : Fin (ternSize h)) (hs : s ∈ Loaded) := (pathVerts s hs).head (hpath_ne s hs)
  let pStar (s : Fin (ternSize h)) (hs : s ∈ Loaded) := (pathVerts s hs).tail.toFinset
  have hPU_hle : ternHeight freeRoot + (h₁ - 1 - (h₀ + 1)) ≤ h := by rw [hfree_mem.2]; omega
  let pU : Finset (Fin (thGraph k h).numV) :=
    ((upwardPath (h₁ - 1 - (h₀ + 1)) freeRoot hPU_hle).map
      (fun b => packVert (ternSize h) k b ⟨0, hk⟩)).toFinset
  let U₀ : Finset (Fin (thGraph k h).numV) := Loaded.attach.image fun ⟨s, hs⟩ => firstOf s hs
  let U₁ : Finset (Fin (thGraph k h).numV) :=
    liftVerts k h {rootU} ∪ subVerts k h freeRoot ∪ pU ∪
      Loaded.attach.biUnion fun ⟨s, hs⟩ => pStar s hs
  have hfirst_eq : ∀ s (hs : s ∈ Loaded),
      let w := wOf s hs
      have hw0 : (bagVert hk w).1 ≠ 0 := fun h0 => by
        have := (ternHeight_eq_self_iff (bagVert hk w)).mpr h0
        have := hwOf_h_le s hs; change ternHeight (bagVert hk w) ≤ h₀ at this; omega
      firstOf s hs = packVert (ternSize h) k (ternParent (bagVert hk w) hw0) (idxVert hk w) := by
    intro s hs w hw0
    have hwle := hwOf_h_le s hs
    have hup_len := upwardPath_len (h₁ - 1 - vertHeight hk (wOf s hs)) (bagVert hk (wOf s hs)) (hlen_ge s hs)
    have hup_tne : (upwardPath (h₁ - 1 - vertHeight hk (wOf s hs))
        (bagVert hk (wOf s hs)) (hlen_ge s hs)).tail ≠ [] := by
      rw [← List.length_pos_iff_ne_nil, List.length_tail, hup_len]; omega
    have hup_hd := upwardPath_tail_head (bagVert hk (wOf s hs)) (hlen_ge s hs)
      (by omega) hup_tne
    dsimp only [firstOf, pathVerts]
    rw [List.head_map, hup_hd]
  have hfirst_in_s : ∀ s (hs : s ∈ Loaded), firstOf s hs ∈ subVerts k h s := fun s hs => by
    let w := wOf s hs
    have hwb : bagVert hk w ∈ ternDesc s := (mem_subVerts hk).mp (Finset.mem_inter.mp (hwOf_spec s hs).1).2
    have hsl := Finset.mem_filter.mp (Finset.mem_erase.mp hs).2
    have hwle : vertHeight hk w ≤ h₀ := hwOf_h_le s hs
    have hne_s : bagVert hk w ≠ s := fun e => by
      have h1 : ternHeight (bagVert hk w) = h₀ + 1 := by rw [e]; exact hsl.2
      change ternHeight (bagVert hk w) ≤ h₀ at hwle; omega
    obtain ⟨hw0, hp_mem⟩ := ternDesc_parent_mem hwb hne_s
    rw [hfirst_eq s hs]; exact (mem_subVerts hk).mpr (by simpa [bagVert] using hp_mem)
  have hpStar_heights : ∀ s (hs : s ∈ Loaded), ∀ v ∈ pStar s hs,
      vertHeight hk (wOf s hs) + 2 ≤ vertHeight hk v ∧ bagVert hk v ∈ ternDesc rootU := by
    intro s hs v hv
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hv)
    let up := upwardPath (h₁ - 1 - vertHeight hk (wOf s hs)) (bagVert hk (wOf s hs)) (hlen_ge s hs)
    have hr' : r < up.length - 1 - 1 := by
      simpa only [pathVerts, up, List.length_tail, List.length_map] using hr
    have hr1 : r + 2 < up.length := by omega
    have hveq : (pathVerts s hs).tail[r] = packVert (ternSize h) k (up[r + 2]'hr1) (idxVert hk (wOf s hs)) := by
      simp [pathVerts, up, List.getElem_tail, List.getElem_map, Nat.add_assoc]
    rw [hveq]
    have hht2 := upwardPath_getElem_height _ (bagVert hk (wOf s hs)) (hlen_ge s hs) (r + 2) hr1
    have hlast_mem := upwardPath_mem_desc _ (bagVert hk (wOf s hs)) (hlen_ge s hs) rootU
      (ternDesc_subset_of_mem (Finset.mem_filter.mp (Finset.mem_erase.mp hs).2).1
        ((mem_subVerts hk).mp (Finset.mem_inter.mp (hwOf_spec s hs).1).2))
      (by rw [hrootU_h]; change h₁ - 1 = vertHeight hk (wOf s hs) + (h₁ - 1 - vertHeight hk (wOf s hs))
          have := hwOf_h_le s hs; omega)
      _ (List.getElem_mem hr1)
    have hv_ge : vertHeight hk (wOf s hs) + 2 ≤
        vertHeight hk (packVert (ternSize h) k (up[r + 2]'hr1) (idxVert hk (wOf s hs))) := by
      dsimp only [vertHeight, bagVert]; rw [vertFst_packVert]
      simp only [List.get_eq_getElem] at hht2
      change ternHeight (up[r + 2]'hr1) = ternHeight (bagVert hk (wOf s hs)) + (r + 2) at hht2
      rw [hht2]
      change vertHeight hk (wOf s hs) + 2 ≤ vertHeight hk (wOf s hs) + (r + 2)
      omega
    exact ⟨hv_ge, by simpa [bagVert] using hlast_mem⟩
  have hU1_conn : (thGraph k h).IsConnectedOn U₁ := by
    let hub := packVert (ternSize h) k rootU ⟨0, hk⟩
    have hhub_mem : hub ∈ U₁ := Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ ((mem_liftVerts hk).mpr (by simp [bagVert, hub]))))
    have hroot_conn := liftVerts_isConnectedOn hk ⟨⟨rootU, Finset.mem_singleton_self _⟩,
      fun a ha b hb => by
        rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]
        exact ⟨.nil _ (Finset.mem_singleton_self _)⟩⟩
    have hfree_conn := liftVerts_isConnectedOn hk (ternDesc_isConnectedOn freeRoot)
    have hpU_conn := liftUpwardPath_connected hk (h₁ - 1 - (h₀ + 1)) freeRoot hPU_hle ⟨0, hk⟩
    have hlift_w : ∀ {A : Finset (Fin (thGraph k h).numV)} (_ : A ⊆ U₁) {a b},
        (thGraph k h).WalkIn A a b → (thGraph k h).WalkIn U₁ a b := by
      intro A hA a b w; induction w with
      | nil x hx => exact .nil x (hA hx)
      | cons hx hadj rest ih => exact .cons (hA hx) hadj ih
    have hne_upU : upwardPath (h₁ - 1 - (h₀ + 1)) freeRoot hPU_hle ≠ [] :=
      List.ne_nil_of_length_pos (by rw [upwardPath_len]; omega)
    have hpU_hub : hub ∈ pU := by
      have hl := List.getLast_mem hne_upU
      rw [upwardPath_last _ freeRoot hPU_hle rootU hfree_in_rootU
        (by rw [hrootU_h, hfree_mem.2]; omega)] at hl
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨rootU, hl, rfl⟩)
    have hpU_free : packVert (ternSize h) k freeRoot ⟨0, hk⟩ ∈ pU := by
      have hh := List.head_mem hne_upU
      rw [upwardPath_head] at hh
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨freeRoot, hh, rfl⟩)
    have hsub_root : liftVerts k h {rootU} ⊆ U₁ :=
      Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
    have hsub_free : subVerts k h freeRoot ⊆ U₁ :=
      Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
    have hsub_pU : pU ⊆ U₁ := Finset.subset_union_right.trans Finset.subset_union_left
    have htoHub : ∀ v ∈ U₁, Nonempty ((thGraph k h).WalkIn U₁ v hub) := fun v hv => by
      simp only [U₁, Finset.mem_union] at hv
      rcases hv with ((hv1 | hv2) | hv3) | hv4
      · exact ⟨hlift_w hsub_root (Classical.choice (hroot_conn.2 v hv1 hub
          ((mem_liftVerts hk).mpr (by simp [bagVert, hub]))))⟩
      · exact ⟨(hlift_w hsub_free (Classical.choice (hfree_conn.2 v hv2 (packVert (ternSize h) k freeRoot ⟨0, hk⟩)
          ((mem_subVerts hk).mpr (by simpa [bagVert] using self_mem_ternDesc freeRoot))))).append
          (hlift_w hsub_pU (Classical.choice (hpU_conn.2 _ hpU_free hub hpU_hub)))⟩
      · exact ⟨hlift_w hsub_pU (Classical.choice (hpU_conn.2 v hv3 hub hpU_hub))⟩
      · obtain ⟨⟨s, hs⟩, _, hvs⟩ := Finset.mem_biUnion.mp hv4
        let vs := pathVerts s hs
        have hlen_p := hpath_len s hs
        have hne_t : vs.tail ≠ [] := List.ne_nil_of_length_pos (by
          dsimp only [vs]; rw [List.length_tail]; omega)
        have hlast_vs : vs.tail.getLast hne_t = packVert (ternSize h) k rootU (idxVert hk (wOf s hs)) := by
          rw [List.getLast_tail hne_t]
          let up := upwardPath (h₁ - 1 - vertHeight hk (wOf s hs)) (bagVert hk (wOf s hs)) (hlen_ge s hs)
          have hup_len := upwardPath_len (h₁ - 1 - vertHeight hk (wOf s hs))
            (bagVert hk (wOf s hs)) (hlen_ge s hs)
          have hne_up_t : up.tail ≠ [] := by
            dsimp only [up]
            rw [← List.length_pos_iff_ne_nil, List.length_tail, hup_len]
            have := hwOf_h_le s hs; omega
          simp only [vs, pathVerts]
          change (up.tail.map fun b => packVert (ternSize h) k b (idxVert hk (wOf s hs))).getLast _ = _
          rw [List.getLast_map, List.getLast_tail hne_up_t]
          rw [upwardPath_last _ _ (hlen_ge s hs) rootU
            (ternDesc_subset_of_mem (Finset.mem_filter.mp (Finset.mem_erase.mp hs).2).1
              ((mem_subVerts hk).mp (Finset.mem_inter.mp (hwOf_spec s hs).1).2))
            (by rw [hrootU_h]; change h₁ - 1 = vertHeight hk (wOf s hs) + (h₁ - 1 - vertHeight hk (wOf s hs))
                have := hwOf_h_le s hs; omega)]
        obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hvs)
        have hwalk_end : ∀ k0 : Nat, ∀ r0 : Nat, (hr0 : r0 < vs.tail.length) →
            r0 + k0 = vs.tail.length - 1 →
            Nonempty ((thGraph k h).WalkIn (pStar s hs) (vs.tail[r0]'hr0) (vs.tail.getLast hne_t)) := by
          intro k0; induction k0 with
          | zero =>
              intro r0 hr0 hsum
              have heq : vs.tail[r0]'hr0 = vs.tail.getLast hne_t := by
                rw [List.getLast_eq_getElem hne_t]; congr 1
              rw [heq]; exact ⟨.nil _ (List.mem_toFinset.mpr (List.getLast_mem hne_t))⟩
          | succ k0 ih =>
              intro r0 hr0 hsum
              have hr1 : r0 + 1 < vs.tail.length := by omega
              obtain ⟨rest⟩ := ih (r0 + 1) hr1 (by omega)
              have hadj : (thGraph k h).adj (vs.tail[r0]'hr0) (vs.tail[r0 + 1]'hr1) = true := by
                simp only [vs, pathVerts, List.getElem_tail, List.getElem_map, Nat.add_assoc]
                have hup_lt : r0 + 2 + 1 < (upwardPath (h₁ - 1 - vertHeight hk (wOf s hs))
                    (bagVert hk (wOf s hs)) (hlen_ge s hs)).length := by
                  dsimp only [vs, pathVerts] at hr1
                  rw [List.length_tail, List.length_map, List.length_tail] at hr1
                  omega
                exact thGraph_adj_pack_right hk (idxVert hk (wOf s hs))
                  (upwardPath_adj _ _ (hlen_ge s hs) (r0 + 2) hup_lt)
              exact ⟨.cons (List.mem_toFinset.mpr (List.getElem_mem hr0)) hadj rest⟩
        obtain ⟨w1⟩ := hwalk_end (vs.tail.length - 1 - r) r hr (by dsimp only [vs] at hr ⊢; omega)
        rw [hlast_vs] at w1
        have hsub_ps : pStar s hs ⊆ U₁ := fun z hz =>
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨s, hs⟩, Finset.mem_attach _ _, hz⟩)
        exact ⟨(hlift_w hsub_ps w1).append (hlift_w hsub_root (Classical.choice
          (hroot_conn.2 _ ((mem_liftVerts hk).mpr (by simp [bagVert])) hub
            ((mem_liftVerts hk).mpr (by simp [bagVert, hub])))))⟩
    exact ⟨⟨hub, hhub_mem⟩, fun u hu v hv =>
      ⟨(Classical.choice (htoHub u hu)).append (Classical.choice (htoHub v hv)).reverse⟩⟩
  have hU1_in_rootU : ∀ v ∈ U₁, bagVert hk v ∈ ternDesc rootU := fun v hv => by
    simp only [U₁, Finset.mem_union] at hv
    rcases hv with ((hv1 | hv2) | hv3) | hv4
    · rw [mem_liftVerts hk, Finset.mem_singleton] at hv1; rw [hv1]; exact self_mem_ternDesc _
    · exact ternDesc_subset_of_mem hfree_in_rootU ((mem_subVerts hk).mp hv2)
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv3)
      simpa [bagVert] using upwardPath_mem_desc _ freeRoot hPU_hle rootU hfree_in_rootU
        (by rw [hrootU_h, hfree_mem.2]; omega) b hb
    · obtain ⟨⟨s, hs⟩, _, hvs⟩ := Finset.mem_biUnion.mp hv4; exact (hpStar_heights s hs v hvs).2
  have hdisj_root_U : ∀ v, bagVert hk v = rootU → v ∉ U := fun v hv hvU =>
    Finset.disjoint_left.mp hU_gt hvU ((mem_gtLevelVerts hk).mpr
      ⟨hv ▸ hrootU_mem.1, by change h₀ < ternHeight (bagVert hk v); rw [hv, hrootU_h]; omega⟩)
  have hU_in_rootU_to_s : ∀ u ∈ U, bagVert hk u ∈ ternDesc rootU → ∃ s ∈ Loaded, u ∈ subVerts k h s := by
    intro u hu hu_rootU
    have hu_h : vertHeight hk u ≤ h₀ := by
      by_contra hgt
      exact Finset.disjoint_left.mp hU_gt hu ((mem_gtLevelVerts hk).mpr
        ⟨ternDesc_subset_of_mem hrootU_mem.1 hu_rootU, Nat.lt_of_not_le hgt⟩)
    have hex_s : ∃ s ∈ levelTrees h (h₀ + 1) rootU, bagVert hk u ∈ ternDesc s := by
      have hup_to : ∀ (d : Nat) (x : Fin (ternSize h)), x ∈ ternDesc rootU →
          ternHeight x + d = h₀ + 1 → ∃ s ∈ levelTrees h (h₀ + 1) rootU, x ∈ ternDesc s := by
        intro d; induction d with
        | zero => intro x hx hh; exact ⟨x, Finset.mem_filter.mpr ⟨hx, by omega⟩, self_mem_ternDesc x⟩
        | succ d ih =>
            intro x hx hh
            obtain ⟨hx0, hp_mem⟩ := ternDesc_parent_mem hx (fun e => by rw [e, hrootU_h] at hh; omega)
            obtain ⟨s, hs, hp_s⟩ := ih (ternParent x hx0) hp_mem (by rw [ternHeight_parent x hx0]; omega)
            exact ⟨s, hs, ternDesc_subset_of_mem hp_s (self_mem_ternDesc_parent x hx0)⟩
      exact hup_to (h₀ + 1 - vertHeight hk u) (bagVert hk u) hu_rootU
        (by change vertHeight hk u + (h₀ + 1 - vertHeight hk u) = h₀ + 1; omega)
    obtain ⟨s, hs, hbu_s⟩ := hex_s
    exact ⟨s, Finset.mem_erase.mpr ⟨fun e => Finset.disjoint_left.mp hfree_disj hu
      ((mem_subVerts hk).mpr (e ▸ hbu_s)), hs⟩, (mem_subVerts hk).mpr hbu_s⟩
  have hU1_not_in_U_and_not_adj : ∀ v ∈ U₁, v ∉ U ∧ ∀ u ∈ U, (thGraph k h).adj v u = false := by
    have hU1_disj : ∀ v ∈ U₁, v ∉ U := fun v hv hvU => by
      simp only [U₁, Finset.mem_union] at hv
      rcases hv with ((hv1 | hv2) | hv3) | hv4
      · rw [mem_liftVerts hk, Finset.mem_singleton] at hv1; exact hdisj_root_U v hv1 hvU
      · exact Finset.disjoint_left.mp hfree_disj hvU hv2
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv3)
        have hht := (upwardPath_mem_spec _ _ hPU_hle hb).1
        have hb_root : b ∈ ternDesc rootU := upwardPath_mem_desc _ freeRoot hPU_hle rootU
          hfree_in_rootU (by rw [hrootU_h, hfree_mem.2]; omega) b hb
        rw [hfree_mem.2] at hht
        exact Finset.disjoint_left.mp hU_gt hvU ((mem_gtLevelVerts hk).mpr
          ⟨ternDesc_subset_of_mem hrootU_mem.1 (by simpa [bagVert] using hb_root),
            by change h₀ < ternHeight (bagVert hk _); simpa [bagVert] using by omega⟩)
      · obtain ⟨⟨s, hs⟩, _, hvs⟩ := Finset.mem_biUnion.mp hv4
        by_cases hgt0 : h₀ < vertHeight hk v
        · exact Finset.disjoint_left.mp hU_gt hvU ((mem_gtLevelVerts hk).mpr
            ⟨ternDesc_subset_of_mem hrootU_mem.1 (hpStar_heights s hs v hvs).2, hgt0⟩)
        · have hv_le : vertHeight hk v ≤ h₀ := Nat.le_of_not_lt hgt0
          obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hvs)
          let up' := upwardPath (h₁ - 1 - vertHeight hk (wOf s hs)) (bagVert hk (wOf s hs)) (hlen_ge s hs)
          have hr1 : r + 2 < up'.length := by
            have := hr
            dsimp only [pathVerts, up'] at this ⊢
            rw [List.length_tail, List.length_map, List.length_tail] at this
            omega
          have hveq : (pathVerts s hs).tail[r] =
              packVert (ternSize h) k (up'[r + 2]'hr1) (idxVert hk (wOf s hs)) := by
            simp [pathVerts, up', List.getElem_tail, List.getElem_map, Nat.add_assoc]
          have hw_up : bagVert hk (wOf s hs) ∈ ternDesc (up'[r + 2]'hr1) :=
            (upwardPath_mem_spec _ _ (hlen_ge s hs) (List.getElem_mem hr1)).2
          have hw_s : bagVert hk (wOf s hs) ∈ ternDesc s :=
            (mem_subVerts hk).mp (Finset.mem_inter.mp (hwOf_spec s hs).1).2
          have hsl := Finset.mem_filter.mp (Finset.mem_erase.mp hs).2
          have hv_s : bagVert hk ((pathVerts s hs).tail[r]'hr) ∈ ternDesc s := by
            rw [hveq]; dsimp only [bagVert]; rw [vertFst_packVert]
            exact ternDesc_ancestor_chain hw_up hw_s (by
              have hv_h : ternHeight (up'[r + 2]'hr1) ≤ h₀ := by
                have := hv_le
                rw [hveq] at this
                change ternHeight (bagVert hk _) ≤ h₀ at this
                simpa [bagVert] using this
              rw [hsl.2]; omega)
          have hmax := (hwOf_spec s hs).2 ((pathVerts s hs).tail[r]'hr)
            (Finset.mem_inter.mpr ⟨hvU, (mem_subVerts hk).mpr hv_s⟩)
          have hvh := (hpStar_heights s hs ((pathVerts s hs).tail[r]'hr) hvs).1
          change vertHeight hk ((pathVerts s hs).tail[r]'hr) ≤ vertHeight hk (wOf s hs) at hmax
          omega
    refine fun v hv => ⟨hU1_disj v hv, fun u hu => ?_⟩
    by_contra hbad; have hadj := Bool.eq_true_of_not_eq_false hbad
    have hu_in_rootU : bagVert hk u ∈ ternDesc rootU := by
      by_cases hvr : bagVert hk v = rootU
      · rcases (thGraph_adj_coords hk hadj).1 with heq | hadj_t
        · exact False.elim (hdisj_root_U u (heq.symm.trans hvr) hu)
        · rcases (ternAdj_eq_parent_iff rootU (bagVert hk u)).mp (hvr ▸ hadj_t) with ⟨hr0, hp⟩ | ⟨hu0, hp⟩
          · have hadj_t' := ternAdj_of_child hrootU_mem.1 (by rw [ht, hrootU_h]; omega)
            obtain ⟨_, hp'⟩ := ternAdj_parent_of_height_le (by rw [ternAdj_symm]; exact hadj_t') (by omega)
            have hbe : bagVert hk u = t := hp.trans hp'.symm
            have htp : ternHeight (bagVert hk u) = h₁ := by rw [hbe, ht]
            exact False.elim (Finset.disjoint_left.mp hU_gt hu ((mem_gtLevelVerts hk).mpr
              ⟨hbe ▸ self_mem_ternDesc t, by change h₀ < ternHeight (bagVert hk u); omega⟩))
          · exact hp ▸ self_mem_ternDesc_parent (bagVert hk u) hu0
      · rcases (thGraph_adj_coords hk hadj).1 with heq | hadj_t
        · exact heq ▸ hU1_in_rootU v hv
        · exact ternDesc_boundary (hU1_in_rootU v hv) hvr hadj_t
    obtain ⟨s, hs, hus⟩ := hU_in_rootU_to_s u hu hu_in_rootU
    have hvs_in_s : bagVert hk v ∈ ternDesc s := by
      have hu_h : vertHeight hk u ≤ h₀ := by
        by_contra hgt; exact Finset.disjoint_left.mp hU_gt hu ((mem_gtLevelVerts hk).mpr
          ⟨ternDesc_subset_of_mem hrootU_mem.1 hu_in_rootU, Nat.lt_of_not_le hgt⟩)
      have hsl := Finset.mem_filter.mp (Finset.mem_erase.mp hs).2
      have hne_us : bagVert hk u ≠ s := fun e => by
        have : ternHeight (bagVert hk u) = h₀ + 1 := e ▸ hsl.2
        change ternHeight (bagVert hk u) ≤ h₀ at hu_h; omega
      rcases (thGraph_adj_coords hk hadj).1 with heq | hadj_t
      · exact heq.symm ▸ ((mem_subVerts hk).mp hus)
      · exact ternDesc_boundary ((mem_subVerts hk).mp hus) hne_us (by rw [ternAdj_symm]; exact hadj_t)
    have hsl := Finset.mem_filter.mp (Finset.mem_erase.mp hs).2
    have hdisj_s_free := ternDesc_disjoint_of_same_height (hsl.2.trans hfree_mem.2.symm) (Finset.mem_erase.mp hs).1
    simp only [U₁, Finset.mem_union] at hv
    rcases hv with ((hv1 | hv2) | hv3) | hv4
    · rw [mem_liftVerts hk, Finset.mem_singleton] at hv1
      have := (ternDesc_height_le_and_eq hvs_in_s).1; rw [hv1, hrootU_h, hsl.2] at this; omega
    · exact Finset.disjoint_left.mp hdisj_s_free hvs_in_s ((mem_subVerts hk).mp hv2)
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv3)
      exact Finset.disjoint_left.mp hdisj_s_free
        (ternDesc_subset_of_mem (by simpa [bagVert] using hvs_in_s) (upwardPath_mem_spec _ _ hPU_hle hb).2)
        (self_mem_ternDesc freeRoot)
    · obtain ⟨⟨s', hs'⟩, _, hvs'⟩ := Finset.mem_biUnion.mp hv4
      by_cases hss' : s = s'
      · subst hss'
        have hvh := (hpStar_heights s hs v hvs').1
        have huh := (hwOf_spec s hs).2 u (Finset.mem_inter.mpr ⟨hu, hus⟩)
        change vertHeight hk u ≤ vertHeight hk (wOf s hs) at huh
        have := (thGraph_adj_coords hk hadj).2.1; omega
      · obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hvs')
        let up' := upwardPath (h₁ - 1 - vertHeight hk (wOf s' hs')) (bagVert hk (wOf s' hs')) (hlen_ge s' hs')
        have hup_len' := upwardPath_len (h₁ - 1 - vertHeight hk (wOf s' hs'))
          (bagVert hk (wOf s' hs')) (hlen_ge s' hs')
        have hr1 : r + 2 < up'.length := by
          have := hr
          dsimp only [pathVerts, up'] at this ⊢
          rw [List.length_tail, List.length_map, List.length_tail] at this
          omega
        have hveq : (pathVerts s' hs').tail[r] =
            packVert (ternSize h) k (up'[r + 2]'hr1) (idxVert hk (wOf s' hs')) := by
          simp [pathVerts, up', List.getElem_tail, List.getElem_map, Nat.add_assoc]
        rw [hveq] at hvs_in_s
        have h1 := ternDesc_subset_of_mem (by simpa [bagVert] using hvs_in_s)
          (upwardPath_mem_spec _ _ (hlen_ge s' hs') (List.getElem_mem hr1)).2
        have hw_s' := (mem_subVerts hk).mp (Finset.mem_inter.mp (hwOf_spec s' hs').1).2
        have hsl' := Finset.mem_filter.mp (Finset.mem_erase.mp hs').2
        exact Finset.disjoint_left.mp (ternDesc_disjoint_of_same_height (hsl.2.trans hsl'.2.symm) hss') h1 hw_s'
  have hadj_first_in_s : ∀ s (hs : s ∈ Loaded), ∀ u ∈ U,
      (thGraph k h).adj (firstOf s hs) u = true → u ∈ subVerts k h s := by
    intro s hs u hu hadj
    have hf_in := (mem_subVerts hk).mp (hfirst_in_s s hs)
    have hsl := Finset.mem_filter.mp (Finset.mem_erase.mp hs).2
    have hf_h : ternHeight (bagVert hk (firstOf s hs)) ≤ h₀ + 1 := by
      have := (ternDesc_height_le_and_eq hf_in).1; rw [hsl.2] at this; exact this
    have hf_ne_t : bagVert hk (firstOf s hs) ≠ t := fun e => by rw [e, ht] at hf_h; omega
    have hu_in_t : bagVert hk u ∈ ternDesc t := by
      rcases (thGraph_adj_coords hk hadj).1 with heq | hadj_t
      · exact heq ▸ ternDesc_subset_of_mem hrootU_mem.1 (ternDesc_subset_of_mem hsl.1 hf_in)
      · exact ternDesc_boundary (ternDesc_subset_of_mem hrootU_mem.1 (ternDesc_subset_of_mem hsl.1 hf_in))
          hf_ne_t hadj_t
    have hu_h : vertHeight hk u ≤ h₀ := by
      by_contra hgt; exact Finset.disjoint_left.mp hU_gt hu ((mem_gtLevelVerts hk).mpr
        ⟨hu_in_t, Nat.lt_of_not_le hgt⟩)
    rcases (thGraph_adj_coords hk hadj).1 with heq | hadj_t
    · exact (mem_subVerts hk).mpr (heq ▸ hf_in)
    · by_cases hfs : bagVert hk (firstOf s hs) = s
      · obtain ⟨hu0, hpar⟩ := ternAdj_parent_of_height_le (by rw [ternAdj_symm]; exact hadj_t)
          (by rw [hfs, hsl.2]; change ternHeight (bagVert hk u) ≤ h₀ at hu_h; omega)
        exact (mem_subVerts hk).mpr (by rw [← hfs, hpar]; exact self_mem_ternDesc_parent _ hu0)
      · exact (mem_subVerts hk).mpr (ternDesc_boundary hf_in hfs hadj_t)
  refine ⟨U₀, U₁, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.disjoint_left]; intro x hxU hxU0
    obtain ⟨⟨s, hs⟩, _, rfl⟩ := Finset.mem_image.mp hxU0
    have hw0 : (bagVert hk (wOf s hs)).1 ≠ 0 := fun h0 => by
      have := (ternHeight_eq_self_iff (bagVert hk (wOf s hs))).mpr h0
      have := hwOf_h_le s hs; change ternHeight (bagVert hk (wOf s hs)) ≤ h₀ at this; omega
    have h2 : vertHeight hk (firstOf s hs) = vertHeight hk (wOf s hs) + 1 := by
      have htpar := ternHeight_parent (bagVert hk (wOf s hs)) hw0
      change vertHeight hk (firstOf s hs) = ternHeight (bagVert hk (wOf s hs)) + 1
      rw [hfirst_eq s hs]
      dsimp only [vertHeight, bagVert]; rw [vertFst_packVert]
      exact htpar
    have hmax := (hwOf_spec s hs).2 (firstOf s hs) (Finset.mem_inter.mpr ⟨hxU, hfirst_in_s s hs⟩)
    change vertHeight hk (firstOf s hs) ≤ vertHeight hk (wOf s hs) at hmax
    omega
  · exact Finset.disjoint_right.mpr fun v hv => (hU1_not_in_U_and_not_adj v hv).1
  · rw [Finset.disjoint_left]; intro x hxU0 hxU1
    obtain ⟨⟨s, hs⟩, _, rfl⟩ := Finset.mem_image.mp hxU0
    have hhw0 : (bagVert hk (wOf s hs)).1 ≠ 0 := fun h0 => by
      have := (ternHeight_eq_self_iff (bagVert hk (wOf s hs))).mpr h0
      have := hwOf_h_le s hs; change ternHeight (bagVert hk (wOf s hs)) ≤ h₀ at this; omega
    have hadj_w : (thGraph k h).adj (firstOf s hs) (wOf s hs) = true := by
      rw [hfirst_eq s hs]
      conv_lhs => rhs; rw [← packVert_vertFst_vertSnd hk (wOf s hs)]
      exact thGraph_adj_pack_right hk (idxVert hk (wOf s hs))
        (by rw [ternAdj_symm]; exact (ternParent_spec _ hhw0).2)
    have := (hU1_not_in_U_and_not_adj (firstOf s hs) hxU1).2 (wOf s hs)
      (Finset.mem_inter.mp (hwOf_spec s hs).1).1
    rw [hadj_w] at this; cases this
  · intro v hv; refine ⟨U₁, Finset.Subset.refl _, hv, hU1_conn, ?_⟩
    have hsub : subVerts k h freeRoot ⊆ U₁ :=
      Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
    have hcard : (subVerts k h freeRoot).card = ternSize (h₀ + 1) * k := by
      dsimp [subVerts, liftVerts]
      rw [prodFinset_card (T := completeTernary h) (H := pathGraph k) hk, ternDesc_card, hfree_mem.2]
    exact lt_of_lt_of_le hthresh (hcard ▸ Finset.card_le_card hsub)
  · intro u hu; obtain ⟨⟨s, hs⟩, _, rfl⟩ := Finset.mem_image.mp hu
    have hwle := hwOf_h_le s hs
    have hhw0 : (bagVert hk (wOf s hs)).1 ≠ 0 := fun h0 => by
      have := (ternHeight_eq_self_iff (bagVert hk (wOf s hs))).mpr h0
      change ternHeight (bagVert hk (wOf s hs)) ≤ h₀ at hwle; omega
    have hlen_p := hpath_len s hs
    let ps0 := pathVerts s hs
    have hne_t : ps0.tail ≠ [] := List.ne_nil_of_length_pos (by
      rw [List.length_tail]; dsimp only [ps0] at hlen_p ⊢; omega)
    let nxt := ps0.tail.head hne_t
    have hadj_nxt : (thGraph k h).adj (firstOf s hs) nxt = true := by
      have h0 : firstOf s hs = ps0[0]'(by dsimp only [ps0] at hlen_p ⊢; omega) := List.head_eq_getElem _
      have h1 : nxt = ps0[1]'(by dsimp only [ps0] at hlen_p ⊢; omega) := by
        dsimp [nxt]; rw [List.head_eq_getElem hne_t, List.getElem_tail]
      rw [h0, h1]
      simp only [ps0, pathVerts, List.getElem_map, List.getElem_tail]
      exact thGraph_adj_pack_right hk (idxVert hk (wOf s hs))
        (upwardPath_adj _ _ (hlen_ge s hs) 1 (by
          have hup_len := upwardPath_len (h₁ - 1 - vertHeight hk (wOf s hs))
            (bagVert hk (wOf s hs)) (hlen_ge s hs)
          have := hwOf_h_le s hs; omega))
    have hadj_w : (thGraph k h).adj (firstOf s hs) (wOf s hs) = true := by
      rw [hfirst_eq s hs]
      conv_lhs => rhs; rw [← packVert_vertFst_vertSnd hk (wOf s hs)]
      exact thGraph_adj_pack_right hk (idxVert hk (wOf s hs))
        (by rw [ternAdj_symm]; exact (ternParent_spec _ hhw0).2)
    exact ⟨⟨nxt, Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨⟨s, hs⟩, Finset.mem_attach _ _, List.mem_toFinset.mpr (List.head_mem hne_t)⟩), hadj_nxt⟩,
      ⟨wOf s hs, (Finset.mem_inter.mp (hwOf_spec s hs).1).1, hadj_w⟩⟩
  · exact fun v hv u hu => (hU1_not_in_U_and_not_adj v hv).2 u hu
  · intro u₁ hu₁ u₂ hu₂
    obtain ⟨⟨s₁, hs₁⟩, _, rfl⟩ := Finset.mem_image.mp hu₁
    obtain ⟨⟨s₂, hs₂⟩, _, rfl⟩ := Finset.mem_image.mp hu₂
    by_cases h12 : s₁ = s₂
    · subst h12; exact (thGraph k h).loopless _
    · have hsl1 := Finset.mem_filter.mp (Finset.mem_erase.mp hs₁).2
      have hsl2 := Finset.mem_filter.mp (Finset.mem_erase.mp hs₂).2
      exact (subVerts_not_adj_ne hk (hsl1.2.trans hsl2.2.symm) h12
        (hfirst_in_s s₁ hs₁) (hfirst_in_s s₂ hs₂)).2
  · intro u₁ hu₁ u₂ hu₂ w₁ hw₁ w₂ hw₂ h1 h2
    obtain ⟨⟨s₁, hs₁⟩, _, rfl⟩ := Finset.mem_image.mp hu₁
    obtain ⟨⟨s₂, hs₂⟩, _, rfl⟩ := Finset.mem_image.mp hu₂
    by_cases h12 : s₁ = s₂
    · subst h12
      exact thGraph_triangle_free (by rw [(thGraph k h).symm]; exact h1) h2
    · have hsl1 := Finset.mem_filter.mp (Finset.mem_erase.mp hs₁).2
      have hsl2 := Finset.mem_filter.mp (Finset.mem_erase.mp hs₂).2
      exact (subVerts_not_adj_ne hk (hsl1.2.trans hsl2.2.symm) h12
        (hadj_first_in_s s₁ hs₁ w₁ hw₁ h1) (hadj_first_in_s s₂ hs₂ w₂ hw₂ h2)).2
  · intro w hw u₁ hu₁ u₂ hu₂ h1 h2
    obtain ⟨⟨s₁, hs₁⟩, _, rfl⟩ := Finset.mem_image.mp hu₁
    obtain ⟨⟨s₂, hs₂⟩, _, rfl⟩ := Finset.mem_image.mp hu₂
    by_cases h12 : s₁ = s₂
    · subst h12; rfl
    · have hsl1 := Finset.mem_filter.mp (Finset.mem_erase.mp hs₁).2
      have hsl2 := Finset.mem_filter.mp (Finset.mem_erase.mp hs₂).2
      exact False.elim ((subVerts_not_adj_ne hk (hsl1.2.trans hsl2.2.symm) h12
        (hadj_first_in_s s₁ hs₁ w hw h1) (hadj_first_in_s s₂ hs₂ w hw h2)).1 rfl)
  · have hinj : ∀ a ∈ Loaded.attach, ∀ b ∈ Loaded.attach,
        firstOf a.1 a.2 = firstOf b.1 b.2 → a = b := by
      intro ⟨s₁, hs₁⟩ _ ⟨s₂, hs₂⟩ _ heq
      by_cases h12 : s₁ = s₂
      · subst h12; rfl
      · have hsl1 := Finset.mem_filter.mp (Finset.mem_erase.mp hs₁).2
        have hsl2 := Finset.mem_filter.mp (Finset.mem_erase.mp hs₂).2
        exact False.elim ((subVerts_not_adj_ne hk (hsl1.2.trans hsl2.2.symm) h12
          (hfirst_in_s s₁ hs₁) (hfirst_in_s s₂ hs₂)).1 heq)
    rw [Finset.card_image_of_injOn (fun a ha b hb heq => hinj a ha b hb heq),
      Finset.card_attach, hLoaded_card]

/-- **Lemma 8 (`lemma8_target_triple_nat`, Parametric & Exact `ℚ` Threshold):** Let `256 ≤ k`,
`1 ≤ h`, `0 < h₀`, `h₁ = h₀ + 2 * Nat.clog 3 k + Nat.clog 2 h ≤ h`, and `thresh < ternSize (h₀ - 1) * k`.
Then for every permutation `π` of `V(h, k)`, there exists a prefix `π₀ = π.take m` and disjoint
`U₀, U₁ ⊆ V(h, k) \ π₀` forming a `TargetTriple (thGraph k h) thresh π₀ U₀ U₁` of rank
`U₀.card ≥ min ((h - h₁ + 1) * Nat.sqrt k / 260) (3 ^ (Nat.clog 3 k + Nat.clog 2 h - 2) - 1)`
(and in particular `520 * q * U₀.card ≥ (q - p) * h * Nat.sqrt k` when `h₀ = (p * h + q - 1) / q + 2`
and `2 * q * (Nat.clog 2 h + 2 * Nat.clog 3 k + 3) ≤ (q - p) * h`). -/
theorem lemma8_target_triple_parametric {k h h₀ thresh : Nat} (hk256 : 256 ≤ k) (_hh : 1 ≤ h)
    (hh0 : 0 < h₀) (hthresh : thresh < ternSize (h₀ - 1) * k)
    (hh1_le : h₀ + 2 * Nat.clog 3 k + Nat.clog 2 h ≤ h)
    {π : List (Fin (thGraph k h).numV)} (hperm : IsPermList Finset.univ π) :
    ∃ m ≤ π.length, ∃ U₀ U₁ : Finset (Fin (thGraph k h).numV),
      TargetTriple (thGraph k h) thresh (π.take m).toFinset U₀ U₁ ∧
      (260 * U₀.card ≥ (h - (h₀ + 2 * Nat.clog 3 k + Nat.clog 2 h)) * Nat.sqrt k ∨
        U₀.card ≥ k * h / 9 - 1) := by
  classical
  have hkpos : 1 ≤ k := by omega
  let h₁ := h₀ + 2 * Nat.clog 3 k + Nat.clog 2 h
  have hclog_k : 6 ≤ Nat.clog 3 k := by
    by_contra hlt; have hlt' : Nat.clog 3 k ≤ 5 := by omega
    have := le_trans (Nat.le_pow_clog (by decide) k) (Nat.pow_le_pow_right (by decide) hlt')
    omega
  have hh01 : h₀ < h₁ := by dsimp [h₁]; omega
  by_cases htd : IsTDPerm k h h₀ h₁ π
  · let r := (⟨0, ternSize_pos h⟩ : Fin (ternSize h))
    have hrh : ternHeight r = h := ternHeight_root h
    obtain ⟨m, hm, ⟨ps, hps_ind, _, hps_len⟩, _, _⟩ :=
      theorem19_main_topdown_comb hk256 hh0 hh01 hh1_le hperm htd (h - h₁) r (by omega) (by omega)
    obtain ⟨U₀, U₁, hTT, hcard⟩ := lemma20_triple_topdown hkpos hh0 hthresh hps_ind
    refine ⟨m, hm, U₀, U₁, hTT, Or.inl ?_⟩
    rw [hrh] at hps_len
    have hmul4 : h - h₁ ≤ 4 * ((h - h₁) / 4 + 1) := by omega
    have h4 : (h - h₁) * Nat.sqrt k ≤ 4 * (((h - h₁) / 4 + 1) * Nat.sqrt k) := by
      calc (h - h₁) * Nat.sqrt k ≤ 4 * ((h - h₁) / 4 + 1) * Nat.sqrt k := Nat.mul_le_mul_right _ hmul4
        _ = 4 * (((h - h₁) / 4 + 1) * Nat.sqrt k) := Nat.mul_assoc _ _ _
    dsimp only [h₁] at hps_len
    have h4len' : 4 * (((h - (h₀ + 2 * Nat.clog 3 k + Nat.clog 2 h)) / 4 + 1) * Nat.sqrt k) ≤
        4 * (65 * ps.length) := Nat.mul_le_mul_left 4 hps_len
    rw [hcard]; linarith
  · have hgap : h₀ + Nat.clog 3 k < h₁ := by dsimp [h₁]; omega
    obtain ⟨t, ht_h, m, hm, hnon, hdisj_gt⟩ := lemma13_td_or_bu hkpos hgap hh1_le hperm htd
    let h₂ := h₁ - Nat.clog 3 k
    have hh2_eq : h₂ = h₀ + Nat.clog 3 k + Nat.clog 2 h := by dsimp [h₂, h₁]; omega
    have hgap4 : h₀ + 4 ≤ h₂ := by omega
    have hh2_le : h₂ ≤ h := by omega
    -- Shrink prefix `π.take m` minimally so it intersects every `s ∈ levelTrees h (h₀ + 1) t`
    -- except a unique `freeRoot` (`IsEasyOn k h h₀ t`).
    have hinter_h1 : ∀ s ∈ levelTrees h (h₀ + 1) t, ((π.take m).toFinset ∩ subVerts k h s).Nonempty := by
      intro s hs; rw [levelTrees, Finset.mem_filter] at hs
      have hne_c : ((ternDesc s).filter fun u => ternHeight u = h₀).Nonempty := by
        rw [← Finset.card_pos, ternDesc_level_card s (by omega)]; exact Nat.pow_pos (by decide)
      obtain ⟨c, hc⟩ := hne_c; rw [Finset.mem_filter] at hc
      obtain ⟨z, hz⟩ := hnon c (Finset.mem_filter.mpr ⟨ternDesc_subset_of_mem hs.1 hc.1, hc.2⟩)
      rw [Finset.mem_inter, mem_subVerts hkpos] at hz
      exact ⟨z, Finset.mem_inter.mpr ⟨hz.1, (mem_subVerts hkpos).mpr (ternDesc_subset_of_mem hc.1 hz.2)⟩⟩
    let Q := fun m' => ∀ s ∈ levelTrees h (h₀ + 1) t, ((π.take m').toFinset ∩ subVerts k h s).Nonempty
    have hexQ : ∃ m' ≤ m, Q m' := ⟨m, le_rfl, hinter_h1⟩
    let m' := Nat.find hexQ
    have hm'_spec : m' ≤ m ∧ Q m' := Nat.find_spec hexQ
    have hm'_pos : 0 < m' := by
      by_contra h0; have he0 : m' = 0 := by omega
      have hne_s : (levelTrees h (h₀ + 1) t).Nonempty := by
        rw [← Finset.card_pos]
        dsimp only [levelTrees]
        rw [ternDesc_level_card t (by rw [ht_h]; omega)]
        exact Nat.pow_pos (by decide)
      obtain ⟨s, hs⟩ := hne_s
      obtain ⟨z, hz⟩ := hm'_spec.2 s hs
      rw [he0, List.take_zero] at hz; simp at hz
    have hm'_min : ¬ Q (m' - 1) := fun hq => Nat.find_min hexQ (by omega : m' - 1 < m') ⟨by omega, hq⟩
    dsimp only [Q] at hm'_min; push Not at hm'_min
    obtain ⟨freeRoot, hfree_mem, hfree_empty⟩ := hm'_min
    have htake_sub : (π.take (m' - 1)).toFinset ⊆ (π.take m).toFinset := by
      intro z hz; rw [List.mem_toFinset, List.mem_iff_getElem] at hz ⊢
      obtain ⟨idx, hidx, rfl⟩ := hz; rw [List.length_take] at hidx
      exact ⟨idx, by rw [List.length_take]; omega, by simp⟩
    have htake_step : π.take m' = π.take (m' - 1) ++ [π[m' - 1]'(by omega)] := by
      have hm1 : (m' - 1) + 1 = m' := by omega
      conv_lhs => rw [← hm1]
      exact List.take_succ_eq_append_getElem (by omega)
    have hlast_in_free : π[m' - 1]'(by omega) ∈ subVerts k h freeRoot := by
      obtain ⟨z, hz⟩ := hm'_spec.2 freeRoot hfree_mem
      simp only [Finset.mem_inter, htake_step, List.toFinset_append,
        Finset.mem_union, List.mem_toFinset, List.mem_singleton] at hz
      rcases hz with ⟨hz1 | rfl, hz2⟩
      · have hmt : z ∈ (π.take (m' - 1)).toFinset ∩ subVerts k h freeRoot :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hz1, hz2⟩
        rw [hfree_empty] at hmt; cases hmt
      · exact hz2
    have hfree_m := Finset.mem_filter.mp hfree_mem
    have hdisj_free : Disjoint (π.take (m' - 1)).toFinset (subVerts k h freeRoot) :=
      Finset.disjoint_iff_inter_eq_empty.mpr hfree_empty
    have heasy : IsEasyOn k h h₀ t (π.take (m' - 1)).toFinset := by
      refine ⟨Finset.disjoint_of_subset_left htake_sub hdisj_gt, freeRoot, hfree_mem, hdisj_free, fun s hs hne => ?_⟩
      obtain ⟨z, hz⟩ := hm'_spec.2 s hs
      simp only [Finset.mem_inter, htake_step, List.toFinset_append,
        Finset.mem_union, List.mem_toFinset, List.mem_singleton] at hz
      rcases hz with ⟨hz1 | rfl, hz2⟩
      · exact ⟨z, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hz1, hz2⟩⟩
      · have hs_m := Finset.mem_filter.mp hs
        have hd := ternDesc_disjoint_of_same_height (hs_m.2.trans hfree_m.2.symm) hne
        rw [mem_subVerts hkpos] at hz2 hlast_in_free
        exact False.elim (Finset.disjoint_left.mp hd hz2 hlast_in_free)
    have hthresh_bu : thresh < ternSize (h₀ + 1) * k :=
      lt_of_lt_of_le hthresh (Nat.mul_le_mul_right k (ternSize_mono (by omega)))
    obtain ⟨U₀, U₁, hTT, hcard⟩ := lemma21_triple_bottomup hkpos hgap4 hh2_le hthresh_bu ht_h heasy
    refine ⟨m' - 1, by omega, U₀, U₁, hTT, Or.inr ?_⟩
    have hpow_kh : k * h ≤ 9 * 3 ^ (h₂ - h₀ - 2) := by
      have hk3 : k ≤ 3 ^ Nat.clog 3 k := Nat.le_pow_clog (by decide) k
      have hh2 : h ≤ 2 ^ Nat.clog 2 h := Nat.le_pow_clog (by decide) h
      have hh3 : 2 ^ Nat.clog 2 h ≤ 3 ^ Nat.clog 2 h := Nat.pow_le_pow_left (by decide) _
      have hexp : Nat.clog 3 k + Nat.clog 2 h = (h₂ - h₀ - 2) + 2 := by omega
      calc k * h ≤ 3 ^ Nat.clog 3 k * 3 ^ Nat.clog 2 h := Nat.mul_le_mul hk3 (le_trans hh2 hh3)
        _ = 3 ^ (Nat.clog 3 k + Nat.clog 2 h) := (Nat.pow_add 3 _ _).symm
        _ = 3 ^ ((h₂ - h₀ - 2) + 2) := by rw [hexp]
        _ = 9 * 3 ^ (h₂ - h₀ - 2) := by rw [Nat.pow_add]; ring
    rw [hcard]; omega

/-- Rational `α = p / q` (`0 < p < q`) instantiation of `Lemma 8` (`h₀ = (p * h + q - 1) / q + 2`):
guarantees `(ternSize h * k) ^ p < (ternSize (h₀ - 1) * k) ^ q` and rank
`520 * q * U₀.card ≥ (q - p) * h * Nat.sqrt k`. -/
theorem lemma8_target_triple_rat {k h p q : Nat} (hk256 : 256 ≤ k) (hh : 1 ≤ h)
    (hp : 0 < p) (hpq : p < q)
    (hh_bound : 2 * q * (Nat.clog 2 h + 2 * Nat.clog 3 k + 3) ≤ (q - p) * h)
    {π : List (Fin (thGraph k h).numV)} (hperm : IsPermList Finset.univ π) :
    let hex : ∃ m : Nat, (ternSize h * k) ^ p < m ^ q :=
      ⟨ternSize h * k + 1, lt_of_le_of_lt
        (Nat.pow_le_pow_right (Nat.mul_pos (ternSize_pos h) (by omega)) (Nat.le_of_lt hpq))
        (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega))⟩
    let thresh := Nat.find hex - 1
    ∃ m ≤ π.length, ∃ U₀ U₁ : Finset (Fin (thGraph k h).numV),
      TargetTriple (thGraph k h) thresh (π.take m).toFinset U₀ U₁ ∧
      (q - p) * h * Nat.sqrt k ≤ 520 * q * U₀.card := by
  intro hex thresh
  let h₀ := (p * h + q - 1) / q + 2
  have hq : 0 < q := by omega
  -- Prove `(ternSize h * k) ^ p < (ternSize (h₀ - 1) * k) ^ q`.
  have hpow_strict : (ternSize h * k) ^ p < (ternSize (h₀ - 1) * k) ^ q := by
    have h1 := (ternSize_sandwich h).2
    have h2 := (ternSize_sandwich (h₀ - 1)).1
    have hceil : p * (h + 1) < (h₀ - 1) * q := by
      have hdiv := Nat.lt_div_mul_add (a := p * h + q - 1) (b := q) hq
      have hdiv_ge : p * h + q ≤ ((p * h + q - 1) / q + 1) * q := by
        have hdm := Nat.div_add_mod (p * h + q - 1) q
        have hmlt := Nat.mod_lt (p * h + q - 1) hq
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ q]; omega
      have h0eq : h₀ - 1 = (p * h + q - 1) / q + 1 := rfl
      rw [h0eq]; nlinarith
    have hk_pow : k ^ p < k ^ q := Nat.pow_lt_pow_right (by omega) hpq
    have h3_pow : (3 ^ (h + 1)) ^ p ≤ (3 ^ (h₀ - 1)) ^ q := by
      rw [← Nat.pow_mul, ← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)
    have h3pos : 0 < (3 ^ (h + 1)) ^ p := Nat.pow_pos (Nat.pow_pos (by decide))
    calc (ternSize h * k) ^ p
        = (ternSize h) ^ p * k ^ p := Nat.mul_pow _ _ _
      _ ≤ (3 ^ (h + 1)) ^ p * k ^ p := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (le_of_lt h1) _)
      _ < (3 ^ (h + 1)) ^ p * k ^ q := Nat.mul_lt_mul_of_pos_left hk_pow h3pos
      _ ≤ (3 ^ (h₀ - 1)) ^ q * k ^ q := Nat.mul_le_mul_right _ h3_pow
      _ ≤ (ternSize (h₀ - 1)) ^ q * k ^ q := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2 _)
      _ = (ternSize (h₀ - 1) * k) ^ q := (Nat.mul_pow _ _ _).symm
  have hthresh_lt : thresh < ternSize (h₀ - 1) * k := by
    have hle := Nat.find_min' hex hpow_strict
    have hpos : 0 < Nat.find hex := by
      by_contra h0
      have hspec := Nat.find_spec hex
      have he0 : Nat.find hex = 0 := by omega
      rw [he0, Nat.zero_pow (by omega)] at hspec; omega
    dsimp [thresh]; omega
  have hqh0 : q * h₀ ≤ p * h + 3 * q - 1 := by
    have hdm : ((p * h + q - 1) / q) * q ≤ p * h + q - 1 := Nat.div_mul_le_self _ _
    have h1 : q * h₀ = ((p * h + q - 1) / q) * q + 2 * q := by dsimp [h₀]; ring
    have h2 : q * h₀ ≤ p * h + q - 1 + 2 * q := by rw [h1]; exact Nat.add_le_add_right hdm _
    have h3 : 1 ≤ p * h + q := by omega
    omega
  have hadd_p : (q - p) * h + p * h = q * h := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hpq)]
  have hh1_le : h₀ + 2 * Nat.clog 3 k + Nat.clog 2 h ≤ h := by
    have hmul : q * (h₀ + 2 * Nat.clog 3 k + Nat.clog 2 h) ≤ q * h := by
      have h3q : p * h + 3 * q - 1 ≤ p * h + 3 * q := Nat.sub_le _ _
      have hclog2 : 2 * Nat.clog 3 k + Nat.clog 2 h ≤ 2 * (Nat.clog 2 h + 2 * Nat.clog 3 k) := by omega
      have hstep : q * (2 * Nat.clog 3 k + Nat.clog 2 h) ≤ 2 * q * (Nat.clog 2 h + 2 * Nat.clog 3 k) := by
        rw [show 2 * q * (Nat.clog 2 h + 2 * Nat.clog 3 k) = q * (2 * (Nat.clog 2 h + 2 * Nat.clog 3 k)) by ring]
        exact Nat.mul_le_mul_left q hclog2
      calc q * (h₀ + 2 * Nat.clog 3 k + Nat.clog 2 h)
          = q * h₀ + q * (2 * Nat.clog 3 k + Nat.clog 2 h) := by ring
        _ ≤ p * h + 3 * q + 2 * q * (Nat.clog 2 h + 2 * Nat.clog 3 k) := by
            have := Nat.add_le_add (le_trans hqh0 h3q) hstep
            omega
        _ ≤ p * h + 2 * q * (Nat.clog 2 h + 2 * Nat.clog 3 k + 3) := by nlinarith
        _ ≤ p * h + (q - p) * h := Nat.add_le_add_left hh_bound _
        _ = q * h := by rw [Nat.add_comm, hadd_p]
    exact Nat.le_of_mul_le_mul_left hmul hq
  have hgap_h1 : (q - p) * h ≤ 2 * q * (h - (h₀ + 2 * Nat.clog 3 k + Nat.clog 2 h)) := by
    have hsub_add : h - (h₀ + 2 * Nat.clog 3 k + Nat.clog 2 h) + (h₀ + 2 * Nat.clog 3 k + Nat.clog 2 h) = h :=
      Nat.sub_add_cancel hh1_le
    have hmul_eq : 2 * q * (h - (h₀ + 2 * Nat.clog 3 k + Nat.clog 2 h)) +
        2 * q * (h₀ + 2 * Nat.clog 3 k + Nat.clog 2 h) = 2 * q * h := by
      rw [← Nat.mul_add, hsub_add]
    have h2qh0 : 2 * q * h₀ ≤ 2 * p * h + 6 * q := by
      have h3q : p * h + 3 * q - 1 ≤ p * h + 3 * q := Nat.sub_le _ _
      have := Nat.mul_le_mul_left 2 (le_trans hqh0 h3q)
      linarith
    have htot : 2 * q * (h₀ + 2 * Nat.clog 3 k + Nat.clog 2 h) + (q - p) * h ≤ 2 * q * h := by
      have hcomm : 2 * q * (2 * Nat.clog 3 k + Nat.clog 2 h) + 6 * q =
          2 * q * (Nat.clog 2 h + 2 * Nat.clog 3 k + 3) := by ring
      calc 2 * q * (h₀ + 2 * Nat.clog 3 k + Nat.clog 2 h) + (q - p) * h
          = 2 * q * h₀ + 2 * q * (2 * Nat.clog 3 k + Nat.clog 2 h) + (q - p) * h := by ring
        _ ≤ (2 * p * h + 6 * q) + 2 * q * (2 * Nat.clog 3 k + Nat.clog 2 h) + (q - p) * h := by omega
        _ = 2 * p * h + 2 * q * (Nat.clog 2 h + 2 * Nat.clog 3 k + 3) + (q - p) * h := by
            rw [← hcomm]; ring
        _ ≤ 2 * p * h + (q - p) * h + (q - p) * h := by omega
        _ = 2 * (p * h + (q - p) * h) := by ring
        _ = 2 * q * h := by rw [Nat.add_comm (p * h), hadd_p]; ring
    omega
  obtain ⟨m, hm, U₀, U₁, hTT, hrank⟩ :=
    lemma8_target_triple_parametric hk256 hh (by dsimp [h₀]; exact Nat.succ_pos _) hthresh_lt hh1_le hperm
  refine ⟨m, hm, U₀, U₁, hTT, ?_⟩
  rcases hrank with h1 | h2
  · calc (q - p) * h * Nat.sqrt k
        ≤ 2 * q * (h - (h₀ + 2 * Nat.clog 3 k + Nat.clog 2 h)) * Nat.sqrt k :=
          Nat.mul_le_mul_right _ hgap_h1
      _ = 2 * q * ((h - (h₀ + 2 * Nat.clog 3 k + Nat.clog 2 h)) * Nat.sqrt k) := Nat.mul_assoc _ _ _
      _ ≤ 2 * q * (260 * U₀.card) := Nat.mul_le_mul_left _ h1
      _ = 520 * q * U₀.card := by ring
  · have hs16 : 16 ≤ Nat.sqrt k := by rw [Nat.le_sqrt]; omega
    have hksq : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
    have hkh : h * Nat.sqrt k ≤ k * h / 9 - 1 := by
      have h9s : 9 * Nat.sqrt k + 9 ≤ Nat.sqrt k * Nat.sqrt k := by nlinarith
      have hmul9 : 9 * (h * Nat.sqrt k + 1) ≤ k * h := by
        calc 9 * (h * Nat.sqrt k + 1)
            = 9 * Nat.sqrt k * h + 9 := by ring
          _ ≤ 9 * Nat.sqrt k * h + 9 * h := by nlinarith
          _ = h * (9 * Nat.sqrt k + 9) := by ring
          _ ≤ h * (Nat.sqrt k * Nat.sqrt k) := Nat.mul_le_mul_left h h9s
          _ ≤ h * k := Nat.mul_le_mul_left h hksq
          _ = k * h := Nat.mul_comm _ _
      omega
    have hqp : q - p ≤ q := Nat.sub_le _ _
    calc (q - p) * h * Nat.sqrt k
        ≤ q * (h * Nat.sqrt k) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hqp
      _ ≤ q * U₀.card := Nat.mul_le_mul_left _ (le_trans hkh h2)
      _ ≤ 520 * q * U₀.card := by nlinarith

/-- Explicit height threshold `h₀` beyond which all `h ≥ h₀` satisfy
`2 * q * (Nat.clog 2 h + 2 * Nat.clog 3 k + 3) ≤ (q - p) * h`. -/
theorem exists_admissible_height {k p q : Nat} (hpq : p < q) :
    ∃ h_min : Nat, 1 ≤ h_min ∧
      ∀ h ≥ h_min, 2 * q * (Nat.clog 2 h + 2 * Nat.clog 3 k + 3) ≤ (q - p) * h := by
  have hsq_pow : ∀ t : Nat, 4 ≤ t → t * t ≤ 2 ^ t := by
    intro t ht; induction t with
    | zero => omega
    | succ t ih =>
        by_cases h4 : t = 3
        · subst h4; decide
        · have ih' := ih (by omega)
          rw [Nat.pow_succ]; nlinarith
  let M := 4 * q
  let C := 2 * Nat.clog 3 k + 3
  refine ⟨max 1 (max (2 ^ (M + 5)) (4 * q * C)), le_max_left _ _, fun h hh => ?_⟩
  have h1 : 2 ^ (M + 5) ≤ h := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hh
  have h2 : 4 * q * C ≤ h := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hh
  let t := Nat.clog 2 h
  have ht_ge : M + 5 ≤ t := by
    by_contra hlt
    have hle : t ≤ M + 4 := by omega
    have := lt_of_le_of_lt (Nat.le_pow_clog (by decide) h) (Nat.pow_lt_pow_right (by decide) (by omega : t < M + 5))
    omega
  have hpow_lt : 2 ^ (t - 1) < h :=
    (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega : t - 1 < Nat.clog 2 h)
  have hsq : (t - 1) * (t - 1) ≤ 2 ^ (t - 1) := hsq_pow (t - 1) (by omega)
  have hMt : M * t ≤ h := by
    by_contra hlt
    have hlt' : h < M * t := Nat.lt_of_not_le hlt
    have h1m : M + 4 ≤ t - 1 := by omega
    have ht1 : t = (t - 1) + 1 := by omega
    have hM_le : M ≤ 4 * (t - 1) := by omega
    have hprod : M * t ≤ (t - 1) * (t - 1) := by
      calc M * t = M * ((t - 1) + 1) := by rw [← ht1]
        _ = M * (t - 1) + M := by ring
        _ ≤ M * (t - 1) + 4 * (t - 1) := Nat.add_le_add_left hM_le _
        _ = (M + 4) * (t - 1) := by ring
        _ ≤ (t - 1) * (t - 1) := Nat.mul_le_mul_right (t - 1) h1m
    have := lt_of_le_of_lt (le_trans hprod hsq) hpow_lt
    omega
  have hqp1 : 1 ≤ q - p := by omega
  have ht_half : 2 * q * t ≤ h / 2 := by
    have : 2 * (2 * q * t) ≤ h := by dsimp [M] at hMt; linarith
    omega
  have hC_half : 2 * q * C ≤ h / 2 := by
    have : 2 * (2 * q * C) ≤ h := by linarith
    omega
  calc 2 * q * (Nat.clog 2 h + 2 * Nat.clog 3 k + 3)
      = 2 * q * t + 2 * q * C := by dsimp [t, C]; ring
    _ ≤ (h / 2) + (h / 2) := Nat.add_le_add ht_half hC_half
    _ ≤ 1 * h := by omega
    _ ≤ (q - p) * h := Nat.mul_le_mul_right h hqp1

end PNP.Razgon25TargetTripleCore
