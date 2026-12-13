/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GTT18VarSpaceAndDPSDGameCore
import PNP.GTT18EdgeCopsRobberTseitinCore
import PNP.BCC25BoundedTreewidthAndPathwidthCore
import PNP.ABSRWUnifiedProofSpaceCore

/-!
# Monotone Searching, Graph-Width Dualities, and Tseitin Measure Collapse (`GTT18/20 §5–6`)

This module completes the zero-black-box (`[GTT18-0BB]`) structural graph-width dualities and
all Tseitin Resolution measure-collapse and width/space-to-depth theorems from
Galesi–Talebanfard–Torán (*SAT 2018* `doi:10.1007/978-3-319-94144-8_19` /
*ACM Trans. Comput. Theory* 12(2), Art. 9, 2020, `doi:10.1145/3378667` / *ECCC TR18-170*),
with all repaired boundary conditions (`[GTT18-E1..E5]`, `[GTT18-P2-E7]`):

1. **Inline Bienstock–Seymour Monotonicity & Pathwidth (`Section 1`, `[GTT18-0BB]`):**
   - Vertex boundary `vertBorder H X`, disjointness from `Y \ X`, and exact submodularity
     `|∂(A ∪ B)| + |∂(A ∩ B)| ≤ |∂(A)| + |∂(B)|`.
   - Crusade uncrossing transforming any winning `CopsWinInvisVertexGame H k` sweep into a
     monotone sequence and a path decomposition `PathDecomp H` of width `≤ k - 1`, closing
     `pw(H) + 1 = kp(H) = ivc(H)` inline, plus bridge to `BCC25BoundedTreewidthAndPathwidthCore`.

2. **Tseitin Pathwidth & Variable-Space Collapse (`Section 2`, `Corollaries 19–20`, `[GTT18-E5]`):**
   - Interval Helly property for `IsForgetOnceSeq` and Duplicator assignment gluing, proving
     `pw(L(G)) + 1 = kp(L(G)) = ivc(L(G)) = iec(G) = nisd(T(G, ϕ)) = Vs(T(G, ϕ)) = dpVs(T(G, ϕ))`
     for connected graphs with `2 ≤ G.numV`, plus explicit `K_1` boundary separation (`[GTT18-E5]`).

3. **Inline Menger (`Section 3`, `[GTT18-0BB]`):**
   - `HasTreeWidth H w ↔ CopsWinMonVertexGame H (w + 1)`, bramble lower bound
     (`HasBrambleGe H (k + 1) → ¬ CopsWinVertexGame H k`), and inline Göring's vertex Menger
     theorem (`goring_menger`), feeding into the downstream Bellenbaum–Diestel treewidth–bramble
     collapse, `Corollaries 15–16`, and Section 4 depth/space theorems in
     `PNP.GTT18CopsRobberTseitinResAtlas`.

## References

- Nicola Galesi, Navid Talebanfard, and Jacobo Torán (2018/2020), *Cops-Robber games and the
  resolution of Tseitin formulas*, *SAT 2018* `doi:10.1007/978-3-319-94144-8_19` /
  *ACM Trans. Comput. Theory* 12(2), Art. 9 `doi:10.1145/3378667` / *ECCC TR18-170*.
- Dan Bienstock and Paul Seymour (1991), *Monotonicity in graph searching*, *J. Algorithms* 12(2).
- Patrick Bellenbaum and Reinhard Diestel (2002), *Two short proofs concerning tree-decompositions*,
  *Combin. Probab. Comput.* 11(6), 541–547.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GTT18MonotoneSearchAndMeasureCollapseTheorem

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.ExistentialPebbleConsistencyCore
open PNP.AtseriasDalmauWidthDuality
open PNP.SubResolutionHierarchyCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.ResolutionDepthAndSearchTreeCore
open PNP.GraphBranchWidthAndTreeWidthCore
open PNP.ABSRWUnifiedProofSpaceCore
open PNP.GTT18VarSpaceAndDPSDGameCore
open PNP.GTT18EdgeCopsRobberTseitinCore
open PNP.MonotoneHomomorphismHierarchyCore
open PNP.BCC25BoundedTreewidthAndPathwidthCore hiding trivialTreeDecomp

/-! ## Section 1: Inline Bienstock–Seymour (`ivc = kp = pw + 1`, `[GTT18-0BB]`) -/

/-- Canonical duplicate-free list enumeration of `S : Finset (Fin n)`. -/
def finsetToList (n : Nat) (S : Finset (Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun v => decide (v ∈ S)

/-- Membership equivalence for `finsetToList`. -/
theorem mem_finsetToList {n : Nat} (S : Finset (Fin n)) (v : Fin n) :
    v ∈ finsetToList n S ↔ v ∈ S := by
  simp [finsetToList, List.mem_finRange]

/-- `finsetToList n S` contains no duplicate elements. -/
theorem nodup_finsetToList {n : Nat} (S : Finset (Fin n)) :
    (finsetToList n S).Nodup :=
  (List.nodup_finRange n).filter _

/-- Exact length of `finsetToList n S`. -/
theorem length_finsetToList {n : Nat} (S : Finset (Fin n)) :
    (finsetToList n S).length = S.card := by
  rw [← List.toFinset_card_of_nodup (nodup_finsetToList S)]
  congr 1; ext v; simp [mem_finsetToList]

private theorem memBool_fin_iff {n : Nat} (v : Fin n) (xs : List (Fin n)) :
    memBool v xs = true ↔ v ∈ xs := by
  have h := BagTree.hasVert_iff_mem_allBags v (.node xs [])
  simpa [BagTree.hasVert_node, BagTree.allBags_node, List.any_nil, Bool.or_false,
    List.flatMap_nil] using h

private theorem memBool_fin_false_iff {n : Nat} (v : Fin n) (xs : List (Fin n)) :
    memBool v xs = false ↔ v ∉ xs := by
  by_cases hm : memBool v xs = true
  · have hmem : v ∈ xs := (memBool_fin_iff v xs).mp hm
    simp only [hm, Bool.true_eq_false, hmem, not_true_eq_false]
  · have hf : memBool v xs = false := Bool.eq_false_iff.mpr hm
    have hnm : v ∉ xs := fun h => hm ((memBool_fin_iff v xs).mpr h)
    simp only [hf, hnm, not_false_eq_true]

private theorem not_mem_of_notInLaterSets {n : Nat} {x : Fin n} :
    ∀ {rs : List (Finset (Fin n))}, NotInLaterSets x rs → ∀ B ∈ rs, x ∉ B
  | [], _, _, h => nomatch h
  | _ :: rs, hn, B, hB => by
      rcases List.mem_cons.mp hB with rfl | hrest
      · exact hn.1
      · exact not_mem_of_notInLaterSets hn.2 B hrest

private def firstRangePredAux (p : Nat → Bool) : Nat → Nat → Option Nat
  | _, 0 => none
  | start, len + 1 => if p start then some start else firstRangePredAux p (start + 1) len

private theorem firstRangePredAux_spec (p : Nat → Bool) :
    ∀ (len start i : Nat), firstRangePredAux p start len = some i →
      start ≤ i ∧ i < start + len ∧ p i = true ∧ ∀ j, start ≤ j → j < i → p j = false
  | 0, _, _, h => by simp [firstRangePredAux] at h
  | len + 1, start, i, h => by
      dsimp only [firstRangePredAux] at h
      by_cases hp : p start = true
      · have hite : (if p start then some start else firstRangePredAux p (start + 1) len) =
            some start := by simp [hp]
        rw [hite] at h
        obtain rfl := Option.some.inj h
        exact ⟨Nat.le_refl _, by omega, hp, fun j h1 h2 => by omega⟩
      · have hpf : p start = false := Bool.eq_false_iff.mpr hp
        have hite : (if p start then some start else firstRangePredAux p (start + 1) len) =
            firstRangePredAux p (start + 1) len := by simp [hp]
        rw [hite] at h
        obtain ⟨h1, h2, h3, h4⟩ := firstRangePredAux_spec p len (start + 1) i h
        refine ⟨by omega, by omega, h3, fun j hj1 hj2 => ?_⟩
        by_cases hj : j = start
        · subst hj; exact hpf
        · exact h4 j (by omega) hj2

private theorem firstRangePredAux_none (p : Nat → Bool) :
    ∀ (len start j : Nat), firstRangePredAux p start len = none →
      start ≤ j → j < start + len → p j = false
  | 0, _, _, _, h1, h2 => by omega
  | len + 1, start, j, h, h1, h2 => by
      dsimp only [firstRangePredAux] at h
      by_cases hp : p start = true
      · have hite : (if p start then some start else firstRangePredAux p (start + 1) len) =
            some start := by simp [hp]
        rw [hite] at h; cases h
      · have hite : (if p start then some start else firstRangePredAux p (start + 1) len) =
            firstRangePredAux p (start + 1) len := by simp [hp]
        rw [hite] at h
        by_cases hj : j = start
        · subst hj; exact Bool.eq_false_iff.mpr hp
        · exact firstRangePredAux_none p len (start + 1) j h (by omega) (by omega)

private theorem firstRangePred_exists (p : Nat → Bool) (n : Nat)
    (hex : ∃ i, i < n ∧ p i = true) :
    ∃ i, i < n ∧ p i = true ∧ ∀ j, j < i → p j = false := by
  cases hf : firstRangePredAux p 0 n with
  | some i =>
      obtain ⟨_, h2, h3, h4⟩ := firstRangePredAux_spec p n 0 i hf
      exact ⟨i, by omega, h3, fun j hj => h4 j (Nat.zero_le _) hj⟩
  | none =>
      obtain ⟨i, hi, hpi⟩ := hex
      have hfalse := firstRangePredAux_none p n 0 i hf (Nat.zero_le _) (by omega)
      rw [hpi] at hfalse; cases hfalse

/-- Set of vertices in `X` having at least one hypergraph-adjacent neighbor outside `X`. -/
def vertBorder (H : FiniteHypergraph) (X : Finset (Fin H.numV)) : Finset (Fin H.numV) :=
  X.filter fun u => (List.finRange H.numV).any fun w => decide (w ∉ X) && hyperAdjBool H u w

/-- Exact membership characterization of `vertBorder`. -/
theorem mem_vertBorder_iff {H : FiniteHypergraph} {X : Finset (Fin H.numV)} {u : Fin H.numV} :
    u ∈ vertBorder H X ↔ u ∈ X ∧ ∃ w : Fin H.numV, w ∉ X ∧ HyperAdj H u w := by
  simp only [vertBorder, Finset.mem_filter, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true, decide_eq_true_eq, hyperAdjBool_eq_true_iff]

/-- Every vertex in `vertBorder H X` belongs to `X`. -/
theorem vertBorder_subset {H : FiniteHypergraph} {X : Finset (Fin H.numV)} :
    vertBorder H X ⊆ X := fun _ hu => (mem_vertBorder_iff.mp hu).1

/-- `vertBorder H ∅ = ∅` and `vertBorder H Finset.univ = ∅`. -/
theorem vertBorder_empty_univ (H : FiniteHypergraph) :
    vertBorder H ∅ = ∅ ∧ vertBorder H Finset.univ = ∅ := by
  constructor
  · ext u; simp [mem_vertBorder_iff]
  · ext u; simp [mem_vertBorder_iff]

/-- `vertBorder H X` is disjoint from `Y \ X` for any `X, Y`. -/
theorem vertBorder_disjoint_sdiff (H : FiniteHypergraph) (X Y : Finset (Fin H.numV)) :
    Disjoint (vertBorder H X) (Y \ X) :=
  Finset.disjoint_left.mpr fun _ hu hy => (Finset.mem_sdiff.mp hy).2 (vertBorder_subset hu)

/-- Exact card decomposition `(vertBorder H X ∪ (Y \ X)).card = (vertBorder H X).card + (Y \ X).card`. -/
theorem card_vertBorder_union_sdiff (H : FiniteHypergraph) (X Y : Finset (Fin H.numV)) :
    (vertBorder H X ∪ (Y \ X)).card = (vertBorder H X).card + (Y \ X).card :=
  Finset.card_union_of_disjoint (vertBorder_disjoint_sdiff H X Y)

/-- **Submodularity of `vertBorder` (`[GTT18-0BB]`):**
`|∂(A ∪ B)| + |∂(A ∩ B)| ≤ |∂(A)| + |∂(B)|`. -/
theorem vertBorder_union_add_inter_le (H : FiniteHypergraph) (A B : Finset (Fin H.numV)) :
    (vertBorder H (A ∪ B)).card + (vertBorder H (A ∩ B)).card ≤
      (vertBorder H A).card + (vertBorder H B).card := by
  have hsum_eq : ∀ X : Finset (Fin H.numV),
      (vertBorder H X).card = ∑ u : Fin H.numV, if u ∈ vertBorder H X then 1 else 0 := fun X => by
    have hfilt : vertBorder H X = Finset.univ.filter (fun u => u ∈ vertBorder H X) := by
      ext u; simp
    conv_lhs => rw [hfilt, Finset.card_filter]
  rw [hsum_eq (A ∪ B), hsum_eq (A ∩ B), hsum_eq A, hsum_eq B,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  by_cases hAuB : u ∈ vertBorder H (A ∪ B) <;> by_cases hAnB : u ∈ vertBorder H (A ∩ B)
  · obtain ⟨huU, w, hwU, hadj⟩ := mem_vertBorder_iff.mp hAuB
    obtain ⟨huI, _, _, _⟩ := mem_vertBorder_iff.mp hAnB
    have huA : u ∈ A := (Finset.mem_inter.mp huI).1
    have huB : u ∈ B := (Finset.mem_inter.mp huI).2
    have hwA : w ∉ A := fun h => hwU (Finset.mem_union_left B h)
    have hwB : w ∉ B := fun h => hwU (Finset.mem_union_right A h)
    have ha : u ∈ vertBorder H A := mem_vertBorder_iff.mpr ⟨huA, w, hwA, hadj⟩
    have hb : u ∈ vertBorder H B := mem_vertBorder_iff.mpr ⟨huB, w, hwB, hadj⟩
    simp [hAuB, hAnB, ha, hb]
  · obtain ⟨huU, w, hwU, hadj⟩ := mem_vertBorder_iff.mp hAuB
    have hwA : w ∉ A := fun h => hwU (Finset.mem_union_left B h)
    have hwB : w ∉ B := fun h => hwU (Finset.mem_union_right A h)
    rcases Finset.mem_union.mp huU with huA | huB
    · have ha : u ∈ vertBorder H A := mem_vertBorder_iff.mpr ⟨huA, w, hwA, hadj⟩
      simp [hAuB, hAnB, ha]
    · have hb : u ∈ vertBorder H B := mem_vertBorder_iff.mpr ⟨huB, w, hwB, hadj⟩
      simp [hAuB, hAnB, hb]
  · obtain ⟨huI, w, hwI, hadj⟩ := mem_vertBorder_iff.mp hAnB
    have huA : u ∈ A := (Finset.mem_inter.mp huI).1
    have huB : u ∈ B := (Finset.mem_inter.mp huI).2
    by_cases hwA : w ∈ A
    · have hwB : w ∉ B := fun h => hwI (Finset.mem_inter.mpr ⟨hwA, h⟩)
      have hb : u ∈ vertBorder H B := mem_vertBorder_iff.mpr ⟨huB, w, hwB, hadj⟩
      simp [hAuB, hAnB, hb]
    · have ha : u ∈ vertBorder H A := mem_vertBorder_iff.mpr ⟨huA, w, hwA, hadj⟩
      simp [hAuB, hAnB, ha]
  · simp [hAuB, hAnB]

/-- Linear **Path Decomposition** of `FiniteHypergraph H`: non-empty list of bags covering every
vertex and every hyperedge while satisfying `IsForgetOnceSeq`. -/
structure PathDecomp (H : FiniteHypergraph) where
  -- Sequence of bags along the path.
  bags : List (Finset (Fin H.numV))
  -- At least one bag exists.
  nonempty : bags ≠ []
  -- Every vertex appears in at least one bag.
  vert_covered : ∀ v : Fin H.numV, ∃ B ∈ bags, v ∈ B
  -- Every hyperedge is contained in at least one bag.
  edge_covered : ∀ e : Fin H.numE, ∃ B ∈ bags, ∀ v : Fin H.numV, H.inc e v = true → v ∈ B
  -- Contiguous interval running-intersection property (`IsForgetOnceSeq`).
  forget_once : IsForgetOnceSeq bags

/-- Maximum bag cardinality of a `PathDecomp H`. -/
def PathDecomp.maxBagCard {H : FiniteHypergraph} (pd : PathDecomp H) : Nat :=
  pd.bags.foldl (fun m B => max m B.card) 0

/-- Width of a `PathDecomp H`: `max |bag| - 1`. -/
def PathDecomp.width {H : FiniteHypergraph} (pd : PathDecomp H) : Nat :=
  pd.maxBagCard - 1

/-- Existence of a `PathDecomp H` of width at most `w`. -/
def HasPathWidth (H : FiniteHypergraph) (w : Nat) : Prop :=
  ∃ pd : PathDecomp H, pd.width ≤ w

private theorem foldl_max_card_le {α : Type} (xs : List (Finset α)) (M init : Nat)
    (hi : init ≤ M) (h : ∀ B ∈ xs, B.card ≤ M) :
    xs.foldl (fun m B => max m B.card) init ≤ M := by
  induction xs generalizing init with
  | nil => exact hi
  | cons x xs ih =>
      exact ih (max init x.card) (Nat.max_le.mpr ⟨hi, h x List.mem_cons_self⟩)
        (fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem card_le_foldl_max {α : Type} (xs : List (Finset α)) :
    ∀ (init : Nat) {B : Finset α}, B ∈ xs → B.card ≤ xs.foldl (fun m x => max m x.card) init := by
  induction xs with
  | nil => intro _ _ h; cases h
  | cons x xs ih =>
      intro init B hB
      have hmono : ∀ (zs : List (Finset α)) (a : Nat), a ≤ zs.foldl (fun m z => max m z.card) a := by
        intro zs; induction zs with
        | nil => intro a; exact Nat.le_refl a
        | cons z zs ihz => intro a; exact Nat.le_trans (Nat.le_max_left a z.card) (ihz _)
      dsimp only [List.foldl_cons]
      rcases List.mem_cons.mp hB with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right init B.card) (hmono xs _)
      · exact ih _ hmem

/-- Every bag in `pd : PathDecomp H` has cardinality at most `pd.maxBagCard`. -/
theorem PathDecomp.card_le_maxBagCard {H : FiniteHypergraph} (pd : PathDecomp H)
    {B : Finset (Fin H.numV)} (hB : B ∈ pd.bags) : B.card ≤ pd.maxBagCard :=
  card_le_foldl_max pd.bags 0 hB

/-- Whenever `∀ B ∈ pd.bags, B.card ≤ k`, `pd.maxBagCard ≤ k`. -/
theorem PathDecomp.maxBagCard_le_of_all {H : FiniteHypergraph} (pd : PathDecomp H) {k : Nat}
    (h : ∀ B ∈ pd.bags, B.card ≤ k) : pd.maxBagCard ≤ k :=
  foldl_max_card_le pd.bags k 0 (Nat.zero_le k) h

private def buildPathBagTree (numV : Nat) : List (Finset (Fin numV)) → BagTree numV
  | [] => .node [] []
  | [B] => .node (finsetToList numV B) []
  | B :: bs => .node (finsetToList numV B) [buildPathBagTree numV bs]

private theorem buildPathBagTree_mem_all (numV : Nat) :
    ∀ (xs : List (Finset (Fin numV))) (B : Finset (Fin numV)),
      B ∈ xs → ∃ b ∈ (buildPathBagTree numV xs).allBags, ∀ v, v ∈ b ↔ v ∈ B
  | [], _, hB => nomatch hB
  | x :: xs, B, hB => by
      cases xs with
      | nil =>
          obtain rfl := List.mem_singleton.mp hB
          exact ⟨finsetToList numV B, by simp [buildPathBagTree, BagTree.allBags_node],
            fun v => mem_finsetToList B v⟩
      | cons y ys =>
          rcases List.mem_cons.mp hB with rfl | hrest
          · exact ⟨finsetToList numV B, by simp [buildPathBagTree, BagTree.allBags_node],
              fun v => mem_finsetToList B v⟩
          · obtain ⟨b, hb, heqv⟩ := buildPathBagTree_mem_all numV (y :: ys) B hrest
            refine ⟨b, ?_, heqv⟩
            simp only [buildPathBagTree, BagTree.allBags_node, List.flatMap_cons, List.flatMap_nil,
              List.append_nil]
            exact List.mem_cons_of_mem _ hb

private theorem buildPathBagTree_hasVert (numV : Nat) :
    ∀ (xs : List (Finset (Fin numV))) (v : Fin numV),
      (buildPathBagTree numV xs).hasVert v = true ↔ ∃ B ∈ xs, v ∈ B
  | [], v => by
      simp [buildPathBagTree, BagTree.hasVert_node, memBool_fin_iff]
  | x :: xs, v => by
      cases xs with
      | nil =>
          simp [buildPathBagTree, BagTree.hasVert_node, memBool_fin_iff, mem_finsetToList]
      | cons y ys =>
          simp only [buildPathBagTree, BagTree.hasVert_node, memBool_fin_iff,
            List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, mem_finsetToList]
          constructor
          · rintro (hx | hrest)
            · exact ⟨x, List.mem_cons_self, hx⟩
            · obtain ⟨B, hB, hvB⟩ := (buildPathBagTree_hasVert numV (y :: ys) v).mp hrest
              exact ⟨B, List.mem_cons_of_mem _ hB, hvB⟩
          · rintro ⟨B, hB, hvB⟩
            rcases List.mem_cons.mp hB with rfl | hrest
            · exact Or.inl hvB
            · exact Or.inr ((buildPathBagTree_hasVert numV (y :: ys) v).mpr ⟨B, hrest, hvB⟩)

private theorem buildPathBagTree_localRI (numV : Nat) :
    ∀ (xs : List (Finset (Fin numV))) (v : Fin numV),
      IsForgetOnceSeq xs → (buildPathBagTree numV xs).LocalRI v
  | [], v, _ =>
      (BagTree.localRI_node v [] []).mpr
        ⟨fun _ h => False.elim (List.not_mem_nil h),
         fun _ h => False.elim (List.not_mem_nil h),
         fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | x :: xs, v, hfo => by
      cases xs with
      | nil =>
          exact (BagTree.localRI_node v (finsetToList numV x) []).mpr
            ⟨fun _ h => False.elim (List.not_mem_nil h),
             fun _ h => False.elim (List.not_mem_nil h),
             fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
      | cons y ys =>
          obtain ⟨hlat, hfo'⟩ := hfo
          have ihc := buildPathBagTree_localRI numV (y :: ys) v hfo'
          refine (BagTree.localRI_node v (finsetToList numV x) [buildPathBagTree numV (y :: ys)]).mpr
            ⟨?_, ?_, ?_⟩
          · intro c hc; obtain rfl := List.mem_singleton.mp hc; exact ihc
          · intro c hc hvx hhv
            obtain rfl := List.mem_singleton.mp hc
            rw [mem_finsetToList] at hvx
            obtain ⟨B, hB, hvB⟩ := (buildPathBagTree_hasVert numV (y :: ys) v).mp hhv
            rcases List.mem_cons.mp hB with rfl | hys
            · cases ys <;> simp [buildPathBagTree, BagTree.bag, mem_finsetToList, hvB]
            · by_cases hvy : v ∈ y
              · cases ys with
                | nil => cases hys
                | cons _ _ => simp [buildPathBagTree, BagTree.bag, mem_finsetToList, hvy]
              · exact absurd hvB (not_mem_of_notInLaterSets (hlat v hvx hvy) B hys)
          · intro i j hi hj hne
            simp only [List.length_singleton] at hi hj
            omega

private theorem buildPathBagTree_maxBagCard (numV : Nat) :
    ∀ (xs : List (Finset (Fin numV))) (M : Nat),
      (∀ B ∈ xs, B.card ≤ M) → (buildPathBagTree numV xs).maxBagCard ≤ M := by
  intro xs M h
  apply BagTree.maxBagCard_le_of_allBags
  intro b hb
  induction xs generalizing b with
  | nil =>
      simp only [buildPathBagTree, BagTree.allBags_node, List.flatMap_nil, List.mem_singleton] at hb
      subst hb; simp [bagCard, dedupLits]
  | cons x xs ih =>
      cases xs with
      | nil =>
          simp only [buildPathBagTree, BagTree.allBags_node, List.flatMap_nil, List.mem_singleton] at hb
          subst hb
          have hle : bagCard (finsetToList numV x) ≤ (finsetToList numV x).length := by
            dsimp only [bagCard]
            exact PigeonholeTreeResolution.nodup_length_le_of_subset _ _ (nodup_dedupLits _)
              fun u hu => mem_dedupLits.mp hu
          rw [length_finsetToList] at hle
          exact Nat.le_trans hle (h x List.mem_cons_self)
      | cons y ys =>
          simp only [buildPathBagTree, BagTree.allBags_node, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.mem_cons] at hb
          rcases hb with rfl | hrest
          · have hle : bagCard (finsetToList numV x) ≤ (finsetToList numV x).length := by
              dsimp only [bagCard]
              exact PigeonholeTreeResolution.nodup_length_le_of_subset _ _ (nodup_dedupLits _)
                fun u hu => mem_dedupLits.mp hu
            rw [length_finsetToList] at hle
            exact Nat.le_trans hle (h x List.mem_cons_self)
          · exact ih (fun B hB => h B (List.mem_cons_of_mem _ hB)) b hrest

private theorem bagTree_coversHyperedge_of_mem_allBags (H : FiniteHypergraph) (e : Fin H.numE) :
    ∀ (t : BagTree H.numV) (bag : List (Fin H.numV)),
      bag ∈ t.allBags → (∀ v : Fin H.numV, H.inc e v = true → v ∈ bag) →
      t.coversHyperedge H e = true
  | .node rootBag cs, bag, hbag, hinc => by
      rw [BagTree.allBags_node] at hbag
      rw [BagTree.coversHyperedge_node, Bool.or_eq_true]
      rcases List.mem_cons.mp hbag with rfl | hmem
      · left; rw [List.all_eq_true]
        intro v hv
        exact (memBool_fin_iff v bag).mpr (hinc v (mem_canonSubset.mp hv))
      · right; rw [List.any_eq_true]
        obtain ⟨c, hc, hbc⟩ := List.mem_flatMap.mp hmem
        exact ⟨c, hc, bagTree_coversHyperedge_of_mem_allBags H e c bag hbc hinc⟩

/-- Convert any `PathDecomp H` of width `≤ w` into a `TreeDecomp H` of width `≤ w`. -/
def pathDecompToTreeDecomp {H : FiniteHypergraph} (pd : PathDecomp H) : TreeDecomp H where
  root := buildPathBagTree H.numV pd.bags
  vert_covered v := (buildPathBagTree_hasVert H.numV pd.bags v).mpr (pd.vert_covered v)
  edge_covered e := by
    obtain ⟨B, hB, he⟩ := pd.edge_covered e
    obtain ⟨b, hb, heqv⟩ := buildPathBagTree_mem_all H.numV pd.bags B hB
    exact bagTree_coversHyperedge_of_mem_allBags H e (buildPathBagTree H.numV pd.bags) b hb
      fun v hv => (heqv v).mpr (he v hv)
  running_intersection v := buildPathBagTree_localRI H.numV pd.bags v pd.forget_once

/-- Converting `PathDecomp H` via `pathDecompToTreeDecomp` never increases width (`tw ≤ pw`). -/
theorem hasPathWidth_implies_hasTreeWidth {H : FiniteHypergraph} {w : Nat}
    (h : HasPathWidth H w) : HasTreeWidth H w := by
  obtain ⟨pd, hpd⟩ := h
  refine ⟨pathDecompToTreeDecomp pd, ?_⟩
  have hmax : (pathDecompToTreeDecomp pd).root.maxBagCard ≤ pd.maxBagCard :=
    buildPathBagTree_maxBagCard H.numV pd.bags pd.maxBagCard fun B hB => pd.card_le_maxBagCard hB
  dsimp only [TreeDecomp.width, PathDecomp.width] at hpd ⊢
  omega

/-- Single-step Bienstock–Seymour crusade invariant between consecutive subsets `X` and `Y`. -/
def IsCrusadeStep (H : FiniteHypergraph) (k : Nat) (X Y : Finset (Fin H.numV)) : Prop :=
  (Y \ X).card ≤ 1 ∧ (vertBorder H X ∪ (Y \ X)).card ≤ k

private theorem getD_append_left_l {α : Type} :
    ∀ (xs ys : List α) {i : Nat} (d : α), i < xs.length → (xs ++ ys).getD i d = xs.getD i d
  | [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, 0, _, _ => rfl
  | _ :: xs, ys, i + 1, d, hi => by
      simpa using getD_append_left_l xs ys d (Nat.lt_of_succ_lt_succ hi)

private theorem getD_append_right_l {α : Type} :
    ∀ (xs ys : List α) {i : Nat} (d : α), xs.length ≤ i → (xs ++ ys).getD i d = ys.getD (i - xs.length) d
  | [], ys, _, _, _ => by simp
  | _ :: _, _, 0, _, h => absurd h (Nat.not_le_of_gt (Nat.zero_lt_succ _))
  | _ :: xs, ys, i + 1, d, hi => by
      have hi' : xs.length ≤ i := Nat.le_of_succ_le_succ hi
      simpa [List.length_cons, Nat.add_sub_add_right] using getD_append_right_l xs ys d hi'

private theorem getD_set_self_l {α : Type} :
    ∀ (xs : List α) (i : Nat) (y d : α), i < xs.length → (xs.set i y).getD i d = y
  | [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, _, _ => rfl
  | _ :: xs, i + 1, y, d, hi => by
      simpa using getD_set_self_l xs i y d (Nat.lt_of_succ_lt_succ hi)

private theorem getD_set_ne_l {α : Type} :
    ∀ (xs : List α) (i j : Nat) (y d : α), i ≠ j → (xs.set i y).getD j d = xs.getD j d
  | [], _, _, _, _, _ => by simp
  | _ :: _, 0, 0, _, _, hne => absurd rfl hne
  | _ :: _, 0, j + 1, _, _, _ => rfl
  | _ :: _, i + 1, 0, _, _, _ => rfl
  | _ :: xs, i + 1, j + 1, y, d, hne => by
      simpa using getD_set_ne_l xs i j y d (fun h => hne (congrArg Nat.succ h))

private theorem getD_eq_getElem_l {α : Type} :
    ∀ (xs : List α) {i : Nat} (hi : i < xs.length) (d : α), xs.getD i d = xs[i]'hi
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, _ + 1, hi, d => getD_eq_getElem_l xs (Nat.lt_of_succ_lt_succ hi) d

/-- A finite width-`≤ k` crusade on `H`: non-empty chain from `∅` to `Finset.univ`. -/
def IsCrusade (H : FiniteHypergraph) (k : Nat) : List (Finset (Fin H.numV)) → Prop
  | [] => False
  | [X] => X = ∅ ∧ X = Finset.univ
  | X :: Y :: rest =>
      X = ∅ ∧
      (∃ Z, (Y :: rest).getLast? = some Z ∧ Z = Finset.univ) ∧
      ∀ i : Nat, i + 1 < (X :: Y :: rest).length →
        IsCrusadeStep H k ((X :: Y :: rest).getD i ∅) ((X :: Y :: rest).getD (i + 1) ∅)

private theorem isCrusade_all_steps (H : FiniteHypergraph) (k : Nat)
    (xs : List (Finset (Fin H.numV))) (hcr : IsCrusade H k xs) :
    ∀ i : Nat, (hi : i + 1 < xs.length) →
      IsCrusadeStep H k (xs[i]'(Nat.lt_of_succ_lt hi)) (xs[i + 1]'hi) := by
  cases xs with
  | nil => exact False.elim hcr
  | cons X tl =>
      cases tl with
      | nil => intro i hi; simp at hi
      | cons Y rest =>
          obtain ⟨_, _, hall⟩ := hcr
          intro i hi
          have hs := hall i hi
          rwa [getD_eq_getElem_l _ (Nat.lt_of_succ_lt hi), getD_eq_getElem_l _ hi] at hs

private theorem expandGrowStep_spec (H : FiniteHypergraph) (k : Nat)
    (A B Z : Finset (Fin H.numV))
    (_hsub : A ⊆ B) (hAZ : vertBorder H A ⊆ Z) (hBZ : B \ A ⊆ Z) (hZk : Z.card ≤ k) :
    ∀ (vs : List (Fin H.numV)) (_hnd : vs.Nodup) (_hvs : ∀ v, v ∈ vs ↔ v ∈ B \ A)
      (M_start : Finset (Fin H.numV)),
      A ⊆ M_start → M_start ⊆ B → (∀ u ∈ B \ M_start, u ∈ vs) →
      ∃ tail : List (Finset (Fin H.numV)),
        (M_start :: tail).getLast (List.cons_ne_nil _ _) = B ∧
        ∀ i, i + 1 < (M_start :: tail).length →
          IsCrusadeStep H k ((M_start :: tail).getD i ∅) ((M_start :: tail).getD (i + 1) ∅) := by
  intro vs _hnd _hvs M_start hAM hMB hrem
  let addList := vs.filter fun v => decide (v ∉ M_start)
  have hadd_nd : addList.Nodup := _hnd.filter _
  have hadd_cov : ∀ v, v ∈ addList ↔ v ∈ B \ M_start := fun v => by
    simp only [addList, List.mem_filter, decide_eq_true_eq, Finset.mem_sdiff]
    constructor
    · rintro ⟨hv, hnm⟩; exact ⟨(Finset.mem_sdiff.mp ((_hvs v).mp hv)).1, hnm⟩
    · rintro ⟨hvB, hnm⟩; exact ⟨hrem v (Finset.mem_sdiff.mpr ⟨hvB, hnm⟩), hnm⟩
  suffices hbuild : ∀ (ws : List (Fin H.numV)) (M : Finset (Fin H.numV)),
      ws.Nodup → A ⊆ M → M ⊆ B → (∀ v, v ∈ ws ↔ v ∈ B \ M) →
      ∃ tail : List (Finset (Fin H.numV)),
        (M :: tail).getLast (List.cons_ne_nil _ _) = B ∧
        ∀ i, i + 1 < (M :: tail).length →
          IsCrusadeStep H k ((M :: tail).getD i ∅) ((M :: tail).getD (i + 1) ∅) from
    hbuild addList M_start hadd_nd hAM hMB hadd_cov
  intro ws
  induction ws with
  | nil =>
      intro M _ hAM hMB hws
      have hMB' : M = B := Finset.Subset.antisymm hMB fun v hv => by
        by_contra hn
        have : v ∈ ([] : List (Fin H.numV)) := (hws v).mpr (Finset.mem_sdiff.mpr ⟨hv, hn⟩)
        cases this
      exact ⟨[], by simp [hMB'], fun _ hi => by simp at hi⟩
  | cons w ws ih =>
      intro M hwnd hAM hMB hws
      have hw_diff : w ∈ B \ M := (hws w).mp List.mem_cons_self
      have hwB := (Finset.mem_sdiff.mp hw_diff).1
      have hwM := (Finset.mem_sdiff.mp hw_diff).2
      have hw_nin := (List.nodup_cons.mp hwnd).1
      let M' := insert w M
      have hAM' : A ⊆ M' := Finset.Subset.trans hAM (Finset.subset_insert _ _)
      have hMB' : M' ⊆ B := Finset.insert_subset_iff.mpr ⟨hwB, hMB⟩
      have hws' : ∀ v, v ∈ ws ↔ v ∈ B \ M' := fun v => by
        rw [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · intro hv
          have hvdiff := (hws v).mp (List.mem_cons_of_mem _ hv)
          have hne : v ≠ w := fun h => hw_nin (h ▸ hv)
          exact ⟨(Finset.mem_sdiff.mp hvdiff).1, fun h => h.elim hne (Finset.mem_sdiff.mp hvdiff).2⟩
        · rintro ⟨hvB, hvnM'⟩
          have hvdiff : v ∈ B \ M := Finset.mem_sdiff.mpr ⟨hvB, fun hm => hvnM' (Or.inr hm)⟩
          exact ((List.mem_cons.mp ((hws v).mpr hvdiff)).resolve_left fun heq =>
            hvnM' (Or.inl heq))
      obtain ⟨tail, hlast, hsteps⟩ := ih M' (List.nodup_cons.mp hwnd).2 hAM' hMB' hws'
      refine ⟨M' :: tail, hlast, fun i hi => ?_⟩
      cases i with
      | zero =>
          change IsCrusadeStep H k M M'
          have hsdiff : M' \ M = {w} := by
            ext u; simp only [M', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right h2, fun h => ⟨Or.inl h, h ▸ hwM⟩⟩
          refine ⟨by rw [hsdiff, Finset.card_singleton], ?_⟩
          have hsubZ : vertBorder H M ∪ (M' \ M) ⊆ Z := by
            intro u hu
            rcases Finset.mem_union.mp hu with hbd | hsd
            · obtain ⟨huM, z, hzM, hadj⟩ := mem_vertBorder_iff.mp hbd
              by_cases huA : u ∈ A
              · exact hAZ (mem_vertBorder_iff.mpr ⟨huA, z, fun hzA => hzM (hAM hzA), hadj⟩)
              · exact hBZ (Finset.mem_sdiff.mpr ⟨hMB huM, huA⟩)
            · rw [hsdiff, Finset.mem_singleton] at hsd
              subst hsd; exact hBZ (Finset.mem_sdiff.mpr ⟨hwB, fun h => hwM (hAM h)⟩)
          exact Nat.le_trans (Finset.card_le_card hsubZ) hZk
      | succ j =>
          exact hsteps j (Nat.lt_of_succ_lt_succ hi)

private theorem chain_append (H : FiniteHypergraph) (k : Nat) (x y z : Finset (Fin H.numV))
    (p q : List (Finset (Fin H.numV)))
    (hp_last : (x :: p).getLast (List.cons_ne_nil _ _) = y)
    (hp_steps : ∀ i, i + 1 < (x :: p).length →
      IsCrusadeStep H k ((x :: p).getD i ∅) ((x :: p).getD (i + 1) ∅))
    (hq_last : (y :: q).getLast (List.cons_ne_nil _ _) = z)
    (hq_steps : ∀ i, i + 1 < (y :: q).length →
      IsCrusadeStep H k ((y :: q).getD i ∅) ((y :: q).getD (i + 1) ∅)) :
    (x :: (p ++ q)).getLast (List.cons_ne_nil _ _) = z ∧
    ∀ i, i + 1 < (x :: (p ++ q)).length →
      IsCrusadeStep H k ((x :: (p ++ q)).getD i ∅) ((x :: (p ++ q)).getD (i + 1) ∅) := by
  have hcons_app : ∀ (a : Finset (Fin H.numV)) (u v : List (Finset (Fin H.numV))),
      a :: (u ++ v) = (a :: u) ++ v := fun _ _ _ => rfl
  constructor
  · cases q with
    | nil =>
        simp only [List.append_nil] at *
        have hyz : y = z := by simpa using hq_last
        rw [← hyz]; exact hp_last
    | cons b q' =>
        change ((x :: p) ++ (b :: q')).getLast (List.cons_ne_nil _ _) = z
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil b q')]
        simpa using hq_last
  · intro i hi
    rw [hcons_app]
    by_cases hilt : i + 1 < (x :: p).length
    · rw [getD_append_left_l (x :: p) q ∅ (Nat.lt_of_succ_lt hilt),
        getD_append_left_l (x :: p) q ∅ hilt]
      exact hp_steps i hilt
    · have hge : p.length ≤ i := by simp only [List.length_cons] at hilt; omega
      cases hpi : i - p.length with
      | zero =>
          have hieq : i = p.length := by omega
          subst hieq
          have ha : ((x :: p) ++ q).getD p.length ∅ = y := by
            rw [getD_append_left_l (x :: p) q ∅ (by simp),
              getD_eq_getElem_l (x :: p) (by simp) ∅]
            have hp_getLast := hp_last
            rw [List.getLast_eq_getElem (List.cons_ne_nil x p),
              ← getD_eq_getElem_l (x :: p) _ ∅] at hp_getLast
            have hlen1 : (x :: p).length - 1 = p.length := by simp
            rw [hlen1] at hp_getLast
            rw [← getD_eq_getElem_l (x :: p) (by simp) ∅]
            exact hp_getLast
          cases q with
          | nil =>
              simp only [List.append_nil, List.length_cons] at hi; omega
          | cons b q' =>
              have hb : ((x :: p) ++ b :: q').getD (p.length + 1) ∅ = b := by
                rw [getD_append_right_l (x :: p) (b :: q') ∅ (by simp)]
                simp [List.length_cons]
              rw [ha, hb]
              exact hq_steps 0 (by simp)
      | succ j =>
          have hj_lt : j + 1 + 1 < (y :: q).length := by
            simp only [List.length_cons, List.length_append] at hi ⊢; omega
          have hidx1 : (x :: p).length ≤ i := by simp [List.length_cons]; omega
          have hidx2 : (x :: p).length ≤ i + 1 := by omega
          have hs1 : i - (x :: p).length = j := by simp [List.length_cons]; omega
          have hs2 : i + 1 - (x :: p).length = j + 1 := by simp [List.length_cons]; omega
          rw [getD_append_right_l (x :: p) q ∅ hidx1, getD_append_right_l (x :: p) q ∅ hidx2, hs1, hs2]
          have hq1 : q.getD j ∅ = (y :: q).getD (j + 1) ∅ := rfl
          have hq2 : q.getD (j + 1) ∅ = (y :: q).getD (j + 2) ∅ := rfl
          rw [hq1, hq2]
          exact hq_steps (j + 1) hj_lt

private theorem kpContam_to_crusade (H : FiniteHypergraph) (k : Nat)
    (hkp : KPNodeSearch H k) :
    ∃ xs : List (Finset (Fin H.numV)), IsCrusade H k xs := by
  obtain ⟨seq, hne, hcard, _, _, hcontam⟩ := hkp
  cases seq with
  | nil => exact absurd rfl hne
  | cons Z₀ rest =>
      have hk0 := hcontam Z₀ rest rfl
      have hZ0 : Z₀.card ≤ k := hcard Z₀ List.mem_cons_self
      have buildPrefix : ∀ (Z : Finset (Fin H.numV)), Z.card ≤ k →
          ∃ p : List (Finset (Fin H.numV)),
            (∅ :: p).getLast (List.cons_ne_nil _ _) = Z ∧
            ∀ i, i + 1 < (∅ :: p).length →
              IsCrusadeStep H k ((∅ :: p).getD i ∅) ((∅ :: p).getD (i + 1) ∅) := by
        intro Z hZ
        exact expandGrowStep_spec H k ∅ Z Z (Finset.empty_subset Z)
          (by rw [(vertBorder_empty_univ H).1]; exact Finset.empty_subset _)
          (by simp) hZ (finsetToList H.numV Z) (nodup_finsetToList Z)
          (fun v => by simp [mem_finsetToList]) ∅ (Finset.Subset.refl _) (Finset.empty_subset _)
          (fun u hu => (mem_finsetToList Z u).mpr (Finset.mem_sdiff.mp hu).1)
      have stepInvar : ∀ (rs : List (Finset (Fin H.numV)))
          (Zprev contam : Finset (Fin H.numV)),
          Zprev.card ≤ k →
          (∀ u ∈ contam, u ∉ Zprev) →
          vertBorder H (Finset.univ \ contam) ⊆ Zprev →
          (∀ Z ∈ rs, Z.card ≤ k) →
          kpContamAfter H Zprev contam rs = ∅ →
          ∃ tail : List (Finset (Fin H.numV)),
            ((Finset.univ \ contam) :: tail).getLast (List.cons_ne_nil _ _) = Finset.univ ∧
            ∀ i, i + 1 < ((Finset.univ \ contam) :: tail).length →
              IsCrusadeStep H k (((Finset.univ \ contam) :: tail).getD i ∅)
                (((Finset.univ \ contam) :: tail).getD (i + 1) ∅) := by
        intro rs
        induction rs with
        | nil =>
            intro Zprev contam _ _ _ _ hfin
            simp only [kpContamAfter] at hfin
            rw [hfin, Finset.sdiff_empty]
            exact ⟨[], rfl, fun i hi => by simp at hi⟩
        | cons Znext rs' ih =>
            intro Zprev contam hZp_card hc_nin hbd_prev hrs_card hfin
            let Uprev := Finset.univ \ contam
            let contam' := kpVertContamStep H Zprev Znext contam
            let Unext := Finset.univ \ contam'
            have hZn_card : Znext.card ≤ k := hrs_card Znext List.mem_cons_self
            have hc'_nin : ∀ u ∈ contam', u ∉ Znext := fun u hu => by
              dsimp only [contam', kpVertContamStep] at hu
              simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Bool.and_eq_true, decide_eq_true_eq] at hu
              exact hu.1
            have hwalk_contam : ∀ u w, u ∈ contam →
                Nonempty (WalkAvoidsV H (Zprev ∩ Znext) u w) → w ∉ Znext → w ∈ contam' := by
              intro u w hu hw hwZn
              dsimp only [contam', kpVertContamStep]
              simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_finRange]
              exact ⟨hwZn, u, ⟨hu, fun h => hc_nin u hu (Finset.mem_inter.mp h).1⟩,
                (walkVBool_eq_true_iff _ _ _ _).mpr hw⟩
            have hsdiff_sub : Unext \ Uprev ⊆ Znext := by
              intro u hu
              obtain ⟨huUn, huUp⟩ := Finset.mem_sdiff.mp hu
              have huc : u ∈ contam := by
                by_contra hn; exact huUp (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hn⟩)
              by_contra huZn
              have hw : Nonempty (WalkAvoidsV H (Zprev ∩ Znext) u u) :=
                ⟨.nil u (fun h => huZn (Finset.mem_inter.mp h).2)⟩
              exact (Finset.mem_sdiff.mp huUn).2 (hwalk_contam u u huc hw huZn)
            have hbd_inter : vertBorder H (Uprev ∩ Unext) ⊆ Znext := by
              intro u hu
              obtain ⟨huUI, w, hwUI, hadj⟩ := mem_vertBorder_iff.mp hu
              have huUp : u ∈ Uprev := (Finset.mem_inter.mp huUI).1
              have huUn : u ∈ Unext := (Finset.mem_inter.mp huUI).2
              by_contra huZn
              have hw_or : w ∈ contam ∨ w ∈ contam' := by
                by_cases hwUp : w ∈ Uprev
                · exact Or.inr (by
                    by_contra hnc
                    exact hwUI (Finset.mem_inter.mpr ⟨hwUp, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnc⟩⟩))
                · exact Or.inl (by
                    by_contra hnc
                    exact hwUp (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnc⟩))
              have hu_nin_inter : u ∉ Zprev ∩ Znext := fun h => huZn (Finset.mem_inter.mp h).2
              rcases hw_or with hwc | hwc'
              · have hw_nin_inter : w ∉ Zprev ∩ Znext := fun h =>
                  hc_nin w hwc (Finset.mem_inter.mp h).1
                have hw' : Nonempty (WalkAvoidsV H (Zprev ∩ Znext) w u) :=
                  ⟨.step w hw_nin_inter (hyperAdj_symm hadj) (.nil u hu_nin_inter)⟩
                exact (Finset.mem_sdiff.mp huUn).2 (hwalk_contam w u hwc hw' huZn)
              · dsimp only [contam', kpVertContamStep] at hwc'
                simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_finRange] at hwc'
                obtain ⟨_, y, ⟨hyc, _⟩, hyw⟩ := hwc'
                obtain ⟨hw1⟩ := (walkVBool_eq_true_iff _ _ _ _).mp hyw
                have hw2 : WalkAvoidsV H (Zprev ∩ Znext) w u :=
                  .step w (walkAvoidsV_snd_not_mem hw1) (hyperAdj_symm hadj) (.nil u hu_nin_inter)
                exact (Finset.mem_sdiff.mp huUn).2
                  (hwalk_contam y u hyc ⟨walkAvoidsV_trans hw1 hw2⟩ huZn)
            have hbd_next : vertBorder H Unext ⊆ Znext := by
              intro u hu
              obtain ⟨huUn, w, hwUn, hadj⟩ := mem_vertBorder_iff.mp hu
              have hwc' : w ∈ contam' := by
                by_contra hn; exact hwUn (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hn⟩)
              by_contra huZn
              dsimp only [contam', kpVertContamStep] at hwc'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_finRange] at hwc'
              obtain ⟨_, y, ⟨hyc, _⟩, hyw⟩ := hwc'
              obtain ⟨hw1⟩ := (walkVBool_eq_true_iff _ _ _ _).mp hyw
              have hw2 : WalkAvoidsV H (Zprev ∩ Znext) w u :=
                .step w (walkAvoidsV_snd_not_mem hw1) (hyperAdj_symm hadj)
                  (.nil u (fun h => huZn (Finset.mem_inter.mp h).2))
              exact (Finset.mem_sdiff.mp huUn).2
                (hwalk_contam y u hyc ⟨walkAvoidsV_trans hw1 hw2⟩ huZn)
            obtain ⟨tail_rec, hlast_rec, hsteps_rec⟩ := ih Znext contam' hZn_card hc'_nin hbd_next
              (fun Z hZ => hrs_card Z (List.mem_cons_of_mem _ hZ)) hfin
            let M0 := Uprev ∩ Unext
            obtain ⟨mid, hlast_mid, hsteps_mid⟩ := expandGrowStep_spec H k M0 Unext Znext
              Finset.inter_subset_right hbd_inter
              (fun x hx => by
                obtain ⟨hxUn, hxM0⟩ := Finset.mem_sdiff.mp hx
                exact hsdiff_sub (Finset.mem_sdiff.mpr ⟨hxUn, fun hxUp =>
                  hxM0 (Finset.mem_inter.mpr ⟨hxUp, hxUn⟩)⟩))
              hZn_card (finsetToList H.numV (Unext \ M0)) (nodup_finsetToList _)
              (fun v => mem_finsetToList _ v) M0 (Finset.Subset.refl _) Finset.inter_subset_right
              (fun u hu => (mem_finsetToList _ u).mpr hu)
            have hstep_drop : IsCrusadeStep H k Uprev M0 := by
              have h0 : M0 \ Uprev = ∅ := by
                ext u
                simp only [M0, Finset.mem_sdiff, Finset.mem_inter, Finset.notMem_empty, iff_false]
                rintro ⟨⟨h1, _⟩, h2⟩; exact h2 h1
              refine ⟨?_, ?_⟩
              · rw [h0, Finset.card_empty]; exact Nat.zero_le 1
              · rw [h0, Finset.union_empty]
                exact Nat.le_trans (Finset.card_le_card hbd_prev) hZp_card
            obtain ⟨hl1, hs1⟩ := chain_append H k Uprev M0 Unext [M0] mid rfl
              (fun i hi => by
                simp only [List.length_cons, List.length_nil] at hi
                obtain rfl : i = 0 := by omega
                exact hstep_drop)
              hlast_mid hsteps_mid
            obtain ⟨hl2, hs2⟩ := chain_append H k Uprev Unext Finset.univ ([M0] ++ mid) tail_rec
              hl1 hs1 hlast_rec hsteps_rec
            exact ⟨([M0] ++ mid) ++ tail_rec, hl2, hs2⟩
      obtain ⟨p0, hlast0, hsteps0⟩ := buildPrefix Z₀ hZ0
      have hc0_nin : ∀ u ∈ Finset.univ \ Z₀, u ∉ Z₀ := fun u hu => (Finset.mem_sdiff.mp hu).2
      have hU0 : Finset.univ \ (Finset.univ \ Z₀) = Z₀ := by
        ext u; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
      have hbd0 : vertBorder H (Finset.univ \ (Finset.univ \ Z₀)) ⊆ Z₀ := by
        rw [hU0]; exact vertBorder_subset
      obtain ⟨tail0, hlast_t, hsteps_t⟩ := stepInvar rest Z₀ (Finset.univ \ Z₀) hZ0 hc0_nin hbd0
        (fun Z hZ => hcard Z (List.mem_cons_of_mem _ hZ)) hk0
      rw [hU0] at hlast_t hsteps_t
      obtain ⟨hlast_all, hsteps_all⟩ := chain_append H k ∅ Z₀ Finset.univ p0 tail0
        hlast0 hsteps0 hlast_t hsteps_t
      cases hpt : p0 ++ tail0 with
      | nil =>
          rw [hpt] at hlast_all
          exact ⟨[∅], by dsimp only [IsCrusade]; exact ⟨rfl, by simpa using hlast_all⟩⟩
      | cons Y rs =>
          refine ⟨∅ :: Y :: rs, rfl, ⟨Finset.univ, ?_, rfl⟩, fun i hi => ?_⟩
          · have hl1 : (Y :: rs).getLast? = (∅ :: (p0 ++ tail0)).getLast? := by
              rw [hpt]; rfl
            rw [hl1, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), hlast_all]
          · have hi' : i + 1 < (∅ :: (p0 ++ tail0)).length := by rw [hpt]; exact hi
            have hs := hsteps_all i hi'
            simpa [hpt] using hs

private def crusadeBorderSum (H : FiniteHypergraph) (xs : List (Finset (Fin H.numV))) : Nat :=
  (xs.map fun X => (vertBorder H X).card).sum

private def crusadeCardSum (H : FiniteHypergraph) (xs : List (Finset (Fin H.numV))) : Nat :=
  (xs.map Finset.card).sum

private def crusadePot (H : FiniteHypergraph) (xs : List (Finset (Fin H.numV))) : Nat :=
  crusadeBorderSum H xs * (xs.length * H.numV + 1) + (xs.length * H.numV - crusadeCardSum H xs)

private theorem crusadeCardSum_le (H : FiniteHypergraph) :
    ∀ xs : List (Finset (Fin H.numV)), crusadeCardSum H xs ≤ xs.length * H.numV
  | [] => by simp [crusadeCardSum]
  | X :: xs => by
      unfold crusadeCardSum
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have hX : X.card ≤ H.numV := by simpa [Fintype.card_fin] using Finset.card_le_univ X
      have hxs : (xs.map Finset.card).sum ≤ xs.length * H.numV := crusadeCardSum_le H xs
      omega

private theorem map_sum_set_eq {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (idx : Nat) (hi : idx < xs.length) (y : α),
      ((xs.set idx y).map f).sum + f (xs[idx]'hi) = (xs.map f).sum + f y
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => by simp; omega
  | x :: xs, idx + 1, hi, y => by
      have hi' : idx < xs.length := Nat.lt_of_succ_lt_succ hi
      have ih := map_sum_set_eq f xs idx hi' y
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      omega

private theorem isCrusade_set_mid (H : FiniteHypergraph) (k : Nat)
    (xs : List (Finset (Fin H.numV))) (hcr : IsCrusade H k xs)
    {idx : Nat} (h1 : 1 ≤ idx) (h2 : idx + 1 < xs.length) (Y' : Finset (Fin H.numV))
    (hs1 : IsCrusadeStep H k (xs[idx - 1]'(by omega)) Y')
    (hs2 : IsCrusadeStep H k Y' (xs[idx + 1]'h2)) :
    IsCrusade H k (xs.set idx Y') := by
  have hall := isCrusade_all_steps H k xs hcr
  cases xs with
  | nil => exact False.elim hcr
  | cons X tl =>
      cases tl with
      | nil => simp at h2
      | cons Y rest =>
          obtain ⟨hX0, ⟨Z, hlast, hZ⟩, _⟩ := hcr
          have hset : (X :: Y :: rest).set idx Y' =
              X :: ((Y :: rest).set (idx - 1) Y') := by
            cases idx with | zero => omega | succ j => simp
          have hlast' : ((Y :: rest).set (idx - 1) Y').getLast? = some Z := by
            have hne1 : Y :: rest ≠ [] := List.cons_ne_nil _ _
            let yrSet := (Y :: rest).set (idx - 1) Y'
            have hne2 : yrSet ≠ [] := by
              intro h; have := congrArg List.length h; simp [yrSet] at this
            rw [List.getLast?_eq_some_getLast hne2]
            rw [List.getLast?_eq_some_getLast hne1] at hlast
            congr 1
            have hlen_yr : (Y :: rest).length = rest.length + 1 := rfl
            have hlen_s : yrSet.length = rest.length + 1 := by
              dsimp only [yrSet]; rw [List.length_set]; exact hlen_yr
            have hne_idx : idx - 1 ≠ rest.length := by
              have h2' : idx + 1 < rest.length + 2 := h2
              omega
            have hn_lt : rest.length < (Y :: rest).length := by rw [hlen_yr]; omega
            have hstep : yrSet.getD (yrSet.length - 1) ∅ = (Y :: rest).getD rest.length ∅ := by
              have hl : yrSet.length - 1 = rest.length := by rw [hlen_s]; simp
              rw [hl]
              exact getD_set_ne_l _ _ _ _ _ hne_idx
            rw [List.getLast_eq_getElem hne2, ← getD_eq_getElem_l yrSet _ ∅, hstep,
              getD_eq_getElem_l (Y :: rest) hn_lt ∅]
            have hlast_eq := List.getLast_eq_getElem hne1
            have hlen1 : (Y :: rest).length - 1 = rest.length := by rw [hlen_yr]; simp
            rw [← getD_eq_getElem_l (Y :: rest) _ ∅, hlen1,
              getD_eq_getElem_l (Y :: rest) hn_lt ∅] at hlast_eq
            rw [← hlast_eq]
            exact Option.some.inj hlast
          have hstep_all : ∀ i, i + 1 < ((X :: Y :: rest).set idx Y').length →
              IsCrusadeStep H k (((X :: Y :: rest).set idx Y').getD i ∅)
                (((X :: Y :: rest).set idx Y').getD (i + 1) ∅) := by
            intro i hi
            rw [List.length_set] at hi
            by_cases hia : i = idx
            · subst hia
              rw [getD_set_self_l _ _ _ _ (Nat.lt_of_succ_lt h2),
                getD_set_ne_l _ _ _ _ _ (by omega), getD_eq_getElem_l _ h2]
              exact hs2
            · by_cases hib : i + 1 = idx
              · have hip : i = idx - 1 := by omega
                subst hip
                rw [getD_set_ne_l _ _ _ _ _ (by omega),
                  getD_eq_getElem_l _ (by omega)]
                have h2eq : idx - 1 + 1 = idx := by omega
                rw [h2eq, getD_set_self_l _ _ _ _ (Nat.lt_of_succ_lt h2)]
                exact hs1
              · rw [getD_set_ne_l _ _ _ _ _ (Ne.symm hia),
                  getD_set_ne_l _ _ _ _ _ (Ne.symm hib),
                  getD_eq_getElem_l _ (Nat.lt_of_succ_lt hi), getD_eq_getElem_l _ hi]
                exact hall i hi
          cases hsub : (Y :: rest).set (idx - 1) Y' with
          | nil => have := congrArg List.length hsub; simp at this
          | cons Y₂ tl' =>
              rw [hset, hsub]
              refine ⟨hX0, ⟨Z, by rw [← hsub]; exact hlast', hZ⟩, fun i hi => ?_⟩
              rw [← hsub, ← hset]
              exact hstep_all i (by rwa [hset, hsub])

private theorem uncrossCrusade (H : FiniteHypergraph) (k : Nat) :
    ∀ (xs : List (Finset (Fin H.numV))), IsCrusade H k xs →
      ∃ ms : List (Finset (Fin H.numV)),
        IsCrusade H k ms ∧
        ∀ i : Nat, (hi : i + 1 < ms.length) →
          ms[i]'(Nat.lt_of_succ_lt hi) ⊆ ms[i + 1]'hi := by
  have hgen : ∀ (p : Nat) (xs : List (Finset (Fin H.numV))),
      crusadePot H xs = p → IsCrusade H k xs →
      ∃ ms : List (Finset (Fin H.numV)),
        IsCrusade H k ms ∧
        ∀ i : Nat, (hi : i + 1 < ms.length) →
          ms[i]'(Nat.lt_of_succ_lt hi) ⊆ ms[i + 1]'hi := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
        intro xs hp hcr
        have hall := isCrusade_all_steps H k xs hcr
        cases hfind : (List.range (xs.length - 1)).find? fun i =>
            !(decide (xs[i]! ⊆ xs[i + 1]!)) with
        | none =>
            refine ⟨xs, hcr, fun i hi => ?_⟩
            have hf := List.find?_eq_none.mp hfind i (List.mem_range.mpr (by omega))
            simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not,
              List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (Nat.lt_of_succ_lt hi),
              List.getElem?_eq_getElem hi, Option.getD_some] at hf
            exact hf
        | some idx =>
            have hidx_range : idx ∈ List.range (xs.length - 1) := List.mem_of_find?_eq_some hfind
            have hidx_lt : idx + 1 < xs.length := by
              have hlt := List.mem_range.mp hidx_range; omega
            have hidx_pred := List.find?_some hfind
            simp only [Bool.not_eq_true', decide_eq_false_iff_not,
              List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (Nat.lt_of_succ_lt hidx_lt),
              List.getElem?_eq_getElem hidx_lt, Option.getD_some] at hidx_pred
            let B := xs[idx]'(Nat.lt_of_succ_lt hidx_lt)
            let C := xs[idx + 1]'hidx_lt
            have hB_not_C : ¬ B ⊆ C := hidx_pred
            have hidx_pos : 1 ≤ idx := by
              by_contra hlt
              have hz : idx = 0 := by omega
              subst hz
              have hx0 : B = ∅ := by
                cases xs with
                | nil => exact False.elim hcr
                | cons X tl =>
                    cases tl with
                    | nil => simp at hidx_lt
                    | cons Y rest => exact hcr.1
              apply hB_not_C; rw [hx0]; exact Finset.empty_subset _
            have hidx_p2 : idx + 2 < xs.length := by
              by_contra hge
              have hlast_idx : idx + 1 = xs.length - 1 := by omega
              have hC_univ : C = Finset.univ := by
                cases xs with
                | nil => exact False.elim hcr
                | cons X tl =>
                    cases tl with
                    | nil => simp at hidx_lt
                    | cons Y rest =>
                        obtain ⟨_, ⟨Z, hlast, hZ⟩, _⟩ := hcr
                        have hne' : Y :: rest ≠ [] := List.cons_ne_nil _ _
                        rw [List.getLast?_eq_some_getLast hne'] at hlast
                        have hlen' : idx = rest.length := by simp at hlast_idx; omega
                        have hC_eq : C = (Y :: rest).getLast hne' := by
                          rw [List.getLast_eq_getElem hne']
                          have hsub_len : (Y :: rest).length - 1 = rest.length := by simp
                          simp only [C, List.getElem_cons_succ, hlen', hsub_len]
                        exact hC_eq.trans ((Option.some.inj hlast).trans hZ)
              apply hB_not_C; rw [hC_univ]; exact Finset.subset_univ _
            have hsubmod := vertBorder_union_add_inter_le H B C
            have hs_BC := hall idx hidx_lt
            have hs_CD := hall (idx + 1) hidx_p2
            by_cases hbr1 : (vertBorder H (B ∪ C)).card ≤ (vertBorder H C).card
            · let xs' := xs.set (idx + 1) (B ∪ C)
              have hs_B_BuC : IsCrusadeStep H k B (B ∪ C) := by
                have hsd : (B ∪ C) \ B = C \ B := by ext u; simp; tauto
                refine ⟨by rw [hsd]; exact hs_BC.1, by rw [hsd]; exact hs_BC.2⟩
              have hs_BuC_D : IsCrusadeStep H k (B ∪ C) (xs[idx + 2]'hidx_p2) := by
                let D := xs[idx + 2]'hidx_p2
                have hsd : D \ (B ∪ C) ⊆ D \ C := fun u hu => by
                  obtain ⟨huD, huBC⟩ := Finset.mem_sdiff.mp hu
                  exact Finset.mem_sdiff.mpr ⟨huD, fun h => huBC (Finset.mem_union_right B h)⟩
                refine ⟨Nat.le_trans (Finset.card_le_card hsd) hs_CD.1, ?_⟩
                rw [card_vertBorder_union_sdiff]
                have hcd := hs_CD.2
                rw [card_vertBorder_union_sdiff] at hcd
                exact Nat.le_trans (Nat.add_le_add hbr1 (Finset.card_le_card hsd)) hcd
              have hcr' := isCrusade_set_mid H k xs hcr (by omega) hidx_p2 (B ∪ C) hs_B_BuC hs_BuC_D
              have hlt_card : C.card < (B ∪ C).card := by
                obtain ⟨u, huB, huC⟩ : ∃ u ∈ B, u ∉ C := by
                  by_contra hn; apply hB_not_C; intro u hu; by_contra hnc; exact hn ⟨u, hu, hnc⟩
                exact Finset.card_lt_card ⟨Finset.subset_union_right, fun hs =>
                  huC (hs (Finset.mem_union_left C huB))⟩
              have hbd_sum := map_sum_set_eq (fun X => (vertBorder H X).card) xs (idx + 1) hidx_lt (B ∪ C)
              have hcd_sum := map_sum_set_eq Finset.card xs (idx + 1) hidx_lt (B ∪ C)
              have hle_bd : crusadeBorderSum H xs' ≤ crusadeBorderSum H xs := by
                change ((xs.set (idx + 1) (B ∪ C)).map fun X => (vertBorder H X).card).sum ≤
                    (xs.map fun X => (vertBorder H X).card).sum
                have hC_eq : xs[idx + 1]'hidx_lt = C := rfl
                rw [hC_eq] at hbd_sum
                omega
              have hgt_cd : crusadeCardSum H xs < crusadeCardSum H xs' := by
                change (xs.map Finset.card).sum < ((xs.set (idx + 1) (B ∪ C)).map Finset.card).sum
                have hC_eq : xs[idx + 1]'hidx_lt = C := rfl
                rw [hC_eq] at hcd_sum
                omega
              have hcs_le := crusadeCardSum_le H xs'
              have hcs_le0 := crusadeCardSum_le H xs
              have hlen_eq : xs'.length = xs.length := List.length_set
              have hpot_lt : crusadePot H xs' < p := by
                rw [← hp]
                dsimp only [crusadePot]
                rw [hlen_eq]
                have hmul : crusadeBorderSum H xs' * (xs.length * H.numV + 1) ≤
                    crusadeBorderSum H xs * (xs.length * H.numV + 1) :=
                  Nat.mul_le_mul_right _ hle_bd
                rw [hlen_eq] at hcs_le
                omega
              exact ih (crusadePot H xs') hpot_lt xs' rfl hcr'
            · have hbr2 : (vertBorder H (B ∩ C)).card < (vertBorder H B).card := by omega
              let xs' := xs.set idx (B ∩ C)
              have hs_A_BnC : IsCrusadeStep H k (xs[idx - 1]'(by omega)) (B ∩ C) := by
                let A := xs[idx - 1]'(by omega)
                have hs_AB := hall (idx - 1) (by omega)
                have hidx_eq : idx - 1 + 1 = idx := by omega
                have hB_eq : xs[idx - 1 + 1]'(by omega) = B := by
                  congr 1
                have hs_AB' : IsCrusadeStep H k A B := by
                  simpa [hidx_eq] using hs_AB
                have hsd : (B ∩ C) \ A ⊆ B \ A := fun u hu => by
                  obtain ⟨huBC, huA⟩ := Finset.mem_sdiff.mp hu
                  exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp huBC).1, huA⟩
                refine ⟨Nat.le_trans (Finset.card_le_card hsd) hs_AB'.1, ?_⟩
                rw [card_vertBorder_union_sdiff]
                have hab := hs_AB'.2
                rw [card_vertBorder_union_sdiff] at hab
                exact Nat.le_trans (Nat.add_le_add_left (Finset.card_le_card hsd) _) hab
              have hs_BnC_C : IsCrusadeStep H k (B ∩ C) C := by
                have hsd : C \ (B ∩ C) = C \ B := by
                  ext u; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
                refine ⟨by rw [hsd]; exact hs_BC.1, ?_⟩
                rw [hsd]
                have hdisj1 : Disjoint (vertBorder H (B ∩ C)) (C \ B) :=
                  Finset.disjoint_iff_ne.mpr fun u hu v hv heq => by
                    subst heq
                    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mp (vertBorder_subset hu)).1
                rw [Finset.card_union_of_disjoint hdisj1]
                have hs_BC' : IsCrusadeStep H k B C := hs_BC
                have hbc := hs_BC'.2
                rw [card_vertBorder_union_sdiff] at hbc
                omega
              have hcr' := isCrusade_set_mid H k xs hcr hidx_pos hidx_lt (B ∩ C) hs_A_BnC hs_BnC_C
              have hbd_sum := map_sum_set_eq (fun X => (vertBorder H X).card) xs idx
                (Nat.lt_of_succ_lt hidx_lt) (B ∩ C)
              have hlt_bd : crusadeBorderSum H xs' < crusadeBorderSum H xs := by
                change ((xs.set idx (B ∩ C)).map fun X => (vertBorder H X).card).sum <
                    (xs.map fun X => (vertBorder H X).card).sum
                have hB_eq : xs[idx]'(Nat.lt_of_succ_lt hidx_lt) = B := rfl
                rw [hB_eq] at hbd_sum
                omega
              have hcs_le1 := crusadeCardSum_le H xs
              have hcs_le2 := crusadeCardSum_le H xs'
              have hlen_eq : xs'.length = xs.length := List.length_set
              have hpot_lt : crusadePot H xs' < p := by
                rw [← hp]
                dsimp only [crusadePot]
                rw [hlen_eq]
                have hbd_succ : crusadeBorderSum H xs' + 1 ≤ crusadeBorderSum H xs := hlt_bd
                have hmul : (crusadeBorderSum H xs' + 1) * (xs.length * H.numV + 1) ≤
                    crusadeBorderSum H xs * (xs.length * H.numV + 1) :=
                  Nat.mul_le_mul_right _ hbd_succ
                rw [Nat.add_mul, Nat.one_mul] at hmul
                omega
              exact ih (crusadePot H xs') hpot_lt xs' rfl hcr'
  exact fun xs hcr => hgen (crusadePot H xs) xs rfl hcr

private theorem notInLaterSets_of_forall {n : Nat} (v : Fin n) :
    ∀ rs : List (Finset (Fin n)), (∀ B ∈ rs, v ∉ B) → NotInLaterSets v rs
  | [], _ => trivial
  | B :: rs, h =>
      ⟨h B List.mem_cons_self,
       notInLaterSets_of_forall v rs fun C hC => h C (List.mem_cons_of_mem _ hC)⟩

private theorem isForgetOnceSeq_of_interval {n : Nat} :
    ∀ bags : List (Finset (Fin n)),
      (∀ i j l : Nat, (hij : i ≤ j) → (hjl : j ≤ l) → (hl : l < bags.length) →
        bags[i]'(Nat.lt_of_le_of_lt (Nat.le_trans hij hjl) hl) ∩ bags[l]'hl ⊆
          bags[j]'(Nat.lt_of_le_of_lt hjl hl)) →
      IsForgetOnceSeq bags
  | [], _ => trivial
  | [_], _ => trivial
  | B₀ :: B₁ :: rest, h => by
      refine ⟨fun v hv0 hv1 => ?_, isForgetOnceSeq_of_interval (B₁ :: rest) fun i j l hij hjl hl => ?_⟩
      · apply notInLaterSets_of_forall
        intro B hB hvB
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hB
        have hl : k + 2 < (B₀ :: B₁ :: rest).length := by
          simp only [List.length_cons] at hk ⊢; omega
        have hsub := h 0 1 (k + 2) (by omega) (by omega) hl
        exact hv1 (hsub (Finset.mem_inter.mpr ⟨hv0, hvB⟩))
      · have hl' : l + 1 < (B₀ :: B₁ :: rest).length := by
          simp only [List.length_cons] at hl ⊢; omega
        exact h (i + 1) (j + 1) (l + 1) (Nat.succ_le_succ hij) (Nat.succ_le_succ hjl) hl'

private theorem monoCrusade_to_pathDecomp (H : FiniteHypergraph) (k : Nat)
    (xs : List (Finset (Fin H.numV))) (hcr : IsCrusade H k xs)
    (hmono : ∀ i : Nat, (hi : i + 1 < xs.length) →
      xs[i]'(Nat.lt_of_succ_lt hi) ⊆ xs[i + 1]'hi) :
    ∃ pd : PathDecomp H, pd.maxBagCard ≤ k := by
  have hall := isCrusade_all_steps H k xs hcr
  have hmono_le : ∀ i j : Nat, (hi : i < xs.length) → (hj : j < xs.length) → i ≤ j →
      xs[i]'hi ⊆ xs[j]'hj := by
    intro i j hi hj hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
    induction d generalizing i with
    | zero =>
        obtain rfl : i = j := by omega
        exact Finset.Subset.refl _
    | succ d ih =>
        have hi1 : i + 1 < xs.length := by omega
        exact Finset.Subset.trans (hmono i hi1) (ih (i + 1) hi1 (by omega) (by omega))
  have hlen_pos : 0 < xs.length := by
    cases xs with | nil => exact False.elim hcr | cons _ _ => simp
  have hx0 : xs[0]'hlen_pos = ∅ := by
    cases xs with
    | nil => exact False.elim hcr
    | cons X tl => cases tl with | nil => exact hcr.1 | cons _ _ => exact hcr.1
  have hlast_univ : ∃ Z, xs.getLast? = some Z ∧ Z = Finset.univ := by
    cases xs with
    | nil => exact False.elim hcr
    | cons X tl =>
        cases tl with
        | nil => exact ⟨X, rfl, hcr.2⟩
        | cons Y rest =>
            obtain ⟨_, ⟨Z, hlast, hZ⟩, _⟩ := hcr
            refine ⟨Z, ?_, hZ⟩
            simpa [List.getLast?_eq_some_getLast] using hlast
  have hxlast : xs[xs.length - 1]'(Nat.sub_lt hlen_pos Nat.one_pos) = Finset.univ := by
    obtain ⟨Z, hlast, hZ⟩ := hlast_univ
    have hne : xs ≠ [] := List.ne_nil_of_length_pos hlen_pos
    rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem hne] at hlast
    exact (Option.some.inj hlast).trans hZ
  cases hlen1 : xs.length - 1 with
  | zero =>
      have hx0_u : Finset.univ = (∅ : Finset (Fin H.numV)) := by
        have hidx0 : xs.length - 1 = 0 := hlen1
        have h0 : xs[0]'hlen_pos = Finset.univ := by simpa [hidx0] using hxlast
        exact h0.symm.trans hx0
      have hn0 : H.numV = 0 := by
        by_contra hp
        have h0 : 0 < H.numV := Nat.pos_of_ne_zero hp
        have hm : (⟨0, h0⟩ : Fin H.numV) ∈ (∅ : Finset (Fin H.numV)) :=
          hx0_u ▸ Finset.mem_univ _
        exact Finset.notMem_empty _ hm
      refine ⟨{
        bags := [∅]
        nonempty := List.cons_ne_nil _ _
        vert_covered := fun v => absurd v.isLt (by omega)
        edge_covered := fun _ => ⟨∅, List.mem_singleton.mpr rfl, fun v _ => absurd v.isLt (by omega)⟩
        forget_once := trivial }, ?_⟩
      simp [PathDecomp.maxBagCard]
  | succ m =>
      have hxs_len : xs.length = m + 2 := by omega
      let bagAt : Nat → Finset (Fin H.numV) := fun i =>
        vertBorder H (xs.getD i ∅) ∪ (xs.getD (i + 1) ∅ \ xs.getD i ∅)
      let bags : List (Finset (Fin H.numV)) := (List.range (m + 1)).map bagAt
      have hbags_ne : bags ≠ [] := by
        dsimp only [bags]; rw [List.range_succ, List.map_append]
        exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      have hgetD_eq : ∀ i, (hi : i < xs.length) → xs.getD i ∅ = xs[i]'hi := fun i hi => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      have hbagAt_eq : ∀ i (hi : i < m + 1),
          bagAt i = vertBorder H (xs[i]'(by omega)) ∪ (xs[i + 1]'(by omega) \ xs[i]'(by omega)) :=
        fun i hi => by simp only [bagAt, hgetD_eq i (by omega), hgetD_eq (i + 1) (by omega)]
      have hbag_sub : ∀ i (hi : i < m + 1), bagAt i ⊆ xs[i + 1]'(by omega) := fun i hi => by
        rw [hbagAt_eq i hi]
        intro u hu
        rcases Finset.mem_union.mp hu with hbd | hsd
        · exact hmono i (by omega) (vertBorder_subset hbd)
        · exact (Finset.mem_sdiff.mp hsd).1
      have hcov_v : ∀ v : Fin H.numV, ∃ B ∈ bags, v ∈ B := by
        intro v
        let p : Nat → Bool := fun i => decide (v ∈ xs.getD (i + 1) ∅)
        have hex : ∃ i, i < m + 1 ∧ p i = true := by
          refine ⟨m, Nat.lt_succ_self m, decide_eq_true ?_⟩
          rw [hgetD_eq (m + 1) (by omega)]
          have hlast' : xs[m + 1]'(by omega) = Finset.univ := by
            have heq : m + 1 = xs.length - 1 := by omega
            simpa [heq] using hxlast
          rw [hlast']; exact Finset.mem_univ v
        obtain ⟨i, hi_lt, hi_true, hi_min⟩ := firstRangePred_exists p (m + 1) hex
        have hv_succ : v ∈ xs[i + 1]'(by omega) := by
          have h := of_decide_eq_true hi_true
          rwa [hgetD_eq (i + 1) (by omega)] at h
        have hv_nin : v ∉ xs[i]'(by omega) := by
          cases i with
          | zero => rw [hx0]; exact Finset.notMem_empty v
          | succ j =>
              have hj := hi_min j (Nat.lt_succ_self j)
              simp only [p, decide_eq_false_iff_not] at hj
              rwa [hgetD_eq (j + 1) (by omega)] at hj
        refine ⟨bagAt i, List.mem_map.mpr ⟨i, List.mem_range.mpr hi_lt, rfl⟩, ?_⟩
        rw [hbagAt_eq i hi_lt]
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv_succ, hv_nin⟩)
      have hcov_e : ∀ e : Fin H.numE, ∃ B ∈ bags, ∀ v : Fin H.numV, H.inc e v = true → v ∈ B := by
        intro e
        by_cases hnone : ∀ v : Fin H.numV, H.inc e v = false
        · refine ⟨bagAt 0, List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ m), rfl⟩,
            fun v hv => by rw [hnone v] at hv; cases hv⟩
        · have hex_v : ∃ v : Fin H.numV, H.inc e v = true := by
            by_contra hn; apply hnone; intro v; cases hb : H.inc e v <;> simp_all
          let p : Nat → Bool := fun i =>
            decide (∀ v : Fin H.numV, H.inc e v = true → v ∈ xs.getD (i + 1) ∅)
          have hex : ∃ i, i < m + 1 ∧ p i = true := by
            refine ⟨m, Nat.lt_succ_self m, decide_eq_true fun v _ => ?_⟩
            rw [hgetD_eq (m + 1) (by omega)]
            have hlast' : xs[m + 1]'(by omega) = Finset.univ := by
              have heq : m + 1 = xs.length - 1 := by omega
              simpa [heq] using hxlast
            rw [hlast']; exact Finset.mem_univ v
          obtain ⟨i, hi_lt, hi_true, hi_min⟩ := firstRangePred_exists p (m + 1) hex
          have hcov_succ : ∀ v : Fin H.numV, H.inc e v = true → v ∈ xs[i + 1]'(by omega) := by
            have h := of_decide_eq_true hi_true
            intro v hv; have h' := h v hv; rwa [hgetD_eq (i + 1) (by omega)] at h'
          have hmiss : ∃ v_last : Fin H.numV,
              H.inc e v_last = true ∧ v_last ∉ xs[i]'(by omega) := by
            cases i with
            | zero =>
                obtain ⟨v₀, hv₀⟩ := hex_v
                exact ⟨v₀, hv₀, by rw [hx0]; exact Finset.notMem_empty v₀⟩
            | succ j =>
                have hj := hi_min j (Nat.lt_succ_self j)
                simp only [p, decide_eq_false_iff_not] at hj
                by_contra hn; apply hj; intro v hv
                rw [hgetD_eq (j + 1) (by omega)]; by_contra hnv; exact hn ⟨v, hv, hnv⟩
          obtain ⟨v_last, hv_inc, hv_nin⟩ := hmiss
          have hv_diff : v_last ∈ xs[i + 1]'(by omega) \ xs[i]'(by omega) :=
            Finset.mem_sdiff.mpr ⟨hcov_succ v_last hv_inc, hv_nin⟩
          have hstep_i := hall i (by omega)
          refine ⟨bagAt i, List.mem_map.mpr ⟨i, List.mem_range.mpr hi_lt, rfl⟩, fun u hu => ?_⟩
          rw [hbagAt_eq i hi_lt]
          by_cases hueq : u = v_last
          · subst hueq; exact Finset.mem_union_right _ hv_diff
          · have hu_in : u ∈ xs[i]'(by omega) := by
              by_contra hu_nin
              have hu_diff : u ∈ xs[i + 1]'(by omega) \ xs[i]'(by omega) :=
                Finset.mem_sdiff.mpr ⟨hcov_succ u hu, hu_nin⟩
              have hpair_sub : ({u, v_last} : Finset (Fin H.numV)) ⊆
                  xs[i + 1]'(by omega) \ xs[i]'(by omega) := by
                intro z hz
                rcases Finset.mem_insert.mp hz with rfl | hz'
                · exact hu_diff
                · obtain rfl := Finset.mem_singleton.mp hz'; exact hv_diff
              have hc2 := Finset.card_le_card hpair_sub
              rw [Finset.card_pair hueq] at hc2
              have := hstep_i.1; omega
            exact Finset.mem_union_left _ (mem_vertBorder_iff.mpr
              ⟨hu_in, v_last, hv_nin, ⟨hueq, e, hu, hv_inc⟩⟩)
      have hfo : IsForgetOnceSeq bags := by
        apply isForgetOnceSeq_of_interval
        intro i j l hij hjl hl
        have hbags_len : bags.length = m + 1 := by simp [bags]
        have hl' : l < m + 1 := by rwa [hbags_len] at hl
        have hgi : bags[i]'(by omega) = bagAt i := by
          dsimp only [bags]; rw [List.getElem_map, List.getElem_range]
        have hgj : bags[j]'(by omega) = bagAt j := by
          dsimp only [bags]; rw [List.getElem_map, List.getElem_range]
        have hgl : bags[l]'hl = bagAt l := by
          dsimp only [bags]; rw [List.getElem_map, List.getElem_range]
        rw [hgi, hgj, hgl]
        intro v hv
        rcases Finset.mem_inter.mp hv with ⟨hvi, hvl⟩
        by_cases hij_eq : i = j
        · subst hij_eq; exact hvi
        · by_cases hjl_eq : j = l
          · subst hjl_eq; exact hvl
          · have hv_xj : v ∈ xs[j]'(by omega) :=
              hmono_le (i + 1) j (by omega) (by omega) (by omega) (hbag_sub i (by omega) hvi)
            have hv_xl : v ∈ xs[l]'(by omega) :=
              hmono_le j l (by omega) (by omega) hjl hv_xj
            rw [hbagAt_eq l hl'] at hvl
            rw [hbagAt_eq j (by omega)]
            have hv_bdl : v ∈ vertBorder H (xs[l]'(by omega)) := by
              rcases Finset.mem_union.mp hvl with h | h
              · exact h
              · exact absurd hv_xl (Finset.mem_sdiff.mp h).2
            obtain ⟨_, w, hwl, hadj⟩ := mem_vertBorder_iff.mp hv_bdl
            have hwj : w ∉ xs[j]'(by omega) := fun hm =>
              hwl (hmono_le j l (by omega) (by omega) hjl hm)
            exact Finset.mem_union_left _ (mem_vertBorder_iff.mpr ⟨hv_xj, w, hwj, hadj⟩)
      let pd : PathDecomp H :=
        { bags := bags
          nonempty := hbags_ne
          vert_covered := hcov_v
          edge_covered := hcov_e
          forget_once := hfo }
      refine ⟨pd, pd.maxBagCard_le_of_all fun B hB => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hB
      have hi' : i < m + 1 := List.mem_range.mp hi
      rw [hbagAt_eq i hi']
      exact (hall i (by omega)).2

/-- **Inline Bienstock–Seymour Theorem (`[GTT18-0BB]`):**
Any invisible vertex Cops-Robber strategy `CopsWinInvisVertexGame H k` gives a `PathDecomp H`
with `maxBagCard ≤ k` (width `≤ k - 1`), closing `pw(H) + 1 = kp(H) = ivc(H)` inline. -/
theorem copsWinInvisVertexGame_implies_pathDecomp (H : FiniteHypergraph) (k : Nat)
    (hwin : CopsWinInvisVertexGame H k) :
    ∃ pd : PathDecomp H, pd.maxBagCard ≤ k ∧ pd.width ≤ k - 1 := by
  have hkp := (kpNodeSearch_iff_copsWinInvisVertexGame H k).mpr hwin
  obtain ⟨xs, hcr⟩ := kpContam_to_crusade H k hkp
  obtain ⟨ms, hcr_m, hmono⟩ := uncrossCrusade H k xs hcr
  obtain ⟨pd, hmax⟩ := monoCrusade_to_pathDecomp H k ms hcr_m hmono
  exact ⟨pd, hmax, by dsimp only [PathDecomp.width]; omega⟩

/-- Converse of Bienstock–Seymour (`ivc ≤ pw + 1`, and for `1 ≤ H.numV`, `maxBagCard = width + 1`):
any `PathDecomp H` with `maxBagCard ≤ k` defeats every invisible Robber trajectory (`ivc(H) ≤ k`). -/
theorem pathDecomp_implies_copsWinInvisVertexGame (H : FiniteHypergraph) (k : Nat)
    (pd : PathDecomp H) (hmax : pd.maxBagCard ≤ k) :
    CopsWinInvisVertexGame H k := by
  refine ⟨pd.bags, pd.nonempty, fun B hB => Nat.le_trans (pd.card_le_maxBagCard hB) hmax, ?_⟩
  have haux : ∀ (seq : List (Finset (Fin H.numV))) (cleared : Finset (Fin H.numV)),
      IsForgetOnceSeq seq →
      (∀ x y : Fin H.numV, HyperAdj H x y → x ∈ cleared →
        y ∈ cleared ∨ ∃ S₀ rest, seq = S₀ :: rest ∧ y ∈ S₀) →
      (∀ u v : Fin H.numV, HyperAdj H u v → u ∉ cleared → v ∉ cleared →
        ∃ B ∈ seq, u ∈ B ∧ v ∈ B) →
      (∀ v : Fin H.numV, v ∈ cleared ∨ ∃ B ∈ seq, v ∈ B) →
      ∀ (S₀ : Finset (Fin H.numV)) (rest : List (Finset (Fin H.numV))), seq = S₀ :: rest →
      ∀ (r₀ : Fin H.numV), r₀ ∉ cleared → r₀ ∉ S₀ →
      ¬ InvisVertexRobberSurvivesFrom H S₀ r₀ rest := by
    intro seq
    induction seq with
    | nil => intro _ _ _ _ _ _ _ heq; cases heq
    | cons S₀ tl ih =>
        intro cleared hfo hclosed hadj hcov A₀ rest heq r₀ hr0_cl hr0_S0 hsurv
        cases heq
        cases tl with
        | nil =>
            rcases hcov r₀ with hcl | ⟨B, hB, hrB⟩
            · exact hr0_cl hcl
            · rw [List.mem_singleton.mp hB] at hrB; exact hr0_S0 hrB
        | cons S₁ rest' =>
            obtain ⟨r₁, ⟨hw⟩, hr1_nin, hrest_surv⟩ := hsurv
            have hlat := hfo.1
            have hstay_walk : ∀ {a b : Fin H.numV}, WalkAvoidsV H (S₀ ∩ S₁) a b →
                a ∉ cleared → a ∉ S₀ → b ∉ cleared ∧ b ∉ S₀ := by
              intro a b hwk
              induction hwk with
              | nil x _ => exact fun h1 h2 => ⟨h1, h2⟩
              | @step u _ m v h_uv hrest_w ihw =>
                  intro hu_cl hu_S0
                  have hmnin : m ∉ S₀ ∩ S₁ := walkAvoidsV_fst_not_mem hrest_w
                  have hm_cl : m ∉ cleared := fun hm_in => by
                    rcases hclosed m u (hyperAdj_symm h_uv) hm_in with huc | ⟨A', r', heq', huA'⟩
                    · exact hu_cl huc
                    · cases heq'; exact hu_S0 huA'
                  have hm_S0 : m ∉ S₀ := fun hmS0 => by
                    obtain ⟨B, hB, huB, hmB⟩ := hadj u m h_uv hu_cl hm_cl
                    have hB_tail : B ∈ S₁ :: rest' :=
                      (List.mem_cons.mp hB).resolve_left fun h => hu_S0 (h ▸ huB)
                    rcases List.mem_cons.mp hB_tail with rfl | hB_rest
                    · exact hmnin (Finset.mem_inter.mpr ⟨hmS0, hmB⟩)
                    · by_cases hmS1 : m ∈ S₁
                      · exact hmnin (Finset.mem_inter.mpr ⟨hmS0, hmS1⟩)
                      · exact not_mem_of_notInLaterSets (hlat m hmS0 hmS1) B hB_rest hmB
                  exact ihw hm_cl hm_S0
            have hr1_out := hstay_walk hw hr0_cl hr0_S0
            let cleared' := cleared ∪ (S₀ \ S₁)
            refine ih cleared' hfo.2 ?_ ?_ ?_ S₁ rest' rfl r₁
              (fun h => (Finset.mem_union.mp h).elim hr1_out.1 fun h' =>
                hr1_out.2 (Finset.mem_sdiff.mp h').1) hr1_nin hrest_surv
            · intro x y hxy hx
              rcases Finset.mem_union.mp hx with hx_cl | hx_sd
              · rcases hclosed x y hxy hx_cl with hy_cl | ⟨A', r', heq', hyA'⟩
                · exact Or.inl (Finset.mem_union_left _ hy_cl)
                · cases heq'
                  by_cases hy1 : y ∈ S₁
                  · exact Or.inr ⟨S₁, rest', rfl, hy1⟩
                  · exact Or.inl (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyA', hy1⟩))
              · obtain ⟨hx0, hx1⟩ := Finset.mem_sdiff.mp hx_sd
                by_cases hx_cl : x ∈ cleared
                · rcases hclosed x y hxy hx_cl with hy_cl | ⟨A', r', heq', hyA'⟩
                  · exact Or.inl (Finset.mem_union_left _ hy_cl)
                  · cases heq'
                    by_cases hy1 : y ∈ S₁
                    · exact Or.inr ⟨S₁, rest', rfl, hy1⟩
                    · exact Or.inl (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyA', hy1⟩))
                · by_cases hy_cl : y ∈ cleared
                  · exact Or.inl (Finset.mem_union_left _ hy_cl)
                  · obtain ⟨B, hB, hxB, hyB⟩ := hadj x y hxy hx_cl hy_cl
                    rcases List.mem_cons.mp hB with rfl | hB_tail
                    · by_cases hy1 : y ∈ S₁
                      · exact Or.inr ⟨S₁, rest', rfl, hy1⟩
                      · exact Or.inl (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyB, hy1⟩))
                    · rcases List.mem_cons.mp hB_tail with rfl | hB_r
                      · exact absurd hxB hx1
                      · exact absurd hxB (not_mem_of_notInLaterSets (hlat x hx0 hx1) B hB_r)
            · intro u v huv hu_cl' hv_cl'
              have hu_cl : u ∉ cleared := fun h => hu_cl' (Finset.mem_union_left _ h)
              have hv_cl : v ∉ cleared := fun h => hv_cl' (Finset.mem_union_left _ h)
              obtain ⟨B, hB, huB, hvB⟩ := hadj u v huv hu_cl hv_cl
              rcases List.mem_cons.mp hB with rfl | hB_t
              · have hu1 : u ∈ S₁ := by
                  by_contra hn; exact hu_cl' (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨huB, hn⟩))
                have hv1 : v ∈ S₁ := by
                  by_contra hn; exact hv_cl' (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvB, hn⟩))
                exact ⟨S₁, List.mem_cons_self, hu1, hv1⟩
              · exact ⟨B, hB_t, huB, hvB⟩
            · intro v
              rcases hcov v with hcl | ⟨B, hB, hvB⟩
              · exact Or.inl (Finset.mem_union_left _ hcl)
              · rcases List.mem_cons.mp hB with rfl | hB_t
                · by_cases hv1 : v ∈ S₁
                  · exact Or.inr ⟨S₁, List.mem_cons_self, hv1⟩
                  · exact Or.inl (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvB, hv1⟩))
                · exact Or.inr ⟨B, hB_t, hvB⟩
  intro hsurv
  cases hbags : pd.bags with
  | nil => exact absurd hbags pd.nonempty
  | cons B₀ rest =>
      rw [hbags] at hsurv
      dsimp only [InvisVertexRobberSurvivesSeq] at hsurv
      obtain ⟨r₀, hr0, hfrom⟩ := hsurv
      have hfo := hbags ▸ pd.forget_once
      have hadj : ∀ u v : Fin H.numV, HyperAdj H u v →
          u ∉ (∅ : Finset (Fin H.numV)) → v ∉ (∅ : Finset (Fin H.numV)) →
          ∃ B ∈ B₀ :: rest, u ∈ B ∧ v ∈ B := fun u v ⟨_, e, hu, hv⟩ _ _ => by
        obtain ⟨B, hB, hcov⟩ := pd.edge_covered e
        rw [hbags] at hB
        exact ⟨B, hB, hcov u hu, hcov v hv⟩
      have hcov : ∀ v : Fin H.numV, v ∈ (∅ : Finset (Fin H.numV)) ∨ ∃ B ∈ B₀ :: rest, v ∈ B :=
        fun v => Or.inr (by obtain ⟨B, hB, hvB⟩ := pd.vert_covered v; rw [hbags] at hB; exact ⟨B, hB, hvB⟩)
      exact haux (B₀ :: rest) ∅ hfo (fun _ _ _ h => nomatch h) hadj hcov B₀ rest rfl r₀
        (Finset.notMem_empty _) hr0 hfrom

/-- **Inline Bienstock–Seymour Equivalence (`[GTT18-0BB]`, `ivc = kp = pw + 1`):**
When `1 ≤ H.numV` and `1 ≤ k`, `CopsWinInvisVertexGame H k ↔ KPNodeSearch H k ↔ HasPathWidth H (k - 1)`. -/
theorem copsWinInvisVertexGame_iff_hasPathWidth (H : FiniteHypergraph) (k : Nat)
    (hV : 1 ≤ H.numV) (hk : 1 ≤ k) :
    CopsWinInvisVertexGame H k ↔ HasPathWidth H (k - 1) := by
  constructor
  · intro hwin
    obtain ⟨pd, _, hw⟩ := copsWinInvisVertexGame_implies_pathDecomp H k hwin
    exact ⟨pd, hw⟩
  · rintro ⟨pd, hw⟩
    have hpos : 1 ≤ pd.maxBagCard := by
      obtain ⟨B, hB, hvB⟩ := pd.vert_covered ⟨0, hV⟩
      exact Nat.le_trans (Finset.card_pos.mpr ⟨_, hvB⟩) (pd.card_le_maxBagCard hB)
    have hmax : pd.maxBagCard ≤ k := by
      dsimp only [PathDecomp.width] at hw; omega
    exact pathDecomp_implies_copsWinInvisVertexGame H k pd hmax

/-- Hypergraph encoding of a `PatternGraph` (`MonotoneHomomorphismHierarchyCore`). -/
def patternGraphToHypergraph (G : PatternGraph) : FiniteHypergraph where
  numV := G.numV
  numE := G.edges.length
  inc e v :=
    let pr := G.edges[e]
    decide (pr.1 = v.val) || decide (pr.2 = v.val)

private def mkBCCPathTree {α : Type} : List (Finset α) → RootedBagTree α
  | [] => .node ∅ []
  | [B] => .node B []
  | B :: bs => .node B [mkBCCPathTree bs]

private theorem mkBCCPathTree_mem_cone {α : Type} [DecidableEq α] :
    ∀ (xs : List (Finset α)) (v : α), v ∈ (mkBCCPathTree xs).cone ↔ ∃ B ∈ xs, v ∈ B
  | [], v => by
      dsimp only [mkBCCPathTree, RootedBagTree.cone, RootedBagTree.listCone]
      simp
  | x :: xs, v => by
      cases xs with
      | nil =>
          dsimp only [mkBCCPathTree, RootedBagTree.cone, RootedBagTree.listCone]
          simp
      | cons y ys =>
          simp only [mkBCCPathTree, RootedBagTree.cone, Finset.mem_union,
            RootedBagTree.mem_listCone_iff, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left]
          constructor
          · rintro (hx | hrec)
            · exact ⟨x, Or.inl rfl, hx⟩
            · obtain ⟨B, hB, hvB⟩ := (mkBCCPathTree_mem_cone (y :: ys) v).mp hrec
              exact ⟨B, Or.inr (List.mem_cons.mp hB), hvB⟩
          · rintro ⟨B, hB, hvB⟩
            rcases hB with rfl | hB_tail
            · exact Or.inl hvB
            · exact Or.inr ((mkBCCPathTree_mem_cone (y :: ys) v).mpr
                ⟨B, List.mem_cons.mpr hB_tail, hvB⟩)

private theorem mkBCCPathTree_coversPair {α : Type} [DecidableEq α] :
    ∀ (xs : List (Finset α)) (u v : α), (∃ B ∈ xs, u ∈ B ∧ v ∈ B) →
      (mkBCCPathTree xs).CoversPair u v
  | [], _, _, ⟨_, hB, _⟩ => nomatch hB
  | x :: xs, u, v, ⟨B, hB, hu, hv⟩ => by
      cases xs with
      | nil => obtain rfl := List.mem_singleton.mp hB; exact Or.inl ⟨hu, hv⟩
      | cons y ys =>
          rcases List.mem_cons.mp hB with rfl | hrest
          · exact Or.inl ⟨hu, hv⟩
          · refine Or.inr ?_
            rw [RootedBagTree.listCoversPair_iff]
            exact ⟨mkBCCPathTree (y :: ys), List.mem_cons_self,
              mkBCCPathTree_coversPair (y :: ys) u v ⟨B, hrest, hu, hv⟩⟩

private theorem mkBCCPathTree_isConnectedFor (numV : Nat) :
    ∀ (xs : List (Finset (Fin numV))) (v : Fin numV),
      IsForgetOnceSeq xs → (mkBCCPathTree xs).IsConnectedFor v
  | [], v, _ => by
      simp [mkBCCPathTree, RootedBagTree.IsConnectedFor, RootedBagTree.ListIsConnectedFor]
  | x :: xs, v, hfo => by
      cases xs with
      | nil =>
          simp [mkBCCPathTree, RootedBagTree.IsConnectedFor, RootedBagTree.ListIsConnectedFor]
      | cons y ys =>
          obtain ⟨hlat, hfo'⟩ := hfo
          dsimp only [mkBCCPathTree, RootedBagTree.IsConnectedFor]
          refine ⟨?_, ?_, ?_⟩
          · rw [RootedBagTree.listIsConnectedFor_iff]
            intro c hc
            obtain rfl := List.mem_singleton.mp hc
            exact mkBCCPathTree_isConnectedFor numV (y :: ys) v hfo'
          · intro c hc hvx hhc
            obtain rfl := List.mem_singleton.mp hc
            obtain ⟨B, hB, hvB⟩ := (mkBCCPathTree_mem_cone (y :: ys) v).mp hhc
            rcases List.mem_cons.mp hB with rfl | hys
            · cases ys <;> exact hvB
            · by_cases hvy : v ∈ y
              · cases ys with | nil => cases hys | cons _ _ => exact hvy
              · exact absurd hvB (not_mem_of_notInLaterSets (hlat v hvx hvy) B hys)
          · intro c1 c2 hc1 hc2 hne
            simp only [List.length_singleton] at hc1 hc2
            omega

private theorem mkBCCPathTree_isPath {α : Type} [DecidableEq α] :
    ∀ (xs : List (Finset α)), (mkBCCPathTree xs).IsPath
  | [] => ⟨Nat.zero_le _, trivial⟩
  | x :: xs => by
      cases xs with
      | nil => exact ⟨Nat.zero_le _, trivial⟩
      | cons y ys =>
          exact ⟨Nat.le_refl _, ⟨mkBCCPathTree_isPath (y :: ys), trivial⟩⟩

private theorem mkBCCPathTree_maxBagSize {α : Type} [DecidableEq α] :
    ∀ (xs : List (Finset α)) (M : Nat), (∀ B ∈ xs, B.card ≤ M) →
      (mkBCCPathTree xs).maxBagSize ≤ M
  | [], M, _ => by
      simp [mkBCCPathTree, RootedBagTree.maxBagSize, RootedBagTree.listMaxBagSize]
  | x :: xs, M, h => by
      cases xs with
      | nil =>
          simpa [mkBCCPathTree, RootedBagTree.maxBagSize, RootedBagTree.listMaxBagSize] using
            h x List.mem_cons_self
      | cons y ys =>
          have hrec := mkBCCPathTree_maxBagSize (y :: ys) M fun B hB => h B (List.mem_cons_of_mem _ hB)
          simp only [mkBCCPathTree, RootedBagTree.maxBagSize, RootedBagTree.listMaxBagSize]
          exact Nat.max_le.mpr ⟨h x List.mem_cons_self, Nat.max_le.mpr ⟨hrec, Nat.zero_le _⟩⟩

/-- Bridge from `PathDecomp (patternGraphToHypergraph G)` to `BCC25`'s `IsValidPathDecomp G`. -/
theorem pathDecomp_to_bcc25_isValidPathDecomp (G : PatternGraph)
    (pd : PathDecomp (patternGraphToHypergraph G)) :
    ∃ T : RootedBagTree (Fin G.numV), IsValidPathDecomp G T ∧ T.width ≤ pd.width := by
  refine ⟨mkBCCPathTree pd.bags, ⟨⟨fun v => (mkBCCPathTree_mem_cone pd.bags v).mpr (pd.vert_covered v),
    ?_, fun v => mkBCCPathTree_isConnectedFor G.numV pd.bags v pd.forget_once⟩,
    mkBCCPathTree_isPath pd.bags⟩, ?_⟩
  · intro e
    obtain ⟨B, hB, he⟩ := pd.edge_covered e
    refine mkBCCPathTree_coversPair pd.bags _ _ ⟨B, hB, he _ ?_, he _ ?_⟩ <;>
      simp [patternGraphToHypergraph]
  · exact Nat.sub_le_sub_right
      (mkBCCPathTree_maxBagSize pd.bags pd.maxBagCard fun B hB => pd.card_le_maxBagCard hB) 1

/-! ## Section 2: Pathwidth & Variable Space Collapse (`Cors 19–20`, `[GTT18-E5]`) -/

private theorem forgetOnce_interval_helly {n : Nat} :
    ∀ (seq : List (Finset (Fin n))) (Q : Finset (Fin n)),
      IsForgetOnceSeq seq → Q.Nonempty →
      (∀ a ∈ Q, ∀ b ∈ Q, ∃ B ∈ seq, a ∈ B ∧ b ∈ B) →
      ∃ B ∈ seq, Q ⊆ B := by
  intro seq
  induction seq with
  | nil =>
      intro Q _ hne hpair
      obtain ⟨a, ha⟩ := hne
      obtain ⟨B, hB, _⟩ := hpair a ha a ha
      cases hB
  | cons B₀ tl ih =>
      intro Q hfo hne hpair
      cases tl with
      | nil =>
          refine ⟨B₀, List.mem_cons_self, fun a ha => ?_⟩
          obtain ⟨B, hB, haB, _⟩ := hpair a ha a ha
          rw [List.mem_singleton.mp hB] at haB; exact haB
      | cons B₁ rest =>
          by_cases hsub : Q ⊆ B₀
          · exact ⟨B₀, List.mem_cons_self, hsub⟩
          · obtain ⟨a₀, ha0Q, ha0B⟩ : ∃ a ∈ Q, a ∉ B₀ := by
              by_contra hn; apply hsub; intro a ha; by_contra hb; exact hn ⟨a, ha, hb⟩
            have hlat := hfo.1
            have hmem_tail : ∀ b ∈ Q, ∃ B ∈ B₁ :: rest, b ∈ B := fun b hb => by
              obtain ⟨B, hB, haB, hbB⟩ := hpair a₀ ha0Q b hb
              exact ⟨B, (List.mem_cons.mp hB).resolve_left (fun heq => ha0B (heq ▸ haB)), hbB⟩
            have hpair' : ∀ x ∈ Q, ∀ y ∈ Q, ∃ B ∈ B₁ :: rest, x ∈ B ∧ y ∈ B := fun x hx y hy => by
              obtain ⟨B, hB, hxB, hyB⟩ := hpair x hx y hy
              rcases List.mem_cons.mp hB with rfl | hB_t
              · refine ⟨B₁, List.mem_cons_self, ?_, ?_⟩
                · obtain ⟨Bx, hBx, hxBx⟩ := hmem_tail x hx
                  by_contra hxB1
                  rcases List.mem_cons.mp hBx with rfl | hBx_r
                  · exact hxB1 hxBx
                  · exact not_mem_of_notInLaterSets (hlat x hxB hxB1) Bx hBx_r hxBx
                · obtain ⟨By, hBy, hyBy⟩ := hmem_tail y hy
                  by_contra hyB1
                  rcases List.mem_cons.mp hBy with rfl | hBy_r
                  · exact hyB1 hyBy
                  · exact not_mem_of_notInLaterSets (hlat y hyB hyB1) By hBy_r hyBy
              · exact ⟨B, hB_t, hxB, hyB⟩
            obtain ⟨B, hB, hQB⟩ := ih Q hfo.2 hne hpair'
            exact ⟨B, List.mem_cons_of_mem _ hB, hQB⟩

private theorem nisdDuplicator_global_assign_of_forgetOnce {n : Nat} {F : CNF n} :
    ∀ (S₀ : Finset (Fin n)) (rest : List (Finset (Fin n))) (ρ₀ : PartialAssign n),
      HasExactDom ρ₀ S₀ → LocallyConsistent F ρ₀ →
      IsForgetOnceSeq (S₀ :: rest) →
      NISDDuplicatorSurvivesFrom F S₀ ρ₀ rest →
      ∃ a : Assignment n,
        (∀ v ∈ S₀, ρ₀ v = some (a v)) ∧
        ∀ S ∈ (S₀ :: rest), ∀ c ∈ F, (∀ lt ∈ c, lt.var ∈ S) → c.eval a = true := by
  intro S₀ rest
  induction rest generalizing S₀ with
  | nil =>
      intro ρ₀ hdom hlc _ _
      let a : Assignment n := fun v => (ρ₀ v).getD false
      have hagr : ∀ v ∈ S₀, ρ₀ v = some (a v) := fun v hv => by
        have hs := (hdom v).mpr hv
        cases hrv : ρ₀ v with
        | none => rw [hrv] at hs; cases hs
        | some b => simp [a, hrv]
      refine ⟨a, hagr, fun S hS c hc hvars => ?_⟩
      obtain rfl := List.mem_singleton.mp hS
      have hnf := (locallyConsistent_iff F ρ₀).mp hlc c hc
      cases hev : c.eval a with
      | true => rfl
      | false =>
          exfalso
          have hf : c.falsifiedBy ρ₀ = true := by
            rw [Clause.falsifiedBy_iff]
            intro lt hlt
            have hlt_f : lt.eval a = false := by
              cases hl : lt.eval a with
              | false => rfl
              | true =>
                  have ht := (Clause.eval_eq_true_iff c a).mpr ⟨lt, hlt, hl⟩
                  rw [ht] at hev; cases hev
            rw [hagr lt.var (hvars lt hlt)]
            cases hs : lt.sign <;> simp [Lit.eval, hs] at hlt_f ⊢ <;> exact hlt_f
          rw [hnf] at hf; cases hf
  | cons S₁ rest' ih =>
      intro ρ₀ hdom0 hlc0 hfo hsurv
      obtain ⟨ρ₁, hdom1, hlc1, hagr01, hsurv1⟩ := hsurv
      obtain ⟨a₁, hagr1, hall1⟩ := ih S₁ ρ₁ hdom1 hlc1 hfo.2 hsurv1
      let a : Assignment n := fun v => if v ∈ S₀ ∧ v ∉ S₁ then (ρ₀ v).getD false else a₁ v
      have hagr0 : ∀ v ∈ S₀, ρ₀ v = some (a v) := fun v hv0 => by
        by_cases hv1 : v ∈ S₁
        · have ha_eq : a v = a₁ v := by simp [a, hv1]
          rw [ha_eq, ← hagr1 v hv1]; exact hagr01 v hv0 hv1
        · have ha_eq : a v = (ρ₀ v).getD false := by simp [a, hv0, hv1]
          have hs := (hdom0 v).mpr hv0
          cases hrv : ρ₀ v with
          | none => rw [hrv] at hs; cases hs
          | some b => simp [ha_eq, hrv]
      refine ⟨a, hagr0, fun S hS c hc hvars => ?_⟩
      rcases List.mem_cons.mp hS with rfl | hS_tail
      · have hnf := (locallyConsistent_iff F ρ₀).mp hlc0 c hc
        cases hev : c.eval a with
        | true => rfl
        | false =>
            exfalso
            have hf : c.falsifiedBy ρ₀ = true := by
              rw [Clause.falsifiedBy_iff]
              intro lt hlt
              have hlt_f : lt.eval a = false := by
                cases hl : lt.eval a with
                | false => rfl
                | true =>
                    have ht := (Clause.eval_eq_true_iff c a).mpr ⟨lt, hlt, hl⟩
                    rw [ht] at hev; cases hev
              rw [hagr0 lt.var (hvars lt hlt)]
              cases hs : lt.sign <;> simp [Lit.eval, hs] at hlt_f ⊢ <;> exact hlt_f
            rw [hnf] at hf; cases hf
      · have hev1 := hall1 S hS_tail c hc hvars
        have hcongr : ∀ lt ∈ c, lt.eval a = lt.eval a₁ := fun lt hlt => by
          have hvS := hvars lt hlt
          have hne : ¬ (lt.var ∈ S₀ ∧ lt.var ∉ S₁) := by
            rintro ⟨hv0, hv1⟩
            rcases List.mem_cons.mp hS_tail with rfl | hS_r
            · exact hv1 hvS
            · exact not_mem_of_notInLaterSets (hfo.1 lt.var hv0 hv1) S hS_r hvS
          dsimp only [Lit.eval]; simp [a, hne]
        have hcl_eq : ∀ c' : Clause n, (∀ lt ∈ c', lt.eval a = lt.eval a₁) → c'.eval a = c'.eval a₁ := by
          intro c' hc'
          induction c' with
          | nil => rfl
          | cons l ls ihl =>
              change (l.eval a || Clause.eval ls a) = (l.eval a₁ || Clause.eval ls a₁)
              rw [hc' l List.mem_cons_self, ihl (fun x hx => hc' x (List.mem_cons_of_mem _ hx))]
        rw [hcl_eq c hcongr]; exact hev1

private theorem parityClauses_var_mem_incEdges {n : Nat} (vs : List (Fin n)) (target : Bool)
    {cl : Clause n} (hcl : cl ∈ parityClausesAux vs target) :
    ∀ {lt : Lit n}, lt ∈ cl → lt.var ∈ vs := by
  induction vs generalizing target cl with
  | nil =>
      intro lt hlt
      cases target with
      | false => simp [parityClausesAux] at hcl
      | true => simp [parityClausesAux] at hcl; subst hcl; cases hlt
  | cons x xs ih =>
      intro lt hlt
      simp only [parityClausesAux, List.mem_append, List.mem_map] at hcl
      rcases hcl with ⟨c₀, hc₀, rfl⟩ | ⟨c₀, hc₀, rfl⟩ <;>
        · rcases List.mem_cons.mp hlt with rfl | hrest
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih _ hc₀ hrest)

/-- **Tseitin Pathwidth to Forget-Once `NISD` (`[GTT18-E5]`):**
On any connected `TseitinGraph G` with `2 ≤ G.numV` and `totalCharge G charge = true`, any
`PathDecomp (lineHypergraph G)` of width `≤ w` (`maxBagCard ≤ w + 1`, wait: `w + 1` edges per bag)
gives `ForgetOnceNISDSpoilerWins (tseitinCNF G charge) (w + 1)`. -/
theorem pathDecomp_lineHypergraph_implies_forgetOnceNISD (G : TseitinGraph)
    (charge : Fin G.numV → Bool) (h2 : 2 ≤ G.numV) (hconn : IsConnected G)
    (hodd : totalCharge G charge = true) {w : Nat}
    (hpd : HasPathWidth (lineHypergraph G) w) :
    ForgetOnceNISDSpoilerWins (tseitinCNF G charge) (w + 1) := by
  obtain ⟨pd, hpw⟩ := hpd
  have hE_pos : 0 < G.numE := numE_pos_of_connected hconn h2
  have hbag_pos : 1 ≤ pd.maxBagCard := by
    obtain ⟨B, hB, hvB⟩ := pd.vert_covered ⟨0, hE_pos⟩
    exact Nat.le_trans (Finset.card_pos.mpr ⟨_, hvB⟩) (pd.card_le_maxBagCard hB)
  have hmax : pd.maxBagCard ≤ w + 1 := by
    dsimp only [PathDecomp.width] at hpw; omega
  refine ⟨pd.bags, ⟨pd.nonempty, fun B hB => Nat.le_trans (pd.card_le_maxBagCard hB) hmax, ?_⟩,
    pd.forget_once⟩
  intro hsurv
  cases hbags : pd.bags with
  | nil => exact absurd hbags pd.nonempty
  | cons B₀ rest =>
      rw [hbags] at hsurv
      have hfo := hbags ▸ pd.forget_once
      obtain ⟨ρ₀, hdom0, hlc0, hfrom⟩ := hsurv
      obtain ⟨a, _, hall_cl⟩ := nisdDuplicator_global_assign_of_forgetOnce B₀ rest ρ₀ hdom0 hlc0 hfo hfrom
      let aE : Assignment G.numE := a
      have hpar_all : ∀ v : Fin G.numV, parityAt G v aE = charge v := by
        intro v
        obtain ⟨e₀, he₀⟩ := incEdges_nonempty_of_connected hconn h2 v
        have hQ_ne : (incEdgesFinset G v).Nonempty := ⟨e₀, mem_incEdgesFinset_iff.mpr (mem_incEdges_iff.mp he₀)⟩
        have hpair : ∀ e₁ ∈ incEdgesFinset G v, ∀ e₂ ∈ incEdgesFinset G v,
            ∃ B ∈ B₀ :: rest, e₁ ∈ B ∧ e₂ ∈ B := fun e₁ he1 e₂ he2 => by
          by_cases heq : e₁ = e₂
          · subst heq
            obtain ⟨B, hB, heB⟩ := pd.vert_covered e₁
            exact ⟨B, hbags ▸ hB, heB, heB⟩
          · have hadj : HyperAdj (lineHypergraph G) e₁ e₂ := by
              refine (hyperAdj_line_iff G e₁ e₂).mpr ⟨heq, ?_⟩
              have hi1 := mem_incEdgesFinset_iff.mp he1
              have hi2 := mem_incEdgesFinset_iff.mp he2
              dsimp only [sharesEndpoint]; simp only [Bool.or_eq_true, decide_eq_true_eq]
              rcases hi1 with h1 | h1 <;> rcases hi2 with h2 | h2
              · exact Or.inl (Or.inl (Or.inl (h1.trans h2.symm)))
              · exact Or.inl (Or.inl (Or.inr (h1.trans h2.symm)))
              · exact Or.inl (Or.inr (h1.trans h2.symm))
              · exact Or.inr (h1.trans h2.symm)
            obtain ⟨_, p, hp1, hp2⟩ := hadj
            obtain ⟨B, hB, hcov⟩ := pd.edge_covered p
            exact ⟨B, hbags ▸ hB, hcov e₁ hp1, hcov e₂ hp2⟩
        obtain ⟨B, hB, hQB⟩ := forgetOnce_interval_helly (B₀ :: rest) (incEdgesFinset G v) hfo hQ_ne hpair
        have hev : (parityClausesAux (incEdges G v) (charge v)).eval aE = true := by
          rw [CNF.eval, List.all_eq_true]
          intro c hc
          have hcF : c ∈ tseitinCNF G charge := by
            rw [tseitinCNF, List.mem_flatMap]; exact ⟨v, List.mem_finRange v, hc⟩
          apply hall_cl B hB c hcF
          intro lt hlt
          have hmem := parityClauses_var_mem_incEdges (incEdges G v) (charge v) hc hlt
          exact hQB (mem_incEdgesFinset_iff.mpr (mem_incEdges_iff.mp hmem))
        rwa [parityClausesAux_eval, beq_iff_eq] at hev
      have hxor : totalCharge G charge = xorList (fun v => parityAt G v aE) (List.finRange G.numV) := by
        dsimp only [totalCharge]; congr 1; funext v; exact (hpar_all v).symm
      rw [xor_parityAt_all_false, hodd] at hxor
      cases hxor

/-- **GTT18 Corollaries 19–20 (`[GTT18-E1]`, `[GTT18-E5]`):**
On every connected `TseitinGraph G` with `2 ≤ G.numV`, odd charge, and `1 ≤ k`, all seven
pathwidth, Kirousis–Papadimitriou node-searching, invisible Cops-Robber, non-interactive
Spoiler–Duplicator, blackboard Resolution variable space, and Davis–Putnam variable space
measures collapse:
`pw(L(G)) + 1 = kp(L(G)) = ivc(L(G)) = iec(G) = nisd(T(G, ϕ)) = Vs(T(G, ϕ)) = dpVs(T(G, ϕ))`. -/
theorem gtt18_cor19_cor20_varSpace_collapse (G : TseitinGraph)
    (charge : Fin G.numV → Bool) (h2 : 2 ≤ G.numV) (hconn : IsConnected G)
    (hodd : totalCharge G charge = true) {k : Nat} (hk : 1 ≤ k) :
    let F := tseitinCNF G charge
    let L := lineHypergraph G
    (HasPathWidth L (k - 1) ↔ KPNodeSearch L k) ∧
    (KPNodeSearch L k ↔ CopsWinInvisVertexGame L k) ∧
    (CopsWinInvisVertexGame L k ↔ CopsWinInvisEdgeGame G k) ∧
    (CopsWinInvisEdgeGame G k ↔ NISDSpoilerWins F k) ∧
    (NISDSpoilerWins F k ↔ ∃ π : ResConfigProof F, π.varSpace ≤ k) ∧
    ((∃ π : ResConfigProof F, π.varSpace ≤ k) ↔ ForgetOnceNISDSpoilerWins F k) ∧
    (ForgetOnceNISDSpoilerWins F k ↔ ∃ σ : VarOrder G.numE, ∃ π : DPVarSpaceProof F σ, π.varSpace ≤ k) := by
  have hE_pos : 0 < G.numE := numE_pos_of_connected hconn h2
  have h1 : HasPathWidth (lineHypergraph G) (k - 1) ↔ CopsWinInvisVertexGame (lineHypergraph G) k :=
    (copsWinInvisVertexGame_iff_hasPathWidth (lineHypergraph G) k hE_pos hk).symm
  have h2_kp : KPNodeSearch (lineHypergraph G) k ↔ CopsWinInvisVertexGame (lineHypergraph G) k :=
    kpNodeSearch_iff_copsWinInvisVertexGame (lineHypergraph G) k
  have h3_edge : CopsWinInvisVertexGame (lineHypergraph G) k ↔ CopsWinInvisEdgeGame G k :=
    (copsWinInvisEdgeGame_iff_lineInvisVertexGame G k).symm
  have h_pw_to_fo : HasPathWidth (lineHypergraph G) (k - 1) →
      ForgetOnceNISDSpoilerWins (tseitinCNF G charge) k := fun hpw => by
    have h := pathDecomp_lineHypergraph_implies_forgetOnceNISD G charge h2 hconn hodd hpw
    have hk_eq : k - 1 + 1 = k := by omega
    rwa [hk_eq] at h
  have h_fo_to_dp : ForgetOnceNISDSpoilerWins (tseitinCNF G charge) k →
      ∃ σ : VarOrder G.numE, ∃ π : DPVarSpaceProof (tseitinCNF G charge) σ, π.varSpace ≤ k :=
    fun hfo => let ⟨σ, π, hvs, _⟩ := dpVarSpace_le_of_forgetOnceNISD hfo; ⟨σ, π, hvs⟩
  have h_dp_to_rc : (∃ σ : VarOrder G.numE,
      ∃ π : DPVarSpaceProof (tseitinCNF G charge) σ, π.varSpace ≤ k) →
      ∃ π : ResConfigProof (tseitinCNF G charge), π.varSpace ≤ k :=
    fun ⟨_, π, hvs⟩ => ⟨π.toResConfigProof, hvs⟩
  have h_rc_to_nisd : (∃ π : ResConfigProof (tseitinCNF G charge), π.varSpace ≤ k) ↔
      NISDSpoilerWins (tseitinCNF G charge) k :=
    resConfig_varSpace_iff_nisdSpoilerWins (tseitinCNF G charge)
  have h_nisd_to_edge : NISDSpoilerWins (tseitinCNF G charge) k → CopsWinInvisEdgeGame G k :=
    nisdSpoilerWins_implies_copsWinInvisEdgeGame G charge hconn hodd
  have h_edge_to_pw : CopsWinInvisEdgeGame G k → HasPathWidth (lineHypergraph G) (k - 1) :=
    fun he => h1.mpr (h3_edge.mpr he)
  refine ⟨h1.trans h2_kp.symm, h2_kp, h3_edge, ?_, h_rc_to_nisd.symm, ?_, ?_⟩
  · exact ⟨fun he => h_rc_to_nisd.mp (h_dp_to_rc (h_fo_to_dp (h_pw_to_fo (h_edge_to_pw he)))),
      h_nisd_to_edge⟩
  · exact ⟨fun hrc => h_pw_to_fo (h_edge_to_pw (h_nisd_to_edge (h_rc_to_nisd.mp hrc))),
      fun hfo => h_dp_to_rc (h_fo_to_dp hfo)⟩
  · exact ⟨h_fo_to_dp, fun hdp => h_pw_to_fo (h_edge_to_pw (h_nisd_to_edge (h_rc_to_nisd.mp (h_dp_to_rc hdp))))⟩

/-- Canonical `K_1` Tseitin graph (`1` vertex, `0` edges, odd charge): exhibits why `[GTT18-E5]`
requires `2 ≤ G.numV` for `Vs(T(G, ϕ)) = pw(L(G)) + 1`. -/
def k1Graph : TseitinGraph where
  numV := 1
  numE := 0
  endpoints e := Fin.elim0 e
  no_self_loop e := Fin.elim0 e

/-- **`[GTT18-E5]` `K_1` Degenerate `|V| = 1` Boundary Separation:**
On `K_1` (`1` vertex, `0` edges, `charge 0 = true`), `tseitinCNF k1Graph (fun _ => true)` contains
`[]` (`Vs = 0`), whereas `pw(L(K_1)) + 1 = 0 + 1 = 1 > 0`. -/
theorem k1_boundary_varSpace_zero_vs_pw_plus_one :
    (∃ π : ResConfigProof (tseitinCNF k1Graph (fun _ => true)), π.varSpace = 0) ∧
    (∃ pd : PathDecomp (lineHypergraph k1Graph), pd.width = 0) ∧
    ¬ 1 ≤ 0 := by
  have hnil_mem : [] ∈ tseitinCNF k1Graph (fun _ => true) := by
    rw [tseitinCNF, List.mem_flatMap]
    refine ⟨⟨0, Nat.zero_lt_one⟩, List.mem_finRange _, ?_⟩
    have hinc : incEdges k1Graph ⟨0, Nat.zero_lt_one⟩ = [] := rfl
    rw [hinc]; simp [parityClausesAux]
  let π : ResConfigProof (tseitinCNF k1Graph (fun _ => true)) :=
    { steps := [.download []]
      valid := by simp [resConfigValid, ResConfigStep.isValid, hnil_mem]
      derives_nil := by simp [resConfigRun, ResConfigStep.next] }
  have hvs : π.varSpace = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply resConfigTraceVarSpace_le
    intro m hm
    have hsub : cfgVarSet m ⊆ ∅ := fun x _ => Fin.elim0 x
    rw [cfgResVarSpace]
    simpa using Finset.card_le_card hsub
  let pd : PathDecomp (lineHypergraph k1Graph) :=
    { bags := [∅]
      nonempty := List.cons_ne_nil _ _
      vert_covered := fun e => Fin.elim0 e
      edge_covered := fun p => by
        have hlt := p.isLt
        simp [lineHypergraph, linePairs, prodList, k1Graph] at hlt
      forget_once := trivial }
  have hpw : pd.width = 0 := by simp [PathDecomp.width, PathDecomp.maxBagCard, pd]
  exact ⟨⟨π, hvs⟩, ⟨pd, hpw⟩, by omega⟩

/-! ## Section 3: Treewidth–Cops-Robber–Bramble Duality & Tseitin Width Collapse -/

private def bagFinset {numV : Nat} (xs : List (Fin numV)) : Finset (Fin numV) :=
  xs.toFinset

private theorem mem_bagFinset_iff {numV : Nat} (xs : List (Fin numV)) (v : Fin numV) :
    v ∈ bagFinset xs ↔ v ∈ xs :=
  List.mem_toFinset

private theorem bagFinset_card_le_bagCard {numV : Nat} (xs : List (Fin numV)) :
    (bagFinset xs).card ≤ bagCard xs := by
  have heq : bagFinset xs = (dedupLits xs).toFinset := by
    ext v; simp [bagFinset, mem_dedupLits]
  rw [heq, List.toFinset_card_of_nodup (nodup_dedupLits xs)]
  exact Nat.le_refl _

private theorem liftToBagMonAux (H : FiniteHypergraph) (w : Nat)
    (B Z₀ : Finset (Fin H.numV)) (r_orig : Fin H.numV)
    (hB : B.card ≤ w + 1)
    (hZ0_B : Z₀ ⊆ B)
    (hwin : ∀ r'' : Fin H.numV, r'' ∉ B → Nonempty (WalkAvoidsV H Z₀ r_orig r'') →
      CopsWinMonVertexGameAux H (w + 1) B r'') :
    ∀ (ws : List (Fin H.numV)) (Z_cur : Finset (Fin H.numV)),
      Z₀ ⊆ Z_cur → Z_cur ⊆ B → (∀ v, v ∈ ws ↔ v ∈ B \ Z_cur) →
      ∀ (r : Fin H.numV), r ∉ Z_cur → Nonempty (WalkAvoidsV H Z₀ r_orig r) →
      CopsWinMonVertexGameAux H (w + 1) Z_cur r
  | [], Z_cur, _, hcurB, hws, r, hr, hreach => by
      have hBcur : B ⊆ Z_cur := fun v hv => by
        by_contra hnv
        have hm : v ∈ ([] : List (Fin H.numV)) := (hws v).mpr (Finset.mem_sdiff.mpr ⟨hv, hnv⟩)
        cases hm
      have heq : Z_cur = B := Finset.Subset.antisymm hcurB hBcur
      subst heq
      exact hwin r hr hreach
  | v :: ws, Z_cur, hZ0_cur, hcurB, hws, r, hr, hreach => by
      have hv_diff : v ∈ B \ Z_cur := (hws v).mp List.mem_cons_self
      have hvB := (Finset.mem_sdiff.mp hv_diff).1
      have hvZ := (Finset.mem_sdiff.mp hv_diff).2
      have hZcard : Z_cur.card ≤ w + 1 := Nat.le_trans (Finset.card_le_card hcurB) hB
      have hlt : Z_cur.card + 1 ≤ w + 1 := by
        have hltB : Z_cur.card < B.card :=
          Finset.card_lt_card ⟨hcurB, fun hsub => hvZ (hsub hvB)⟩
        omega
      refine .move Z_cur Z_cur r v hZcard (Finset.Subset.refl _) hlt (fun _ h => h) ?_
      intro r' hr'
      by_cases hr'_in : r' ∈ insert v Z_cur
      · exact .caught (insert v Z_cur) r'
          (Nat.le_trans (Finset.card_insert_le _ _) hlt) hr'_in
      · let Z_next := insert v Z_cur
        have hZ0_next : Z₀ ⊆ Z_next := Finset.Subset.trans hZ0_cur (Finset.subset_insert _ _)
        have hnext_B : Z_next ⊆ B := Finset.insert_subset_iff.mpr ⟨hvB, hcurB⟩
        let ws' := ws.filter fun u => decide (u ∉ Z_next)
        have hws' : ∀ u, u ∈ ws' ↔ u ∈ B \ Z_next := fun u => by
          simp only [ws', List.mem_filter, decide_eq_true_eq, Finset.mem_sdiff]
          constructor
          · rintro ⟨hu, hnu⟩
            have huB := (Finset.mem_sdiff.mp ((hws u).mp (List.mem_cons_of_mem _ hu))).1
            exact ⟨huB, hnu⟩
          · rintro ⟨huB, hnu⟩
            have huZ : u ∉ Z_cur := fun hc => hnu (Finset.mem_insert_of_mem hc)
            have hne : u ≠ v := fun heq => hnu (heq ▸ Finset.mem_insert_self v Z_cur)
            have hmem := (List.mem_cons.mp ((hws u).mpr (Finset.mem_sdiff.mpr ⟨huB, huZ⟩))).resolve_left hne
            exact ⟨hmem, hnu⟩
        obtain ⟨hw'⟩ := hr'
        have hw'_Z0 : WalkAvoidsV H Z₀ r r' := walkAvoidsV_mono hZ0_cur hw'
        obtain ⟨hr_orig⟩ := hreach
        exact liftToBagMonAux H w B Z₀ r_orig hB hZ0_B hwin ws' Z_next
          hZ0_next hnext_B hws' r' hr'_in ⟨walkAvoidsV_trans hr_orig hw'_Z0⟩
termination_by ws _ _ _ _ _ _ _ => ws.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem treeToMonCops_aux (H : FiniteHypergraph) (w : Nat) :
    ∀ (sz : Nat) (t : BagTree H.numV) (Z : Finset (Fin H.numV)) (r : Fin H.numV),
      t.treeSize ≤ sz → Z.card ≤ w + 1 → r ∉ Z → t.maxBagCard ≤ w + 1 →
      (∀ v, t.LocalRI v) →
      (∀ u, Nonempty (WalkAvoidsV H Z r u) → t.hasVert u = true) →
      (∀ e, (∃ u, u ∉ Z ∧ Nonempty (WalkAvoidsV H Z r u) ∧ H.inc e u = true) →
        t.coversHyperedge H e = true) →
      (∀ u ∈ Z, t.hasVert u = true → u ∈ t.bag) →
      CopsWinMonVertexGameAux H (w + 1) Z r
  | 0, .node _ _, _, _, hsz, _, _, _, _, _, _, _ => by
      dsimp only [BagTree.treeSize] at hsz; omega
  | sz + 1, .node bag cs, Z, r, hsz, hZcard, hrZ, hmax, hri, hreach, hedge, hmono => by
      let B := bagFinset bag
      let Z₀ := Z ∩ B
      have hB_card : B.card ≤ w + 1 :=
        Nat.le_trans (bagFinset_card_le_bagCard bag)
          (Nat.le_trans (BagTree.bagCard_root_le_maxBagCard (.node bag cs)) hmax)
      have hreach_Z0 : ∀ {x y : Fin H.numV}, WalkAvoidsV H Z₀ x y →
          Nonempty (WalkAvoidsV H Z r x) → Nonempty (WalkAvoidsV H Z r y) := by
        intro x y hwk
        induction hwk with
        | nil _ _ => exact id
        | @step a haZ0 m b hadj hrest ih =>
            intro hrx
            obtain ⟨rx⟩ := hrx
            have haZ : a ∉ Z := walkAvoidsV_snd_not_mem rx
            have ⟨_, e, hea, hem⟩ := hadj
            have hcov : (BagTree.node bag cs).coversHyperedge H e = true :=
              hedge e ⟨a, haZ, ⟨rx⟩, hea⟩
            have hm_v : (BagTree.node bag cs).hasVert m = true :=
              BagTree.hasVert_of_coversHyperedge H e _ hcov m hem
            have hmZ : m ∉ Z := fun hm =>
              walkAvoidsV_fst_not_mem hrest
                (Finset.mem_inter.mpr ⟨hm, (mem_bagFinset_iff bag m).mpr (hmono m hm hm_v)⟩)
            exact ih ⟨walkAvoidsV_trans rx (.step a haZ hadj (.nil m hmZ))⟩
      have hchild_of : ∀ (Z_p : Finset (Fin H.numV)) (r' : Fin H.numV),
          B ⊆ Z_p → Z_p ⊆ Z ∪ B → Z_p.card ≤ w + 1 → r' ∉ Z_p →
          Nonempty (WalkAvoidsV H Z₀ r r') →
          CopsWinMonVertexGameAux H (w + 1) Z_p r' := by
        intro Z_p r' hB_Zp hZp_sub hZp_card hr'_nin hr'_Z0
        have hr'_Z : Nonempty (WalkAvoidsV H Z r r') :=
          hreach_Z0 hr'_Z0.some ⟨.nil r hrZ⟩
        have hr'_t : (BagTree.node bag cs).hasVert r' = true := hreach r' hr'_Z
        have hr'_nbag : r' ∉ bag := fun hm => hr'_nin (hB_Zp ((mem_bagFinset_iff bag r').mpr hm))
        rw [BagTree.hasVert_node, Bool.or_eq_true, memBool_fin_iff, List.any_eq_true] at hr'_t
        obtain ⟨c, hc, hc_r'⟩ := hr'_t.resolve_left hr'_nbag
        obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp hc
        let c := cs[idx]'hidx_lt
        have hc_sz : c.treeSize ≤ sz :=
          Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
            (BagTree.treeSize_lt_of_mem (bag := bag) (List.getElem_mem hidx_lt)) hsz)
        have hc_max : c.maxBagCard ≤ w + 1 :=
          Nat.le_trans (BagTree.child_maxBagCard_le (.node bag cs) (List.getElem_mem hidx_lt)) hmax
        have hc_ri : ∀ v, c.LocalRI v := fun v => ((BagTree.localRI_node v bag cs).mp (hri v)).1 c
          (List.getElem_mem hidx_lt)
        have hstep_walk : ∀ {x y : Fin H.numV}, WalkAvoidsV H Z_p x y →
            Nonempty (WalkAvoidsV H Z₀ r x) → c.hasVert x = true →
            c.hasVert y = true ∧ ∀ e, H.inc e y = true → c.coversHyperedge H e = true := by
          intro x y hxy
          induction hxy with
          | nil u hu =>
              intro hru hcu
              refine ⟨hcu, fun e he => ?_⟩
              have huZ_r := hreach_Z0 hru.some ⟨.nil r hrZ⟩
              have hu_nbag : u ∉ bag := fun hm => hu (hB_Zp ((mem_bagFinset_iff bag u).mpr hm))
              have hcov := hedge e ⟨u, walkAvoidsV_snd_not_mem huZ_r.some, huZ_r, he⟩
              rw [BagTree.coversHyperedge_node, Bool.or_eq_true, List.all_eq_true] at hcov
              rcases hcov with hbag | hch
              · exfalso
                exact hu_nbag ((memBool_fin_iff u bag).mp (hbag u (mem_canonSubset.mpr he)))
              · obtain ⟨c', hc', hc'_cov⟩ := List.any_eq_true.mp hch
                obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hc'
                by_cases hij : idx = j
                · subst hij; exact hc'_cov
                · exfalso
                  have hcx := BagTree.hasVert_of_coversHyperedge H e _ hc'_cov u he
                  exact hu_nbag (BagTree.LocalRI.join (hri u) hidx_lt hj_lt hij hcu hcx)
          | @step a haZp m b hadj hrest ih =>
              intro hra hca
              have hm_nin_Z0 : m ∉ Z₀ :=
                fun hm => walkAvoidsV_fst_not_mem hrest (hB_Zp (Finset.mem_inter.mp hm).2)
              have ha_nin_Z0 : a ∉ Z₀ := fun ha => haZp (hB_Zp (Finset.mem_inter.mp ha).2)
              have hraZ := hreach_Z0 hra.some ⟨.nil r hrZ⟩
              have ⟨_, e_am, hea, hem⟩ := hadj
              have hcov_am := hedge e_am ⟨a, walkAvoidsV_snd_not_mem hraZ.some, hraZ, hea⟩
              have ha_nbag : a ∉ bag := fun hm => haZp (hB_Zp ((mem_bagFinset_iff bag a).mpr hm))
              rw [BagTree.coversHyperedge_node, Bool.or_eq_true, List.all_eq_true] at hcov_am
              have hc_cov_am : c.coversHyperedge H e_am = true := by
                rcases hcov_am with hbag | hch
                · exact absurd ((memBool_fin_iff a bag).mp (hbag a (mem_canonSubset.mpr hea))) ha_nbag
                · obtain ⟨c', hc', hc'_cov⟩ := List.any_eq_true.mp hch
                  obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp hc'
                  by_cases hij : idx = j
                  · subst hij; exact hc'_cov
                  · exfalso
                    have hcx := BagTree.hasVert_of_coversHyperedge H e_am _ hc'_cov a hea
                    exact ha_nbag (BagTree.LocalRI.join (hri a) hidx_lt hj_lt hij hca hcx)
              have hcm := BagTree.hasVert_of_coversHyperedge H e_am c hc_cov_am m hem
              have hrm : Nonempty (WalkAvoidsV H Z₀ r m) :=
                ⟨walkAvoidsV_trans hra.some (.step a ha_nin_Z0 hadj (.nil m hm_nin_Z0))⟩
              exact ih hrm hcm
        have hc_reach : ∀ u, Nonempty (WalkAvoidsV H Z_p r' u) → c.hasVert u = true := fun u ⟨hu⟩ =>
          (hstep_walk hu hr'_Z0 hc_r').1
        have hc_edge : ∀ e, (∃ u, u ∉ Z_p ∧ Nonempty (WalkAvoidsV H Z_p r' u) ∧ H.inc e u = true) →
            c.coversHyperedge H e = true := fun e ⟨u, _, ⟨hu⟩, heu⟩ =>
          (hstep_walk hu hr'_Z0 hc_r').2 e heu
        have hc_mono : ∀ u ∈ Z_p, c.hasVert u = true → u ∈ c.bag := fun u hu huc => by
          have huB : u ∈ bag := by
            rcases Finset.mem_union.mp (hZp_sub hu) with huZ | huB
            · refine hmono u huZ ?_
              rw [BagTree.hasVert_node, Bool.or_eq_true, List.any_eq_true]
              exact Or.inr ⟨c, List.getElem_mem hidx_lt, huc⟩
            · exact (mem_bagFinset_iff bag u).mp huB
          exact BagTree.LocalRI.down (hri u) (List.getElem_mem hidx_lt) huB huc
        exact treeToMonCops_aux H w sz c Z_p r' hc_sz hZp_card hr'_nin hc_max hc_ri
          hc_reach hc_edge hc_mono
      by_cases hsub : B ⊆ Z
      · exact hchild_of Z r hsub Finset.subset_union_left hZcard hrZ
          ⟨.nil r (fun h => hrZ (Finset.mem_inter.mp h).1)⟩
      · obtain ⟨v₀, hv₀B, hv₀Z⟩ : ∃ v₀, v₀ ∈ B ∧ v₀ ∉ Z := by
          by_contra hn; apply hsub; intro u hu; by_contra hnu; exact hn ⟨u, hu, hnu⟩
        have hv₀_diff : v₀ ∈ B \ Z₀ :=
          Finset.mem_sdiff.mpr ⟨hv₀B, fun h => hv₀Z (Finset.mem_inter.mp h).1⟩
        have hZ0_card : Z₀.card < B.card :=
          Finset.card_lt_card ⟨Finset.inter_subset_right, fun hs =>
            (Finset.mem_sdiff.mp hv₀_diff).2 (hs hv₀B)⟩
        have hZ0_lt : Z₀.card + 1 ≤ w + 1 := by omega
        have hreach_Z0_r : ∀ u, Nonempty (WalkAvoidsV H Z₀ r u) → Nonempty (WalkAvoidsV H Z r u) :=
          fun u ⟨hw⟩ => hreach_Z0 hw ⟨.nil r hrZ⟩
        refine .move Z Z₀ r v₀ hZcard Finset.inter_subset_left hZ0_lt hreach_Z0_r ?_
        intro r' hr'
        by_cases hr'_in : r' ∈ insert v₀ Z₀
        · exact .caught (insert v₀ Z₀) r' (Nat.le_trans (Finset.card_insert_le _ _) hZ0_lt) hr'_in
        · let Z₁ := insert v₀ Z₀
          have hZ1_B : Z₁ ⊆ B := Finset.insert_subset_iff.mpr ⟨hv₀B, Finset.inter_subset_right⟩
          let ws := (finsetToList H.numV (B \ Z₁)).filter fun u => decide (u ∉ Z₁)
          have hws : ∀ u, u ∈ ws ↔ u ∈ B \ Z₁ := fun u => by
            simp only [ws, List.mem_filter, decide_eq_true_eq, mem_finsetToList, Finset.mem_sdiff]
            exact ⟨fun ⟨h, h2⟩ => ⟨h.1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2⟩, h2⟩⟩
          obtain ⟨hw'⟩ := hr'
          exact liftToBagMonAux H w B Z₀ r hB_card Finset.inter_subset_right
            (fun r'' hr'' hr''_Z0 =>
              hchild_of B r'' (Finset.Subset.refl _) Finset.subset_union_right hB_card hr'' hr''_Z0)
            ws Z₁ (Finset.subset_insert _ _) hZ1_B hws r' hr'_in ⟨hw'⟩

/-- Every `TreeDecomp H` of width `≤ w` gives a winning monotone visible vertex Cops-Robber
strategy with `w + 1` cops (`vc_mon(H) ≤ tw(H) + 1`). -/
theorem hasTreeWidth_implies_copsWinMonVertexGame (H : FiniteHypergraph) (w : Nat)
    (htw : HasTreeWidth H w) : CopsWinMonVertexGame H (w + 1) := by
  obtain ⟨td, hw⟩ := htw
  have hmax : td.root.maxBagCard ≤ w + 1 := by
    dsimp only [TreeDecomp.width] at hw
    by_cases hpos : 0 < td.root.maxBagCard
    · omega
    · have hz : td.root.maxBagCard = 0 := by omega
      omega
  intro r₀
  exact treeToMonCops_aux H w td.root.treeSize td.root ∅ r₀ (Nat.le_refl _)
    (by simp) (Finset.notMem_empty _) hmax td.running_intersection
    (fun u _ => td.vert_covered u) (fun e _ => td.edge_covered e)
    (fun _ h => nomatch h)

private def filterBagTree {numV : Nat} (U : Finset (Fin numV)) : BagTree numV → BagTree numV
  | .node bag children =>
      .node (bag.filter fun v => decide (v ∈ U)) (children.map (filterBagTree U))

private theorem filterBagTree_bag {numV : Nat} (U : Finset (Fin numV)) (bag : List (Fin numV))
    (cs : List (BagTree numV)) :
    (filterBagTree U (.node bag cs)).bag = bag.filter (fun v => decide (v ∈ U)) := by
  rw [filterBagTree, BagTree.bag]

private theorem list_any_map_eq {α : Type} (f g : α → Bool) (cs : List α)
    (h : ∀ c ∈ cs, f c = g c) : cs.any f = cs.any g := by
  induction cs with
  | nil => rfl
  | cons c cs' ih =>
      simp only [List.any_cons, h c List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

private theorem list_any_const_and {α : Type} (b : Bool) (g : α → Bool) (cs : List α) :
    cs.any (fun c => b && g c) = (b && cs.any g) := by
  induction cs with
  | nil => cases b <;> rfl
  | cons c cs' ih =>
      simp only [List.any_cons, ih]
      cases b <;> cases g c <;> simp

private theorem filterBagTree_hasVert {numV : Nat} (U : Finset (Fin numV)) (v : Fin numV) :
    ∀ t : BagTree numV, (filterBagTree U t).hasVert v = (decide (v ∈ U) && t.hasVert v)
  | .node bag cs => by
      rw [filterBagTree, BagTree.hasVert_node, BagTree.hasVert_node]
      have hbag : memBool v (bag.filter fun u => decide (u ∈ U)) =
          (decide (v ∈ U) && memBool v bag) := by
        cases hvU : decide (v ∈ U) with
        | false =>
            rw [Bool.false_and]
            exact (memBool_fin_false_iff v _).mpr fun hm =>
              by have hf := (List.mem_filter.mp hm).2; rw [hvU] at hf; cases hf
        | true =>
            rw [Bool.true_and]
            cases hb : memBool v bag with
            | false =>
                exact (memBool_fin_false_iff v _).mpr fun hm =>
                  (memBool_fin_false_iff v bag).mp hb (List.mem_filter.mp hm).1
            | true =>
                exact (memBool_fin_iff v _).mpr
                  (List.mem_filter.mpr ⟨(memBool_fin_iff v bag).mp hb, hvU⟩)
      have hcs : (cs.map (filterBagTree U)).any (BagTree.hasVert v) =
          (decide (v ∈ U) && cs.any (BagTree.hasVert v)) := by
        rw [List.any_map]
        have hcongr : cs.any (BagTree.hasVert v ∘ filterBagTree U) =
            cs.any (fun c => decide (v ∈ U) && c.hasVert v) :=
          list_any_map_eq _ _ cs fun c hc => filterBagTree_hasVert U v c
        exact hcongr.trans (list_any_const_and _ _ cs)
      rw [hbag, hcs]
      cases decide (v ∈ U) <;> cases memBool v bag <;> cases cs.any (BagTree.hasVert v) <;> rfl
termination_by t => t.treeSize
decreasing_by exact BagTree.treeSize_lt_of_mem hc

private theorem filterBagTree_coversHyperedge (H : FiniteHypergraph) (U : Finset (Fin H.numV))
    (e : Fin H.numE) (heU : ∀ v : Fin H.numV, H.inc e v = true → v ∈ U) :
    ∀ t : BagTree H.numV,
      (filterBagTree U t).coversHyperedge H e = t.coversHyperedge H e
  | .node bag cs => by
      rw [filterBagTree, BagTree.coversHyperedge_node, BagTree.coversHyperedge_node]
      have hbag : ((H.incVerts e).all fun v => memBool v (bag.filter fun u => decide (u ∈ U))) =
          ((H.incVerts e).all fun v => memBool v bag) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true, memBool_fin_iff, List.mem_filter, decide_eq_true_eq]
        exact ⟨fun h v hv => (h v hv).1, fun h v hv => ⟨h v hv, heU v (mem_canonSubset.mp hv)⟩⟩
      have hcs : (cs.map (filterBagTree U)).any (BagTree.coversHyperedge H e) =
          cs.any (BagTree.coversHyperedge H e) := by
        rw [List.any_map]
        exact list_any_map_eq _ _ cs fun c hc => filterBagTree_coversHyperedge H U e heU c
      rw [hbag, hcs]
termination_by t => t.treeSize
decreasing_by exact BagTree.treeSize_lt_of_mem hc

private theorem filterBagTree_localRI {numV : Nat} (U : Finset (Fin numV)) :
    ∀ (t : BagTree numV) (v : Fin numV), t.LocalRI v → (filterBagTree U t).LocalRI v
  | .node bag cs, v, hri => by
      rw [filterBagTree, BagTree.localRI_node]
      have hnode := (BagTree.localRI_node v bag cs).mp hri
      refine ⟨?_, ?_, ?_⟩
      · intro c' hc'
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        exact filterBagTree_localRI U c v (hnode.1 c hc)
      · intro c' hc' hvb hhc
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        have hvU : v ∈ U := of_decide_eq_true (List.mem_filter.mp hvb).2
        have hvbag : v ∈ bag := (List.mem_filter.mp hvb).1
        rw [filterBagTree_hasVert U v c, Bool.and_eq_true] at hhc
        have hcb := hnode.2.1 c hc hvbag hhc.2
        cases c with
        | node cb cs_c =>
            rw [filterBagTree_bag]
            simp only [List.mem_filter, decide_eq_true_eq]
            exact ⟨hcb, hvU⟩
      · intro i j hi hj hne h1 h2
        rw [List.length_map] at hi hj
        rw [List.getElem_map, filterBagTree_hasVert U v _, Bool.and_eq_true] at h1
        rw [List.getElem_map, filterBagTree_hasVert U v _, Bool.and_eq_true] at h2
        simp only [List.mem_filter, decide_eq_true_eq]
        exact ⟨hnode.2.2 i j hi hj hne h1.2 h2.2, of_decide_eq_true h1.1⟩
termination_by t _ => t.treeSize
decreasing_by exact BagTree.treeSize_lt_of_mem hc

private theorem foldl_bagMax_le {numV : Nat} (M init : Nat) (cs : List (BagTree numV))
    (hinit : init ≤ M) (hcs : ∀ c ∈ cs, c.maxBagCard ≤ M) :
    cs.foldl (fun m c => max m c.maxBagCard) init ≤ M := by
  induction cs generalizing init with
  | nil => exact hinit
  | cons c cs' ih =>
      exact ih (max init c.maxBagCard) (Nat.max_le.mpr ⟨hinit, hcs c List.mem_cons_self⟩)
        (fun x hx => hcs x (List.mem_cons_of_mem _ hx))

private theorem filterBagTree_maxBagCard {numV : Nat} (U : Finset (Fin numV)) :
    ∀ t : BagTree numV, (filterBagTree U t).maxBagCard ≤ t.maxBagCard
  | .node bag cs => by
      rw [filterBagTree, BagTree.maxBagCard_node]
      refine Nat.max_le.mpr ⟨?_, ?_⟩
      · refine Nat.le_trans ?_ (BagTree.bagCard_root_le_maxBagCard (.node bag cs))
        dsimp only [bagCard, BagTree.bag]
        exact PigeonholeTreeResolution.nodup_length_le_of_subset _ _ (nodup_dedupLits _)
          fun u hu => mem_dedupLits.mpr (List.mem_filter.mp (mem_dedupLits.mp hu)).1
      · refine foldl_bagMax_le (BagTree.node bag cs).maxBagCard 0 (cs.map (filterBagTree U))
          (Nat.zero_le _) fun c' hc' => ?_
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
        exact Nat.le_trans (filterBagTree_maxBagCard U c)
          ((BagTree.node bag cs).child_maxBagCard_le hc)
termination_by t => t.treeSize
decreasing_by exact BagTree.treeSize_lt_of_mem hc

private def dedupVertComps (H : FiniteHypergraph) (Z' : Finset (Fin H.numV)) :
    List (Fin H.numV) → List (Fin H.numV)
  | [] => []
  | r :: rs =>
      let rest := dedupVertComps H Z' rs
      if rest.any (fun r' => walkVBool H Z' r r') then rest else r :: rest

private theorem dedupVertComps_sub {H : FiniteHypergraph} {Z' : Finset (Fin H.numV)} :
    ∀ {rs : List (Fin H.numV)} {x : Fin H.numV}, x ∈ dedupVertComps H Z' rs → x ∈ rs
  | [], _, hx => nomatch hx
  | r :: rs, x, hx => by
      dsimp only [dedupVertComps] at hx
      split_ifs at hx
      · exact List.mem_cons_of_mem _ (dedupVertComps_sub hx)
      · rcases List.mem_cons.mp hx with rfl | hr
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (dedupVertComps_sub hr)

private theorem dedupVertComps_covers (H : FiniteHypergraph) (Z' : Finset (Fin H.numV)) :
    ∀ (rs : List (Fin H.numV)) (x : Fin H.numV), x ∈ rs → x ∉ Z' →
      ∃ r' ∈ dedupVertComps H Z' rs, Nonempty (WalkAvoidsV H Z' r' x)
  | [], _, hx, _ => nomatch hx
  | r :: rs, x, hx, hxZ => by
      dsimp only [dedupVertComps]
      by_cases hkeep : (dedupVertComps H Z' rs).any (fun r' => walkVBool H Z' r r') = true
      · simp only [hkeep, ↓reduceIte]
        rcases List.mem_cons.mp hx with rfl | hrs
        · obtain ⟨r', hr', hr'w⟩ := List.any_eq_true.mp hkeep
          have hwk := (walkVBool_eq_true_iff H Z' x r').mp hr'w
          exact ⟨r', hr', ⟨walkAvoidsV_symm hwk.some⟩⟩
        · exact dedupVertComps_covers H Z' rs x hrs hxZ
      · simp only [hkeep, Bool.false_eq_true, ↓reduceIte]
        rcases List.mem_cons.mp hx with rfl | hrs
        · exact ⟨x, List.mem_cons_self, ⟨.nil x hxZ⟩⟩
        · obtain ⟨r', hr', hwk⟩ := dedupVertComps_covers H Z' rs x hrs hxZ
          exact ⟨r', List.mem_cons_of_mem _ hr', hwk⟩

private theorem dedupVertComps_disjoint (H : FiniteHypergraph) (Z' : Finset (Fin H.numV)) :
    ∀ (rs : List (Fin H.numV)) (i j : Nat) (x y : Fin H.numV),
      GetElem?.getElem? (dedupVertComps H Z' rs) i = some x →
      GetElem?.getElem? (dedupVertComps H Z' rs) j = some y →
      i ≠ j → ¬ Nonempty (WalkAvoidsV H Z' x y)
  | [], i, _, x, _, hx, _, _ => by simp [dedupVertComps] at hx
  | r :: rs, i, j, x, y, hx, hy, hij => by
      dsimp only [dedupVertComps] at hx hy
      by_cases hkeep : (dedupVertComps H Z' rs).any (fun r' => walkVBool H Z' r r') = true
      · simp only [hkeep, ↓reduceIte] at hx hy
        exact dedupVertComps_disjoint H Z' rs i j x y hx hy hij
      · simp only [hkeep, Bool.false_eq_true, ↓reduceIte] at hx hy
        have hk_false : ∀ r' ∈ dedupVertComps H Z' rs, walkVBool H Z' r r' = false := by
          intro r' hr'
          cases hb : walkVBool H Z' r r' with
          | false => rfl
          | true => exact False.elim (hkeep (List.any_eq_true.mpr ⟨r', hr', hb⟩))
        cases i with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
            subst hx
            cases j with
            | zero => exact absurd rfl hij
            | succ j' =>
                simp only [List.getElem?_cons_succ] at hy
                intro ⟨hw⟩
                have hf := hk_false y (List.mem_of_getElem? hy)
                have ht := (walkVBool_eq_true_iff H Z' r y).mpr ⟨hw⟩
                rw [hf] at ht; cases ht
        | succ i' =>
            simp only [List.getElem?_cons_succ] at hx
            cases j with
            | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hy
                subst hy
                intro ⟨hw⟩
                have hf := hk_false x (List.mem_of_getElem? hx)
                have ht := (walkVBool_eq_true_iff H Z' r x).mpr ⟨walkAvoidsV_symm hw⟩
                rw [hf] at ht; cases ht
            | succ j' =>
                simp only [List.getElem?_cons_succ] at hy
                exact dedupVertComps_disjoint H Z' rs i' j' x y hx hy
                  (fun h => hij (congrArg Nat.succ h))

private theorem buildChildTrees_of_forall {n : Nat} {P : Fin n → BagTree n → Prop} :
    ∀ (rs : List (Fin n)), (∀ r ∈ rs, ∃ t, P r t) →
      ∃ ts : List (BagTree n), ∃ hlen : ts.length = rs.length,
        ∀ i : Nat, (hi : i < rs.length) → P (rs[i]'hi) (ts[i]'(hlen ▸ hi))
  | [], _ => ⟨[], rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | r :: rs, h => by
      obtain ⟨t, ht⟩ := h r List.mem_cons_self
      obtain ⟨ts, hlen, hrec⟩ := buildChildTrees_of_forall rs fun x hx => h x (List.mem_cons_of_mem _ hx)
      refine ⟨t :: ts, congrArg Nat.succ hlen, fun i hi => ?_⟩
      cases i with
      | zero => exact ht
      | succ j => exact hrec j (Nat.lt_of_succ_lt_succ hi)

private theorem copsAux_to_bagTree (H : FiniteHypergraph) (k : Nat)
    {Z : Finset (Fin H.numV)} {r : Fin H.numV} (hwin : CopsWinMonVertexGameAux H k Z r) :
    r ∉ Z →
    ∃ t : BagTree H.numV,
      t.bag = finsetToList H.numV Z ∧
      t.maxBagCard ≤ k ∧
      (∀ v, t.LocalRI v) ∧
      (∀ w, Nonempty (WalkAvoidsV H Z r w) → t.hasVert w = true) ∧
      (∀ w, t.hasVert w = true → w ∈ Z ∨ Nonempty (WalkAvoidsV H Z r w)) ∧
      (∀ e, (∃ w, w ∉ Z ∧ Nonempty (WalkAvoidsV H Z r w) ∧ H.inc e w = true) →
        t.coversHyperedge H e = true) := by
  induction hwin with
  | caught Z r hcard hr => exact fun hnin => absurd hr hnin
  | move Z Z₀ r v hcard hsub hlt hmono hrec ih =>
      intro hrZ
      let Z' := insert v Z₀
      have hZ'_card : Z'.card ≤ k := Nat.le_trans (Finset.card_insert_le _ _) hlt
      let U_Z := Finset.univ.filter fun w : Fin H.numV =>
        decide (w ∈ Z) || walkVBool H Z r w
      have mem_UZ : ∀ w, w ∈ U_Z ↔ w ∈ Z ∨ Nonempty (WalkAvoidsV H Z r w) := fun w => by
        simp only [U_Z, Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true,
          decide_eq_true_eq, walkVBool_eq_true_iff]
      let raw := (List.finRange H.numV).filter fun r' => decide (r' ∉ Z') && walkVBool H Z₀ r r'
      let reps := dedupVertComps H Z' raw
      have hreps_spec : ∀ r' ∈ reps, r' ∉ Z' ∧ Nonempty (WalkAvoidsV H Z₀ r r') := fun r' hr' => by
        have hraw := List.mem_filter.mp (dedupVertComps_sub hr')
        simp only [Bool.and_eq_true, decide_eq_true_eq, walkVBool_eq_true_iff] at hraw
        exact hraw.2
      have hreps_trees : ∀ r' ∈ reps, ∃ t_c : BagTree H.numV,
          t_c.bag = finsetToList H.numV Z' ∧ t_c.maxBagCard ≤ k ∧ (∀ x, t_c.LocalRI x) ∧
          (∀ w, Nonempty (WalkAvoidsV H Z' r' w) → t_c.hasVert w = true) ∧
          (∀ w, t_c.hasVert w = true → w ∈ Z' ∨ Nonempty (WalkAvoidsV H Z' r' w)) ∧
          (∀ e, (∃ w, w ∉ Z' ∧ Nonempty (WalkAvoidsV H Z' r' w) ∧ H.inc e w = true) →
            t_c.coversHyperedge H e = true) := fun r' hr' => by
        have hs := hreps_spec r' hr'
        exact ih r' hs.2 hs.1
      obtain ⟨ts, hts_len, hts_spec⟩ := buildChildTrees_of_forall reps hreps_trees
      let mid_raw : BagTree H.numV := .node (finsetToList H.numV Z') ts
      have hmid_max : mid_raw.maxBagCard ≤ k := by
        rw [BagTree.maxBagCard_node]
        refine Nat.max_le.mpr ⟨?_, ?_⟩
        · have hle : bagCard (finsetToList H.numV Z') ≤ (finsetToList H.numV Z').length := by
            dsimp only [bagCard]
            exact PigeonholeTreeResolution.nodup_length_le_of_subset _ _ (nodup_dedupLits _)
              fun u hu => mem_dedupLits.mp hu
          rw [length_finsetToList] at hle; exact Nat.le_trans hle hZ'_card
        · refine foldl_bagMax_le k 0 ts (Nat.zero_le k) fun c hc => ?_
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
          exact (hts_spec i (hts_len ▸ hi)).2.1
      have hmid_ri : ∀ x, mid_raw.LocalRI x := fun x => by
        rw [BagTree.localRI_node]
        refine ⟨?_, ?_, ?_⟩
        · intro c hc
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
          exact (hts_spec i (hts_len ▸ hi)).2.2.1 x
        · intro c hc hxb hhc
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
          have hsp := hts_spec i (hts_len ▸ hi)
          rw [hsp.1]; exact hxb
        · intro i j hi hj hne h1 h2
          rw [mem_finsetToList]
          by_contra hxZ'
          have hsp1 := hts_spec i (hts_len ▸ hi)
          have hsp2 := hts_spec j (hts_len ▸ hj)
          rcases hsp1.2.2.2.2.1 x h1 with h_in | hne1
          · exact hxZ' h_in
          · rcases hsp2.2.2.2.2.1 x h2 with h_in2 | hne2
            · exact hxZ' h_in2
            · obtain ⟨hw1⟩ := hne1
              obtain ⟨hw2⟩ := hne2
              exact dedupVertComps_disjoint H Z' raw i j (reps[i]'(hts_len ▸ hi))
                (reps[j]'(hts_len ▸ hj)) (List.getElem?_eq_getElem (hts_len ▸ hi))
                (List.getElem?_eq_getElem (hts_len ▸ hj)) hne
                ⟨walkAvoidsV_trans hw1 (walkAvoidsV_symm hw2)⟩
      have hmid_vert_sub : ∀ w, mid_raw.hasVert w = true →
          w ∈ Z' ∨ ∃ r' ∈ reps, Nonempty (WalkAvoidsV H Z' r' w) := by
        intro w hw
        rw [BagTree.hasVert_node, Bool.or_eq_true, memBool_fin_iff, mem_finsetToList,
          List.any_eq_true] at hw
        rcases hw with hwZ' | ⟨c, hc, hwc⟩
        · exact Or.inl hwZ'
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
          have hsp := hts_spec i (hts_len ▸ hi)
          rcases hsp.2.2.2.2.1 w hwc with hwZ' | hww
          · exact Or.inl hwZ'
          · exact Or.inr ⟨reps[i]'(hts_len ▸ hi), List.getElem_mem (hts_len ▸ hi), hww⟩
      let mid := filterBagTree U_Z mid_raw
      let root := BagTree.node (finsetToList H.numV Z) [mid]
      refine ⟨root, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · rw [BagTree.maxBagCard_node]
        refine Nat.max_le.mpr ⟨?_, ?_⟩
        · have hle : bagCard (finsetToList H.numV Z) ≤ (finsetToList H.numV Z).length := by
            dsimp only [bagCard]
            exact PigeonholeTreeResolution.nodup_length_le_of_subset _ _ (nodup_dedupLits _)
              fun u hu => mem_dedupLits.mp hu
          rw [length_finsetToList] at hle; exact Nat.le_trans hle hcard
        · simp only [List.foldl_cons, List.foldl_nil, Nat.zero_max]
          exact Nat.le_trans (filterBagTree_maxBagCard U_Z mid_raw) hmid_max
      · intro x
        rw [BagTree.localRI_node]
        refine ⟨?_, ?_, ?_⟩
        · intro c hc; obtain rfl := List.mem_singleton.mp hc
          exact filterBagTree_localRI U_Z mid_raw x (hmid_ri x)
        · intro c hc hxZ hhc
          obtain rfl := List.mem_singleton.mp hc
          rw [mem_finsetToList] at hxZ
          rw [filterBagTree_hasVert, Bool.and_eq_true] at hhc
          have hxZ' : x ∈ Z' := by
            rcases hmid_vert_sub x hhc.2 with h1 | ⟨r', hr', ⟨hw⟩⟩
            · exact h1
            · exfalso
              have hwr : WalkAvoidsV H Z₀ r x :=
                walkAvoidsV_trans (hreps_spec r' hr').2.some (walkAvoidsV_mono (Finset.subset_insert _ _) hw)
              exact walkAvoidsV_snd_not_mem (hmono x ⟨hwr⟩).some hxZ
          dsimp only [mid, mid_raw]
          rw [filterBagTree_bag]
          simp only [List.mem_filter, decide_eq_true_eq, mem_finsetToList]
          exact ⟨hxZ', (mem_UZ x).mpr (Or.inl hxZ)⟩
        · intro i j hi hj hne
          simp only [List.length_singleton] at hi hj; omega
      · intro w hwk
        rw [BagTree.hasVert_node, Bool.or_eq_true, memBool_fin_iff, mem_finsetToList]
        right
        rw [List.any_cons, List.any_nil, Bool.or_false, filterBagTree_hasVert, Bool.and_eq_true,
          decide_eq_true_eq]
        refine ⟨(mem_UZ w).mpr (Or.inr hwk), ?_⟩
        rw [BagTree.hasVert_node, Bool.or_eq_true, memBool_fin_iff, mem_finsetToList,
          List.any_eq_true]
        by_cases hwZ' : w ∈ Z'
        · exact Or.inl hwZ'
        · right
          have hw_Z0 : Nonempty (WalkAvoidsV H Z₀ r w) := ⟨walkAvoidsV_mono hsub hwk.some⟩
          have hw_raw : w ∈ raw := by
            simp only [raw, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
              decide_eq_true_eq, walkVBool_eq_true_iff]
            exact ⟨hwZ', hw_Z0⟩
          obtain ⟨r', hr'_mem, ⟨hw_r'⟩⟩ := dedupVertComps_covers H Z' raw w hw_raw hwZ'
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr'_mem
          have hsp := hts_spec i hi
          exact ⟨ts[i]'(hts_len ▸ hi), List.getElem_mem (hts_len ▸ hi), hsp.2.2.2.1 w ⟨hw_r'⟩⟩
      · intro w hw
        rw [BagTree.hasVert_node, Bool.or_eq_true, memBool_fin_iff, mem_finsetToList,
          List.any_cons, List.any_nil, Bool.or_false] at hw
        rcases hw with hwZ | hmid_w
        · exact Or.inl hwZ
        · rw [filterBagTree_hasVert, Bool.and_eq_true, decide_eq_true_eq] at hmid_w
          exact (mem_UZ w).mp hmid_w.1
      · intro e ⟨w, hwZ, hwk, hew⟩
        rw [BagTree.coversHyperedge_node, Bool.or_eq_true, List.any_cons, List.any_nil,
          Bool.or_false]
        right
        have heU : ∀ u : Fin H.numV, H.inc e u = true → u ∈ U_Z := fun u heu => by
          by_cases huZ : u ∈ Z
          · exact (mem_UZ u).mpr (Or.inl huZ)
          · refine (mem_UZ u).mpr (Or.inr ?_)
            by_cases huw : u = w
            · subst huw; exact hwk
            · exact ⟨walkAvoidsV_trans hwk.some (.step w hwZ ⟨Ne.symm huw, e, hew, heu⟩ (.nil u huZ))⟩
        rw [filterBagTree_coversHyperedge H U_Z e heU]
        rw [BagTree.coversHyperedge_node, Bool.or_eq_true, List.all_eq_true]
        by_cases hallZ' : ∀ u : Fin H.numV, H.inc e u = true → u ∈ Z'
        · left; intro u hu
          exact (memBool_fin_iff u _).mpr ((mem_finsetToList Z' u).mpr (hallZ' u (mem_canonSubset.mp hu)))
        · right
          obtain ⟨u, heu, huZ'⟩ : ∃ u : Fin H.numV, H.inc e u = true ∧ u ∉ Z' := by
            by_contra hn; apply hallZ'; intro x hx; by_contra hnx; exact hn ⟨x, hx, hnx⟩
          have hw_Z0 : WalkAvoidsV H Z₀ r w := walkAvoidsV_mono hsub hwk.some
          have hu_Z0 : Nonempty (WalkAvoidsV H Z₀ r u) := by
            by_cases huw : u = w
            · subst huw; exact ⟨hw_Z0⟩
            · have huZ0 : u ∉ Z₀ := fun hm => huZ' (Finset.mem_insert_of_mem hm)
              exact ⟨walkAvoidsV_trans hw_Z0 (.step w (fun h => hwZ (hsub h)) ⟨Ne.symm huw, e, hew, heu⟩ (.nil u huZ0))⟩
          have hu_raw : u ∈ raw := by
            simp only [raw, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
              decide_eq_true_eq, walkVBool_eq_true_iff]
            exact ⟨huZ', hu_Z0⟩
          obtain ⟨r', hr'_mem, ⟨hu_r'⟩⟩ := dedupVertComps_covers H Z' raw u hu_raw huZ'
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr'_mem
          have hsp := hts_spec i hi
          exact List.any_eq_true.mpr ⟨ts[i]'(hts_len ▸ hi), List.getElem_mem (hts_len ▸ hi),
            hsp.2.2.2.2.2 e ⟨u, huZ', ⟨hu_r'⟩, heu⟩⟩

/-- Any winning monotone visible vertex Cops-Robber strategy with `k` cops produces a
`TreeDecomp H` of width `≤ k - 1` (`tw(H) + 1 ≤ vc_mon(H)`). -/
theorem copsWinMonVertexGame_implies_hasTreeWidth (H : FiniteHypergraph) (k : Nat)
    (hwin : CopsWinMonVertexGame H k) : HasTreeWidth H (k - 1) := by
  cases k with
  | zero =>
      have h0 : H.numV = 0 := by
        by_contra hp
        have hpos : 0 < H.numV := Nat.pos_of_ne_zero hp
        cases hwin ⟨0, hpos⟩ with
        | caught _ _ _ hr => exact Finset.notMem_empty _ hr
        | move _ _ _ _ _ _ hlt _ _ => omega
      refine ⟨trivialTreeDecomp H, ?_⟩
      dsimp only [TreeDecomp.width, trivialTreeDecomp]
      rw [BagTree.maxBagCard_node]
      have hfin : List.finRange H.numV = [] := by simp [h0]
      have hd0 : dedupLits ([] : List (Fin H.numV)) = [] := rfl
      simp only [bagCard, hfin, hd0, List.length_nil, List.foldl_nil, Nat.max_zero]
      exact Nat.zero_le _
  | succ k' =>
      let allV := List.finRange H.numV
      let reps := dedupVertComps H ∅ allV
      have hreps_trees : ∀ r₀ ∈ reps, ∃ t_c : BagTree H.numV,
          t_c.bag = finsetToList H.numV ∅ ∧ t_c.maxBagCard ≤ k' + 1 ∧ (∀ x, t_c.LocalRI x) ∧
          (∀ w, Nonempty (WalkAvoidsV H ∅ r₀ w) → t_c.hasVert w = true) ∧
          (∀ w, t_c.hasVert w = true → w ∈ (∅ : Finset (Fin H.numV)) ∨ Nonempty (WalkAvoidsV H ∅ r₀ w)) ∧
          (∀ e, (∃ w, w ∉ (∅ : Finset (Fin H.numV)) ∧ Nonempty (WalkAvoidsV H ∅ r₀ w) ∧ H.inc e w = true) →
            t_c.coversHyperedge H e = true) := fun r₀ _ =>
        copsAux_to_bagTree H (k' + 1) (hwin r₀) (Finset.notMem_empty r₀)
      obtain ⟨ts, hts_len, hts_spec⟩ := buildChildTrees_of_forall reps hreps_trees
      let root : BagTree H.numV := .node [] ts
      let htd : TreeDecomp H :=
        { root := root
          vert_covered := fun v => by
            rw [BagTree.hasVert_node, Bool.or_eq_true, List.any_eq_true]
            right
            obtain ⟨r', hr', ⟨hw⟩⟩ := dedupVertComps_covers H ∅ allV v (List.mem_finRange v)
              (Finset.notMem_empty v)
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr'
            exact ⟨ts[i]'(hts_len ▸ hi), List.getElem_mem (hts_len ▸ hi),
              (hts_spec i hi).2.2.2.1 v ⟨hw⟩⟩
          edge_covered := fun e => by
            rw [BagTree.coversHyperedge_node, Bool.or_eq_true, List.all_eq_true]
            by_cases hnone : ∀ v : Fin H.numV, H.inc e v = false
            · left; intro v hv; exact absurd (mem_canonSubset.mp hv) (by simp [hnone v])
            · right
              have hex : ∃ v : Fin H.numV, H.inc e v = true := by
                by_contra hn; apply hnone; intro v; cases hb : H.inc e v <;> simp_all
              obtain ⟨v, hev⟩ := hex
              obtain ⟨r', hr', ⟨hw⟩⟩ := dedupVertComps_covers H ∅ allV v (List.mem_finRange v)
                (Finset.notMem_empty v)
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr'
              exact List.any_eq_true.mpr ⟨ts[i]'(hts_len ▸ hi), List.getElem_mem (hts_len ▸ hi),
                (hts_spec i hi).2.2.2.2.2 e ⟨v, Finset.notMem_empty v, ⟨hw⟩, hev⟩⟩
          running_intersection := fun v => by
            rw [BagTree.localRI_node]
            refine ⟨?_, ?_, ?_⟩
            · intro c hc
              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
              exact (hts_spec i (hts_len ▸ hi)).2.2.1 v
            · intro _ _ hvb; cases hvb
            · intro i j hi hj hne h1 h2
              exfalso
              rcases (hts_spec i (hts_len ▸ hi)).2.2.2.2.1 v h1 with hv0 | hne1
              · exact Finset.notMem_empty v hv0
              · rcases (hts_spec j (hts_len ▸ hj)).2.2.2.2.1 v h2 with hv02 | hne2
                · exact Finset.notMem_empty v hv02
                · obtain ⟨hw1⟩ := hne1
                  obtain ⟨hw2⟩ := hne2
                  exact dedupVertComps_disjoint H ∅ allV i j (reps[i]'(hts_len ▸ hi))
                    (reps[j]'(hts_len ▸ hj)) (List.getElem?_eq_getElem (hts_len ▸ hi))
                    (List.getElem?_eq_getElem (hts_len ▸ hj)) hne
                    ⟨walkAvoidsV_trans hw1 (walkAvoidsV_symm hw2)⟩ }
      refine ⟨htd, ?_⟩
      have hmax : root.maxBagCard ≤ k' + 1 := by
        rw [BagTree.maxBagCard_node]
        refine Nat.max_le.mpr ⟨by simp [bagCard, dedupLits], foldl_bagMax_le (k' + 1) 0 ts (Nat.zero_le _) ?_⟩
        intro c hc
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
        exact (hts_spec i (hts_len ▸ hi)).2.1
      change root.maxBagCard - 1 ≤ k' + 1 - 1
      omega

/-- **Exact Equivalence `tw(H) + 1 = vc_mon(H)` (`[GTT18-0BB]`):**
A hypergraph has treewidth `≤ w` iff `w + 1` cops win the monotone visible vertex
Cops-Robber game on `H` (written equivalently for `1 ≤ k` as `CopsWinMonVertexGame H k ↔ HasTreeWidth H (k - 1)`). -/
theorem copsWinMonVertexGame_iff_hasTreeWidth (H : FiniteHypergraph) (k : Nat)
    (hk : 1 ≤ k) :
    CopsWinMonVertexGame H k ↔ HasTreeWidth H (k - 1) := by
  constructor
  · exact copsWinMonVertexGame_implies_hasTreeWidth H k
  · intro htw
    have heq : k - 1 + 1 = k := by omega
    rw [← heq]
    exact hasTreeWidth_implies_copsWinMonVertexGame H (k - 1) htw

/-! ### Inline Brambles, Göring Vertex Menger, & Bellenbaum–Diestel (`[GTT18-0BB]`) -/

/-- A non-empty vertex subset `S` of `H` is connected if every two vertices of `S` are linked
by a hypergraph walk staying inside `S`. -/
def IsConnectedSet (H : FiniteHypergraph) (S : Finset (Fin H.numV)) : Prop :=
  S.Nonempty ∧ ∀ u ∈ S, ∀ v ∈ S, Nonempty (WalkAvoidsV H (Finset.univ \ S) u v)

/-- Two vertex subsets `S₁, S₂` of `H` touch if they intersect or some hyperedge meets both. -/
def HyperTouch (H : FiniteHypergraph) (S₁ S₂ : Finset (Fin H.numV)) : Prop :=
  (∃ v, v ∈ S₁ ∧ v ∈ S₂) ∨ (∃ e u w, u ∈ S₁ ∧ w ∈ S₂ ∧ H.inc e u = true ∧ H.inc e w = true)

/-- A **Bramble** on `FiniteHypergraph H`: a collection `B` of connected vertex sets such that
every pair in `B` touches (`HyperTouch`). -/
def IsBramble (H : FiniteHypergraph) (B : Finset (Finset (Fin H.numV))) : Prop :=
  (∀ S ∈ B, IsConnectedSet H S) ∧ (∀ S₁ ∈ B, ∀ S₂ ∈ B, HyperTouch H S₁ S₂)

/-- Hitting-set predicate: vertex set `X` covers bramble `B` if `X` meets every `S ∈ B`. -/
def BrambleHits {numV : Nat} (B : Finset (Finset (Fin numV))) (X : Finset (Fin numV)) : Prop :=
  ∀ S ∈ B, (S ∩ X).Nonempty

/-- Existence of a bramble on `H` of hitting order at least `k`. -/
def HasBrambleGe (H : FiniteHypergraph) (k : Nat) : Prop :=
  ∃ B : Finset (Finset (Fin H.numV)), IsBramble H B ∧ ∀ X, BrambleHits B X → k ≤ X.card

private theorem walkAvoidsV_touch (H : FiniteHypergraph) (Z₀ : Finset (Fin H.numV))
    {S₁ S₂ : Finset (Fin H.numV)} (h1 : IsConnectedSet H S₁) (h2 : IsConnectedSet H S₂)
    (hd1 : Disjoint S₁ Z₀) (hd2 : Disjoint S₂ Z₀) (htouch : HyperTouch H S₁ S₂)
    {r₁ r₂ : Fin H.numV} (hr1 : r₁ ∈ S₁) (hr2 : r₂ ∈ S₂) :
    Nonempty (WalkAvoidsV H Z₀ r₁ r₂) := by
  have sub1 : Z₀ ⊆ Finset.univ \ S₁ := fun z hz =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hc => Finset.disjoint_left.mp hd1 hc hz⟩
  have sub2 : Z₀ ⊆ Finset.univ \ S₂ := fun z hz =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hc => Finset.disjoint_left.mp hd2 hc hz⟩
  rcases htouch with ⟨w, hw1, hw2⟩ | ⟨e, u, w, hu1, hw2, heu, hew⟩
  · have p1 := walkAvoidsV_mono sub1 (h1.2 r₁ hr1 w hw1).some
    have p2 := walkAvoidsV_mono sub2 (h2.2 w hw2 r₂ hr2).some
    exact ⟨walkAvoidsV_trans p1 p2⟩
  · have p1 := walkAvoidsV_mono sub1 (h1.2 r₁ hr1 u hu1).some
    have p2 := walkAvoidsV_mono sub2 (h2.2 w hw2 r₂ hr2).some
    have huZ : u ∉ Z₀ := Finset.disjoint_left.mp hd1 hu1
    have hwZ : w ∉ Z₀ := Finset.disjoint_left.mp hd2 hw2
    by_cases huw : u = w
    · subst huw; exact ⟨walkAvoidsV_trans p1 p2⟩
    · exact ⟨walkAvoidsV_trans p1 (.step u huZ ⟨huw, e, heu, hew⟩ p2)⟩

/-- **Weak Bramble Duality (`bramble(H) ≤ vc(H)`):**
A bramble of order `≥ k + 1` blocks any `k`-cop winning strategy in the visible vertex game. -/
theorem hasBrambleGe_implies_not_copsWinVertexGame (H : FiniteHypergraph) (k : Nat)
    (hbr : HasBrambleGe H (k + 1)) : ¬ CopsWinVertexGame H k := by
  obtain ⟨B, hB, hord⟩ := hbr
  intro hwin
  have hno_empty : ¬ BrambleHits B ∅ := fun h => by
    have h0 := hord ∅ h
    rw [Finset.card_empty] at h0
    exact Nat.not_succ_le_zero k h0
  obtain ⟨S₀, hS0, hS0_disj⟩ : ∃ S₀ ∈ B, Disjoint S₀ ∅ := by
    by_contra hn
    apply hno_empty
    intro S hS
    by_contra hem
    apply hn ⟨S, hS, Finset.disjoint_empty_right S⟩
  obtain ⟨r₀, hr0⟩ := (hB.1 S₀ hS0).1
  have hstep : ∀ (Z : Finset (Fin H.numV)) (r : Fin H.numV),
      CopsWinVertexGameAux H k Z r →
      ∀ S ∈ B, r ∈ S → Disjoint S Z → False := by
    intro Z r hw
    induction hw with
    | caught Z r _ hrZ =>
        intro S _ hrS hdisj
        exact Finset.disjoint_left.mp hdisj hrS hrZ
    | move Z Z₀ r v _ hsub hlt hnext ih =>
        intro S hSB hrS hdisj
        let Z' := insert v Z₀
        have hZ'card : Z'.card < k + 1 :=
          Nat.lt_of_le_of_lt (Nat.le_trans (Finset.card_insert_le _ _) hlt) (Nat.lt_succ_self k)
        have hno_Z' : ¬ BrambleHits B Z' := fun h => by have := hord Z' h; omega
        obtain ⟨S', hS'B, hS'disj⟩ : ∃ S' ∈ B, Disjoint S' Z' := by
          by_contra hn
          apply hno_Z'
          intro T hT
          by_contra hem
          apply hn ⟨T, hT, Finset.disjoint_left.mpr fun x hxT hxZ =>
            hem ⟨x, Finset.mem_inter.mpr ⟨hxT, hxZ⟩⟩⟩
        obtain ⟨r', hr'S'⟩ := (hB.1 S' hS'B).1
        have hd1 : Disjoint S Z₀ := Finset.disjoint_of_subset_right hsub hdisj
        have hd2 : Disjoint S' Z₀ :=
          Finset.disjoint_of_subset_right (Finset.subset_insert v Z₀) hS'disj
        have hreach := walkAvoidsV_touch H Z₀ (hB.1 S hSB) (hB.1 S' hS'B) hd1 hd2
          (hB.2 S hSB S' hS'B) hrS hr'S'
        exact ih r' hreach S' hS'B hr'S' hS'disj
  exact hstep ∅ r₀ (hwin r₀) S₀ hS0 hr0 hS0_disj

/-- Symmetric graph walk avoiding vertex separator `Y` over adjacency matrix `E`. -/
inductive EWalk {n : Nat} (E : Fin n → Fin n → Bool) (Y : Finset (Fin n)) :
    Fin n → Fin n → Prop where
  | nil (u : Fin n) : u ∉ Y → EWalk E Y u u
  | step (u v w : Fin n) : u ∉ Y → E u v = true → EWalk E Y v w → EWalk E Y u w

/-- Start vertex of an `EWalk` avoids separator `Y`. -/
theorem EWalk.fst_not_mem {n : Nat} {E : Fin n → Fin n → Bool} {Y : Finset (Fin n)}
    {u v : Fin n} (h : EWalk E Y u v) : u ∉ Y := by
  cases h with | nil _ hu => exact hu | step _ _ _ hu _ _ => exact hu

/-- Transitivity of `EWalk`. -/
theorem EWalk.trans {n : Nat} {E : Fin n → Fin n → Bool} {Y : Finset (Fin n)}
    {u m v : Fin n} (h1 : EWalk E Y u m) (h2 : EWalk E Y m v) : EWalk E Y u v := by
  induction h1 with
  | nil _ _ => exact h2
  | step a b _ ha hab _ ih => exact .step a b _ ha hab (ih h2)

/-- Symmetry of `EWalk` under symmetric edge predicate `E`. -/
theorem EWalk.symm {n : Nat} {E : Fin n → Fin n → Bool} (hSym : ∀ x y, E x y = E y x)
    {Y : Finset (Fin n)} {u v : Fin n} (h : EWalk E Y u v) : EWalk E Y v u := by
  induction h with
  | nil a ha => exact .nil a ha
  | step a b _ ha hab rest ih =>
      exact ih.trans (.step b a a rest.fst_not_mem (hSym a b ▸ hab) (.nil a ha))

private theorem EWalk.mono {n : Nat} {E E' : Fin n → Fin n → Bool}
    {Y Y' : Finset (Fin n)} (hY : Y' ⊆ Y) (hE : ∀ a b, E a b = true → E' a b = true)
    {u v : Fin n} (hw : EWalk E Y u v) : EWalk E' Y' u v := by
  induction hw with
  | nil a ha => exact .nil a fun h => ha (hY h)
  | step a b c ha hab _ ih => exact .step a b c (fun h => ha (hY h)) (hE a b hab) ih

/-- Vertex separator `Y` disconnecting `A` from `B` in `E`. -/
def IsESep {n : Nat} (E : Fin n → Fin n → Bool)
    (A B Y : Finset (Fin n)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬ EWalk E Y a b

/-- Valid path sequence predicate with respect to adjacency `E`. -/
def IsEPath {n : Nat} (E : Fin n → Fin n → Bool) : List (Fin n) → Prop
  | [] => False
  | [_] => True
  | u :: v :: rest => E u v = true ∧ IsEPath E (v :: rest)

private theorem isEPath_ne_nil {n : Nat} {E : Fin n → Fin n → Bool} {p : List (Fin n)}
    (h : IsEPath E p) : p ≠ [] := by
  cases p with | nil => cases h | cons _ _ => exact List.cons_ne_nil _ _

private theorem isEPath_mono {n : Nat} {E E' : Fin n → Fin n → Bool}
    (hE : ∀ a b, E a b = true → E' a b = true) :
    ∀ {p : List (Fin n)}, IsEPath E p → IsEPath E' p
  | [], h => False.elim h
  | [_], _ => trivial
  | u :: v :: _, ⟨huv, hr⟩ => ⟨hE u v huv, isEPath_mono hE hr⟩

private theorem isEPath_append_of_adj {n : Nat} {E : Fin n → Fin n → Bool} :
    ∀ {p q : List (Fin n)} {u v : Fin n},
      IsEPath E p → IsEPath E q →
      p.getLast? = some u → q.head? = some v → E u v = true →
      IsEPath E (p ++ q)
  | [], _, _, _, hp, _, _, _, _ => False.elim hp
  | [x], q, u, v, _, hq, hl, hhd, huv => by
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst hl
      cases q with
      | nil => cases hhd
      | cons y ys =>
          simp only [List.head?_cons, Option.some.injEq] at hhd
          subst hhd
          exact ⟨huv, hq⟩
  | x :: y :: rest, q, u, v, ⟨hxy, hrest⟩, hq, hl, hhd, huv => by
      have hl' : (y :: rest).getLast? = some u := by
        simpa [List.getLast?_cons_cons] using hl
      exact ⟨hxy, isEPath_append_of_adj hrest hq hl' hhd huv⟩

private theorem isEPath_append_tail {n : Nat} {E : Fin n → Fin n → Bool}
    {p q : List (Fin n)} {u : Fin n} (hp : IsEPath E p) (hq : IsEPath E q)
    (hl : p.getLast? = some u) (hhd : q.head? = some u) :
    IsEPath E (p ++ q.tail) := by
  cases q with
  | nil => cases hhd
  | cons y ys =>
      simp only [List.head?_cons, Option.some.injEq] at hhd
      subst hhd
      cases ys with
      | nil => simpa using hp
      | cons z zs =>
          exact isEPath_append_of_adj hp hq.2 hl rfl hq.1

private theorem isEPath_reverse {n : Nat} {E : Fin n → Fin n → Bool}
    (hSym : ∀ x y, E x y = E y x) :
    ∀ {p : List (Fin n)}, IsEPath E p → IsEPath E p.reverse
  | [], h => False.elim h
  | [_], _ => trivial
  | x :: y :: rest, ⟨hxy, hr⟩ => by
      have hrev : IsEPath E (y :: rest).reverse := isEPath_reverse hSym hr
      have hhd : (y :: rest).reverse.getLast? = some y := by
        simp [List.getLast?_reverse]
      rw [List.reverse_cons]
      exact isEPath_append_of_adj hrev trivial hhd rfl (hSym x y ▸ hxy)

private theorem isEPath_ewalk_of_sub {n : Nat} {E : Fin n → Fin n → Bool}
    {Y : Finset (Fin n)} :
    ∀ {p : List (Fin n)} {u v : Fin n},
      IsEPath E p → p.head? = some u → p.getLast? = some v →
      (∀ x ∈ p, x ∉ Y) → EWalk E Y u v
  | [], _, _, hp, _, _, _ => False.elim hp
  | [x], u, v, _, hhd, hl, hno => by
      simp only [List.head?_cons, Option.some.injEq] at hhd
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst hhd; subst hl
      exact .nil x (hno x List.mem_cons_self)
  | x :: y :: rest, u, v, ⟨hxy, hrest⟩, hhd, hl, hno => by
      simp only [List.head?_cons, Option.some.injEq] at hhd
      subst hhd
      have hl' : (y :: rest).getLast? = some v := by
        simpa [List.getLast?_cons_cons] using hl
      exact .step x y v (hno x List.mem_cons_self) hxy
        (isEPath_ewalk_of_sub hrest rfl hl' fun z hz => hno z (List.mem_cons_of_mem _ hz))

private def trimToFirst {n : Nat} (C : Finset (Fin n)) : List (Fin n) → List (Fin n)
  | [] => []
  | x :: xs => if x ∈ C then [x] else x :: trimToFirst C xs

private theorem trimToFirst_head? {n : Nat} (C : Finset (Fin n)) :
    ∀ p : List (Fin n), (trimToFirst C p).head? = p.head?
  | [] => rfl
  | x :: _ => by dsimp only [trimToFirst]; split_ifs <;> rfl

private theorem trimToFirst_sub {n : Nat} (C : Finset (Fin n)) :
    ∀ {p : List (Fin n)} {x : Fin n}, x ∈ trimToFirst C p → x ∈ p
  | [], _, hx => nomatch hx
  | a :: xs, x, hx => by
      dsimp only [trimToFirst] at hx
      split_ifs at hx
      · rcases List.mem_singleton.mp hx with rfl; exact List.mem_cons_self
      · rcases List.mem_cons.mp hx with rfl | hr
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (trimToFirst_sub C hr)

private theorem trimToFirst_isEPath {n : Nat} {E : Fin n → Fin n → Bool}
    (C : Finset (Fin n)) :
    ∀ {p : List (Fin n)}, IsEPath E p → IsEPath E (trimToFirst C p)
  | [], h => False.elim h
  | [x], _ => by dsimp only [trimToFirst]; split_ifs <;> trivial
  | x :: y :: rest, ⟨hxy, hrest⟩ => by
      dsimp only [trimToFirst]
      by_cases hx : x ∈ C
      · simp only [hx, ↓reduceIte]; trivial
      · simp only [hx, ↓reduceIte]
        have hih := trimToFirst_isEPath C hrest
        by_cases hy : y ∈ C
        · simp only [trimToFirst, hy, ↓reduceIte] at hih ⊢
          exact ⟨hxy, trivial⟩
        · simp only [trimToFirst, hy, ↓reduceIte] at hih ⊢
          exact ⟨hxy, hih⟩

private theorem trimToFirst_last_mem {n : Nat} (C : Finset (Fin n)) :
    ∀ {p : List (Fin n)}, (∃ z ∈ p, z ∈ C) →
      ∃ z ∈ C, (trimToFirst C p).getLast? = some z
  | [], ⟨_, hz, _⟩ => nomatch hz
  | x :: xs, ⟨z, hz, hzC⟩ => by
      dsimp only [trimToFirst]
      by_cases hx : x ∈ C
      · simp only [hx, ↓reduceIte]; exact ⟨x, hx, rfl⟩
      · simp only [hx, ↓reduceIte]
        rcases List.mem_cons.mp hz with rfl | hzs
        · exact absurd hzC hx
        · obtain ⟨z', hz'C, hlast⟩ := trimToFirst_last_mem C ⟨z, hzs, hzC⟩
          have hne : trimToFirst C xs ≠ [] := by
            intro heq; rw [heq] at hlast; cases hlast
          refine ⟨z', hz'C, ?_⟩
          cases htr : trimToFirst C xs with
          | nil => exact absurd htr hne
          | cons _ _ => simpa [htr] using hlast

private theorem trimToFirst_mem_split {n : Nat} (C : Finset (Fin n)) :
    ∀ {p : List (Fin n)} {w : Fin n}, w ∈ trimToFirst C p →
      ∃ pref suff : List (Fin n), trimToFirst C p = pref ++ [w] ++ suff ∧
        (∀ y ∈ pref, y ∉ C) ∧ (w ∈ C → suff = [])
  | [], _, hw => nomatch hw
  | x :: xs, w, hw => by
      dsimp only [trimToFirst] at hw ⊢
      by_cases hx : x ∈ C
      · simp only [hx, ↓reduceIte] at hw ⊢
        obtain rfl := List.mem_singleton.mp hw
        refine ⟨[], [], rfl, fun _ h => False.elim (List.not_mem_nil h), fun _ => rfl⟩
      · simp only [hx, ↓reduceIte] at hw ⊢
        rcases List.mem_cons.mp hw with rfl | hwr
        · refine ⟨[], trimToFirst C xs, rfl, fun _ h => False.elim (List.not_mem_nil h),
            fun h => absurd h hx⟩
        · obtain ⟨pref, suff, heq, hp, hs⟩ := trimToFirst_mem_split C hwr
          refine ⟨x :: pref, suff, ?_, ?_, hs⟩
          · rw [heq]; simp
          · intro y hy
            rcases List.mem_cons.mp hy with rfl | hyp
            · exact hx
            · exact hp y hyp

/-- Collection `Ps` of `M` pairwise vertex-disjoint `A–B` paths in `E`. -/
def DisjointABPaths {n : Nat} (E : Fin n → Fin n → Bool)
    (A B : Finset (Fin n)) (M : Nat) (Ps : List (List (Fin n))) : Prop :=
  Ps.length = M ∧
  (∀ p ∈ Ps, IsEPath E p ∧ (∃ a ∈ A, p.head? = some a) ∧ (∃ b ∈ B, p.getLast? = some b)) ∧
  (∀ (i j : Nat) (p q : List (Fin n)), Ps[i]? = some p → Ps[j]? = some q →
    i ≠ j → ∀ x, x ∈ p → x ∉ q)

private theorem ewalk_split_uv {n : Nat} {E E' : Fin n → Fin n → Bool}
    {Y : Finset (Fin n)} {u v : Fin n}
    (hdiff : ∀ a b, E a b = true → E' a b = true ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)) :
    ∀ {a b : Fin n}, EWalk E Y a b →
      EWalk E' Y a b ∨ (EWalk E' Y a u ∧ EWalk E Y v b) ∨ (EWalk E' Y a v ∧ EWalk E Y u b)
  | a, _, .nil _ ha => Or.inl (.nil a ha)
  | a, b, .step _ x _ ha hax hrest => by
      rcases hdiff a x hax with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ewalk_split_uv hdiff hrest with h1 | ⟨h2, h3⟩ | ⟨h4, h5⟩
        · exact Or.inl (.step a x b ha h' h1)
        · exact Or.inr (Or.inl ⟨.step a x u ha h' h2, h3⟩)
        · exact Or.inr (Or.inr ⟨.step a x v ha h' h4, h5⟩)
      · exact Or.inr (Or.inl ⟨.nil a ha, hrest⟩)
      · exact Or.inr (Or.inr ⟨.nil a ha, hrest⟩)

private theorem ewalk_last_uv {n : Nat} {E E' : Fin n → Fin n → Bool}
    {Y : Finset (Fin n)} {u v : Fin n} (hSym : ∀ x y, E x y = E y x)
    (hSym' : ∀ x y, E' x y = E' y x)
    (hdiff : ∀ a b, E a b = true → E' a b = true ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u))
    {x b : Fin n} (hw : EWalk E Y x b) :
    EWalk E' Y x b ∨ EWalk E' Y u b ∨ EWalk E' Y v b := by
  rcases ewalk_split_uv hdiff (EWalk.symm hSym hw) with h1 | ⟨h2, _⟩ | ⟨h3, _⟩
  · exact Or.inl (EWalk.symm hSym' h1)
  · exact Or.inr (Or.inl (EWalk.symm hSym' h2))
  · exact Or.inr (Or.inr (EWalk.symm hSym' h3))

private theorem trimToFirst_ne_nil {n : Nat} (C : Finset (Fin n)) {p : List (Fin n)} (hp : p ≠ []) :
    trimToFirst C p ≠ [] := by
  cases p with | nil => exact absurd rfl hp | cons x xs => dsimp [trimToFirst]; split_ifs <;> simp

private theorem map_getElem?_eq_some {α β : Type} {f : α → β} {xs : List α} {i : Nat} {y : β}
    (h : GetElem?.getElem? (xs.map f) i = some y) :
    ∃ x : α, GetElem?.getElem? xs i = some x ∧ f x = y := by
  rw [List.getElem?_map] at h
  cases hx : GetElem?.getElem? xs i with
  | none => rw [hx] at h; cases h
  | some x => rw [hx] at h; exact ⟨x, rfl, Option.some.inj h⟩

private theorem isEPath_takePrefix {n : Nat} {E : Fin n → Fin n → Bool} :
    ∀ (pref : List (Fin n)) (x : Fin n) (suff : List (Fin n)),
      IsEPath E (pref ++ x :: suff) → IsEPath E (pref ++ [x])
  | [], _, _, _ => trivial
  | [_], _, _, h => ⟨h.1, trivial⟩
  | _ :: b :: _, x, suff, ⟨hab, hrest⟩ =>
      ⟨hab, isEPath_takePrefix (b :: _) x suff hrest⟩

private theorem trimToFirst_ewalk_of_not_mem {n : Nat} {E' : Fin n → Fin n → Bool}
    {C Y : Finset (Fin n)} (hYC : Y ⊆ C) {p0 : List (Fin n)} {a x : Fin n}
    (he : IsEPath E' p0) (hhd : p0.head? = some a)
    (hx : x ∈ trimToFirst C p0) (hxC : x ∉ C) : EWalk E' Y a x := by
  obtain ⟨pref, suff, heq, hpref, _⟩ := trimToFirst_mem_split C hx
  have he_tr := trimToFirst_isEPath C he
  rw [heq] at he_tr
  have hpw := isEPath_takePrefix pref x suff (by simpa [List.append_assoc] using he_tr)
  have hhd_tr : (trimToFirst C p0).head? = some a := (trimToFirst_head? C p0).symm ▸ hhd
  have hhd' : (pref ++ [x]).head? = some a := by
    cases pref with
    | nil => simpa [heq] using hhd_tr
    | cons w ws => simpa [heq] using hhd_tr
  have hl' : (pref ++ [x]).getLast? = some x := by
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
  refine isEPath_ewalk_of_sub hpw hhd' hl' fun y hy hyY => ?_
  rcases List.mem_append.mp hy with hy1 | hy2
  · exact hpref y hy1 (hYC hyY)
  · exact hxC (List.mem_singleton.mp hy2 ▸ hYC hyY)

private theorem disjoint_of_map_sub {n : Nat} {f : List (Fin n) → List (Fin n)}
    {Ps : List (List (Fin n))} (hsub : ∀ p ∈ Ps, ∀ x ∈ f p, x ∈ p)
    (hdisj : ∀ (i j : Nat) (p q : List (Fin n)), GetElem?.getElem? Ps i = some p →
      GetElem?.getElem? Ps j = some q → i ≠ j → ∀ x, x ∈ p → x ∉ q) :
    ∀ (i j : Nat) (p q : List (Fin n)), GetElem?.getElem? (Ps.map f) i = some p →
      GetElem?.getElem? (Ps.map f) j = some q → i ≠ j → ∀ x, x ∈ p → x ∉ q := by
  intro i j p q hpi hqj hij x hxp hxq
  rw [List.getElem?_map] at hpi hqj
  cases h1 : Ps[i]? with
  | none => rw [h1] at hpi; cases hpi
  | some p0 =>
      cases h2 : Ps[j]? with
      | none => rw [h2] at hqj; cases hqj
      | some q0 =>
          rw [h1] at hpi; rw [h2] at hqj
          obtain rfl := Option.some.inj hpi; obtain rfl := Option.some.inj hqj
          exact hdisj i j p0 q0 h1 h2 hij x (hsub p0 (List.mem_of_getElem? h1) x hxp)
            (hsub q0 (List.mem_of_getElem? h2) x hxq)

private theorem pigeonhole_last_surj {n : Nat} (E : Fin n → Fin n → Bool)
    (A C : Finset (Fin n)) (M : Nat) (Ps : List (List (Fin n)))
    (hP : DisjointABPaths E A C M Ps) (hC : C.card = M) :
    ∀ z ∈ C, ∃ p ∈ Ps, p.getLast? = some z ∧ ∀ q ∈ Ps, q.getLast? = some z → q = p := by
  have hi_lt : ∀ i : Fin M, i.1 < Ps.length := fun i => hP.1 ▸ i.2
  let f : Fin M → Fin n := fun i =>
    (Ps[i.1]'(hi_lt i)).getLast (isEPath_ne_nil (hP.2.1 _ (List.getElem_mem (hi_lt i))).1)
  have hflast : ∀ i : Fin M, (Ps[i.1]'(hi_lt i)).getLast? = some (f i) := fun i =>
    List.getLast?_eq_some_getLast _
  have hfC : ∀ i : Fin M, f i ∈ C := fun i => by
    obtain ⟨b, hb, hpb⟩ := (hP.2.1 _ (List.getElem_mem (hi_lt i))).2.2
    rw [hflast i] at hpb; exact Option.some.inj hpb ▸ hb
  have hinj : Function.Injective f := fun i j heq => by
    by_contra hij
    have hm_i := List.getLast_mem (isEPath_ne_nil (hP.2.1 _ (List.getElem_mem (hi_lt i))).1)
    have hm_j := List.getLast_mem (isEPath_ne_nil (hP.2.1 _ (List.getElem_mem (hi_lt j))).1)
    exact hP.2.2 i.1 j.1 _ _ (List.getElem?_eq_getElem (hi_lt i)) (List.getElem?_eq_getElem (hi_lt j))
      (fun h => hij (Fin.ext h)) (f i) hm_i (heq ▸ hm_j)
  have hcard : (Finset.univ.image f).card = M := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have himg : Finset.univ.image f = C := by
    refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) (by omega)
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact hfC i
  intro z hzC
  have hz_im : z ∈ Finset.univ.image f := himg ▸ hzC
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz_im
  refine ⟨Ps[i.1]'(hi_lt i), List.getElem_mem (hi_lt i), hflast i, fun q hq hql => ?_⟩
  obtain ⟨j, hj, hqj⟩ := List.getElem_of_mem hq
  by_cases hij : i.1 = j
  · let pi := Ps[i.1]'(hi_lt i)
    have h1 : Ps[i.1]? = some pi := List.getElem?_eq_getElem (hi_lt i)
    rw [hij, List.getElem?_eq_getElem hj, hqj] at h1
    exact Option.some.inj h1
  · exact absurd (List.mem_of_getLast? hql)
      (hP.2.2 i.1 j _ q (List.getElem?_eq_getElem (hi_lt i)) (hqj ▸ List.getElem?_eq_getElem hj)
        hij (f i) (List.mem_of_getLast? (hflast i)))

private theorem disjointABPaths_reverse {n : Nat} {E : Fin n → Fin n → Bool}
    (hSym : ∀ x y, E x y = E y x) {A B : Finset (Fin n)} {M : Nat}
    {Ps : List (List (Fin n))} (hP : DisjointABPaths E A B M Ps) :
    DisjointABPaths E B A M (Ps.map List.reverse) :=
  ⟨by simp [hP.1],
   fun p hp => by
     obtain ⟨p₀, hp0, rfl⟩ := List.mem_map.mp hp
     obtain ⟨he, ⟨a, ha, hhd⟩, ⟨b, hb, hlast⟩⟩ := hP.2.1 p₀ hp0
     exact ⟨isEPath_reverse hSym he, ⟨b, hb, by simpa [List.head?_reverse] using hlast⟩,
       ⟨a, ha, by simpa [List.getLast?_reverse] using hhd⟩⟩,
   disjoint_of_map_sub (fun _ _ _ h => List.mem_reverse.mp h) hP.2.2⟩

private theorem ewalk_hits_of_sep {n : Nat} {E : Fin n → Fin n → Bool}
    {C S : Finset (Fin n)} {a : Fin n} :
    ∀ {b : Fin n}, EWalk E S a b →
      (∀ y ∈ C, ¬ EWalk E S a y) → EWalk E (C ∪ S) a b
  | _, .nil a ha, hno => .nil a fun h =>
      (Finset.mem_union.mp h).elim (fun hC => hno a hC (.nil a ha)) ha
  | b, .step a x _ ha hax hrest, hno =>
      .step a x b (fun h => (Finset.mem_union.mp h).elim (fun hC => hno a hC (.nil a ha)) ha)
        hax (ewalk_hits_of_sep hrest fun y hy hxy => hno y hy (.step a x y ha hax hxy))

private def edgeCount {n : Nat} (E : Fin n → Fin n → Bool) : Nat :=
  (Finset.univ.filter fun p : Fin n × Fin n => E p.1 p.2 = true).card

private noncomputable def pickPathLast {n : Nat} (Ps : List (List (Fin n))) (z : Fin n) :
    List (Fin n) :=
  (Ps.find? fun p => decide (p.getLast? = some z)).getD []

private noncomputable def pickPathHead {n : Nat} (Ps : List (List (Fin n))) (z : Fin n) :
    List (Fin n) :=
  (Ps.find? fun p => decide (p.head? = some z)).getD []

private theorem pickPathLast_spec {n : Nat} {Ps : List (List (Fin n))} {z : Fin n}
    (hex : ∃ p ∈ Ps, p.getLast? = some z) :
    pickPathLast Ps z ∈ Ps ∧ (pickPathLast Ps z).getLast? = some z := by
  cases hf : Ps.find? (fun p => decide (p.getLast? = some z)) with
  | none =>
      exfalso; obtain ⟨p, hp, hpl⟩ := hex
      have := List.find?_eq_none.mp hf p hp; simp [hpl] at this
  | some p =>
      have hmem := List.mem_of_find?_eq_some hf
      have hdec := List.find?_some (p := fun (q : List (Fin n)) => decide (q.getLast? = some z)) hf
      simpa [pickPathLast, hf] using And.intro hmem (of_decide_eq_true hdec)

private theorem pickPathHead_spec {n : Nat} {Ps : List (List (Fin n))} {z : Fin n}
    (hex : ∃ p ∈ Ps, p.head? = some z) :
    pickPathHead Ps z ∈ Ps ∧ (pickPathHead Ps z).head? = some z := by
  cases hf : Ps.find? (fun p => decide (p.head? = some z)) with
  | none =>
      exfalso; obtain ⟨p, hp, hpl⟩ := hex
      have := List.find?_eq_none.mp hf p hp; simp [hpl] at this
  | some p =>
      have hmem := List.mem_of_find?_eq_some hf
      have hdec := List.find?_some (p := fun (q : List (Fin n)) => decide (q.head? = some z)) hf
      simpa [pickPathHead, hf] using And.intro hmem (of_decide_eq_true hdec)

private theorem goring_menger_aux (n : Nat) :
    ∀ (m : Nat) (E : Fin n → Fin n → Bool),
      (∀ x y, E x y = E y x) → (∀ x, E x x = false) → edgeCount E ≤ m →
      ∀ (A B : Finset (Fin n)) (M : Nat),
        (∀ Y : Finset (Fin n), IsESep E A B Y → M ≤ Y.card) →
        ∃ Ps : List (List (Fin n)), DisjointABPaths E A B M Ps := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro E hSym hIrr hm A B M hSep
      by_cases hex : ∃ u v : Fin n, E u v = true
      · obtain ⟨u, v, huv⟩ := hex
        let E' : Fin n → Fin n → Bool := fun x y =>
          if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then false else E x y
        have hSym' : ∀ x y, E' x y = E' y x := fun x y => by
          dsimp only [E']
          by_cases h1 : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
          · have h2 : (y = u ∧ x = v) ∨ (y = v ∧ x = u) :=
              h1.elim (fun a => Or.inr ⟨a.2, a.1⟩) (fun a => Or.inl ⟨a.2, a.1⟩)
            simp [h1, h2]
          · have h2 : ¬ ((y = u ∧ x = v) ∨ (y = v ∧ x = u)) := fun a =>
              h1 (a.elim (fun b => Or.inr ⟨b.2, b.1⟩) (fun b => Or.inl ⟨b.2, b.1⟩))
            simp [h1, h2, hSym x y]
        have hIrr' : ∀ x, E' x x = false := fun x => by
          dsimp only [E']; split_ifs <;> [rfl; exact hIrr x]
        have hE'_sub : ∀ x y, E' x y = true → E x y = true := fun x y h => by
          dsimp only [E'] at h; split_ifs at h; exact h
        have hlt_cnt : edgeCount E' < m := by
          refine Nat.lt_of_lt_of_le (Finset.card_lt_card ⟨fun p hp => ?_, fun hsub => ?_⟩) hm
          · rw [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hE'_sub p.1 p.2 hp.2⟩
          · have hm_in : (u, v) ∈ Finset.univ.filter (fun p : Fin n × Fin n => E p.1 p.2 = true) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
            have hc := (Finset.mem_filter.mp (hsub hm_in)).2; simp [E'] at hc
        by_cases hAll' : ∀ Y : Finset (Fin n), IsESep E' A B Y → M ≤ Y.card
        · obtain ⟨Ps, hP⟩ := ih (edgeCount E') hlt_cnt E' hSym' hIrr' (Nat.le_refl _) A B M hAll'
          exact ⟨Ps, hP.1, fun p hp => ⟨isEPath_mono hE'_sub (hP.2.1 p hp).1, (hP.2.1 p hp).2⟩, hP.2.2⟩
        · obtain ⟨Y, hSepY, hYlt⟩ : ∃ Y : Finset (Fin n), IsESep E' A B Y ∧ Y.card < M := by
            by_contra hn; apply hAll'; intro Y hY; by_contra hlt; apply hn ⟨Y, hY, Nat.lt_of_not_le hlt⟩
          have hsep_of_ins : ∀ x, (∀ a b, E a b = true → a ∉ insert x Y → b ∉ insert x Y →
              E' a b = true) → IsESep E A B (insert x Y) := by
            intro x hno a ha b hb hw
            have hconv : ∀ {c e}, EWalk E (insert x Y) c e → EWalk E' Y c e := by
              intro c e hwk
              induction hwk with
              | nil c hc => exact .nil c (fun h => hc (Finset.mem_insert_of_mem h))
              | step c d e hc hcd hrest ihw =>
                  exact .step c d e (fun h => hc (Finset.mem_insert_of_mem h))
                    (hno c d hcd hc (EWalk.fst_not_mem hrest)) ihw
            exact hSepY a ha b hb (hconv hw)
          have hsep_u : IsESep E A B (insert u Y) := hsep_of_ins u fun a b hab ha hb => by
            dsimp only [E']; split_ifs with h
            · rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · exact absurd (Finset.mem_insert_self _ _) ha
              · exact absurd (Finset.mem_insert_self _ _) hb
            · exact hab
          have hsep_v : IsESep E A B (insert v Y) := hsep_of_ins v fun a b hab ha hb => by
            dsimp only [E']; split_ifs with h
            · rcases h with ⟨_, rfl⟩ | ⟨rfl, _⟩
              · exact absurd (Finset.mem_insert_self _ _) hb
              · exact absurd (Finset.mem_insert_self _ _) ha
            · exact hab
          have hMu := hSep (insert u Y) hsep_u
          have hMv := hSep (insert v Y) hsep_v
          have huY : u ∉ Y := fun hu => by rw [Finset.insert_eq_of_mem hu] at hMu; omega
          have hvY : v ∉ Y := fun hv => by rw [Finset.insert_eq_of_mem hv] at hMv; omega
          have hY_eq : Y.card + 1 = M := by have := Finset.card_insert_of_notMem huY; omega
          have hno_sepY : ¬ IsESep E A B Y := fun h => by have := hSep Y h; omega
          obtain ⟨a₀, ha0, b₀, hb0, hw0⟩ : ∃ a ∈ A, ∃ b ∈ B, EWalk E Y a b := by
            by_contra hn; apply hno_sepY; intro a ha b hb hw; exact hn ⟨a, ha, b, hb, hw⟩
          have hdiff : ∀ a b, E a b = true → E' a b = true ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
            intro a b hab; dsimp only [E']
            by_cases h : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
            · exact Or.inr h
            · exact Or.inl (by simp [h, hab])
          have hsplit : ∃ u₀ v₀ : Fin n, E u₀ v₀ = true ∧ (u₀ = u ∧ v₀ = v ∨ u₀ = v ∧ v₀ = u) ∧
              EWalk E' Y a₀ u₀ ∧ EWalk E' Y v₀ b₀ := by
            rcases ewalk_split_uv hdiff hw0 with h' | ⟨hau, hvb⟩ | ⟨hav, hub⟩
            · exact absurd h' (hSepY a₀ ha0 b₀ hb0)
            · rcases ewalk_last_uv hSym hSym' hdiff hvb with h1 | h2 | h3
              · exact ⟨u, v, huv, Or.inl ⟨rfl, rfl⟩, hau, h1⟩
              · exact absurd (hau.trans h2) (hSepY a₀ ha0 b₀ hb0)
              · exact ⟨u, v, huv, Or.inl ⟨rfl, rfl⟩, hau, h3⟩
            · rcases ewalk_last_uv hSym hSym' hdiff hub with h1 | h2 | h3
              · exact ⟨v, u, hSym u v ▸ huv, Or.inr ⟨rfl, rfl⟩, hav, h1⟩
              · exact ⟨v, u, hSym u v ▸ huv, Or.inr ⟨rfl, rfl⟩, hav, h2⟩
              · exact absurd (hav.trans h3) (hSepY a₀ ha0 b₀ hb0)
          obtain ⟨u₀, v₀, hu0v0, huv0_eq, hau0, hv0b⟩ := hsplit
          have hu0v0_ne : u₀ ≠ v₀ := fun heq => by subst heq; rw [hIrr] at hu0v0; cases hu0v0
          have hu0Y : u₀ ∉ Y := huv0_eq.elim (fun h => h.1 ▸ huY) (fun h => h.1 ▸ hvY)
          have hv0Y : v₀ ∉ Y := huv0_eq.elim (fun h => h.2 ▸ hvY) (fun h => h.2 ▸ huY)
          have hno_av0 : ∀ a ∈ A, ¬ EWalk E' Y a v₀ := fun a ha haw =>
            hSepY a ha b₀ hb0 (haw.trans hv0b)
          have hno_u0b : ∀ b ∈ B, ¬ EWalk E' Y u₀ b := fun b hb hwb =>
            hSepY a₀ ha0 b hb (hau0.trans hwb)
          have hdiff0 : ∀ a b, E a b = true → E' a b = true ∨ (a = u₀ ∧ b = v₀) ∨ (a = v₀ ∧ b = u₀) :=
            fun a b hab => by
              rcases hdiff a b hab with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl h
              · rcases huv0_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h1, h2]
              · rcases huv0_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h1, h2]
          have hL_sep : ∀ S : Finset (Fin n), IsESep E' A (insert u₀ Y) S → M ≤ S.card := by
            intro S hS; apply hSep S; intro a ha b hb hw
            rcases ewalk_split_uv hdiff0 hw with h' | ⟨h1, _⟩ | ⟨h2, _⟩
            · exact hSepY a ha b hb (EWalk.mono Finset.subset_union_left (fun _ _ => id)
                (ewalk_hits_of_sep h' fun y hy => hS a ha y (Finset.mem_insert_of_mem hy)))
            · exact hS a ha u₀ (Finset.mem_insert_self _ _) h1
            · exact hno_av0 a ha (EWalk.mono Finset.subset_union_left (fun _ _ => id)
                (ewalk_hits_of_sep h2 fun y hy => hS a ha y (Finset.mem_insert_of_mem hy)))
          have hR_sep : ∀ T : Finset (Fin n), IsESep E' (insert v₀ Y) B T → M ≤ T.card := by
            intro T hT; apply hSep T; intro a ha b hb hw
            have hT' : ∀ z ∈ insert v₀ Y, ¬ EWalk E' T b z := fun z hz h =>
              hT z hz b hb (EWalk.symm hSym' h)
            rcases ewalk_split_uv hdiff0 (EWalk.symm hSym hw) with h' | ⟨h1, _⟩ | ⟨h2, _⟩
            · exact hSepY a ha b hb (EWalk.symm hSym' (EWalk.mono Finset.subset_union_left
                (fun _ _ => id) (ewalk_hits_of_sep h' fun y hy => hT' y (Finset.mem_insert_of_mem hy))))
            · exact hno_u0b b hb (EWalk.symm hSym' (EWalk.mono Finset.subset_union_left
                (fun _ _ => id) (ewalk_hits_of_sep h1 fun y hy => hT' y (Finset.mem_insert_of_mem hy))))
            · exact hT' v₀ (Finset.mem_insert_self _ _) h2
          obtain ⟨PsL0, hPL0⟩ := ih (edgeCount E') hlt_cnt E' hSym' hIrr' (Nat.le_refl _)
            A (insert u₀ Y) M hL_sep
          obtain ⟨PsR0, hPR0⟩ := ih (edgeCount E') hlt_cnt E' hSym' hIrr' (Nat.le_refl _)
            (insert v₀ Y) B M hR_sep
          let trimL : List (Fin n) → List (Fin n) := trimToFirst (insert u₀ Y)
          let trimR : List (Fin n) → List (Fin n) := fun q => (trimToFirst (insert v₀ Y) q.reverse).reverse
          let PsL := PsL0.map trimL
          let PsR := PsR0.map trimR
          have hPL : DisjointABPaths E' A (insert u₀ Y) M PsL :=
            ⟨by simp [PsL, hPL0.1],
             fun p hp => by
               obtain ⟨p₀, hp0, rfl⟩ := List.mem_map.mp hp
               obtain ⟨he, ⟨a, ha, hhd⟩, ⟨b, hb, hl⟩⟩ := hPL0.2.1 p₀ hp0
               exact ⟨trimToFirst_isEPath _ he, ⟨a, ha, by rwa [trimToFirst_head?]⟩,
                 trimToFirst_last_mem _ ⟨b, List.mem_of_getLast? hl, hb⟩⟩,
             disjoint_of_map_sub (fun _ _ _ hx => trimToFirst_sub _ hx) hPL0.2.2⟩
          have hPR_rev : DisjointABPaths E' B (insert v₀ Y) M (PsR.map List.reverse) := by
            have hPR0_rev := disjointABPaths_reverse hSym' hPR0
            have heq_map : PsR.map List.reverse = (PsR0.map List.reverse).map (trimToFirst (insert v₀ Y)) := by
              simp [PsR, trimR, List.map_map, Function.comp]
            rw [heq_map]
            exact ⟨by simp [hPR0.1],
              fun p hp => by
                obtain ⟨p₀, hp0, rfl⟩ := List.mem_map.mp hp
                obtain ⟨he, ⟨b, hb, hhd⟩, ⟨z, hz, hl⟩⟩ := hPR0_rev.2.1 p₀ hp0
                exact ⟨trimToFirst_isEPath _ he, ⟨b, hb, by rwa [trimToFirst_head?]⟩,
                  trimToFirst_last_mem _ ⟨z, List.mem_of_getLast? hl, hz⟩⟩,
              disjoint_of_map_sub (fun _ _ _ hx => trimToFirst_sub _ hx) hPR0_rev.2.2⟩
          have hPR : DisjointABPaths E' (insert v₀ Y) B M PsR := by
            simpa [List.map_map, Function.comp] using disjointABPaths_reverse hSym' hPR_rev
          have hCu : (insert u₀ Y).card = M := by rw [Finset.card_insert_of_notMem hu0Y, hY_eq]
          have hCv : (insert v₀ Y).card = M := by rw [Finset.card_insert_of_notMem hv0Y, hY_eq]
          have hsurjL := pigeonhole_last_surj E' A (insert u₀ Y) M PsL hPL hCu
          have hsurjR_rev := pigeonhole_last_surj E' B (insert v₀ Y) M (PsR.map List.reverse) hPR_rev hCv
          let getP (z : Fin n) := pickPathLast PsL z
          let getQ (z : Fin n) := pickPathHead PsR z
          have hgetP_spec : ∀ z ∈ insert u₀ Y, getP z ∈ PsL ∧ (getP z).getLast? = some z := fun z hz =>
            pickPathLast_spec (let ⟨p, hp, hpl, _⟩ := hsurjL z hz; ⟨p, hp, hpl⟩)
          have hgetQ_spec : ∀ z ∈ insert v₀ Y, getQ z ∈ PsR ∧ (getQ z).head? = some z := fun z hz =>
            pickPathHead_spec (by
              obtain ⟨qr, hqr, hqrl, _⟩ := hsurjR_rev z hz
              obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hqr
              exact ⟨q, hq, by simpa [List.getLast?_reverse] using hqrl⟩)
          have hP_uniq : ∀ i j, i ∈ insert u₀ Y → j ∈ insert u₀ Y → i ≠ j →
              ∀ x, x ∈ getP i → x ∉ getP j := fun i j hi hj hij x hxi hxj => by
            obtain ⟨hpi, hpil⟩ := hgetP_spec i hi; obtain ⟨hpj, hpjl⟩ := hgetP_spec j hj
            obtain ⟨a, ha, hai⟩ := List.getElem_of_mem hpi; obtain ⟨b, hb, hbj⟩ := List.getElem_of_mem hpj
            have hab : a ≠ b := fun h => by
              subst h; rw [← hai] at hpil; rw [← hbj] at hpjl
              exact hij (Option.some.inj (hpil.symm.trans hpjl))
            exact hPL.2.2 a b _ _ (hai ▸ List.getElem?_eq_getElem ha)
              (hbj ▸ List.getElem?_eq_getElem hb) hab x hxi hxj
          have hQ_uniq : ∀ i j, i ∈ insert v₀ Y → j ∈ insert v₀ Y → i ≠ j →
              ∀ x, x ∈ getQ i → x ∉ getQ j := fun i j hi hj hij x hxi hxj => by
            obtain ⟨hqi, hqih⟩ := hgetQ_spec i hi; obtain ⟨hqj, hqjh⟩ := hgetQ_spec j hj
            obtain ⟨a, ha, hai⟩ := List.getElem_of_mem hqi; obtain ⟨b, hb, hbj⟩ := List.getElem_of_mem hqj
            have hab : a ≠ b := fun h => by
              subst h; rw [← hai] at hqih; rw [← hbj] at hqjh
              exact hij (Option.some.inj (hqih.symm.trans hqjh))
            exact hPR.2.2 a b _ _ (hai ▸ List.getElem?_eq_getElem ha)
              (hbj ▸ List.getElem?_eq_getElem hb) hab x hxi hxj
          have hP_reach : ∀ z ∈ insert u₀ Y, ∀ x ∈ getP z,
              (x ∈ insert u₀ Y → x = z) ∧ (x ∉ insert u₀ Y → ∃ a ∈ A, EWalk E' Y a x) := by
            intro z hz x hx
            obtain ⟨hp, hpl⟩ := hgetP_spec z hz
            obtain ⟨p₀, hp0_mem, hp0_eq⟩ := List.mem_map.mp hp
            have hxp0 : x ∈ trimL p₀ := hp0_eq ▸ hx
            obtain ⟨he0, ⟨a0, ha0, hhd0⟩, _⟩ := hPL0.2.1 p₀ hp0_mem
            refine ⟨fun hx_in => ?_, fun hx_out =>
              ⟨a0, ha0, trimToFirst_ewalk_of_not_mem (Finset.subset_insert u₀ Y) he0 hhd0 hxp0 hx_out⟩⟩
            obtain ⟨pref, suff, heq, _, hsuff⟩ := trimToFirst_mem_split (insert u₀ Y) hxp0
            rw [hsuff hx_in, List.append_nil] at heq
            have hpl' : (trimL p₀).getLast? = some z := hp0_eq ▸ hpl
            dsimp only [trimL] at hpl'
            rw [heq, List.getLast?_append] at hpl'; simp at hpl'; exact hpl'
          have hQ_reach : ∀ z ∈ insert v₀ Y, ∀ x ∈ getQ z,
              (x ∈ insert v₀ Y → x = z) ∧ (x ∉ insert v₀ Y → ∃ b ∈ B, EWalk E' Y x b) := by
            intro z hz x hx
            obtain ⟨hq, hqh⟩ := hgetQ_spec z hz
            obtain ⟨q₀, hq0_mem, hq0_eq⟩ := List.mem_map.mp hq
            have hqr_in : x ∈ trimToFirst (insert v₀ Y) q₀.reverse := by
              rw [← hq0_eq] at hx; exact List.mem_reverse.mp hx
            have hq0_rev_mem : q₀.reverse ∈ PsR0.map List.reverse := List.mem_map.mpr ⟨q₀, hq0_mem, rfl⟩
            obtain ⟨he0, ⟨b0, hb0, hhd0⟩, _⟩ := (disjointABPaths_reverse hSym' hPR0).2.1 q₀.reverse hq0_rev_mem
            refine ⟨fun hx_in => ?_, fun hx_out =>
              ⟨b0, hb0, EWalk.symm hSym'
                (trimToFirst_ewalk_of_not_mem (Finset.subset_insert v₀ Y) he0 hhd0 hqr_in hx_out)⟩⟩
            obtain ⟨pref, suff, heq, _, hsuff⟩ := trimToFirst_mem_split (insert v₀ Y) hqr_in
            rw [hsuff hx_in, List.append_nil] at heq
            have hl : (trimToFirst (insert v₀ Y) q₀.reverse).getLast? = some z := by
              have hq0_hd : (trimR q₀).head? = some z := hq0_eq ▸ hqh
              simpa [trimR, List.getLast?_reverse] using hq0_hd
            rw [heq, List.getLast?_append] at hl; simp at hl; exact hl
          have hPQ_disj : ∀ i ∈ insert u₀ Y, ∀ j ∈ insert v₀ Y,
              ∀ x ∈ getP i, x ∈ getQ j → i ∈ Y ∧ j ∈ Y ∧ i = j ∧ x = i := by
            intro i hi j hj x hxp hxq
            have hP_r := hP_reach i hi x hxp
            have hQ_r := hQ_reach j hj x hxq
            by_cases hxY : x ∈ Y
            · have hi_eq := hP_r.1 (Finset.mem_insert_of_mem hxY)
              have hj_eq := hQ_r.1 (Finset.mem_insert_of_mem hxY)
              exact ⟨hi_eq ▸ hxY, hj_eq ▸ hxY, hi_eq.symm.trans hj_eq, hi_eq⟩
            · exfalso
              by_cases hxu : x = u₀
              · subst hxu
                obtain ⟨b, hb, hwb⟩ := hQ_r.2 fun h => (Finset.mem_insert.mp h).elim hu0v0_ne hu0Y
                exact hno_u0b b hb hwb
              · obtain ⟨a, ha, hwa⟩ := hP_r.2 fun h => (Finset.mem_insert.mp h).elim hxu hxY
                by_cases hxv : x = v₀
                · subst hxv; exact hno_av0 a ha hwa
                · obtain ⟨b, hb, hwb⟩ := hQ_r.2 fun h => (Finset.mem_insert.mp h).elim hxv hxY
                  exact hSepY a ha b hb (hwa.trans hwb)
          have hpair_disj : ∀ iL iR jL jR, iL ∈ insert u₀ Y → iR ∈ insert v₀ Y →
              jL ∈ insert u₀ Y → jR ∈ insert v₀ Y →
              iL ≠ jL → iR ≠ jR → iL ≠ jR → jL ≠ iR →
              ∀ x, (x ∈ getP iL ∨ x ∈ getQ iR) → (x ∈ getP jL ∨ x ∈ getQ jR) → False := by
            intro iL iR jL jR hiL hiR hjL hjR hLL hRR hLR hRL x hx1 hx2
            rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2
            · exact hP_uniq iL jL hiL hjL hLL x h1 h2
            · exact hLR (hPQ_disj iL hiL jR hjR x h1 h2).2.2.1
            · exact hRL (hPQ_disj jL hjL iR hiR x h2 h1).2.2.1
            · exact hQ_uniq iR jR hiR hjR hRR x h1 h2
          let yList := finsetToList n Y
          let pathsY := yList.map fun y => getP y ++ (getQ y).tail
          let Ps := (getP u₀ ++ getQ v₀) :: pathsY
          refine ⟨Ps, ?_, ?_, ?_⟩
          · simp [Ps, pathsY, yList, length_finsetToList]; omega
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hmem
            · obtain ⟨hp0, hpl⟩ := hgetP_spec u₀ (Finset.mem_insert_self _ _)
              obtain ⟨hq0, hqh⟩ := hgetQ_spec v₀ (Finset.mem_insert_self _ _)
              obtain ⟨hep, ha, _⟩ := hPL.2.1 (getP u₀) hp0
              obtain ⟨heq, _, hb⟩ := hPR.2.1 (getQ v₀) hq0
              refine ⟨isEPath_append_of_adj (isEPath_mono hE'_sub hep)
                (isEPath_mono hE'_sub heq) hpl hqh hu0v0, ?_, ?_⟩
              · cases hp1 : getP u₀ with
                | nil => rw [hp1] at hpl; cases hpl
                | cons _ _ => simpa [hp1] using ha
              · cases hq1 : getQ v₀ with
                | nil => rw [hq1] at hqh; cases hqh
                | cons _ _ => simpa [hq1, List.getLast?_append_of_ne_nil] using hb
            · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hmem
              have hyY := (mem_finsetToList Y y).mp hy
              obtain ⟨hp0, hpl⟩ := hgetP_spec y (Finset.mem_insert_of_mem hyY)
              obtain ⟨hq0, hqh⟩ := hgetQ_spec y (Finset.mem_insert_of_mem hyY)
              obtain ⟨hep, ha, _⟩ := hPL.2.1 (getP y) hp0
              obtain ⟨heq, _, hb⟩ := hPR.2.1 (getQ y) hq0
              refine ⟨isEPath_append_tail (isEPath_mono hE'_sub hep)
                (isEPath_mono hE'_sub heq) hpl hqh, ?_, ?_⟩
              · cases hp1 : getP y with
                | nil => rw [hp1] at hpl; cases hpl
                | cons _ _ => simpa [hp1] using ha
              · cases hq1 : getQ y with
                | nil => rw [hq1] at hqh; cases hqh
                | cons y' ys =>
                    have hy' : y' = y := Option.some.inj (by simpa [hq1] using hqh)
                    subst hy'
                    cases ys with
                    | nil =>
                        simp only [List.tail_cons, List.append_nil]
                        obtain ⟨b, hbB, hbl⟩ := hb
                        simp [hq1] at hbl
                        rw [← hbl] at hbB
                        exact ⟨y', hbB, hpl⟩
                    | cons _ _ => simpa [hq1, List.getLast?_append_of_ne_nil] using hb
          · have hnd_y : yList.Nodup := nodup_finsetToList Y
            have hmem_pair : ∀ (p q : List (Fin n)) (x : Fin n),
                x ∈ p ++ q.tail → x ∈ p ∨ x ∈ q := fun p q x hx =>
              (List.mem_append.mp hx).elim Or.inl fun h => Or.inr (List.mem_of_mem_tail h)
            intro i j p q hpi hqj hij x hxp hxq
            cases i with
            | zero =>
                simp only [Ps, List.getElem?_cons_zero, Option.some.injEq] at hpi; subst hpi
                cases j with
                | zero => exact absurd rfl hij
                | succ j' =>
                    simp only [Ps, List.getElem?_cons_succ] at hqj
                    obtain ⟨yj, hyj, rfl⟩ := map_getElem?_eq_some hqj
                    have hyjY := (mem_finsetToList Y yj).mp (List.mem_of_getElem? hyj)
                    exact hpair_disj u₀ v₀ yj yj (Finset.mem_insert_self _ _)
                      (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hyjY)
                      (Finset.mem_insert_of_mem hyjY) (fun h => hu0Y (h ▸ hyjY))
                      (fun h => hv0Y (h ▸ hyjY)) (fun h => hu0Y (h ▸ hyjY))
                      (fun h => hv0Y (h.symm ▸ hyjY)) x (List.mem_append.mp hxp)
                      (hmem_pair _ _ x hxq)
            | succ i' =>
                simp only [Ps, List.getElem?_cons_succ] at hpi
                obtain ⟨yi, hyi, rfl⟩ := map_getElem?_eq_some hpi
                have hyiY := (mem_finsetToList Y yi).mp (List.mem_of_getElem? hyi)
                cases j with
                | zero =>
                    simp only [Ps, List.getElem?_cons_zero, Option.some.injEq] at hqj; subst hqj
                    exact hpair_disj yi yi u₀ v₀ (Finset.mem_insert_of_mem hyiY)
                      (Finset.mem_insert_of_mem hyiY) (Finset.mem_insert_self _ _)
                      (Finset.mem_insert_self _ _) (fun h => hu0Y (h.symm ▸ hyiY))
                      (fun h => hv0Y (h.symm ▸ hyiY)) (fun h => hv0Y (h.symm ▸ hyiY))
                      (fun h => hu0Y (h ▸ hyiY)) x (hmem_pair _ _ x hxp) (List.mem_append.mp hxq)
                | succ j' =>
                    simp only [Ps, List.getElem?_cons_succ] at hqj
                    obtain ⟨yj, hyj, rfl⟩ := map_getElem?_eq_some hqj
                    have hyjY := (mem_finsetToList Y yj).mp (List.mem_of_getElem? hyj)
                    have hi_lt := (List.getElem?_eq_some_iff.mp hyi).1
                    have hj_lt := (List.getElem?_eq_some_iff.mp hyj).1
                    have hne_y : yi ≠ yj := fun h => by
                      have heq_idx : yList[i']'hi_lt = yList[j']'hj_lt := Option.some.inj (by
                        rw [← List.getElem?_eq_getElem hi_lt, ← List.getElem?_eq_getElem hj_lt, hyi, hyj, h])
                      exact hij (congrArg Nat.succ (congrArg Fin.val
                        ((List.nodup_iff_injective_getElem.mp hnd_y)
                          (a₁ := ⟨i', hi_lt⟩) (a₂ := ⟨j', hj_lt⟩) heq_idx)))
                    exact hpair_disj yi yi yj yj (Finset.mem_insert_of_mem hyiY)
                      (Finset.mem_insert_of_mem hyiY) (Finset.mem_insert_of_mem hyjY)
                      (Finset.mem_insert_of_mem hyjY) hne_y hne_y hne_y hne_y.symm x
                      (hmem_pair _ _ x hxp) (hmem_pair _ _ x hxq)
      · have hsep_ab : IsESep E A B (A ∩ B) := fun a ha b hb hw => by
          cases hw with
          | nil _ ha_nin => exact ha_nin (Finset.mem_inter.mpr ⟨ha, hb⟩)
          | step _ v _ _ hav _ => exact hex ⟨a, v, hav⟩
        have hM_le := hSep (A ∩ B) hsep_ab
        let xs := (finsetToList n (A ∩ B)).take M
        refine ⟨xs.map (fun x => [x]), ?_, ?_, ?_⟩
        · simp [xs, List.length_take, length_finsetToList]; exact hM_le
        · intro p hp
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
          have hxAB := (mem_finsetToList (A ∩ B) x).mp (List.mem_of_mem_take hx)
          exact ⟨trivial, ⟨x, (Finset.mem_inter.mp hxAB).1, rfl⟩,
            ⟨x, (Finset.mem_inter.mp hxAB).2, rfl⟩⟩
        · intro i j p q hpi hqj hij x hxp hxq
          obtain ⟨xi, hxi, hpxi⟩ := map_getElem?_eq_some hpi
          obtain ⟨xj, hxj, hqxj⟩ := map_getElem?_eq_some hqj
          have hx_eq : xi = xj := by
            rw [← hpxi] at hxp; rw [← hqxj] at hxq
            exact (List.mem_singleton.mp hxp).symm.trans (List.mem_singleton.mp hxq)
          have hnd : xs.Nodup := (nodup_finsetToList (A ∩ B)).take
          have hi_lt := (List.getElem?_eq_some_iff.mp hxi).1
          have hj_lt := (List.getElem?_eq_some_iff.mp hxj).1
          have heq_ij : xs[i]'hi_lt = xs[j]'hj_lt := Option.some.inj (by
            rw [← List.getElem?_eq_getElem hi_lt, ← List.getElem?_eq_getElem hj_lt, hxi, hxj, hx_eq])
          exact hij (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
            (a₁ := ⟨i, hi_lt⟩) (a₂ := ⟨j, hj_lt⟩) heq_ij))

/-- **Inline Göring Vertex Menger Theorem (`[GTT18-0BB]`):**
if every `(A, B)`-vertex separator in a finite undirected graph `E` has cardinality at least
`M`, then there exist `M` pairwise vertex-disjoint `A–B` paths. -/
theorem goring_menger {n : Nat} (E : Fin n → Fin n → Bool)
    (hSym : ∀ x y, E x y = E y x) (hIrr : ∀ x, E x x = false)
    (A B : Finset (Fin n)) (M : Nat)
    (hSep : ∀ Y : Finset (Fin n), IsESep E A B Y → M ≤ Y.card) :
    ∃ Ps : List (List (Fin n)), DisjointABPaths E A B M Ps :=
  goring_menger_aux n (edgeCount E) E hSym hIrr (Nat.le_refl _) A B M hSep
