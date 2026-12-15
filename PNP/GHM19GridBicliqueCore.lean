/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FMP82FullBasisFormulaCore
import PNP.Goldberg15WireGridCore

/-!
# Grid Biclique Covering Core: $G_{p,q}$, Maximal Bicliques, & Lemmas 2–4

This module formalizes the foundational objects and first three lemmas of Krystal Guo,
Tony Huynh, and Marco Macchia, *The Biclique Covering Number of Grids*,
*Electron. J. Combin.* 26(4):P4.27 (2019), `doi:10.37236/8316`, `arXiv:1811.03396v3`:

1. **Grid Graph $G_{p,q}$ & Outer Cycle (`Section 1`):**
   - Vertices `GridVert := Nat × Nat` (`x < q, y < p`), adjacency `gridAdj` (proven equivalent
     to `PNP.Goldberg15WireGridCore.Dir.stepSq`), edges `GridEdge`, canonical duplicate-free
     edge enumeration `allGridEdges p q` of size `2 * p * q - p - q`, outer cycle `isOutEdge p q`
     of size `2 * p + 2 * q - 4`, and the four corners `isCornerVert p q`.
2. **General Bicliques & Maximal Biclique Classification (`Section 2`):**
   - General complete bipartite subgraphs `Biclique p q`, `IsBicliqueCover`, `HasBicliqueCoverSize`,
     and `IsBicliqueCoveringNumber`.
   - Maximal bicliques `MaxBiclique` (`c4` and `star`), proving `[GHM19-E1]`: for `p = 1`, every
     biclique is a star covering at most `2` edges (`K_{1,1}`/`K_{1,2}`); for `2 ≤ p ≤ q`, every
     non-empty biclique is edge-covered by a proper maximal biclique (`K_{1,3}`, `K_{1,4}`, or
     `C_4`), so general biclique covering reduces without loss to duplicate-free `MaxBiclique`
     covers.
3. **Lemmas 2–3 & Base Cases `p = 1, 2` (`Section 3`):**
   - `lemma2_upper_bound`: checkerboard parity stars yield `bc(G_{p,q}) ≤ (p * q) / 2` for all
     `1 ≤ p ≤ q`.
   - `lemma3_lower_bound`: concentric outer-cycle and horizontal-inner edge subset `S(G_{p,q})` of
     size `p * q - 1` (`p` odd) or `p * q - 2` (`p` even), each biclique hitting at most `2` edges,
     proving `(p * q) / 2 ≤ bc(G_{p,q})` (`p` odd) and `(p * q) / 2 - 1 ≤ bc(G_{p,q})` (`p` even).
   - `theorem1_p_eq_one` (`bc(G_{1,q}) = q / 2`) and `theorem1_p_eq_two` (`bc(G_{2,q}) = q - 1`).
4. **Lemma 4 Explicit Diagonal-Glued Construction (`Section 4`):**
   - Alternating diagonal covers of `G_{p,p}` glued across `k - 1 - ℓ` shared boundary columns and
     `ℓ` `G_{p,3}` bridges, proving `bc(G_{p,q}) = (p * q) / 2 - 1` whenever `p` is even and
     `q - 1 = k * (p - 1) + 2 * ℓ` with `0 ≤ ℓ < k`.
-/

set_option autoImplicit false

namespace PNP.GHM19GridBicliqueCore

open PNP.FMP82FullBasisFormulaCore
open PNP.Goldberg15WireGridCore

/-! ## Section 1: List Summation Bridges, Grid Graph $G_{p,q}$, and Outer Cycle -/

/-- `listSum` distributes through `List.map`. -/
theorem listSum_map {α β : Type} (l : List α) (f : α → β) (g : β → Nat) :
    listSum (l.map f) g = listSum l (fun a => g (f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, listSum_cons, ih]

/-- `listSum` distributes through `List.flatMap`. -/
theorem listSum_flatMap {α β : Type} (l : List α) (f : α → List β) (g : β → Nat) :
    listSum (l.flatMap f) g = listSum l (fun a => listSum (f a) g) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, listSum_append, listSum_cons, ih]

/-- Length of `l.filter p` equals `listSum` of its `0`/`1` indicator. -/
theorem length_filter_eq_listSum {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = listSum l (fun a => if p a then 1 else 0) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons, listSum_cons]
    cases hp : p a <;> simp [ih] <;> omega

/-- Peeling the last index from `listSum (List.range (n + 1))`. -/
theorem listSum_range_succ (n : Nat) (f : Nat → Nat) :
    listSum (List.range (n + 1)) f = listSum (List.range n) f + f n := by
  rw [List.range_succ, listSum_append, listSum_cons, listSum_nil, Nat.add_zero]

/-- Peeling the first index from `listSum (List.range (n + 1))`. -/
theorem listSum_range_succ' (n : Nat) (f : Nat → Nat) :
    listSum (List.range (n + 1)) f = f 0 + listSum (List.range n) (fun i => f (i + 1)) := by
  rw [List.range_succ_eq_map, listSum_cons, listSum_map]

/-- Fubini swap for nested `listSum` over two finite lists. -/
theorem listSum_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Nat) :
    listSum l₁ (fun a => listSum l₂ (fun b => f a b)) =
      listSum l₂ (fun b => listSum l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil => simp [listSum_zero]
  | cons a l₁ ih =>
    simp only [listSum_cons]
    have hadd := listSum_add l₂ (fun b => f a b) (fun b => listSum l₁ (fun x => f x b))
    rw [ih, ← hadd]

/-- Every single term at a member of `l` is bounded by `listSum l f`. -/
theorem le_listSum_of_mem {α : Type} {l : List α} {f : α → Nat} {a : α} (ha : a ∈ l) :
    f a ≤ listSum l f := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    simp only [listSum_cons]
    rcases List.mem_cons.mp ha with rfl | hal
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih hal) (Nat.le_add_left _ _)

/-- A `listSum` is strictly positive iff some element has positive value. -/
theorem listSum_pos_iff {α : Type} {l : List α} {f : α → Nat} :
    0 < listSum l f ↔ ∃ a ∈ l, 0 < f a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [listSum_cons, List.mem_cons]
    constructor
    · intro h
      by_cases hb : 0 < f b
      · exact ⟨b, Or.inl rfl, hb⟩
      · obtain ⟨a, ha, hfa⟩ := ih.mp (by omega)
        exact ⟨a, Or.inr ha, hfa⟩
    · rintro ⟨a, rfl | hal, hfa⟩
      · omega
      · have hpos := ih.mpr ⟨a, hal, hfa⟩
        omega

/-- Bounding a filtered count on a duplicate-free list by mapping passing elements into a
target candidate list `ys`. -/
theorem filter_length_le_of_subset_nodup {α : Type} [DecidableEq α]
    {xs ys : List α} {p : α → Bool} (hnd : xs.Nodup)
    (hsub : ∀ x ∈ xs, p x = true → x ∈ ys) : (xs.filter p).length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at hnd
    by_cases ha : p a = true
    · simp only [List.filter_cons, ha, ↓reduceIte, List.length_cons]
      have hay : a ∈ ys := hsub a List.mem_cons_self ha
      have hpos : 0 < ys.length := List.length_pos_of_mem hay
      have her : (ys.erase a).length = ys.length - 1 := List.length_erase_of_mem hay
      have ih' := ih (ys := ys.erase a) hnd.2 fun x hx hp => by
        have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx) hp)
      omega
    · simp only [List.filter_cons, ha]
      exact ih hnd.2 (fun x hx hp => hsub x (List.mem_cons_of_mem a hx) hp)

private theorem nodup_map_inj {α β : Type} {l : List α} {f : α → β}
    (hnd : l.Nodup) (hinj : ∀ a b, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hnd.2⟩
    rw [List.mem_map] at hm
    obtain ⟨b, hb, hfab⟩ := hm
    exact hnd.1 (hinj b a hfab ▸ hb)

private theorem nodup_flatMap_range {α : Type} (n : Nat) (f : Nat → List α)
    (hnd : ∀ i, (f i).Nodup)
    (hdisj : ∀ i j x, i ≠ j → x ∈ f i → x ∈ f j → False) :
    ((List.range n).flatMap f).Nodup := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.nodup_append]
    refine ⟨ih, hnd k, ?_⟩
    intro x hx1 y hy hxy
    simp only [List.mem_flatMap, List.mem_range] at hx1
    obtain ⟨i, hi, hxi⟩ := hx1
    exact hdisj i k x (by omega) hxi (hxy ▸ hy)

/-- A 2D integer grid coordinate `(x, y)` where `x` indexes columns `[0, q)` and `y` indexes
rows `[0, p)`. -/
abbrev GridVert := Nat × Nat

/-- True iff vertex `v = (x, y)` lies inside the `p × q` grid (`x < q` and `y < p`). -/
def inGridVert (p q : Nat) (v : GridVert) : Bool :=
  decide (v.1 < q ∧ v.2 < p)

/-- Symmetric grid adjacency relation: `|x₁ - x₂| + |y₁ - y₂| = 1`. -/
def gridAdj (u v : GridVert) : Bool :=
  decide (
    (u.1 + 1 = v.1 ∧ u.2 = v.2) ∨
    (v.1 + 1 = u.1 ∧ u.2 = v.2) ∨
    (u.1 = v.1 ∧ u.2 + 1 = v.2) ∨
    (u.1 = v.1 ∧ v.2 + 1 = u.2))

/-- Grid adjacency is symmetric. -/
theorem gridAdj_symm {u v : GridVert} : gridAdj u v = gridAdj v u := by
  simp only [gridAdj]
  by_cases h1 : u.1 + 1 = v.1 <;> by_cases h2 : v.1 + 1 = u.1 <;>
    by_cases h3 : u.2 + 1 = v.2 <;> by_cases h4 : v.2 + 1 = u.2 <;>
    by_cases hx : u.1 = v.1 <;> by_cases hy : u.2 = v.2 <;>
    simp [h1, h2, h3, h4, hx, hy, eq_comm] <;> omega

/-- Grid adjacency is equivalent to taking one cardinal `Dir.stepSq` step without underflow. -/
theorem gridAdj_iff_dirStep (u v : GridVert) :
    gridAdj u v = true ↔
      ∃ d : Dir, (d = .W → 1 ≤ u.1) ∧ (d = .S → 1 ≤ u.2) ∧ Dir.stepSq d u = v := by
  simp only [gridAdj, decide_eq_true_eq]
  constructor
  · intro h
    rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · refine ⟨.E, (fun h => by cases h), (fun h => by cases h), ?_⟩
      exact Prod.ext hx hy
    · refine ⟨.W, (fun _ => by omega), (fun h => by cases h), ?_⟩
      simp only [Dir.stepSq]; exact Prod.ext (by omega) hy
    · refine ⟨.N, (fun h => by cases h), (fun h => by cases h), ?_⟩
      exact Prod.ext hx hy
    · refine ⟨.S, (fun h => by cases h), (fun _ => by omega), ?_⟩
      simp only [Dir.stepSq]; exact Prod.ext hx (by omega)
  · rintro ⟨d, hw, hs, hstep⟩
    cases d <;> simp only [Dir.stepSq] at hstep
    · left; exact Prod.mk.inj hstep
    · right; right; left; exact Prod.mk.inj hstep
    · right; left
      have h1 := hw rfl
      have hfst := congrArg Prod.fst hstep
      have hsnd := congrArg Prod.snd hstep
      exact ⟨by omega, hsnd⟩
    · right; right; right
      have h1 := hs rfl
      have hfst := congrArg Prod.fst hstep
      have hsnd := congrArg Prod.snd hstep
      exact ⟨hfst, by omega⟩

/-- An undirected grid edge represented canonically by its smaller-coordinate endpoint:
`horiz x y` connects `(x, y)` to `(x + 1, y)` and `vert x y` connects `(x, y)` to `(x, y + 1)`. -/
inductive GridEdge : Type
  | horiz (x y : Nat) : GridEdge
  | vert (x y : Nat) : GridEdge
  deriving DecidableEq, Repr

namespace GridEdge

/-- True iff `e` lies inside the `p × q` grid `G_{p,q}`. -/
def inGrid (p q : Nat) : GridEdge → Bool
  | .horiz x y => decide (x + 1 < q ∧ y < p)
  | .vert x y => decide (x < q ∧ y + 1 < p)

/-- Canonical ordered endpoint pair `(u, v)` of `e` with `u` smaller lexicographically. -/
def endpoints : GridEdge → GridVert × GridVert
  | .horiz x y => ((x, y), (x + 1, y))
  | .vert x y => ((x, y), (x, y + 1))

/-- True iff `e` connects `u` and `v` in either orientation. -/
def hasEndpoints (e : GridEdge) (u v : GridVert) : Bool :=
  (e.endpoints.1 == u && e.endpoints.2 == v) ||
  (e.endpoints.1 == v && e.endpoints.2 == u)

/-- True iff `e` is a horizontal edge. -/
def isHoriz : GridEdge → Bool
  | .horiz _ _ => true
  | .vert _ _ => false

/-- True iff `v` is one of the two endpoints of `e`. -/
def incident (e : GridEdge) (v : GridVert) : Bool :=
  e.endpoints.1 == v || e.endpoints.2 == v

/-- Both endpoints of an in-grid edge lie inside `G_{p,q}` and are grid-adjacent. -/
theorem endpoints_inGrid_and_adj {p q : Nat} {e : GridEdge} (he : e.inGrid p q = true) :
    inGridVert p q e.endpoints.1 = true ∧
    inGridVert p q e.endpoints.2 = true ∧
    gridAdj e.endpoints.1 e.endpoints.2 = true := by
  cases e with
  | horiz x y =>
    simp only [inGrid, decide_eq_true_eq] at he
    have hx : x < q := by omega
    refine ⟨?_, ?_, ?_⟩
    · simp [endpoints, inGridVert, hx, he.2]
    · simp [endpoints, inGridVert, he.1, he.2]
    · simp [endpoints, gridAdj]
  | vert x y =>
    simp only [inGrid, decide_eq_true_eq] at he
    have hy : y < p := by omega
    refine ⟨?_, ?_, ?_⟩
    · simp [endpoints, inGridVert, he.1, hy]
    · simp [endpoints, inGridVert, he.1, he.2]
    · simp [endpoints, gridAdj]

/-- Every pair of adjacent in-grid vertices determines a canonical `GridEdge`. -/
theorem exists_edge_of_adj {p q : Nat} {u v : GridVert}
    (hu : inGridVert p q u = true) (hv : inGridVert p q v = true)
    (hadj : gridAdj u v = true) :
    ∃ e : GridEdge, e.inGrid p q = true ∧ e.hasEndpoints u v = true := by
  simp only [inGridVert, decide_eq_true_eq] at hu hv
  simp only [gridAdj, decide_eq_true_eq] at hadj
  rcases hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · refine ⟨.horiz u.1 u.2, by simp [inGrid, hx, hv.1, hu.2], ?_⟩
    simp only [hasEndpoints, endpoints, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    left; exact ⟨trivial, Prod.ext hx hy⟩
  · refine ⟨.horiz v.1 v.2, by simp [inGrid, hx, hu.1, hv.2], ?_⟩
    simp only [hasEndpoints, endpoints, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    right; exact ⟨trivial, Prod.ext hx hy.symm⟩
  · refine ⟨.vert u.1 u.2, by simp [inGrid, hu.1, hy, hv.2], ?_⟩
    simp only [hasEndpoints, endpoints, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    left; exact ⟨trivial, Prod.ext hx hy⟩
  · refine ⟨.vert v.1 v.2, by simp [inGrid, hv.1, hy, hu.2], ?_⟩
    simp only [hasEndpoints, endpoints, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    right; exact ⟨trivial, Prod.ext hx.symm hy⟩

/-- Two edges with the same unordered endpoint pair are equal. -/
theorem eq_of_hasEndpoints {e₁ e₂ : GridEdge} {u v : GridVert}
    (h1 : e₁.hasEndpoints u v = true) (h2 : e₂.hasEndpoints u v = true) : e₁ = e₂ := by
  rcases u with ⟨ux, uy⟩
  rcases v with ⟨vx, vy⟩
  cases e₁ <;> cases e₂ <;>
    simp only [hasEndpoints, endpoints, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      Prod.mk.injEq] at h1 h2
  · rcases h1 with ⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;>
      rcases h2 with ⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;>
      simp only [horiz.injEq] <;> omega
  · rcases h1 with ⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;>
      rcases h2 with ⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;> omega
  · rcases h1 with ⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;>
      rcases h2 with ⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;> omega
  · rcases h1 with ⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;>
      rcases h2 with ⟨⟨_, _⟩, ⟨_, _⟩⟩ | ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;>
      simp only [vert.injEq] <;> omega

end GridEdge

/-- Canonical list of all horizontal edges in `G_{p,q}` ordered by row `y` then `x`. -/
def allHorizEdges (p q : Nat) : List GridEdge :=
  (List.range p).flatMap fun y => (List.range (q - 1)).map fun x => GridEdge.horiz x y

/-- Canonical list of all vertical edges in `G_{p,q}` ordered by column `x` then `y`. -/
def allVertEdges (p q : Nat) : List GridEdge :=
  (List.range q).flatMap fun x => (List.range (p - 1)).map fun y => GridEdge.vert x y

/-- Canonical duplicate-free enumeration of all edges of `G_{p,q}`. -/
def allGridEdges (p q : Nat) : List GridEdge :=
  allHorizEdges p q ++ allVertEdges p q

private theorem mem_allHorizEdges_iff (p q : Nat) (e : GridEdge) :
    e ∈ allHorizEdges p q ↔ ∃ x y, x + 1 < q ∧ y < p ∧ e = .horiz x y := by
  simp only [allHorizEdges, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨y, hy, x, hx, rfl⟩; exact ⟨x, y, by omega, hy, rfl⟩
  · rintro ⟨x, y, hx, hy, rfl⟩; exact ⟨y, hy, x, by omega, rfl⟩

private theorem mem_allVertEdges_iff (p q : Nat) (e : GridEdge) :
    e ∈ allVertEdges p q ↔ ∃ x y, x < q ∧ y + 1 < p ∧ e = .vert x y := by
  simp only [allVertEdges, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨x, y, hx, by omega, rfl⟩
  · rintro ⟨x, y, hx, hy, rfl⟩; exact ⟨x, hx, y, by omega, rfl⟩

/-- `allGridEdges p q` contains `e` iff `e.inGrid p q = true`. -/
theorem mem_allGridEdges_iff (p q : Nat) (e : GridEdge) :
    e ∈ allGridEdges p q ↔ e.inGrid p q = true := by
  simp only [allGridEdges, List.mem_append, mem_allHorizEdges_iff, mem_allVertEdges_iff]
  cases e with
  | horiz x y =>
    simp only [GridEdge.inGrid, decide_eq_true_eq]
    constructor
    · rintro (⟨x', y', hx', hy', heq⟩ | ⟨x', y', _, _, heq⟩)
      · cases heq; exact ⟨hx', hy'⟩
      · cases heq
    · rintro ⟨hx, hy⟩; exact Or.inl ⟨x, y, hx, hy, rfl⟩
  | vert x y =>
    simp only [GridEdge.inGrid, decide_eq_true_eq]
    constructor
    · rintro (⟨x', y', _, _, heq⟩ | ⟨x', y', hx', hy', heq⟩)
      · cases heq
      · cases heq; exact ⟨hx', hy'⟩
    · rintro ⟨hx, hy⟩; exact Or.inr ⟨x, y, hx, hy, rfl⟩

/-- `allGridEdges p q` is duplicate-free (`Nodup`). -/
theorem allGridEdges_nodup (p q : Nat) : (allGridEdges p q).Nodup := by
  rw [allGridEdges, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · apply nodup_flatMap_range
    · intro y; exact nodup_map_inj List.nodup_range (fun _ _ h => by cases h; rfl)
    · intro i j e hij hi hj
      simp only [List.mem_map] at hi hj
      obtain ⟨x1, _, rfl⟩ := hi
      obtain ⟨x2, _, h2⟩ := hj
      cases h2; exact hij rfl
  · apply nodup_flatMap_range
    · intro x; exact nodup_map_inj List.nodup_range (fun _ _ h => by cases h; rfl)
    · intro i j e hij hi hj
      simp only [List.mem_map] at hi hj
      obtain ⟨y1, _, rfl⟩ := hi
      obtain ⟨y2, _, h2⟩ := hj
      cases h2; exact hij rfl
  · intro e he1
    rw [mem_allHorizEdges_iff] at he1
    obtain ⟨_, _, _, _, rfl⟩ := he1
    intro e' he2 heq
    subst heq
    rw [mem_allVertEdges_iff] at he2
    obtain ⟨_, _, _, _, h⟩ := he2
    cases h

private theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (hk : ∀ a ∈ l, (f a).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hk a List.mem_cons_self, ih (fun b hb => hk b (List.mem_cons_of_mem a hb))]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Exact edge count of $G_{p,q}$: `|E(G_{p,q})| = 2 * p * q - p - q` for `1 ≤ p, 1 ≤ q`. -/
theorem allGridEdges_length {p q : Nat} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (allGridEdges p q).length = 2 * p * q - p - q := by
  simp only [allGridEdges, List.length_append]
  have hh : (allHorizEdges p q).length = p * (q - 1) := by
    rw [allHorizEdges, length_flatMap_const _ _ (q - 1) (fun _ _ => by simp), List.length_range]
  have hv : (allVertEdges p q).length = q * (p - 1) := by
    rw [allVertEdges, length_flatMap_const _ _ (p - 1) (fun _ _ => by simp), List.length_range]
  rw [hh, hv]
  have h1 : p * (q - 1) + p = p * q := by
    have : (q - 1) + 1 = q := by omega
    calc p * (q - 1) + p = p * (q - 1) + p * 1 := by simp
      _ = p * ((q - 1) + 1) := by rw [← Nat.mul_add]
      _ = p * q := by rw [this]
  have h2 : q * (p - 1) + q = p * q := by
    have : (p - 1) + 1 = p := by omega
    calc q * (p - 1) + q = q * (p - 1) + q * 1 := by simp
      _ = q * ((p - 1) + 1) := by rw [← Nat.mul_add]
      _ = q * p := by rw [this]
      _ = p * q := Nat.mul_comm q p
  have hle1 : p ≤ p * q := Nat.le_mul_of_pos_right p hq
  have hle2 : q ≤ p * q := Nat.le_mul_of_pos_left q hp
  have h2pq : 2 * p * q = 2 * (p * q) := Nat.mul_assoc 2 p q
  rw [h2pq]
  omega

/-- True iff vertex `v` is one of the four corners of $G_{p,q}$. -/
def isCornerVert (p q : Nat) (v : GridVert) : Bool :=
  decide ((v.1 = 0 ∨ v.1 = q - 1) ∧ (v.2 = 0 ∨ v.2 = p - 1))

/-- True iff `e` lies on the outer cycle `Out` of $G_{p,q}$ (`2 ≤ p, 2 ≤ q`). -/
def isOutEdge (p q : Nat) (e : GridEdge) : Bool :=
  e.inGrid p q &&
  match e with
  | .horiz _ y => decide (y = 0 ∨ y = p - 1)
  | .vert x _ => decide (x = 0 ∨ x = q - 1)

/-- Canonical list of outer-cycle edges `Out` of $G_{p,q}$. -/
def allOutEdges (p q : Nat) : List GridEdge :=
  (allGridEdges p q).filter (isOutEdge p q)

private theorem listSum_range_bdy (n : Nat) (hn : 2 ≤ n) (c : Nat) :
    listSum (List.range n) (fun i => if decide (i = 0 ∨ i = n - 1) then c else 0) = 2 * c := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  subst hm
  rw [listSum_range_succ]
  have hlast : (if decide (m + 1 = 0 ∨ m + 1 = m + 2 - 1) then c else 0) = c := by
    simp
  rw [hlast]
  rw [listSum_range_succ']
  have hfirst : (if decide (0 = 0 ∨ 0 = m + 2 - 1) then c else 0) = c := by simp
  rw [hfirst]
  have hmid : listSum (List.range m)
      (fun i => if decide (i + 1 = 0 ∨ i + 1 = m + 2 - 1) then c else 0) = 0 := by
    rw [listSum_congr (g := fun _ => 0)]
    · exact listSum_zero _
    · intro i hi; rw [List.mem_range] at hi
      have hne : decide (i + 1 = 0 ∨ i + 1 = m + 2 - 1) = false := by
        simp only [decide_eq_false_iff_not]; omega
      rw [hne]; simp
  rw [hmid, Nat.add_zero]
  omega

/-- Exact count of edges in `Out` of $G_{p,q}$ (`2 ≤ p, 2 ≤ q`): `2 * p + 2 * q - 4`. -/
theorem allOutEdges_length {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (allOutEdges p q).length = 2 * p + 2 * q - 4 := by
  rw [allOutEdges, length_filter_eq_listSum, allGridEdges, listSum_append]
  have hh : listSum (allHorizEdges p q) (fun e => if isOutEdge p q e then 1 else 0) =
      2 * (q - 1) := by
    rw [allHorizEdges, listSum_flatMap]
    have hcongr : listSum (List.range p)
        (fun y => listSum ((List.range (q - 1)).map (fun x => GridEdge.horiz x y))
          (fun e => if isOutEdge p q e then 1 else 0)) =
        listSum (List.range p) (fun y => if decide (y = 0 ∨ y = p - 1) then q - 1 else 0) := by
      apply listSum_congr
      intro y hy; rw [List.mem_range] at hy; rw [listSum_map]
      by_cases hyb : y = 0 ∨ y = p - 1
      · simp only [hyb, decide_true, ↓reduceIte]
        rw [listSum_congr (g := fun _ => 1), listSum_ones, List.length_range]
        intro x hx; rw [List.mem_range] at hx
        simp [isOutEdge, GridEdge.inGrid, show x + 1 < q by omega, hy, hyb]
      · simp only [hyb, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [listSum_congr (g := fun _ => 0), listSum_zero]
        intro x _; simp [isOutEdge, hyb]
    rw [hcongr]
    exact listSum_range_bdy p hp (q - 1)
  have hv : listSum (allVertEdges p q) (fun e => if isOutEdge p q e then 1 else 0) =
      2 * (p - 1) := by
    rw [allVertEdges, listSum_flatMap]
    have hcongr : listSum (List.range q)
        (fun x => listSum ((List.range (p - 1)).map (fun y => GridEdge.vert x y))
          (fun e => if isOutEdge p q e then 1 else 0)) =
        listSum (List.range q) (fun x => if decide (x = 0 ∨ x = q - 1) then p - 1 else 0) := by
      apply listSum_congr
      intro x hx; rw [List.mem_range] at hx; rw [listSum_map]
      by_cases hxb : x = 0 ∨ x = q - 1
      · simp only [hxb, decide_true, ↓reduceIte]
        rw [listSum_congr (g := fun _ => 1), listSum_ones, List.length_range]
        intro y hy; rw [List.mem_range] at hy
        simp [isOutEdge, GridEdge.inGrid, hx, show y + 1 < p by omega, hxb]
      · simp only [hxb, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [listSum_congr (g := fun _ => 0), listSum_zero]
        intro y _; simp [isOutEdge, hxb]
    rw [hcongr]
    exact listSum_range_bdy q hq (p - 1)
  rw [hh, hv]
  omega

/-! ## Section 2: General Bicliques & Maximal Biclique Classification (`[GHM19-E1]`) -/

/-- A complete bipartite subgraph (`biclique`) `K = (A, B)` of $G_{p,q}$ with nonempty parts
`left` and `right` of grid vertices such that every `u ∈ left` is adjacent to every
`v ∈ right`. -/
structure Biclique (p q : Nat) where
  -- Left vertex part of the complete bipartite subgraph.
  left : List GridVert
  -- Right vertex part of the complete bipartite subgraph.
  right : List GridVert
  -- Nonemptiness of the left part.
  left_nonempty : left ≠ []
  -- Nonemptiness of the right part.
  right_nonempty : right ≠ []
  -- Every left vertex lies in $G_{p,q}$.
  left_in : ∀ v ∈ left, inGridVert p q v = true
  -- Every right vertex lies in $G_{p,q}$.
  right_in : ∀ v ∈ right, inGridVert p q v = true
  -- Complete bipartite adjacency between `left` and `right`.
  complete : ∀ u ∈ left, ∀ v ∈ right, gridAdj u v = true

namespace Biclique

/-- True iff `e` lies in $G_{p,q}$ and has one endpoint in `K.left` and the other in `K.right`. -/
def coversEdge {p q : Nat} (K : Biclique p q) (e : GridEdge) : Bool :=
  e.inGrid p q &&
  ((decide (e.endpoints.1 ∈ K.left) && decide (e.endpoints.2 ∈ K.right)) ||
   (decide (e.endpoints.2 ∈ K.left) && decide (e.endpoints.1 ∈ K.right)))

end Biclique

/-- True iff list `C` of bicliques covers every edge of $G_{p,q}$. -/
def IsBicliqueCover (p q : Nat) (C : List (Biclique p q)) : Prop :=
  ∀ e : GridEdge, e.inGrid p q = true → ∃ K ∈ C, K.coversEdge e = true

/-- True iff $G_{p,q}$ admits a biclique cover of size at most `k`. -/
def HasBicliqueCoverSize (p q k : Nat) : Prop :=
  ∃ C : List (Biclique p q), C.length ≤ k ∧ IsBicliqueCover p q C

/-- Exact biclique covering number predicate: `bc(G_{p,q}) = k`. -/
def IsBicliqueCoveringNumber (p q k : Nat) : Prop :=
  HasBicliqueCoverSize p q k ∧ ∀ m : Nat, HasBicliqueCoverSize p q m → k ≤ m

/-- Canonical grid biclique families:
- `c4 cx cy`: the unit square 4-cycle `[cx, cx + 1] × [cy, cy + 1]`.
- `star cx cy`: the full star centered at `(cx, cy)` covering all incident grid edges. -/
inductive MaxBiclique : Type
  | c4 (cx cy : Nat) : MaxBiclique
  | star (cx cy : Nat) : MaxBiclique
  deriving DecidableEq, Repr

namespace MaxBiclique

/-- True iff `b` lies within $G_{p,q}$ bounds. -/
def inGrid (p q : Nat) : MaxBiclique → Bool
  | .c4 cx cy => decide (cx + 1 < q ∧ cy + 1 < p)
  | .star cx cy => decide (cx < q ∧ cy < p)

/-- True iff `b` is a proper maximal biclique of $G_{p,q}$ for `2 ≤ p ≤ q`
(`C_4`, non-corner boundary `K_{1,3}`, or interior `K_{1,4}`). -/
def isProper (p q : Nat) : MaxBiclique → Bool
  | .c4 cx cy => decide (cx + 1 < q ∧ cy + 1 < p)
  | .star cx cy => decide (cx < q ∧ cy < p) && !(isCornerVert p q (cx, cy))

/-- True iff `b` is a `C_4` unit square. -/
def isC4 : MaxBiclique → Bool
  | .c4 _ _ => true
  | .star _ _ => false

/-- True iff `b` is a non-corner boundary star `K_{1,3}` in $G_{p,q}$. -/
def isK13 (p q : Nat) : MaxBiclique → Bool
  | .c4 _ _ => false
  | .star cx cy =>
    decide (cx < q ∧ cy < p) && !(isCornerVert p q (cx, cy)) &&
    decide (cx = 0 ∨ cx = q - 1 ∨ cy = 0 ∨ cy = p - 1)

/-- True iff `b` is an interior star `K_{1,4}` in $G_{p,q}$. -/
def isK14 (p q : Nat) : MaxBiclique → Bool
  | .c4 _ _ => false
  | .star cx cy => decide (0 < cx ∧ cx + 1 < q ∧ 0 < cy ∧ cy + 1 < p)

/-- True iff edge `e` belongs to `b` inside $G_{p,q}$. -/
def coversEdge (p q : Nat) (b : MaxBiclique) (e : GridEdge) : Bool :=
  e.inGrid p q && b.inGrid p q &&
  match b with
  | .c4 cx cy =>
    match e with
    | .horiz x y => decide (x = cx ∧ (y = cy ∨ y = cy + 1))
    | .vert x y => decide (y = cy ∧ (x = cx ∨ x = cx + 1))
  | .star cx cy => e.incident (cx, cy)

/-- All edges of `G_{p,q}` covered by `b` (counted cleanly via `allGridEdges p q`). -/
def edgeCount (p q : Nat) (b : MaxBiclique) : Nat :=
  ((allGridEdges p q).filter (b.coversEdge p q)).length

/-- Every `isProper p q` maximal biclique in `2 ≤ p, 2 ≤ q` is `K_{1,3}`, `K_{1,4}`, or `C_4`. -/
theorem isProper_trichotomy {p q : Nat} {b : MaxBiclique} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hb : b.isProper p q = true) :
    b.isC4 = true ∨ b.isK13 p q = true ∨ b.isK14 p q = true := by
  cases b with
  | c4 cx cy => left; rfl
  | star cx cy =>
    right
    simp only [isProper, isCornerVert, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not] at hb
    obtain ⟨⟨hx, hy⟩, hnc⟩ := hb
    by_cases hbdy : cx = 0 ∨ cx = q - 1 ∨ cy = 0 ∨ cy = p - 1
    · left; simp [isK13, isCornerVert, hx, hy, hnc, hbdy]
    · right; simp only [isK14, decide_eq_true_eq]; omega

/-- Star neighbor list of vertex `(cx, cy)` inside $G_{p,q}$. -/
def starNeighbors (p q cx cy : Nat) : List GridVert :=
  (if 0 < cx then [(cx - 1, cy)] else []) ++
  (if cx + 1 < q then [(cx + 1, cy)] else []) ++
  (if 0 < cy then [(cx, cy - 1)] else []) ++
  (if cy + 1 < p then [(cx, cy + 1)] else [])

private theorem starNeighbors_nonempty {p q cx cy : Nat} (hdeg : 2 ≤ p ∨ 2 ≤ q)
    (hx : cx < q) (hy : cy < p) : starNeighbors p q cx cy ≠ [] := by
  rcases hdeg with hp | hq
  · by_cases h0 : 0 < cy
    · simp [starNeighbors, h0]
    · simp [starNeighbors, show cy + 1 < p by omega]
  · by_cases h0 : 0 < cx
    · simp [starNeighbors, h0]
    · simp [starNeighbors, show cx + 1 < q by omega]

private theorem mem_ite_singleton {α : Type} (c : Prop) [Decidable c] (a x : α) :
    x ∈ (if c then [a] else []) ↔ c ∧ x = a := by
  split
  · rename_i hc; simp [hc]
  · rename_i hc; simp [hc]

private theorem mem_starNeighbors_iff {p q cx cy : Nat} (hx : cx < q) (hy : cy < p) (v : GridVert) :
    v ∈ starNeighbors p q cx cy ↔ inGridVert p q v = true ∧ gridAdj (cx, cy) v = true := by
  simp only [starNeighbors, List.mem_append, mem_ite_singleton, inGridVert, gridAdj,
    decide_eq_true_eq]
  constructor
  · rintro (((⟨h0, rfl⟩ | ⟨h1, rfl⟩) | ⟨h0, rfl⟩) | ⟨h1, rfl⟩)
    · exact ⟨⟨by omega, hy⟩, Or.inr (Or.inl ⟨by omega, rfl⟩)⟩
    · exact ⟨⟨h1, hy⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨⟨hx, by omega⟩, Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))⟩
    · exact ⟨⟨hx, h1⟩, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  · rintro ⟨⟨vx, vy⟩, h⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; left; right; exact ⟨by omega, Prod.ext h1.symm h2.symm⟩
    · left; left; left; exact ⟨by omega, Prod.ext (by omega) h2.symm⟩
    · right; exact ⟨by omega, Prod.ext h1.symm h2.symm⟩
    · left; right; exact ⟨by omega, Prod.ext h1.symm (by omega)⟩

/-- Convert a valid `MaxBiclique` (`inGrid`) into a general `Biclique p q`. -/
def toBiclique (p q : Nat) (b : MaxBiclique) (hb : b.inGrid p q = true)
    (hdeg : 2 ≤ p ∨ 2 ≤ q) : Biclique p q :=
  match b with
  | .c4 cx cy =>
    { left := [(cx, cy), (cx + 1, cy + 1)]
      right := [(cx + 1, cy), (cx, cy + 1)]
      left_nonempty := by simp
      right_nonempty := by simp
      left_in := fun v hv => by
        simp only [inGrid, decide_eq_true_eq] at hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl <;> simp [inGridVert] <;> omega
      right_in := fun v hv => by
        simp only [inGrid, decide_eq_true_eq] at hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl <;> simp [inGridVert] <;> omega
      complete := fun u hu v hv => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [gridAdj] <;> omega }
  | .star cx cy =>
    { left := [(cx, cy)]
      right := starNeighbors p q cx cy
      left_nonempty := by simp
      right_nonempty := by
        simp only [inGrid, decide_eq_true_eq] at hb
        exact starNeighbors_nonempty hdeg hb.1 hb.2
      left_in := fun v hv => by
        simp only [inGrid, decide_eq_true_eq] at hb
        simp only [List.mem_singleton] at hv; subst hv
        simp [inGridVert, hb.1, hb.2]
      right_in := fun v hv => by
        simp only [inGrid, decide_eq_true_eq] at hb
        exact ((mem_starNeighbors_iff hb.1 hb.2 v).mp hv).1
      complete := fun u hu v hv => by
        simp only [inGrid, decide_eq_true_eq] at hb
        simp only [List.mem_singleton] at hu; subst hu
        exact ((mem_starNeighbors_iff hb.1 hb.2 v).mp hv).2 }

/-- `toBiclique` covers the exact same edges as `MaxBiclique.coversEdge`. -/
theorem toBiclique_coversEdge_iff {p q : Nat} (b : MaxBiclique) (hb : b.inGrid p q = true)
    (hdeg : 2 ≤ p ∨ 2 ≤ q) (e : GridEdge) :
    (b.toBiclique p q hb hdeg).coversEdge e = b.coversEdge p q e := by
  apply Bool.eq_iff_iff.mpr
  cases b with
  | c4 cx cy =>
    simp only [toBiclique, Biclique.coversEdge, coversEdge, hb, Bool.and_true]
    cases e with
    | horiz x y =>
      simp only [GridEdge.inGrid, GridEdge.endpoints, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true]
      constructor
      · rintro ⟨he, (⟨h1 | h1, h2 | h2⟩ | ⟨h1 | h1, h2 | h2⟩)⟩ <;>
          refine ⟨he, ?_⟩ <;> omega
      · rintro ⟨he, rfl, rfl | rfl⟩
        · exact ⟨he, Or.inl ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩⟩
        · exact ⟨he, Or.inr ⟨Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩⟩
    | vert x y =>
      simp only [GridEdge.inGrid, GridEdge.endpoints, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true]
      constructor
      · rintro ⟨he, (⟨h1 | h1, h2 | h2⟩ | ⟨h1 | h1, h2 | h2⟩)⟩ <;>
          refine ⟨he, ?_⟩ <;> omega
      · rintro ⟨he, rfl, rfl | rfl⟩
        · exact ⟨he, Or.inl ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩⟩
        · exact ⟨he, Or.inr ⟨Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩⟩
  | star cx cy =>
    simp only [inGrid, decide_eq_true_eq] at hb
    simp only [toBiclique, Biclique.coversEdge, coversEdge, inGrid, decide_eq_true_eq, hb,
      and_self, and_true, GridEdge.incident, Bool.and_eq_true, Bool.or_eq_true,
      List.mem_singleton, beq_iff_eq]
    constructor
    · rintro ⟨he, ⟨h1, _⟩ | ⟨h2, _⟩⟩
      · exact ⟨he, Or.inl h1⟩
      · exact ⟨he, Or.inr h2⟩
    · rintro ⟨he, h1 | h2⟩
      · have hadj := GridEdge.endpoints_inGrid_and_adj he
        have hmem := (mem_starNeighbors_iff hb.1 hb.2 e.endpoints.2).mpr
          ⟨hadj.2.1, h1 ▸ hadj.2.2⟩
        exact ⟨he, Or.inl ⟨h1, decide_eq_true hmem⟩⟩
      · have hadj := GridEdge.endpoints_inGrid_and_adj he
        have hadj' : gridAdj (cx, cy) e.endpoints.1 = true := by
          rw [← h2, gridAdj_symm]; exact hadj.2.2
        have hmem := (mem_starNeighbors_iff hb.1 hb.2 e.endpoints.1).mpr ⟨hadj.1, hadj'⟩
        exact ⟨he, Or.inr ⟨h2, decide_eq_true hmem⟩⟩

/-- Every `K_{1,3}`, `K_{1,4}`, or `C_4` covers at most `4` edges. -/
theorem maxBiclique_edgeCount_le_four (p q : Nat) (b : MaxBiclique) :
    b.edgeCount p q ≤ 4 := by
  rw [edgeCount]
  cases b with
  | c4 cx cy =>
    let cand := [GridEdge.horiz cx cy, GridEdge.horiz cx (cy + 1),
                 GridEdge.vert cx cy, GridEdge.vert (cx + 1) cy]
    refine Nat.le_trans (filter_length_le_of_subset_nodup (ys := cand)
      (allGridEdges_nodup p q) ?_) (by simp [cand])
    intro e _ he
    simp only [coversEdge, Bool.and_eq_true] at he
    cases e with
    | horiz x y =>
      simp only [decide_eq_true_eq] at he
      rcases he.2 with ⟨rfl, hy | hy⟩ <;> simp [cand, hy]
    | vert x y =>
      simp only [decide_eq_true_eq] at he
      rcases he.2 with ⟨rfl, hx | hx⟩ <;> simp [cand, hx]
  | star cx cy =>
    let cand := [GridEdge.horiz cx cy, GridEdge.horiz (cx - 1) cy,
                 GridEdge.vert cx cy, GridEdge.vert cx (cy - 1)]
    refine Nat.le_trans (filter_length_le_of_subset_nodup (ys := cand)
      (allGridEdges_nodup p q) ?_) (by simp [cand])
    intro e _ he
    simp only [coversEdge, Bool.and_eq_true, GridEdge.incident, Bool.or_eq_true, beq_iff_eq] at he
    cases e with
    | horiz x y =>
      simp only [GridEdge.endpoints, Prod.mk.injEq] at he
      rcases he.2 with ⟨rfl, rfl⟩ | ⟨h1, rfl⟩
      · simp [cand]
      · simp [cand, show x = cx - 1 by omega]
    | vert x y =>
      simp only [GridEdge.endpoints, Prod.mk.injEq] at he
      rcases he.2 with ⟨rfl, rfl⟩ | ⟨rfl, h2⟩
      · simp [cand]
      · simp [cand, show y = cy - 1 by omega]

/-- Exact edge count of `c4 cx cy` inside $G_{p,q}$: `4` whenever `inGrid`. -/
theorem c4_edgeCount {p q cx cy : Nat} (hb : (c4 cx cy).inGrid p q = true) :
    (c4 cx cy).edgeCount p q = 4 := by
  rw [edgeCount, length_filter_eq_listSum]
  simp only [inGrid, decide_eq_true_eq] at hb
  let es := [GridEdge.horiz cx cy, GridEdge.horiz cx (cy + 1),
             GridEdge.vert cx cy, GridEdge.vert (cx + 1) cy]
  have heq : ∀ e, ((c4 cx cy).coversEdge p q e = true) ↔ e ∈ es := by
    intro e
    simp only [coversEdge, inGrid, Bool.and_eq_true, decide_eq_true_eq, hb, and_self, and_true]
    cases e with
    | horiz x y =>
      simp only [GridEdge.inGrid, decide_eq_true_eq, es, List.mem_cons, List.not_mem_nil, or_false,
        GridEdge.horiz.injEq, reduceCtorEq]
      constructor
      · rintro ⟨_, rfl, rfl | rfl⟩ <;> simp
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨⟨hb.1, by omega⟩, rfl, by simp⟩
    | vert x y =>
      simp only [GridEdge.inGrid, decide_eq_true_eq, es, List.mem_cons, List.not_mem_nil, or_false,
        false_or, reduceCtorEq, GridEdge.vert.injEq]
      constructor
      · rintro ⟨_, rfl, rfl | rfl⟩ <;> simp
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨⟨by omega, hb.2⟩, rfl, by simp⟩
  have h1 : ∀ e ∈ es, e ∈ allGridEdges p q := by
    intro e hm
    rw [mem_allGridEdges_iff]
    simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> simp [GridEdge.inGrid] <;> omega
  have hnd_es : es.Nodup := by
    simp [es]
  have hsum_ind : ∀ e ∈ es, listSum (allGridEdges p q) (fun x => if x = e then 1 else 0) = 1 :=
    fun e hm => listSum_indicator_of_mem (allGridEdges_nodup p q) (h1 e hm)
  have hcongr : listSum (allGridEdges p q) (fun x => if (c4 cx cy).coversEdge p q x then 1 else 0) =
      listSum (allGridEdges p q) (fun x => listSum es (fun e => if x = e then 1 else 0)) := by
    apply listSum_congr
    intro x _
    by_cases hcov : (c4 cx cy).coversEdge p q x = true
    · simp only [hcov, ↓reduceIte]
      have hsum_x := listSum_indicator_of_mem hnd_es ((heq x).mp hcov)
      have hcomm : listSum es (fun e => if x = e then 1 else 0) =
          listSum es (fun e => if e = x then 1 else 0) :=
        listSum_congr fun e _ => by simp [eq_comm]
      rw [hcomm, hsum_x]
    · have hf : (c4 cx cy).coversEdge p q x = false := by cases h : (c4 cx cy).coversEdge p q x <;> simp_all
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hnx : x ∉ es := fun hx => hcov ((heq x).mpr hx)
      rw [listSum_congr (g := fun _ => 0), listSum_zero]
      intro e he; have hne : x ≠ e := fun h => hnx (h ▸ he); simp [hne]
  rw [hcongr, listSum_swap, listSum_congr hsum_ind, listSum_ones]
  simp [es]

/-- Exact edge count of `star cx cy` inside $G_{p,q}$ (`2 ≤ p, 2 ≤ q`): `3` if non-corner boundary
(`isK13`), `4` if interior (`isK14`). -/
theorem star_edgeCount {p q cx cy : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hx : cx < q) (hy : cy < p) (hnc : isCornerVert p q (cx, cy) = false) :
    (star cx cy).edgeCount p q = if (star cx cy).isK13 p q then 3 else 4 := by
  rw [edgeCount, length_filter_eq_listSum]
  let cand : List GridEdge :=
    (if 0 < cx then [GridEdge.horiz (cx - 1) cy] else []) ++
    (if cx + 1 < q then [GridEdge.horiz cx cy] else []) ++
    (if 0 < cy then [GridEdge.vert cx (cy - 1)] else []) ++
    (if cy + 1 < p then [GridEdge.vert cx cy] else [])
  have hnd_cand : cand.Nodup := by
    simp only [cand]
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
    · split <;> simp
    · split <;> simp
    · intro a ha b hb hab; rw [mem_ite_singleton] at ha hb
      rcases ha with ⟨_, rfl⟩; rcases hb with ⟨_, rfl⟩; simp at hab; omega
    · split <;> simp
    · intro a ha b hb hab; simp only [List.mem_append, mem_ite_singleton] at ha
      rw [mem_ite_singleton] at hb
      rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hb with ⟨_, rfl⟩ <;> simp at hab
    · split <;> simp
    · intro a ha b hb hab; simp only [List.mem_append, mem_ite_singleton] at ha
      rw [mem_ite_singleton] at hb
      rcases ha with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩
      · rcases hb with ⟨_, rfl⟩; simp at hab
      · rcases hb with ⟨_, rfl⟩; simp at hab
      · rcases hb with ⟨_, rfl⟩; simp at hab; omega
  have heq : ∀ e, ((star cx cy).coversEdge p q e = true) ↔ e ∈ cand := by
    intro e
    simp only [coversEdge, inGrid, decide_eq_true_eq, hx, hy, and_self, and_true,
      GridEdge.incident, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    cases e with
    | horiz x y =>
      simp only [GridEdge.inGrid, decide_eq_true_eq, GridEdge.endpoints, Prod.mk.injEq, cand,
        List.mem_append, mem_ite_singleton, GridEdge.horiz.injEq, reduceCtorEq, and_false, or_false]
      constructor
      · rintro ⟨⟨hxq, _⟩, ⟨rfl, rfl⟩ | ⟨h1, rfl⟩⟩
        · right; exact ⟨hxq, rfl, rfl⟩
        · left; exact ⟨by omega, by omega, rfl⟩
      · rintro (⟨h1, h2, rfl⟩ | ⟨h1, rfl, rfl⟩)
        · exact ⟨⟨by omega, hy⟩, Or.inr ⟨by omega, rfl⟩⟩
        · exact ⟨⟨h1, hy⟩, Or.inl ⟨rfl, rfl⟩⟩
    | vert x y =>
      simp only [GridEdge.inGrid, decide_eq_true_eq, GridEdge.endpoints, Prod.mk.injEq, cand,
        List.mem_append, mem_ite_singleton, reduceCtorEq, and_false, or_false, false_or,
        GridEdge.vert.injEq]
      constructor
      · rintro ⟨⟨_, hyp⟩, ⟨rfl, rfl⟩ | ⟨rfl, h2⟩⟩
        · right; exact ⟨hyp, rfl, rfl⟩
        · left; exact ⟨by omega, rfl, by omega⟩
      · rintro (⟨h1, rfl, h2⟩ | ⟨h1, rfl, rfl⟩)
        · exact ⟨⟨hx, by omega⟩, Or.inr ⟨rfl, by omega⟩⟩
        · exact ⟨⟨hx, h1⟩, Or.inl ⟨rfl, rfl⟩⟩
  have h1 : ∀ e ∈ cand, e ∈ allGridEdges p q := by
    intro e hm; rw [mem_allGridEdges_iff]
    simp only [cand, List.mem_append, mem_ite_singleton] at hm
    rcases hm with ((⟨h, rfl⟩ | ⟨h, rfl⟩) | ⟨h, rfl⟩) | ⟨h, rfl⟩ <;>
      simp [GridEdge.inGrid] <;> omega
  have hsum_ind : ∀ e ∈ cand, listSum (allGridEdges p q) (fun x => if x = e then 1 else 0) = 1 :=
    fun e hm => listSum_indicator_of_mem (allGridEdges_nodup p q) (h1 e hm)
  have hcongr : listSum (allGridEdges p q) (fun x => if (star cx cy).coversEdge p q x then 1 else 0) =
      listSum (allGridEdges p q) (fun x => listSum cand (fun e => if x = e then 1 else 0)) := by
    apply listSum_congr; intro x _
    by_cases hcov : (star cx cy).coversEdge p q x = true
    · simp only [hcov, ↓reduceIte]
      have hsum_x := listSum_indicator_of_mem hnd_cand ((heq x).mp hcov)
      have hcomm : listSum cand (fun e => if x = e then 1 else 0) =
          listSum cand (fun e => if e = x then 1 else 0) :=
        listSum_congr fun e _ => by simp [eq_comm]
      rw [hcomm, hsum_x]
    · have hf : (star cx cy).coversEdge p q x = false := by cases h : (star cx cy).coversEdge p q x <;> simp_all
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hnx : x ∉ cand := fun hx' => hcov ((heq x).mpr hx')
      rw [listSum_congr (g := fun _ => 0), listSum_zero]
      intro e he; have hne : x ≠ e := fun h => hnx (h ▸ he); simp [hne]
  rw [hcongr, listSum_swap, listSum_congr hsum_ind, listSum_ones]
  have hlen : cand.length =
      (if 0 < cx then 1 else 0) + (if cx + 1 < q then 1 else 0) +
      (if 0 < cy then 1 else 0) + (if cy + 1 < p then 1 else 0) := by
    simp only [cand, List.length_append]
    split <;> split <;> split <;> split <;> simp
  rw [hlen]
  simp only [isCornerVert, decide_eq_false_iff_not] at hnc
  simp only [isK13, Bool.and_eq_true, decide_eq_true_eq, hx, hy, and_self,
    isCornerVert, hnc]
  by_cases hbdy : cx = 0 ∨ cx = q - 1 ∨ cy = 0 ∨ cy = p - 1 <;>
    by_cases h1 : 0 < cx <;> by_cases h2 : cx + 1 < q <;>
    by_cases h3 : 0 < cy <;> by_cases h4 : cy + 1 < p <;>
    simp [hbdy, h1, h2, h3, h4] <;> omega

private theorem corner_star_in_c4 {p q : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) (u₀ : GridVert)
    (hu_in : inGridVert p q u₀ = true) (hc : isCornerVert p q u₀ = true) :
    let cx := if u₀.1 = 0 then 0 else q - 2
    let cy := if u₀.2 = 0 then 0 else p - 2
    (c4 cx cy).inGrid p q = true ∧
    (∀ e : GridEdge, e.inGrid p q = true → e.incident u₀ = true → (c4 cx cy).coversEdge p q e = true) := by
  rcases u₀ with ⟨ux, uy⟩
  simp only [inGridVert, decide_eq_true_eq] at hu_in
  simp only [isCornerVert, decide_eq_true_eq] at hc
  dsimp only
  have hin : (if ux = 0 then 0 else q - 2) + 1 < q ∧ (if uy = 0 then 0 else p - 2) + 1 < p := by
    split <;> split <;> omega
  have hin_c4 : (c4 (if ux = 0 then 0 else q - 2) (if uy = 0 then 0 else p - 2)).inGrid p q = true := by
    simp [inGrid, hin]
  refine ⟨hin_c4, fun e he hinc => ?_⟩
  have hcx : (if ux = 0 then 0 else q - 2) = ux ∨ (if ux = 0 then 0 else q - 2) + 1 = ux := by
    rcases hc.1 with h | h <;> split <;> omega
  have hcy : (if uy = 0 then 0 else p - 2) = uy ∨ (if uy = 0 then 0 else p - 2) + 1 = uy := by
    rcases hc.2 with h | h <;> split <;> omega
  rw [coversEdge.eq_def, he, hin_c4]
  simp only [Bool.true_and]
  cases e with
  | horiz x y =>
    simp only [GridEdge.inGrid, decide_eq_true_eq] at he
    simp only [GridEdge.incident, GridEdge.endpoints, Bool.or_eq_true, beq_iff_eq,
      Prod.mk.injEq] at hinc
    simp only [decide_eq_true_eq]
    rcases hinc with ⟨rfl, rfl⟩ | ⟨h1, rfl⟩ <;> rcases hc.1 with hx0 | hx0 <;>
      rcases hcx with hcx | hcx <;> rcases hcy with hcy | hcy <;> exact ⟨by omega, by omega⟩
  | vert x y =>
    simp only [GridEdge.inGrid, decide_eq_true_eq] at he
    simp only [GridEdge.incident, GridEdge.endpoints, Bool.or_eq_true, beq_iff_eq,
      Prod.mk.injEq] at hinc
    simp only [decide_eq_true_eq]
    rcases hinc with ⟨rfl, rfl⟩ | ⟨rfl, h2⟩ <;> rcases hc.2 with hy0 | hy0 <;>
      rcases hcx with hcx | hcx <;> rcases hcy with hcy | hcy <;> exact ⟨by omega, by omega⟩

private theorem common_neighbor_dichotomy {a b w : GridVert} (hab : a ≠ b)
    (ha : gridAdj a w = true) (hb : gridAdj b w = true) :
    ((a.1 = b.1 ∨ a.2 = b.2) ∧ 2 * w.1 = a.1 + b.1 ∧ 2 * w.2 = a.2 + b.2) ∨
    ((a.1 + 1 = b.1 ∨ b.1 + 1 = a.1) ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2) ∧
      (w = (a.1, b.2) ∨ w = (b.1, a.2))) := by
  simp only [gridAdj, decide_eq_true_eq] at ha hb
  rcases ha with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases hb with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
  all_goals first
    | exact False.elim (hab (Prod.ext (by omega) (by omega)))
    | exact Or.inl ⟨Or.inl (by omega), by omega, by omega⟩
    | exact Or.inl ⟨Or.inr (by omega), by omega, by omega⟩
    | exact Or.inr ⟨by omega, by omega, Or.inl (Prod.ext (by omega) (by omega))⟩
    | exact Or.inr ⟨by omega, by omega, Or.inr (Prod.ext (by omega) (by omega))⟩

private theorem common_neighbors_c4_bounds {u₀ u₁ v₀ v₁ : GridVert}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    (h00 : gridAdj u₀ v₀ = true) (h01 : gridAdj u₀ v₁ = true)
    (h10 : gridAdj u₁ v₀ = true) (h11 : gridAdj u₁ v₁ = true) :
    ∃ cx cy : Nat,
      ((u₀ = (cx, cy) ∧ u₁ = (cx + 1, cy + 1)) ∨ (u₀ = (cx + 1, cy + 1) ∧ u₁ = (cx, cy)) ∨
       (u₀ = (cx + 1, cy) ∧ u₁ = (cx, cy + 1)) ∨ (u₀ = (cx, cy + 1) ∧ u₁ = (cx + 1, cy))) ∧
      (∀ w : GridVert, gridAdj u₀ w = true → gridAdj u₁ w = true → w = v₀ ∨ w = v₁) ∧
      (∀ z : GridVert, gridAdj z v₀ = true → gridAdj z v₁ = true → z = u₀ ∨ z = u₁) := by
  have hd0 := common_neighbor_dichotomy hu h00 h10
  have hd1 := common_neighbor_dichotomy hu h01 h11
  have hdiff : (u₀.1 + 1 = u₁.1 ∨ u₁.1 + 1 = u₀.1) ∧ (u₀.2 + 1 = u₁.2 ∨ u₁.2 + 1 = u₀.2) ∧
      (v₀ = (u₀.1, u₁.2) ∨ v₀ = (u₁.1, u₀.2)) ∧
      (v₁ = (u₀.1, u₁.2) ∨ v₁ = (u₁.1, u₀.2)) := by
    rcases hd0 with ⟨h0a, h0b, h0c⟩ | ⟨h0a, h0b, h0c⟩ <;>
      rcases hd1 with ⟨h1a, h1b, h1c⟩ | ⟨h1a, h1b, h1c⟩
    · exact False.elim (hv (Prod.ext (by omega) (by omega)))
    · omega
    · omega
    · exact ⟨h0a, h0b, h0c, h1c⟩
  refine ⟨min u₀.1 u₁.1, min u₀.2 u₁.2, ?_, ?_, ?_⟩
  · rcases hdiff.1 with hx1 | hx1 <;> rcases hdiff.2.1 with hy1 | hy1
    · left; exact ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩
    · right; right; right; exact ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩
    · right; right; left; exact ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩
    · right; left; exact ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩
  · intro w hw0 hw1
    rcases common_neighbor_dichotomy hu hw0 hw1 with ⟨ha, _⟩ | ⟨_, _, hw⟩
    · exfalso; rcases hdiff.1 with _ | _ <;> rcases hdiff.2.1 with _ | _ <;> rcases ha with _ | _ <;> omega
    · rcases hdiff.2.2.1 with rfl | rfl <;> rcases hdiff.2.2.2 with rfl | rfl <;>
        rcases hw with rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | exact False.elim (hv rfl)
  · intro z hz0 hz1
    have hv00 : gridAdj v₀ u₀ = true := by rw [gridAdj_symm]; exact h00
    have hv01 : gridAdj v₀ u₁ = true := by rw [gridAdj_symm]; exact h10
    have hv10 : gridAdj v₁ u₀ = true := by rw [gridAdj_symm]; exact h01
    have hv11 : gridAdj v₁ u₁ = true := by rw [gridAdj_symm]; exact h11
    have hvz0 : gridAdj v₀ z = true := by rw [gridAdj_symm]; exact hz0
    have hvz1 : gridAdj v₁ z = true := by rw [gridAdj_symm]; exact hz1
    have hdu0 := common_neighbor_dichotomy hv hv00 hv10
    have hdu1 := common_neighbor_dichotomy hv hv01 hv11
    have hudiff : (v₀.1 + 1 = v₁.1 ∨ v₁.1 + 1 = v₀.1) ∧ (v₀.2 + 1 = v₁.2 ∨ v₁.2 + 1 = v₀.2) ∧
        (u₀ = (v₀.1, v₁.2) ∨ u₀ = (v₁.1, v₀.2)) ∧
        (u₁ = (v₀.1, v₁.2) ∨ u₁ = (v₁.1, v₀.2)) := by
      rcases hdu0 with ⟨_, _⟩ | ⟨h0a, h0b, h0c⟩ <;> rcases hdu1 with ⟨_, _⟩ | ⟨h1a, h1b, h1c⟩
      · exact False.elim (hu (Prod.ext (by omega) (by omega)))
      · omega
      · omega
      · exact ⟨h0a, h0b, h0c, h1c⟩
    rcases common_neighbor_dichotomy hv hvz0 hvz1 with ⟨ha, _⟩ | ⟨_, _, hz⟩
    · exfalso; rcases hudiff.1 with _ | _ <;> rcases hudiff.2.1 with _ | _ <;> rcases ha with _ | _ <;> omega
    · rcases hudiff.2.2.1 with rfl | rfl <;> rcases hudiff.2.2.2 with rfl | rfl <;>
        rcases hz with rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | exact False.elim (hu rfl)

end MaxBiclique

open MaxBiclique in
/-- **`[GHM19-E1]` Maximal Biclique Classification (`p = 1` vs `2 ≤ p ≤ q`):**
Every non-empty biclique `K : Biclique p q` (`1 ≤ p`, `1 ≤ q`) is edge-contained in some
`b : MaxBiclique` with `b.inGrid p q = true`. Moreover:
- If `p = 1`, `b` is a `star`, so `K` covers at most `2` edges.
- If `2 ≤ p` and `2 ≤ q`, `K` is edge-contained in a proper maximal biclique (`isProper p q = true`,
  i.e., `K_{1,3}`, `K_{1,4}`, or `C_4`). -/
theorem biclique_sub_maxBiclique {p q : Nat} (_hp : 1 ≤ p) (_hq : 1 ≤ q) (K : Biclique p q) :
    ∃ b : MaxBiclique, b.inGrid p q = true ∧
      (∀ e : GridEdge, K.coversEdge e = true → b.coversEdge p q e = true) ∧
      ((2 ≤ p ∧ 2 ≤ q) → b.isProper p q = true) := by
  have ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil K.left K.left_nonempty
  have ⟨v₀, hv₀⟩ := List.exists_mem_of_ne_nil K.right K.right_nonempty
  have hsingle : ∀ (w₀ : GridVert), inGridVert p q w₀ = true →
      (∀ e, K.coversEdge e = true → e.incident w₀ = true) →
      ∃ b : MaxBiclique, b.inGrid p q = true ∧
        (∀ e, K.coversEdge e = true → b.coversEdge p q e = true) ∧
        ((2 ≤ p ∧ 2 ≤ q) → b.isProper p q = true) := by
    intro w₀ hw₀ hinc
    by_cases hcorner : (2 ≤ p ∧ 2 ≤ q) ∧ isCornerVert p q w₀ = true
    · obtain ⟨⟨hp2, hq2⟩, hc⟩ := hcorner
      obtain ⟨hc4_in, hc4_cov⟩ := corner_star_in_c4 hp2 hq2 w₀ hw₀ hc
      let cx := if w₀.1 = 0 then 0 else q - 2
      let cy := if w₀.2 = 0 then 0 else p - 2
      refine ⟨.c4 cx cy, hc4_in, fun e he => ?_, fun _ => hc4_in⟩
      simp only [Biclique.coversEdge, Bool.and_eq_true] at he
      exact hc4_cov e he.1 (hinc e (by simp [Biclique.coversEdge, he.1, he.2]))
    · have hw₀_in : w₀.1 < q ∧ w₀.2 < p := by
        simpa only [inGridVert, decide_eq_true_eq] using hw₀
      refine ⟨.star w₀.1 w₀.2, by simp [MaxBiclique.inGrid, hw₀_in], fun e he => ?_, fun hpq => ?_⟩
      · simp only [Biclique.coversEdge, Bool.and_eq_true] at he
        simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, he.1, hw₀_in,
          hinc e (by simp [Biclique.coversEdge, he.1, he.2])]
      · have hnc : isCornerVert p q w₀ = false := by
          cases hc : isCornerVert p q w₀
          · rfl
          · exact False.elim (hcorner ⟨hpq, hc⟩)
        simp [MaxBiclique.isProper, hw₀_in, hnc]
  by_cases hL : ∀ u ∈ K.left, u = u₀
  · apply hsingle u₀ (K.left_in u₀ hu₀)
    intro e he
    simp only [Biclique.coversEdge, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at he
    rcases he.2 with ⟨h1, _⟩ | ⟨h2, _⟩
    · simp [GridEdge.incident, hL _ h1]
    · simp [GridEdge.incident, hL _ h2]
  · by_cases hR : ∀ v ∈ K.right, v = v₀
    · apply hsingle v₀ (K.right_in v₀ hv₀)
      intro e he
      simp only [Biclique.coversEdge, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at he
      rcases he.2 with ⟨_, h2⟩ | ⟨_, h1⟩
      · simp [GridEdge.incident, hR _ h2]
      · simp [GridEdge.incident, hR _ h1]
    · have ⟨u₁, hu₁, hu_ne⟩ : ∃ u₁ ∈ K.left, u₀ ≠ u₁ := by
        refine Classical.byContradiction fun hall => ?_
        apply hL; intro u hu
        refine Classical.byContradiction fun hne => ?_
        exact hall ⟨u, hu, fun heq => hne heq.symm⟩
      have ⟨v₁, hv₁, hv_ne⟩ : ∃ v₁ ∈ K.right, v₀ ≠ v₁ := by
        refine Classical.byContradiction fun hall => ?_
        apply hR; intro v hv
        refine Classical.byContradiction fun hne => ?_
        exact hall ⟨v, hv, fun heq => hne heq.symm⟩
      obtain ⟨cx, cy, hdiag, hw_only, hz_only⟩ := common_neighbors_c4_bounds hu_ne hv_ne
        (K.complete u₀ hu₀ v₀ hv₀) (K.complete u₀ hu₀ v₁ hv₁)
        (K.complete u₁ hu₁ v₀ hv₀) (K.complete u₁ hu₁ v₁ hv₁)
      have hu₀_in := K.left_in u₀ hu₀
      have hu₁_in := K.left_in u₁ hu₁
      simp only [inGridVert, decide_eq_true_eq] at hu₀_in hu₁_in
      have hc4_in : cx + 1 < q ∧ cy + 1 < p := by
        rcases hdiag with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have hv_corners : ∀ z ∈ [u₀, u₁, v₀, v₁],
          (z.1 = cx ∨ z.1 = cx + 1) ∧ (z.2 = cy ∨ z.2 = cy + 1) := by
        intro z hz
        have hadj00 := K.complete u₀ hu₀ v₀ hv₀
        have hadj01 := K.complete u₀ hu₀ v₁ hv₁
        have hadj10 := K.complete u₁ hu₁ v₀ hv₀
        have hadj11 := K.complete u₁ hu₁ v₁ hv₁
        simp only [gridAdj, decide_eq_true_eq] at hadj00 hadj01 hadj10 hadj11
        rcases hdiag with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz <;>
          rcases hz with rfl | rfl | rfl | rfl <;> omega
      refine ⟨.c4 cx cy, by simp [MaxBiclique.inGrid, hc4_in], fun e he => ?_,
        fun _ => by simp [MaxBiclique.isProper, hc4_in]⟩
      simp only [Biclique.coversEdge, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at he
      have hpts : ((e.endpoints.1.1 = cx ∨ e.endpoints.1.1 = cx + 1) ∧
                   (e.endpoints.1.2 = cy ∨ e.endpoints.1.2 = cy + 1)) ∧
                  ((e.endpoints.2.1 = cx ∨ e.endpoints.2.1 = cx + 1) ∧
                   (e.endpoints.2.2 = cy ∨ e.endpoints.2.2 = cy + 1)) := by
        rcases he.2 with ⟨h1L, h2R⟩ | ⟨h2L, h1R⟩
        · have h1 := hz_only e.endpoints.1 (K.complete _ h1L v₀ hv₀) (K.complete _ h1L v₁ hv₁)
          have h2 := hw_only e.endpoints.2 (K.complete u₀ hu₀ _ h2R) (K.complete u₁ hu₁ _ h2R)
          exact ⟨hv_corners _ (by rcases h1 with h | h <;> simp [h]),
                 hv_corners _ (by rcases h2 with h | h <;> simp [h])⟩
        · have h2 := hz_only e.endpoints.2 (K.complete _ h2L v₀ hv₀) (K.complete _ h2L v₁ hv₁)
          have h1 := hw_only e.endpoints.1 (K.complete u₀ hu₀ _ h1R) (K.complete u₁ hu₁ _ h1R)
          exact ⟨hv_corners _ (by rcases h1 with h | h <;> simp [h]),
                 hv_corners _ (by rcases h2 with h | h <;> simp [h])⟩
      have he_in : e.inGrid p q = true := he.1
      have hc4_b : (MaxBiclique.c4 cx cy).inGrid p q = true := by simp [MaxBiclique.inGrid, hc4_in]
      rw [MaxBiclique.coversEdge.eq_def, he_in, hc4_b]
      simp only [Bool.true_and]
      cases e with
      | horiz x y =>
        simp only [GridEdge.endpoints] at hpts
        simp only [decide_eq_true_eq]
        exact ⟨by omega, hpts.1.2⟩
      | vert x y =>
        simp only [GridEdge.endpoints] at hpts
        simp only [decide_eq_true_eq]
        exact ⟨by omega, hpts.1.1⟩

/-- When `p = 1` and `1 ≤ q`, every biclique covers at most `2` edges (`[GHM19-E1]`). -/
theorem biclique_edgeCount_le_two_of_p_eq_one {q : Nat} (hq : 1 ≤ q) (K : Biclique 1 q) :
    ((allGridEdges 1 q).filter K.coversEdge).length ≤ 2 := by
  obtain ⟨b, hb, hcov, _⟩ := biclique_sub_maxBiclique (Nat.le_refl 1) hq K
  have hstar : ∃ cx, b = .star cx 0 := by
    cases b with
    | c4 cx cy => simp [MaxBiclique.inGrid] at hb
    | star cx cy =>
      simp only [MaxBiclique.inGrid, decide_eq_true_eq] at hb
      exact ⟨cx, by
        have hcy : cy = 0 := by omega
        rw [hcy]⟩
  obtain ⟨cx, rfl⟩ := hstar
  let cand := [GridEdge.horiz cx 0, GridEdge.horiz (cx - 1) 0]
  refine Nat.le_trans (filter_length_le_of_subset_nodup (ys := cand)
    (allGridEdges_nodup 1 q) ?_) (by simp [cand])
  intro e he_mem he
  have hb_cov := hcov e he
  simp only [MaxBiclique.coversEdge, Bool.and_eq_true] at hb_cov
  have he_in := (mem_allGridEdges_iff 1 q e).mp he_mem
  cases e with
  | horiz x y =>
    simp only [GridEdge.inGrid, decide_eq_true_eq] at he_in
    have hy : y = 0 := by omega
    subst hy
    simp only [GridEdge.incident, GridEdge.endpoints, Bool.or_eq_true, beq_iff_eq,
      Prod.mk.injEq] at hb_cov
    rcases hb_cov.2 with ⟨rfl, _⟩ | ⟨h1, _⟩
    · simp [cand]
    · simp [cand, show x = cx - 1 by omega]
  | vert x y => simp [GridEdge.inGrid] at he_in

/-- Duplicate-free deduplication of a list preserving membership without increasing length. -/
def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: l => let r := dedupList l; if a ∈ r then r else a :: r

/-- Membership is preserved by `dedupList`. -/
theorem mem_dedupList {α : Type} [DecidableEq α] {l : List α} {x : α} :
    x ∈ dedupList l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupList]
  | cons a l ih =>
    simp only [dedupList]
    by_cases h : a ∈ dedupList l
    · simp only [h, ↓reduceIte, List.mem_cons, ih]
      constructor
      · intro hx; exact Or.inr hx
      · rintro (rfl | hx); exact ih.mp h; exact hx
    · simp only [h, ↓reduceIte, List.mem_cons, ih]

/-- Every output of `dedupList` is duplicate-free (`Nodup`). -/
theorem nodup_dedupList {α : Type} [DecidableEq α] (l : List α) : (dedupList l).Nodup := by
  induction l with
  | nil => simp [dedupList]
  | cons a l ih =>
    simp only [dedupList]
    by_cases h : a ∈ dedupList l
    · simp only [h, ↓reduceIte]; exact ih
    · split
      · rename_i h'; exact absurd h' h
      · simp only [List.nodup_cons]; exact ⟨h, ih⟩

/-- Deduplication never increases list length. -/
theorem dedupList_length_le {α : Type} [DecidableEq α] (l : List α) :
    (dedupList l).length ≤ l.length := by
  induction l with
  | nil => simp [dedupList]
  | cons a l ih =>
    simp only [dedupList, List.length_cons]
    by_cases h : a ∈ dedupList l
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte, List.length_cons]; omega

/-- If an element already occurs in `l`, deduplicating `a :: l` gives a list of length
strictly smaller than `(a :: l).length`. -/
theorem dedupList_length_lt_of_mem {α : Type} [DecidableEq α] {a : α} {l : List α}
    (ha : a ∈ l) : (dedupList (a :: l)).length < (a :: l).length := by
  simp only [dedupList, mem_dedupList.mpr ha, ↓reduceIte, List.length_cons]
  exact Nat.lt_succ_of_le (dedupList_length_le l)

/-- True iff `C : List MaxBiclique` is a valid duplicate-free proper cover of $G_{p,q}$. -/
def IsProperMaxCover (p q : Nat) (C : List MaxBiclique) : Prop :=
  C.Nodup ∧ (∀ b ∈ C, b.isProper p q = true) ∧
    (∀ e : GridEdge, e.inGrid p q = true → ∃ b ∈ C, b.coversEdge p q e = true)

private theorem isProper_imp_inGrid {p q : Nat} {b : MaxBiclique} (hb : b.isProper p q = true) :
    b.inGrid p q = true := by
  cases b with
  | c4 _ _ => exact hb
  | star _ _ => simp only [MaxBiclique.isProper, Bool.and_eq_true] at hb; exact hb.1

/-- Equivalence between general biclique covers and duplicate-free proper `MaxBiclique` covers
for `2 ≤ p` and `2 ≤ q`. -/
theorem hasBicliqueCoverSize_iff_properMax {p q k : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    HasBicliqueCoverSize p q k ↔
      ∃ C : List MaxBiclique, C.length ≤ k ∧ IsProperMaxCover p q C := by
  constructor
  · rintro ⟨C, hlen, hcov⟩
    have hmap : ∀ K : Biclique p q, ∃ b : MaxBiclique, b.isProper p q = true ∧
        ∀ e, K.coversEdge e = true → b.coversEdge p q e = true := by
      intro K
      obtain ⟨b, _, hsub, hprop⟩ := biclique_sub_maxBiclique (by omega) (by omega) K
      exact ⟨b, hprop ⟨hp, hq⟩, hsub⟩
    suffices ∀ (Cs : List (Biclique p q)),
        ∃ Bs : List MaxBiclique, Bs.length ≤ Cs.length ∧
          (∀ b ∈ Bs, b.isProper p q = true) ∧
          (∀ e, (∃ K ∈ Cs, K.coversEdge e = true) → ∃ b ∈ Bs, b.coversEdge p q e = true) by
      obtain ⟨Bs, hblen, hbprop, hbcov⟩ := this C
      refine ⟨dedupList Bs, Nat.le_trans (dedupList_length_le Bs)
        (Nat.le_trans hblen hlen), nodup_dedupList Bs, ?_, ?_⟩
      · intro b hb; exact hbprop b (mem_dedupList.mp hb)
      · intro e he
        obtain ⟨b, hbm, hbc⟩ := hbcov e (hcov e he)
        exact ⟨b, mem_dedupList.mpr hbm, hbc⟩
    intro Cs
    induction Cs with
    | nil =>
      refine ⟨[], Nat.le_refl 0, fun _ h => False.elim (List.not_mem_nil h), ?_⟩
      rintro _ ⟨_, h, _⟩
      exact False.elim (List.not_mem_nil h)
    | cons K Ks ih =>
      obtain ⟨b, hbprop, hbsub⟩ := hmap K
      obtain ⟨Bs, hblen, hBsprop, hBscov⟩ := ih
      refine ⟨b :: Bs, Nat.succ_le_succ hblen, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxs
        · exact hbprop
        · exact hBsprop x hxs
      · rintro e ⟨K', hK', hKe⟩
        rcases List.mem_cons.mp hK' with rfl | hKs
        · exact ⟨b, List.mem_cons_self, hbsub e hKe⟩
        · obtain ⟨b', hb'm, hb'c⟩ := hBscov e ⟨K', hKs, hKe⟩
          exact ⟨b', List.mem_cons_of_mem b hb'm, hb'c⟩
  · rintro ⟨C, hlen, _, hprop, hcov⟩
    refine ⟨C.attach.map (fun ⟨b, hb⟩ => b.toBiclique p q (isProper_imp_inGrid (hprop b hb))
      (Or.inl hp)), ?_, ?_⟩
    · simp only [List.length_map, List.length_attach]; exact hlen
    · intro e he
      obtain ⟨b, hbm, hbc⟩ := hcov e he
      refine ⟨b.toBiclique p q (isProper_imp_inGrid (hprop b hbm)) (Or.inl hp), ?_, ?_⟩
      · exact List.mem_map.mpr ⟨⟨b, hbm⟩, List.mem_attach C ⟨b, hbm⟩, rfl⟩
      · rw [MaxBiclique.toBiclique_coversEdge_iff]; exact hbc

/-- For `2 ≤ p, 2 ≤ q` and a proper `MaxBiclique` cover of minimum size `k`, we can obtain a
duplicate-free proper `MaxBiclique` cover of exact length `k`. -/
theorem exact_length_properMaxCover_of_bc {p q k : Nat} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hbc : IsBicliqueCoveringNumber p q k) :
    ∃ C : List MaxBiclique, C.length = k ∧ IsProperMaxCover p q C := by
  obtain ⟨C, hlen, hprop⟩ := (hasBicliqueCoverSize_iff_properMax hp hq).mp hbc.1
  have hge : k ≤ C.length := hbc.2 _ ((hasBicliqueCoverSize_iff_properMax hp hq).mpr
    ⟨C, Nat.le_refl _, hprop⟩)
  exact ⟨C, Nat.le_antisymm hlen hge, hprop⟩

/-! ## Section 3: Lemma 2, Lemma 3 (`S(G_{p,q})`), and Base Cases `p = 1, 2` -/

/-- Black-vertex parity list of `G_{p,q}`: all `(x, y)` with `(x + y) % 2 = 1`. -/
def parityVertices (p q : Nat) : List GridVert :=
  (List.range p).flatMap fun y =>
    ((List.range q).filter (fun x => (x + y) % 2 == 1)).map (fun x => (x, y))

private theorem filter_mod2_count_pair (q : Nat) :
    ((List.range q).filter (fun x => x % 2 == 1)).length +
    ((List.range q).filter (fun x => (x + 1) % 2 == 1)).length = q := by
  induction q with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.filter_append,
      List.length_append, List.length_append]
    simp only [List.filter_cons, List.filter_nil]
    by_cases hk : k % 2 = 1
    · simp [hk, show (k + 1) % 2 ≠ 1 by omega]; omega
    · simp [hk, show (k + 1) % 2 = 1 by omega]; omega

private theorem filter_mod2_odd_len (q : Nat) :
    ((List.range q).filter (fun x => x % 2 == 1)).length = q / 2 := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    match q with
    | 0 => simp
    | 1 => decide
    | m + 2 =>
      rw [List.range_succ, List.filter_append, List.length_append,
          List.range_succ, List.filter_append, List.length_append]
      have ih_m := ih m (by omega)
      simp only [List.filter_cons, List.filter_nil]
      by_cases hm : m % 2 = 1
      · simp [hm, show (m + 1) % 2 ≠ 1 by omega, ih_m]
      · simp [hm, show (m + 1) % 2 = 1 by omega, ih_m]

private theorem filter_mod2_even_len (q : Nat) :
    ((List.range q).filter (fun x => (x + 1) % 2 == 1)).length = (q + 1) / 2 := by
  have h := filter_mod2_count_pair q
  rw [filter_mod2_odd_len] at h
  omega

/-- The number of odd-parity vertices `(x + y) % 2 = 1` in `G_{p,q}` is `(p * q) / 2`. -/
theorem parityVertices_length (p q : Nat) : (parityVertices p q).length = (p * q) / 2 := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    match p with
    | 0 => simp [parityVertices]
    | 1 =>
      simp only [parityVertices, List.range_one, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_map, Nat.add_zero, Nat.one_mul]
      exact filter_mod2_odd_len q
    | k + 2 =>
      have htwo : (parityVertices (k + 2) q).length = (parityVertices k q).length + q := by
        simp only [parityVertices, List.range_succ, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.length_append, List.length_map]
        have hpair : ((List.range q).filter (fun x => (x + k) % 2 == 1)).length +
            ((List.range q).filter (fun x => (x + (k + 1)) % 2 == 1)).length = q := by
          by_cases hk : k % 2 = 0
          · have h1 : ∀ x, ((x + k) % 2 == 1) = (x % 2 == 1) := fun x => by
              simp [show (x + k) % 2 = x % 2 by omega]
            have h2 : ∀ x, ((x + (k + 1)) % 2 == 1) = ((x + 1) % 2 == 1) := fun x => by
              simp [show (x + (k + 1)) % 2 = (x + 1) % 2 by omega]
            simp only [h1, h2]; exact filter_mod2_count_pair q
          · have h1 : ∀ x, ((x + k) % 2 == 1) = ((x + 1) % 2 == 1) := fun x => by
              simp [show (x + k) % 2 = (x + 1) % 2 by omega]
            have h2 : ∀ x, ((x + (k + 1)) % 2 == 1) = (x % 2 == 1) := fun x => by
              simp [show (x + (k + 1)) % 2 = x % 2 by omega]
            simp only [h1, h2]; rw [Nat.add_comm]; exact filter_mod2_count_pair q
        omega
      rw [htwo, ih k (by omega)]
      have : (k + 2) * q = k * q + 2 * q := by rw [Nat.add_mul]
      omega

/-- **Lemma 2 (`bc(G_{p,q}) ≤ ⌊pq/2⌋`):** For all `1 ≤ p` and `1 ≤ q`, `G_{p,q}` admits a
biclique cover of size `(p * q) / 2`. -/
theorem lemma2_upper_bound {p q : Nat} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    HasBicliqueCoverSize p q ((p * q) / 2) := by
  by_cases hpq1 : p = 1 ∧ q = 1
  · rcases hpq1 with ⟨rfl, rfl⟩
    refine ⟨[], Nat.le_refl 0, fun e he => ?_⟩
    cases e <;> simp [GridEdge.inGrid] at he
  · have hdeg : 2 ≤ p ∨ 2 ≤ q := by omega
    have hmem_pv : ∀ v : GridVert, inGridVert p q v = true → (v.1 + v.2) % 2 = 1 →
        v ∈ parityVertices p q := by
      intro ⟨vx, vy⟩ hv hpar
      simp only [inGridVert, decide_eq_true_eq] at hv
      simp only [parityVertices, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
      exact ⟨vy, hv.2, vx, ⟨hv.1, by simp [hpar]⟩, rfl⟩
    have hin_pv : ∀ v ∈ parityVertices p q, inGridVert p q v = true := by
      intro ⟨vx, vy⟩ hv
      simp only [parityVertices, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_range] at hv
      obtain ⟨y, hy, x, ⟨hx, _⟩, heq⟩ := hv
      cases heq; simp [inGridVert, hx, hy]
    refine ⟨(parityVertices p q).attach.map (fun ⟨v, hv⟩ =>
      (MaxBiclique.star v.1 v.2).toBiclique p q (by
        have h := hin_pv v hv
        simp only [inGridVert, decide_eq_true_eq] at h
        simp [MaxBiclique.inGrid, h]) hdeg), ?_, ?_⟩
    · simp only [List.length_map, List.length_attach, parityVertices_length, Nat.le_refl]
    · intro e he
      have hadj := GridEdge.endpoints_inGrid_and_adj he
      have hpar_diff : (e.endpoints.1.1 + e.endpoints.1.2) % 2 = 1 ∨
          (e.endpoints.2.1 + e.endpoints.2.2) % 2 = 1 := by
        cases e <;> simp [GridEdge.endpoints] <;> omega
      rcases hpar_diff with h1 | h2
      · have hm := hmem_pv e.endpoints.1 hadj.1 h1
        have h1_in : (MaxBiclique.star e.endpoints.1.1 e.endpoints.1.2).inGrid p q = true := by
          have := hadj.1; simp only [inGridVert, decide_eq_true_eq] at this
          simp [MaxBiclique.inGrid, this]
        refine ⟨(MaxBiclique.star e.endpoints.1.1 e.endpoints.1.2).toBiclique p q h1_in hdeg,
          List.mem_map.mpr ⟨⟨e.endpoints.1, hm⟩, List.mem_attach _ _, rfl⟩, ?_⟩
        rw [MaxBiclique.toBiclique_coversEdge_iff]
        simp [MaxBiclique.coversEdge, he, h1_in, GridEdge.incident]
      · have hm := hmem_pv e.endpoints.2 hadj.2.1 h2
        have h2_in : (MaxBiclique.star e.endpoints.2.1 e.endpoints.2.2).inGrid p q = true := by
          have := hadj.2.1; simp only [inGridVert, decide_eq_true_eq] at this
          simp [MaxBiclique.inGrid, this]
        refine ⟨(MaxBiclique.star e.endpoints.2.1 e.endpoints.2.2).toBiclique p q h2_in hdeg,
          List.mem_map.mpr ⟨⟨e.endpoints.2, hm⟩, List.mem_attach _ _, rfl⟩, ?_⟩
        rw [MaxBiclique.toBiclique_coversEdge_iff]
        simp [MaxBiclique.coversEdge, he, h2_in, GridEdge.incident]

/-- Concentric layer index `min(x, q - 1 - x, y, p - 1 - y)` of vertex `v` in $G_{p,q}$. -/
def layerOf (p q : Nat) (v : GridVert) : Nat :=
  min (min v.1 (q - 1 - v.1)) (min v.2 (p - 1 - v.2))

/-- Membership predicate for Lemma 3's inductive special edge set `S(G_{p,q})`. -/
def inSpecialEdges (p q : Nat) (e : GridEdge) : Bool :=
  e.inGrid p q &&
  let r := layerOf p q e.endpoints.1
  decide (layerOf p q e.endpoints.2 = r) && (decide (2 * r + 2 < p) || e.isHoriz)

private theorem layerOf_shift {p q x y : Nat} (hx1 : 1 ≤ x) (hx2 : x + 1 < q)
    (hy1 : 1 ≤ y) (hy2 : y + 1 < p) :
    layerOf p q (x, y) = layerOf (p - 2) (q - 2) (x - 1, y - 1) + 1 := by
  simp only [layerOf]; omega

private theorem inSpecialEdges_p1 {q : Nat} (e : GridEdge) :
    inSpecialEdges 1 q e = (e.inGrid 1 q && e.isHoriz) := by
  cases e with
  | horiz x y =>
    by_cases he : (GridEdge.horiz x y).inGrid 1 q = true
    · simp only [GridEdge.inGrid, decide_eq_true_eq] at he
      have hy : y = 0 := by omega
      subst hy
      simp [inSpecialEdges, GridEdge.inGrid, he.1, GridEdge.endpoints, layerOf, GridEdge.isHoriz]
    · have hf : (GridEdge.horiz x y).inGrid 1 q = false := by
        cases h : (GridEdge.horiz x y).inGrid 1 q <;> simp_all
      simp [inSpecialEdges, hf]
  | vert x y => simp [inSpecialEdges, GridEdge.inGrid, GridEdge.isHoriz]

private theorem inSpecialEdges_p2 {q : Nat} (e : GridEdge) :
    inSpecialEdges 2 q e = (e.inGrid 2 q && e.isHoriz) := by
  cases e with
  | horiz x y =>
    by_cases he : (GridEdge.horiz x y).inGrid 2 q = true
    · simp only [GridEdge.inGrid, decide_eq_true_eq] at he
      have h0 : layerOf 2 q (x, y) = 0 := by simp [layerOf]; omega
      have h1 : layerOf 2 q (x + 1, y) = 0 := by simp [layerOf]; omega
      simp [inSpecialEdges, GridEdge.inGrid, he.1, he.2, GridEdge.endpoints, h0, h1,
        GridEdge.isHoriz]
    · have hf : (GridEdge.horiz x y).inGrid 2 q = false := by
        cases h : (GridEdge.horiz x y).inGrid 2 q <;> simp_all
      simp [inSpecialEdges, hf]
  | vert x y => simp [inSpecialEdges, GridEdge.inGrid, GridEdge.isHoriz]

private theorem inSpecialEdges_step {p q : Nat} (hp : 3 ≤ p) (hq : p ≤ q) (e : GridEdge) :
    (if inSpecialEdges p q e then 1 else 0) =
      (if isOutEdge p q e then 1 else 0) +
      (match e with
       | .horiz (x + 1) (y + 1) => if inSpecialEdges (p - 2) (q - 2) (.horiz x y) then 1 else 0
       | .vert (x + 1) (y + 1) => if inSpecialEdges (p - 2) (q - 2) (.vert x y) then 1 else 0
       | _ => 0) := by
  cases e with
  | horiz x y =>
    by_cases he : (GridEdge.horiz x y).inGrid p q = true
    · simp only [GridEdge.inGrid, decide_eq_true_eq] at he
      by_cases hyb : y = 0 ∨ y = p - 1
      · have hout : isOutEdge p q (.horiz x y) = true := by
          simp [isOutEdge, GridEdge.inGrid, he.1, he.2, hyb]
        have h0 : layerOf p q (x, y) = 0 := by simp [layerOf]; omega
        have h1 : layerOf p q (x + 1, y) = 0 := by simp [layerOf]; omega
        have hsp : inSpecialEdges p q (.horiz x y) = true := by
          simp [inSpecialEdges, GridEdge.inGrid, he.1, he.2, GridEdge.endpoints, h0, h1,
            GridEdge.isHoriz]
        have hzero : (match GridEdge.horiz x y with
            | .horiz (x' + 1) (y' + 1) =>
              if inSpecialEdges (p - 2) (q - 2) (.horiz x' y') then 1 else 0
            | .vert (x' + 1) (y' + 1) =>
              if inSpecialEdges (p - 2) (q - 2) (.vert x' y') then 1 else 0
            | _ => 0) = 0 := by
          rcases hyb with rfl | rfl
          · cases x <;> rfl
          · have hp1 : p - 1 = (p - 2) + 1 := by omega
            rw [hp1]
            cases x with
            | zero => rfl
            | succ x' =>
              have hnot : (GridEdge.horiz x' (p - 2)).inGrid (p - 2) (q - 2) = false := by
                simp [GridEdge.inGrid]
              simp [inSpecialEdges, hnot]
        simp [hsp, hout, hzero]
      · have hout : isOutEdge p q (.horiz x y) = false := by simp [isOutEdge, hyb]
        by_cases hx0 : x = 0 ∨ x + 1 = q - 1
        · rcases hx0 with rfl | hx1
          · have h0 : layerOf p q (0, y) = 0 := by simp [layerOf]
            have h1 : layerOf p q (1, y) = 1 := by simp [layerOf]; omega
            simp [inSpecialEdges, GridEdge.endpoints, h0, h1, hout]
          · have h0 : layerOf p q (x, y) = 1 := by simp [layerOf]; omega
            have h1 : layerOf p q (x + 1, y) = 0 := by simp [layerOf]; omega
            have hsp : inSpecialEdges p q (.horiz x y) = false := by
              simp [inSpecialEdges, GridEdge.endpoints, h0, h1]
            have hzero : (match GridEdge.horiz x y with
                | .horiz (x' + 1) (y' + 1) =>
                  if inSpecialEdges (p - 2) (q - 2) (.horiz x' y') then 1 else 0
                | .vert (x' + 1) (y' + 1) =>
                  if inSpecialEdges (p - 2) (q - 2) (.vert x' y') then 1 else 0
                | _ => 0) = 0 := by
              cases x with
              | zero => omega
              | succ x' =>
                cases y with
                | zero => omega
                | succ y' =>
                  have hnot : (GridEdge.horiz x' y').inGrid (p - 2) (q - 2) = false := by
                    simp [GridEdge.inGrid]; omega
                  simp [inSpecialEdges, hnot]
            simp [hsp, hout, hzero]
        · obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
          obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
          have hl1 := layerOf_shift (p := p) (q := q) (x := x' + 1) (y := y' + 1)
            (by omega) (by omega) (by omega) (by omega)
          have hl2 := layerOf_shift (p := p) (q := q) (x := x' + 2) (y := y' + 1)
            (by omega) (by omega) (by omega) (by omega)
          have he' : (GridEdge.horiz x' y').inGrid (p - 2) (q - 2) = true := by
            simp [GridEdge.inGrid]; omega
          simp only [GridEdge.inGrid, decide_eq_true_eq] at he'
          have heq : inSpecialEdges p q (.horiz (x' + 1) (y' + 1)) =
              inSpecialEdges (p - 2) (q - 2) (.horiz x' y') := by
            simp [inSpecialEdges, GridEdge.inGrid, he, he'.1, he'.2, GridEdge.endpoints,
              GridEdge.isHoriz, hl1, hl2]
            rfl
          simp [hout, heq]
    · have hf : (GridEdge.horiz x y).inGrid p q = false := by
        cases h : (GridEdge.horiz x y).inGrid p q <;> simp_all
      have hf' : ∀ x' y', x = x' + 1 → y = y' + 1 →
          (GridEdge.horiz x' y').inGrid (p - 2) (q - 2) = false := by
        intro x' y' hx' hy'
        simp only [GridEdge.inGrid, decide_eq_false_iff_not]
        simp only [GridEdge.inGrid, decide_eq_true_eq] at he
        omega
      simp only [inSpecialEdges, isOutEdge, hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_add]
      cases x with
      | zero => simp
      | succ x' => cases y with | zero => simp | succ y' => simp [hf' x' y' rfl rfl]
  | vert x y =>
    by_cases he : (GridEdge.vert x y).inGrid p q = true
    · simp only [GridEdge.inGrid, decide_eq_true_eq] at he
      by_cases hxb : x = 0 ∨ x = q - 1
      · have hout : isOutEdge p q (.vert x y) = true := by
          simp [isOutEdge, GridEdge.inGrid, he.1, he.2, hxb]
        have h0 : layerOf p q (x, y) = 0 := by simp [layerOf]; omega
        have h1 : layerOf p q (x, y + 1) = 0 := by simp [layerOf]; omega
        have hsp : inSpecialEdges p q (.vert x y) = true := by
          have hp2 : 2 < p := by omega
          simp [inSpecialEdges, GridEdge.inGrid, he.1, he.2, GridEdge.endpoints, h0, h1, hp2]
        have hzero : (match GridEdge.vert x y with
            | .horiz (x' + 1) (y' + 1) =>
              if inSpecialEdges (p - 2) (q - 2) (.horiz x' y') then 1 else 0
            | .vert (x' + 1) (y' + 1) =>
              if inSpecialEdges (p - 2) (q - 2) (.vert x' y') then 1 else 0
            | _ => 0) = 0 := by
          rcases hxb with rfl | rfl
          · cases y <;> rfl
          · have hq1 : q - 1 = (q - 2) + 1 := by omega
            rw [hq1]
            cases y with
            | zero => rfl
            | succ y' =>
              have hnot : (GridEdge.vert (q - 2) y').inGrid (p - 2) (q - 2) = false := by
                simp [GridEdge.inGrid]
              simp [inSpecialEdges, hnot]
        simp [hsp, hout, hzero]
      · have hout : isOutEdge p q (.vert x y) = false := by simp [isOutEdge, hxb]
        by_cases hy0 : y = 0 ∨ y + 1 = p - 1
        · rcases hy0 with rfl | hy1
          · have h0 : layerOf p q (x, 0) = 0 := by simp [layerOf]
            have h1 : layerOf p q (x, 1) = 1 := by simp [layerOf]; omega
            simp [inSpecialEdges, GridEdge.endpoints, h0, h1, hout]
          · have h0 : layerOf p q (x, y) = 1 := by simp [layerOf]; omega
            have h1 : layerOf p q (x, y + 1) = 0 := by simp [layerOf]; omega
            have hsp : inSpecialEdges p q (.vert x y) = false := by
              simp [inSpecialEdges, GridEdge.endpoints, h0, h1]
            have hzero : (match GridEdge.vert x y with
                | .horiz (x' + 1) (y' + 1) =>
                  if inSpecialEdges (p - 2) (q - 2) (.horiz x' y') then 1 else 0
                | .vert (x' + 1) (y' + 1) =>
                  if inSpecialEdges (p - 2) (q - 2) (.vert x' y') then 1 else 0
                | _ => 0) = 0 := by
              cases x with
              | zero => omega
              | succ x' =>
                cases y with
                | zero => omega
                | succ y' =>
                  have hnot : (GridEdge.vert x' y').inGrid (p - 2) (q - 2) = false := by
                    simp [GridEdge.inGrid]; omega
                  simp [inSpecialEdges, hnot]
            simp [hsp, hout, hzero]
        · obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
          obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
          have hl1 := layerOf_shift (p := p) (q := q) (x := x' + 1) (y := y' + 1)
            (by omega) (by omega) (by omega) (by omega)
          have hl2 := layerOf_shift (p := p) (q := q) (x := x' + 1) (y := y' + 2)
            (by omega) (by omega) (by omega) (by omega)
          have he' : (GridEdge.vert x' y').inGrid (p - 2) (q - 2) = true := by
            simp [GridEdge.inGrid]; omega
          simp only [GridEdge.inGrid, decide_eq_true_eq] at he'
          have heq : inSpecialEdges p q (.vert (x' + 1) (y' + 1)) =
              inSpecialEdges (p - 2) (q - 2) (.vert x' y') := by
            simp only [inSpecialEdges, GridEdge.inGrid, he, he'.1, he'.2,
              GridEdge.endpoints, GridEdge.isHoriz, hl1, hl2]
            have heq_r : (2 * (layerOf (p - 2) (q - 2) (x', y') + 1) + 2 < p) ↔
                (2 * layerOf (p - 2) (q - 2) (x', y') + 2 < p - 2) := by omega
            simp [heq_r]
            rfl
          simp [hout, heq]
    · have hf : (GridEdge.vert x y).inGrid p q = false := by
        cases h : (GridEdge.vert x y).inGrid p q <;> simp_all
      have hf' : ∀ x' y', x = x' + 1 → y = y' + 1 →
          (GridEdge.vert x' y').inGrid (p - 2) (q - 2) = false := by
        intro x' y' hx' hy'
        simp only [GridEdge.inGrid, decide_eq_false_iff_not]
        simp only [GridEdge.inGrid, decide_eq_true_eq] at he
        omega
      simp only [inSpecialEdges, isOutEdge, hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_add]
      cases x with
      | zero => simp
      | succ x' => cases y with | zero => simp | succ y' => simp [hf' x' y' rfl rfl]

/-- Exact size of Lemma 3's edge set `S(G_{p,q})`:
`p * q - 1` if `p` is odd, `p * q - 2` if `p` is even. -/
theorem specialEdges_count {p q : Nat} (hp : 1 ≤ p) (hq : p ≤ q) :
    ((allGridEdges p q).filter (inSpecialEdges p q)).length =
      if p % 2 = 1 then p * q - 1 else p * q - 2 := by
  induction p using Nat.strongRecOn generalizing q with
  | ind p ih =>
    match p with
    | 0 => omega
    | 1 =>
      rw [length_filter_eq_listSum, allGridEdges, listSum_append]
      have hh : listSum (allHorizEdges 1 q) (fun e => if inSpecialEdges 1 q e then 1 else 0) =
          q - 1 := by
        rw [allHorizEdges, List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          listSum_map, listSum_congr (g := fun _ => 1), listSum_ones, List.length_range]
        intro x hx; rw [List.mem_range] at hx
        simp [inSpecialEdges_p1, GridEdge.inGrid, GridEdge.isHoriz, show x + 1 < q by omega]
      have hv : listSum (allVertEdges 1 q) (fun e => if inSpecialEdges 1 q e then 1 else 0) = 0 := by
        rw [allVertEdges, listSum_flatMap, listSum_congr (g := fun _ => 0), listSum_zero]
        intro x _; simp
      rw [hh, hv]; simp
    | 2 =>
      rw [length_filter_eq_listSum, allGridEdges, listSum_append]
      have hh : listSum (allHorizEdges 2 q) (fun e => if inSpecialEdges 2 q e then 1 else 0) =
          2 * (q - 1) := by
        rw [allHorizEdges, listSum_flatMap]
        have hcon : listSum (List.range 2)
            (fun y => listSum ((List.range (q - 1)).map (fun x => GridEdge.horiz x y))
              (fun e => if inSpecialEdges 2 q e then 1 else 0)) =
            listSum (List.range 2) (fun _ => q - 1) := by
          apply listSum_congr
          intro y hy; rw [List.mem_range] at hy; rw [listSum_map]
          rw [listSum_congr (g := fun _ => 1), listSum_ones, List.length_range]
          intro x hx; rw [List.mem_range] at hx
          simp [inSpecialEdges_p2, GridEdge.inGrid, GridEdge.isHoriz, hy,
            show x + 1 < q by omega]
        rw [hcon]; simp [List.range_succ, List.range_zero, listSum_cons, listSum_nil]; omega
      have hv : listSum (allVertEdges 2 q) (fun e => if inSpecialEdges 2 q e then 1 else 0) = 0 := by
        rw [allVertEdges, listSum_flatMap, listSum_congr (g := fun _ => 0), listSum_zero]
        intro x _; rw [listSum_map, listSum_congr (g := fun _ => 0), listSum_zero]
        intro y _; simp [inSpecialEdges_p2, GridEdge.isHoriz]
      rw [hh, hv]; simp; omega
    | k + 3 =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hkq : k + 1 ≤ q - 2 := by omega
      have ih' := ih (k + 1) (by omega) hk1 hkq
      rw [length_filter_eq_listSum]
      have hstep : listSum (allGridEdges (k + 3) q)
          (fun e => if inSpecialEdges (k + 3) q e then 1 else 0) =
          listSum (allGridEdges (k + 3) q) (fun e => if isOutEdge (k + 3) q e then 1 else 0) +
          listSum (allGridEdges (k + 3) q) (fun e =>
            match e with
            | .horiz (x + 1) (y + 1) =>
              if inSpecialEdges (k + 1) (q - 2) (.horiz x y) then 1 else 0
            | .vert (x + 1) (y + 1) =>
              if inSpecialEdges (k + 1) (q - 2) (.vert x y) then 1 else 0
            | _ => 0) := by
        rw [← listSum_add]; apply listSum_congr; intro e _
        exact inSpecialEdges_step (p := k + 3) (q := q) (by omega) hq e
      rw [hstep]
      have hout : listSum (allGridEdges (k + 3) q)
          (fun e => if isOutEdge (k + 3) q e then 1 else 0) = 2 * (k + 3) + 2 * q - 4 := by
        rw [← length_filter_eq_listSum]; exact allOutEdges_length (by omega) (by omega)
      have hinner : listSum (allGridEdges (k + 3) q) (fun e =>
          match e with
          | .horiz (x + 1) (y + 1) =>
            if inSpecialEdges (k + 1) (q - 2) (.horiz x y) then 1 else 0
          | .vert (x + 1) (y + 1) =>
            if inSpecialEdges (k + 1) (q - 2) (.vert x y) then 1 else 0
          | _ => 0) =
          ((allGridEdges (k + 1) (q - 2)).filter (inSpecialEdges (k + 1) (q - 2))).length := by
        rw [length_filter_eq_listSum]
        simp only [allGridEdges, listSum_append]
        have hh_in : listSum (allHorizEdges (k + 3) q) (fun e =>
            match e with
            | .horiz (x + 1) (y + 1) =>
              if inSpecialEdges (k + 1) (q - 2) (.horiz x y) then 1 else 0
            | _ => 0) =
            listSum (allHorizEdges (k + 1) (q - 2))
              (fun e => if inSpecialEdges (k + 1) (q - 2) e then 1 else 0) := by
          simp only [allHorizEdges, listSum_flatMap, listSum_map]
          rw [listSum_range_succ']
          have hy0 : listSum (List.range (q - 1)) (fun _ => 0) = 0 := listSum_zero _
          simp only [hy0, Nat.zero_add]
          rw [listSum_range_succ]
          have hylast : listSum (List.range (q - 1)) (fun x =>
              match GridEdge.horiz x (k + 2) with
              | .horiz (x' + 1) (y' + 1) =>
                if inSpecialEdges (k + 1) (q - 2) (.horiz x' y') then 1 else 0
              | _ => 0) = 0 := by
            rw [listSum_congr (g := fun _ => 0), listSum_zero]
            intro x _; cases x with
            | zero => rfl
            | succ x' =>
              have : (GridEdge.horiz x' (k + 1)).inGrid (k + 1) (q - 2) = false := by
                simp [GridEdge.inGrid]
              simp [inSpecialEdges, this]
          rw [hylast, Nat.add_zero]
          apply listSum_congr
          intro y hy; rw [List.mem_range] at hy
          have hqm : q - 1 = (q - 2) + 1 := by omega
          rw [hqm, listSum_range_succ']
          simp only [Nat.zero_add]
          have hqr : List.range (q - 2) = List.range ((q - 3) + 1) := by
            rw [show q - 2 = (q - 3) + 1 by omega]
          rw [hqr, listSum_range_succ]
          have hxlast : (if inSpecialEdges (k + 1) (q - 2) (.horiz (q - 3) y) then 1 else 0) = 0 := by
            have : (GridEdge.horiz (q - 3) y).inGrid (k + 1) (q - 2) = false := by
              simp [GridEdge.inGrid]; omega
            simp [inSpecialEdges, this]
          rw [hxlast, Nat.add_zero]
          have hqr2 : q - 2 - 1 = q - 3 := by omega
          rw [hqr2]
        have hv_in : listSum (allVertEdges (k + 3) q) (fun e =>
            match e with
            | .vert (x + 1) (y + 1) =>
              if inSpecialEdges (k + 1) (q - 2) (.vert x y) then 1 else 0
            | _ => 0) =
            listSum (allVertEdges (k + 1) (q - 2))
              (fun e => if inSpecialEdges (k + 1) (q - 2) e then 1 else 0) := by
          simp only [allVertEdges, listSum_flatMap, listSum_map]
          have hq_r : List.range q = List.range ((q - 2) + 2) := congrArg List.range (by omega)
          have hk32 : k + 3 - 1 = k + 2 := by omega
          rw [hq_r, hk32, listSum_range_succ']
          have hx0 : listSum (List.range (k + 2)) (fun _ => 0) = 0 := listSum_zero _
          simp only [hx0, Nat.zero_add]
          rw [listSum_range_succ]
          have hxlast : listSum (List.range (k + 2)) (fun y =>
              match GridEdge.vert (q - 2 + 1) y with
              | .vert (x' + 1) (y' + 1) =>
                if inSpecialEdges (k + 1) (q - 2) (.vert x' y') then 1 else 0
              | _ => 0) = 0 := by
            rw [listSum_congr (g := fun _ => 0), listSum_zero]
            intro y _; cases y with
            | zero => rfl
            | succ y' =>
              have : (GridEdge.vert (q - 2) y').inGrid (k + 1) (q - 2) = false := by
                simp [GridEdge.inGrid]
              simp [inSpecialEdges, this]
          rw [hxlast, Nat.add_zero]
          apply listSum_congr
          intro x hx; rw [List.mem_range] at hx
          rw [listSum_range_succ', Nat.zero_add, listSum_range_succ]
          have hylast : (match GridEdge.vert (x + 1) (k + 1) with
              | .vert (x' + 1) (y' + 1) =>
                if inSpecialEdges (k + 1) (q - 2) (.vert x' y') then 1 else 0
              | _ => 0) = 0 := by
            have : (GridEdge.vert x k).inGrid (k + 1) (q - 2) = false := by simp [GridEdge.inGrid]
            simp [inSpecialEdges, this]
          rw [hylast, Nat.add_zero]
          have hk1' : k + 1 - 1 = k := by omega
          rw [hk1']
        have hh_eq : listSum (allHorizEdges (k + 3) q) (fun e =>
            match e with
            | .horiz (x + 1) (y + 1) =>
              if inSpecialEdges (k + 1) (q - 2) (.horiz x y) then 1 else 0
            | .vert (x + 1) (y + 1) =>
              if inSpecialEdges (k + 1) (q - 2) (.vert x y) then 1 else 0
            | _ => 0) =
            listSum (allHorizEdges (k + 3) q) (fun e =>
              match e with
              | .horiz (x + 1) (y + 1) =>
                if inSpecialEdges (k + 1) (q - 2) (.horiz x y) then 1 else 0
              | _ => 0) := by
          apply listSum_congr; intro e he; rw [mem_allHorizEdges_iff] at he
          obtain ⟨x, y, _, _, rfl⟩ := he; cases x <;> cases y <;> rfl
        have hv_eq : listSum (allVertEdges (k + 3) q) (fun e =>
            match e with
            | .horiz (x + 1) (y + 1) =>
              if inSpecialEdges (k + 1) (q - 2) (.horiz x y) then 1 else 0
            | .vert (x + 1) (y + 1) =>
              if inSpecialEdges (k + 1) (q - 2) (.vert x y) then 1 else 0
            | _ => 0) =
            listSum (allVertEdges (k + 3) q) (fun e =>
              match e with
              | .vert (x + 1) (y + 1) =>
                if inSpecialEdges (k + 1) (q - 2) (.vert x y) then 1 else 0
              | _ => 0) := by
          apply listSum_congr; intro e he; rw [mem_allVertEdges_iff] at he
          obtain ⟨x, y, _, _, rfl⟩ := he; cases x <;> cases y <;> rfl
        rw [hh_eq, hv_eq, hh_in, hv_in]
      rw [hout, hinner, ih']
      have hmod : (k + 3) % 2 = (k + 1) % 2 := by omega
      rw [hmod]
      have hmul1 : (k + 1) * q = (k + 1) * (q - 2) + 2 * (k + 1) := by
        have hq2 : q = (q - 2) + 2 := by omega
        calc (k + 1) * q = (k + 1) * ((q - 2) + 2) := by conv => lhs; rw [hq2]
          _ = (k + 1) * (q - 2) + (k + 1) * 2 := Nat.mul_add (k + 1) (q - 2) 2
          _ = (k + 1) * (q - 2) + 2 * (k + 1) := by rw [Nat.mul_comm (k + 1) 2]
      have hmul2 : (k + 3) * q = (k + 1) * q + 2 * q := by
        rw [show k + 3 = (k + 1) + 2 by omega, Nat.add_mul]
      by_cases hpar : (k + 1) % 2 = 1
      · have h1_odd : 1 ≤ (k + 1) * (q - 2) := Nat.mul_pos (by omega) (by omega)
        simp only [hpar, ↓reduceIte]
        rw [hmul2, hmul1]; omega
      · have h2_ev : 2 ≤ (k + 1) * (q - 2) :=
          Nat.mul_le_mul (by omega : 2 ≤ k + 1) (by omega : 1 ≤ q - 2)
        simp only [hpar, ↓reduceIte]
        rw [hmul2, hmul1]; omega

private theorem specialEdges_vertex_deg_le_two {p q : Nat} (_hp : 1 ≤ p) (hq : p ≤ q)
    (v : GridVert) :
    ((allGridEdges p q).filter (fun e => inSpecialEdges p q e && e.incident v)).length ≤ 2 := by
  rcases v with ⟨vx, vy⟩
  by_cases hv : inGridVert p q (vx, vy) = true
  · simp only [inGridVert, decide_eq_true_eq] at hv
    let r := layerOf p q (vx, vy)
    have hv_bdy : (vx = r ∨ vx = q - 1 - r ∨ vy = r ∨ vy = p - 1 - r) ∧
        r ≤ vx ∧ vx ≤ q - 1 - r ∧ r ≤ vy ∧ vy ≤ p - 1 - r := by
      simp only [r, layerOf]; omega
    let cand : List GridEdge :=
      if 2 * r + 2 < p then
        (if vx = r ∨ vx = q - 1 - r then
           (if r < vy then [GridEdge.vert vx (vy - 1)] else []) ++
           (if vy < p - 1 - r then [GridEdge.vert vx vy] else [])
         else []) ++
        (if vy = r ∨ vy = p - 1 - r then
           (if r < vx then [GridEdge.horiz (vx - 1) vy] else []) ++
           (if vx < q - 1 - r then [GridEdge.horiz vx vy] else [])
         else [])
      else
        [GridEdge.horiz vx vy, GridEdge.horiz (vx - 1) vy]
    have hcand_len : cand.length ≤ 2 := by
      simp only [cand]
      split
      · rename_i hr
        by_cases hbx : vx = r ∨ vx = q - 1 - r <;> by_cases hby : vy = r ∨ vy = p - 1 - r
        · simp only [hbx, hby, ↓reduceIte, List.length_append]
          have h1 : (if r < vy then 1 else 0) + (if vy < p - 1 - r then 1 else 0) = 1 := by
            rcases hby with h | h <;> split <;> split <;> omega
          have h2 : (if r < vx then 1 else 0) + (if vx < q - 1 - r then 1 else 0) = 1 := by
            rcases hbx with h | h <;> split <;> split <;> omega
          have hla : ∀ (c : Prop) [Decidable c] (x : GridEdge),
              (if c then [x] else []).length = if c then 1 else 0 := fun c _ x => by
            split <;> simp
          rw [hla, hla, hla, hla]; omega
        · simp only [hbx, hby, ↓reduceIte, List.append_nil, List.length_append]
          split <;> split <;> simp
        · simp only [hbx, hby, ↓reduceIte, List.nil_append, List.length_append]
          split <;> split <;> simp
        · exfalso; rcases hv_bdy.1 with h | h | h | h <;> simp_all
      · simp
    refine Nat.le_trans (filter_length_le_of_subset_nodup (ys := cand)
      (allGridEdges_nodup p q) ?_) hcand_len
    intro e _ he
    simp only [Bool.and_eq_true, inSpecialEdges, decide_eq_true_eq, Bool.or_eq_true,
      GridEdge.incident, beq_iff_eq] at he
    obtain ⟨⟨he_in, hlayer, hor⟩, hinc⟩ := he
    have heq_r : layerOf p q e.endpoints.1 = r ∧ layerOf p q e.endpoints.2 = r := by
      rcases hinc with h1 | h2
      · rw [h1] at hlayer ⊢; exact ⟨rfl, hlayer⟩
      · rw [h2] at hlayer ⊢; exact ⟨hlayer.symm, rfl⟩
    simp only [cand]
    split
    · rename_i hr
      cases e with
      | horiz x y =>
        simp only [GridEdge.endpoints, Prod.mk.injEq] at hinc heq_r
        simp only [GridEdge.inGrid, decide_eq_true_eq] at he_in
        have hy : y = vy := by rcases hinc with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact h2
        have hl1 : r ≤ x ∧ x ≤ q - 1 - r := by have := heq_r.1; simp only [layerOf] at this; omega
        have hl2 : r ≤ x + 1 ∧ x + 1 ≤ q - 1 - r := by have := heq_r.2; simp only [layerOf] at this; omega
        have hby : vy = r ∨ vy = p - 1 - r := by
          have ha := heq_r.1; have hb := heq_r.2; simp only [layerOf] at ha hb; omega
        simp only [List.mem_append]
        right
        simp only [hby, ↓reduceIte]
        simp only [List.mem_append, MaxBiclique.mem_ite_singleton]
        rcases hinc with ⟨hx_eq, _⟩ | ⟨hx_eq, _⟩
        · right; refine ⟨by omega, ?_⟩; rw [hx_eq, hy]
        · left; refine ⟨by omega, ?_⟩; rw [show x = vx - 1 by omega, hy]
      | vert x y =>
        simp only [GridEdge.endpoints, Prod.mk.injEq] at hinc heq_r
        simp only [GridEdge.inGrid, decide_eq_true_eq] at he_in
        have hx : x = vx := by rcases hinc with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
        have hl1 : r ≤ y ∧ y ≤ p - 1 - r := by have := heq_r.1; simp only [layerOf] at this; omega
        have hl2 : r ≤ y + 1 ∧ y + 1 ≤ p - 1 - r := by have := heq_r.2; simp only [layerOf] at this; omega
        have hbx : vx = r ∨ vx = q - 1 - r := by
          have ha := heq_r.1; have hb := heq_r.2; simp only [layerOf] at ha hb; omega
        simp only [List.mem_append]
        left
        simp only [hbx, ↓reduceIte]
        simp only [List.mem_append, MaxBiclique.mem_ite_singleton]
        rcases hinc with ⟨_, hy_eq⟩ | ⟨_, hy_eq⟩
        · right; refine ⟨by omega, ?_⟩; rw [hx, hy_eq]
        · left; refine ⟨by omega, ?_⟩; rw [hx, show y = vy - 1 by omega]
    · rename_i hr
      have heq_r' : layerOf p q e.endpoints.1 = r := heq_r.1
      rw [heq_r'] at hor
      rcases hor with hor1 | hor2
      · exact absurd hor1 hr
      · cases e with
        | vert _ _ => simp [GridEdge.isHoriz] at hor2
        | horiz x y =>
          simp only [GridEdge.endpoints, Prod.mk.injEq] at hinc
          rcases hinc with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; simp
          · simp [show x = vx - 1 by omega, h2]
  · have hzero : (allGridEdges p q).filter (fun e => inSpecialEdges p q e && e.incident (vx, vy)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he
      have hein := (mem_allGridEdges_iff p q e).mp he
      have hend := GridEdge.endpoints_inGrid_and_adj hein
      simp only [Bool.and_eq_true, GridEdge.incident, Bool.or_eq_true, beq_iff_eq]
      rintro ⟨_, h1 | h2⟩
      · exact hv (h1 ▸ hend.1)
      · exact hv (h2 ▸ hend.2.1)
    simp [hzero]

private theorem inSpecialEdges_horiz {p q x y : Nat} :
    inSpecialEdges p q (.horiz x y) = true →
      layerOf p q (x + 1, y) = layerOf p q (x, y) := by
  intro h
  dsimp only [inSpecialEdges] at h
  simp only [Bool.and_eq_true, GridEdge.endpoints, GridEdge.isHoriz,
    Bool.or_true, Bool.and_true] at h
  exact of_decide_eq_true h.2

private theorem inSpecialEdges_vert {p q x y : Nat} :
    inSpecialEdges p q (.vert x y) = true →
      layerOf p q (x, y + 1) = layerOf p q (x, y) ∧ 2 * layerOf p q (x, y) + 2 < p := by
  intro h
  dsimp only [inSpecialEdges] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, GridEdge.endpoints,
    GridEdge.isHoriz, Bool.false_eq_true, or_false] at h
  exact ⟨of_decide_eq_true h.2.1, of_decide_eq_true h.2.2⟩

private theorem specialEdges_c4_le_two {p q cx cy : Nat} (_hp : 1 ≤ p) (hq : p ≤ q)
    (hc4 : (MaxBiclique.c4 cx cy).inGrid p q = true) :
    ((allGridEdges p q).filter (fun e =>
      inSpecialEdges p q e && (MaxBiclique.c4 cx cy).coversEdge p q e)).length ≤ 2 := by
  simp only [MaxBiclique.inGrid, decide_eq_true_eq] at hc4
  let es := [GridEdge.horiz cx cy, GridEdge.horiz cx (cy + 1),
             GridEdge.vert cx cy, GridEdge.vert (cx + 1) cy]
  have hnot_all3 : ¬ (
      (inSpecialEdges p q (.horiz cx cy) = true ∧ inSpecialEdges p q (.horiz cx (cy + 1)) = true ∧
        inSpecialEdges p q (.vert cx cy) = true) ∨
      (inSpecialEdges p q (.horiz cx cy) = true ∧ inSpecialEdges p q (.horiz cx (cy + 1)) = true ∧
        inSpecialEdges p q (.vert (cx + 1) cy) = true) ∨
      (inSpecialEdges p q (.horiz cx cy) = true ∧ inSpecialEdges p q (.vert cx cy) = true ∧
        inSpecialEdges p q (.vert (cx + 1) cy) = true) ∨
      (inSpecialEdges p q (.horiz cx (cy + 1)) = true ∧ inSpecialEdges p q (.vert cx cy) = true ∧
        inSpecialEdges p q (.vert (cx + 1) cy) = true)) := by
    have hcon : ∀ (h1 : layerOf p q (cx, cy) = layerOf p q (cx + 1, cy))
        (h2 : layerOf p q (cx, cy) = layerOf p q (cx, cy + 1))
        (h3 : layerOf p q (cx, cy) = layerOf p q (cx + 1, cy + 1)),
        2 * layerOf p q (cx, cy) + 2 ≥ p := by
      intro h1 h2 h3
      refine Classical.byContradiction fun hlt => ?_
      have hq' : 2 * layerOf p q (cx, cy) + 2 < q := by omega
      simp only [layerOf] at h1 h2 h3 hlt hq'
      omega
    rintro (⟨ht, hb, hl⟩ | ⟨ht, hb, hrt⟩ | ⟨ht, hl, hrt⟩ | ⟨hb, hl, hrt⟩)
    · have h1 := inSpecialEdges_horiz ht
      have h2 := inSpecialEdges_vert hl
      have h3 := inSpecialEdges_horiz hb
      exact absurd h2.2 (by have := hcon h1.symm h2.1.symm (by rw [h3, h2.1]); omega)
    · have h1 := inSpecialEdges_horiz ht
      have hrt' := inSpecialEdges_vert hrt
      have hb' := inSpecialEdges_horiz hb
      have h3 : layerOf p q (cx + 1, cy + 1) = layerOf p q (cx, cy) := by rw [hrt'.1, h1]
      have h2 : layerOf p q (cx, cy + 1) = layerOf p q (cx, cy) := by rw [← hb', h3]
      have hlt' : 2 * layerOf p q (cx, cy) + 2 < p := by rw [← h1]; exact hrt'.2
      exact absurd hlt' (by have := hcon h1.symm h2.symm h3.symm; omega)
    · have h1 := inSpecialEdges_horiz ht
      have hl' := inSpecialEdges_vert hl
      have hrt' := inSpecialEdges_vert hrt
      have h3 : layerOf p q (cx + 1, cy + 1) = layerOf p q (cx, cy) := by rw [hrt'.1, h1]
      exact absurd hl'.2 (by have := hcon h1.symm hl'.1.symm h3.symm; omega)
    · have hl' := inSpecialEdges_vert hl
      have hb' := inSpecialEdges_horiz hb
      have hrt' := inSpecialEdges_vert hrt
      have h3 : layerOf p q (cx + 1, cy + 1) = layerOf p q (cx, cy) := by rw [hb', hl'.1]
      have h1 : layerOf p q (cx + 1, cy) = layerOf p q (cx, cy) := by rw [← hrt'.1, h3]
      exact absurd hl'.2 (by have := hcon h1.symm hl'.1.symm h3.symm; omega)
  let es' := es.filter (inSpecialEdges p q)
  have hes'_len : es'.length ≤ 2 := by
    simp only [es', es, List.filter_cons, List.filter_nil]
    cases h0 : inSpecialEdges p q (.horiz cx cy) <;>
      cases h1 : inSpecialEdges p q (.horiz cx (cy + 1)) <;>
      cases h2 : inSpecialEdges p q (.vert cx cy) <;>
      cases h3 : inSpecialEdges p q (.vert (cx + 1) cy) <;>
      simp_all
  refine Nat.le_trans (filter_length_le_of_subset_nodup (ys := es')
    (allGridEdges_nodup p q) ?_) hes'_len
  intro e _ he
  simp only [Bool.and_eq_true, MaxBiclique.coversEdge] at he
  obtain ⟨hsp, hcov⟩ := he
  simp only [es', List.mem_filter, hsp]
  cases e with
  | horiz x y =>
    simp only [decide_eq_true_eq] at hcov
    rcases hcov.2 with ⟨rfl, hy | hy⟩ <;> simp [es, hy]
  | vert x y =>
    simp only [decide_eq_true_eq] at hcov
    rcases hcov.2 with ⟨rfl, hx | hx⟩ <;> simp [es, hx]

/-- Every biclique `K` in `G_{p,q}` (`1 ≤ p ≤ q`) covers at most `2` edges of `S(G_{p,q})`. -/
theorem biclique_specialEdges_le_two {p q : Nat} (hp : 1 ≤ p) (hq : p ≤ q) (K : Biclique p q) :
    ((allGridEdges p q).filter (fun e => inSpecialEdges p q e && K.coversEdge e)).length ≤ 2 := by
  obtain ⟨b, hb, hsub, _⟩ := biclique_sub_maxBiclique hp (by omega) K
  have hle_b : ((allGridEdges p q).filter (fun e =>
      inSpecialEdges p q e && K.coversEdge e)).length ≤
      ((allGridEdges p q).filter (fun e =>
      inSpecialEdges p q e && b.coversEdge p q e)).length := by
    simp only [length_filter_eq_listSum]
    apply listSum_le_listSum
    intro e _
    cases hsp : inSpecialEdges p q e <;> cases hk : K.coversEdge e
    · simp
    · simp
    · simp
    · simp [hsub e hk]
  refine Nat.le_trans hle_b ?_
  cases b with
  | c4 cx cy => exact specialEdges_c4_le_two hp hq hb
  | star cx cy =>
    have hcon : ((allGridEdges p q).filter (fun e =>
        inSpecialEdges p q e && (MaxBiclique.star cx cy).coversEdge p q e)).length ≤
        ((allGridEdges p q).filter (fun e => inSpecialEdges p q e && e.incident (cx, cy))).length := by
      simp only [length_filter_eq_listSum]
      apply listSum_le_listSum
      intro e _
      cases hsp : inSpecialEdges p q e <;> simp only [MaxBiclique.coversEdge, Bool.and_eq_true]
      · simp
      · by_cases hinc : e.incident (cx, cy) = true <;> simp [hinc]
        split <;> omega
    exact Nat.le_trans hcon (specialEdges_vertex_deg_le_two hp hq (cx, cy))

/-- **Lemma 3:** For all `1 ≤ p ≤ q`:
- If `p` is odd, `(p * q) / 2 ≤ bc(G_{p,q})`.
- If `p` is even, `(p * q) / 2 - 1 ≤ bc(G_{p,q})`. -/
theorem lemma3_lower_bound {p q k : Nat} (hp : 1 ≤ p) (hq : p ≤ q)
    (hcov : HasBicliqueCoverSize p q k) :
    (if p % 2 = 1 then (p * q) / 2 else (p * q) / 2 - 1) ≤ k := by
  obtain ⟨C, hlen, hC⟩ := hcov
  have hS := specialEdges_count hp hq
  have hdc1 : ((allGridEdges p q).filter (inSpecialEdges p q)).length ≤
      listSum C (fun K => ((allGridEdges p q).filter
        (fun e => inSpecialEdges p q e && K.coversEdge e)).length) := by
    rw [length_filter_eq_listSum]
    have hswap : listSum C (fun K => ((allGridEdges p q).filter
        (fun e => inSpecialEdges p q e && K.coversEdge e)).length) =
        listSum (allGridEdges p q) (fun e =>
          listSum C (fun K => if inSpecialEdges p q e && K.coversEdge e then 1 else 0)) := by
      rw [listSum_swap]
      apply listSum_congr; intro K _; rw [length_filter_eq_listSum]
    rw [hswap]
    apply listSum_le_listSum
    intro e he
    cases hsp : inSpecialEdges p q e
    · simp
    · simp only [↓reduceIte]
      have he_in := (mem_allGridEdges_iff p q e).mp he
      obtain ⟨K, hKm, hKc⟩ := hC e he_in
      have hmem_le : (if (inSpecialEdges p q e && K.coversEdge e) = true then 1 else 0) ≤
          listSum C (fun K' => if (inSpecialEdges p q e && K'.coversEdge e) = true then 1 else 0) :=
        le_listSum_of_mem (f := fun K' => if (inSpecialEdges p q e && K'.coversEdge e) = true then 1 else 0) hKm
      simpa [hsp, hKc] using hmem_le
  have hdc2 : listSum C (fun K => ((allGridEdges p q).filter
      (fun e => inSpecialEdges p q e && K.coversEdge e)).length) ≤ 2 * C.length := by
    have h1 := listSum_le_listSum (l := C)
      (f := fun K => ((allGridEdges p q).filter
        (fun e => inSpecialEdges p q e && K.coversEdge e)).length)
      (g := fun _ => 2)
      (fun K _ => biclique_specialEdges_le_two hp hq K)
    rw [listSum_congr (g := fun _ => 2 * 1) (fun _ _ => rfl), listSum_mul_left, listSum_ones] at h1
    exact h1
  have h2k : ((allGridEdges p q).filter (inSpecialEdges p q)).length ≤ 2 * k :=
    Nat.le_trans hdc1 (Nat.le_trans hdc2 (Nat.mul_le_mul_left 2 hlen))
  rw [hS] at h2k
  by_cases hpar : p % 2 = 1
  · simp only [hpar, ↓reduceIte] at h2k ⊢; omega
  · simp only [hpar, ↓reduceIte] at h2k ⊢
    have hmul : 2 ≤ p * q := Nat.le_trans (by omega : 2 ≤ 1 * q) (Nat.mul_le_mul_right q hp)
    omega

/-- **Theorem 1 (`p = 1` Base Case, `[GHM19-E1]`):** `bc(G_{1,q}) = ⌊q/2⌋` for all `1 ≤ q`. -/
theorem theorem1_p_eq_one {q : Nat} (hq : 1 ≤ q) :
    IsBicliqueCoveringNumber 1 q (q / 2) := by
  refine ⟨by simpa using lemma2_upper_bound (Nat.le_refl 1) hq, fun m hm => ?_⟩
  have h3 := lemma3_lower_bound (Nat.le_refl 1) hq hm
  simpa using h3

/-- **Theorem 1 (`p = 2` Base Case):** `bc(G_{2,q}) = q - 1` for all `2 ≤ q`. -/
theorem theorem1_p_eq_two {q : Nat} (hq : 2 ≤ q) :
    IsBicliqueCoveringNumber 2 q (q - 1) := by
  constructor
  · let Cs : List (Biclique 2 q) := (List.range (q - 1)).attach.map fun ⟨cx, hcx⟩ =>
      (MaxBiclique.c4 cx 0).toBiclique 2 q (by
        rw [List.mem_range] at hcx
        simp [MaxBiclique.inGrid, show cx + 1 < q by omega]) (Or.inl (Nat.le_refl 2))
    refine ⟨Cs, ?_, ?_⟩
    · simp only [Cs, List.length_map, List.length_attach, List.length_range, Nat.le_refl]
    · intro e he
      cases e with
      | horiz x y =>
        simp only [GridEdge.inGrid, decide_eq_true_eq] at he
        have hx : x ∈ List.range (q - 1) := List.mem_range.mpr (by omega)
        have hc4 : (MaxBiclique.c4 x 0).inGrid 2 q = true := by simp [MaxBiclique.inGrid, he.1]
        refine ⟨(MaxBiclique.c4 x 0).toBiclique 2 q hc4 (Or.inl (Nat.le_refl 2)),
          List.mem_map.mpr ⟨⟨x, hx⟩, List.mem_attach _ _, rfl⟩, ?_⟩
        rw [MaxBiclique.toBiclique_coversEdge_iff]
        simp [MaxBiclique.coversEdge, GridEdge.inGrid, he.1, he.2, MaxBiclique.inGrid,
          show y = 0 ∨ y = 1 by omega]
      | vert x y =>
        simp only [GridEdge.inGrid, decide_eq_true_eq] at he
        have hy : y = 0 := by omega
        subst hy
        let cx := if x + 1 < q then x else q - 2
        have hx : cx ∈ List.range (q - 1) := by
          rw [List.mem_range]; simp only [cx]; split <;> omega
        have hc4 : (MaxBiclique.c4 cx 0).inGrid 2 q = true := by
          simp [MaxBiclique.inGrid, cx]; split <;> omega
        refine ⟨(MaxBiclique.c4 cx 0).toBiclique 2 q hc4 (Or.inl (Nat.le_refl 2)),
          List.mem_map.mpr ⟨⟨cx, hx⟩, List.mem_attach _ _, rfl⟩, ?_⟩
        rw [MaxBiclique.toBiclique_coversEdge_iff]
        simp [MaxBiclique.coversEdge, GridEdge.inGrid, he.1, he.2, MaxBiclique.inGrid, cx]
        split <;> omega
  · intro m hm
    have h3 := lemma3_lower_bound (p := 2) (q := q) (by omega) hq hm
    have hev : (2 * q) / 2 - 1 = q - 1 := by omega
    simpa [hev] using h3

/-! ## Section 4: Lemma 4 Explicit Diagonal-Glued Construction -/

/-- Cover `A` (Figure 3a, `\` diagonal) of `G_{p,p}` shifted horizontally by column offset `ox`:
contains the `p - 1` diagonal squares `(ox + i, i)` and all off-diagonal stars at `(ox + x, y)`
with `x ≠ y` and `(x + y) % 2 = 0` (`p` even, `2 ≤ p`). -/
def diagBlockA (p ox : Nat) : List MaxBiclique :=
  ((List.range (p - 1)).map fun i => MaxBiclique.c4 (ox + i) i) ++
  ((List.range p).flatMap fun x =>
    ((List.range p).filter (fun y => decide (x ≠ y ∧ (x + y) % 2 = 0))).map
      fun y => MaxBiclique.star (ox + x) y)

/-- Cover `B` (Figure 3b, `/` diagonal) of `G_{p,p}` shifted horizontally by `ox`:
contains the `p - 1` anti-diagonal squares `(ox + i, p - 2 - i)` and all stars at `(ox + x, y)`
with `x + y ≠ p - 1` and `(x + y) % 2 = 1` (`p` even, `2 ≤ p`). -/
def diagBlockB (p ox : Nat) : List MaxBiclique :=
  ((List.range (p - 1)).map fun i => MaxBiclique.c4 (ox + i) (p - 2 - i)) ++
  ((List.range p).flatMap fun x =>
    ((List.range p).filter (fun y => decide (x + y ≠ p - 1 ∧ (x + y) % 2 = 1))).map
      fun y => MaxBiclique.star (ox + x) y)

/-- Variant of `diagBlockA p ox` omitting the `x = 0` boundary stars (already shared on column
`ox` when directly glued to a preceding `diagBlockB`). -/
def diagBlockAInner (p ox : Nat) : List MaxBiclique :=
  ((List.range (p - 1)).map fun i => MaxBiclique.c4 (ox + i) i) ++
  ((List.range (p - 1)).flatMap fun x' =>
    let x := x' + 1
    ((List.range p).filter (fun y => decide (x ≠ y ∧ (x + y) % 2 = 0))).map
      fun y => MaxBiclique.star (ox + x) y)

/-- Variant of `diagBlockB p ox` omitting the `x = 0` boundary stars (already shared on column
`ox` when directly glued to a preceding `diagBlockA`). -/
def diagBlockBInner (p ox : Nat) : List MaxBiclique :=
  ((List.range (p - 1)).map fun i => MaxBiclique.c4 (ox + i) (p - 2 - i)) ++
  ((List.range (p - 1)).flatMap fun x' =>
    let x := x' + 1
    ((List.range p).filter (fun y => decide (x + y ≠ p - 1 ∧ (x + y) % 2 = 1))).map
      fun y => MaxBiclique.star (ox + x) y)

/-- Middle-column `G_{p,3}` bridge stars (`p / 2 + 1` stars at column `ox`) matching an adjacent
`\` -> `G_{p,3}` -> `/` (`par = 0`: `{p - 1}` ∪ even `y`) or `/` -> `G_{p,3}` -> `\`
(`par = 1`: `{0}` ∪ odd `y`) transition. -/
def g3BridgeStars (p ox par : Nat) : List MaxBiclique :=
  if par % 2 = 0 then
    ((List.range p).filter (fun y => decide (y % 2 = 0 ∨ y = p - 1))).map
      fun y => MaxBiclique.star ox y
  else
    ((List.range p).filter (fun y => decide (y % 2 = 1 ∨ y = 0))).map
      fun y => MaxBiclique.star ox y

private theorem g3BridgeStars_length {p ox par : Nat} (hp : 2 ≤ p) (hpe : p % 2 = 0) :
    (g3BridgeStars p ox par).length = p / 2 + 1 := by
  simp only [g3BridgeStars]
  split
  · rw [List.length_map, length_filter_eq_listSum]
    have hsplit : listSum (List.range p) (fun y => if decide (y % 2 = 0 ∨ y = p - 1) then 1 else 0) =
        listSum (List.range p) (fun y => (if decide (y % 2 = 0) then 1 else 0) +
          (if y = p - 1 then 1 else 0)) := by
      apply listSum_congr; intro y hy; rw [List.mem_range] at hy
      by_cases hyp : y = p - 1
      · subst hyp; simp [show (p - 1) % 2 ≠ 0 by omega]
      · by_cases hy0 : y % 2 = 0 <;> simp [hy0, hyp]
    rw [hsplit, listSum_add]
    have hlast := listSum_indicator_of_mem List.nodup_range (List.mem_range.mpr (by omega : p - 1 < p))
    have hev : listSum (List.range p) (fun y => if decide (y % 2 = 0) then 1 else 0) = p / 2 := by
      rw [← length_filter_eq_listSum]
      have hcon : (List.range p).filter (fun y => decide (y % 2 = 0)) =
          (List.range p).filter (fun y => (y + 1) % 2 == 1) := by
        apply List.filter_congr; intro y _
        by_cases hy : y % 2 = 0 <;> simp [hy] <;> omega
      rw [hcon, filter_mod2_even_len]; omega
    rw [hev, hlast]
  · rw [List.length_map, length_filter_eq_listSum]
    have hsplit : listSum (List.range p) (fun y => if decide (y % 2 = 1 ∨ y = 0) then 1 else 0) =
        listSum (List.range p) (fun y => (if decide (y % 2 = 1) then 1 else 0) +
          (if y = 0 then 1 else 0)) := by
      apply listSum_congr; intro y hy; rw [List.mem_range] at hy
      by_cases hy0 : y = 0
      · subst hy0; simp
      · by_cases hy1 : y % 2 = 1 <;> simp [hy1, hy0]
    rw [hsplit, listSum_add]
    have h0 := listSum_indicator_of_mem List.nodup_range (List.mem_range.mpr (by omega : 0 < p))
    have hodd : listSum (List.range p) (fun y => if decide (y % 2 = 1) then 1 else 0) = p / 2 := by
      rw [← length_filter_eq_listSum]
      have hcon : (List.range p).filter (fun y => decide (y % 2 = 1)) =
          (List.range p).filter (fun y => y % 2 == 1) := by
        apply List.filter_congr; intro y _; by_cases hy : y % 2 = 1 <;> simp [hy]
      rw [hcon, filter_mod2_odd_len]
    rw [hodd, h0]

private theorem two_m_sq_half (m : Nat) : (2 * m) * (2 * m) / 2 = 2 * m * m := by
  have heq : 2 * m * (2 * m) = 2 * (2 * m * m) := by
    calc 2 * m * (2 * m) = (2 * m) * 2 * m := by rw [← Nat.mul_assoc]
      _ = 2 * (2 * m) * m := by rw [Nat.mul_comm (2 * m) 2]
      _ = 2 * (2 * m * m) := by rw [Nat.mul_assoc]
  rw [heq, Nat.mul_div_right _ (by decide)]

private theorem diagBlockA_length {p ox : Nat} (hp : 2 ≤ p) (hpe : p % 2 = 0) :
    (diagBlockA p ox).length = p * p / 2 - 1 := by
  simp only [diagBlockA, List.length_append, List.length_map, List.length_range]
  have hstars : ((List.range p).flatMap fun x =>
      ((List.range p).filter (fun y => decide (x ≠ y ∧ (x + y) % 2 = 0))).map
        fun y => MaxBiclique.star (ox + x) y).length = p * p / 2 - p := by
    rw [← listSum_ones, listSum_flatMap]
    have hcon : listSum (List.range p)
        (fun x => listSum (((List.range p).filter (fun y => decide (x ≠ y ∧ (x + y) % 2 = 0))).map
          fun y => MaxBiclique.star (ox + x) y) (fun _ => 1)) =
        listSum (List.range p) (fun x =>
          ((List.range p).filter (fun y => (x + y) % 2 == 0)).length - 1) := by
      apply listSum_congr; intro x hx; rw [List.mem_range] at hx
      rw [listSum_map, listSum_ones, length_filter_eq_listSum, length_filter_eq_listSum]
      have h1 : listSum (List.range p) (fun y => if decide (x ≠ y ∧ (x + y) % 2 = 0) then 1 else 0) +
          1 = listSum (List.range p) (fun y => if (x + y) % 2 == 0 then 1 else 0) := by
        have hself := listSum_indicator_of_mem List.nodup_range (List.mem_range.mpr hx)
        have hsum_add : listSum (List.range p) (fun y =>
            (if decide (x ≠ y ∧ (x + y) % 2 = 0) then 1 else 0) +
            (if y = x then 1 else 0)) =
            listSum (List.range p) (fun y => if (x + y) % 2 == 0 then 1 else 0) := by
          apply listSum_congr; intro y _
          by_cases hyx : y = x
          · subst hyx; simp [show (y + y) % 2 = 0 by omega]
          · by_cases hev : (x + y) % 2 = 0 <;> simp [Ne.symm hyx, hyx, hev]
        calc listSum (List.range p) (fun y => if decide (x ≠ y ∧ (x + y) % 2 = 0) then 1 else 0) + 1
            = listSum (List.range p) (fun y => if decide (x ≠ y ∧ (x + y) % 2 = 0) then 1 else 0) +
              listSum (List.range p) (fun y => if y = x then 1 else 0) := by rw [hself]
          _ = listSum (List.range p) (fun y =>
                (if decide (x ≠ y ∧ (x + y) % 2 = 0) then 1 else 0) +
                (if y = x then 1 else 0)) := (listSum_add _ _ _).symm
          _ = listSum (List.range p) (fun y => if (x + y) % 2 == 0 then 1 else 0) := hsum_add
      omega
    rw [hcon]
    have heach : ∀ x ∈ List.range p,
        ((List.range p).filter (fun y => (x + y) % 2 == 0)).length = p / 2 := by
      intro x _
      by_cases hx : x % 2 = 0
      · have hc : (List.range p).filter (fun y => (x + y) % 2 == 0) =
            (List.range p).filter (fun y => (y + 1) % 2 == 1) := by
          apply List.filter_congr; intro y _
          apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
        rw [hc, filter_mod2_even_len]; omega
      · have hc : (List.range p).filter (fun y => (x + y) % 2 == 0) =
            (List.range p).filter (fun y => y % 2 == 1) := by
          apply List.filter_congr; intro y _
          apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
        rw [hc, filter_mod2_odd_len]
    rw [listSum_congr (fun x hx => by rw [heach x hx])]
    rw [listSum_congr (g := fun _ => (p / 2 - 1) * 1) (fun _ _ => by omega)]
    rw [listSum_mul_left, listSum_ones, List.length_range]
    obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m := ⟨p / 2, by omega⟩
    rw [two_m_sq_half m, Nat.mul_div_right m (by decide)]
    rw [Nat.mul_sub_right_distrib, Nat.one_mul, Nat.mul_comm m (2 * m)]
  rw [hstars]
  obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m := ⟨p / 2, by omega⟩
  rw [two_m_sq_half m]
  have hm1 : 1 ≤ m := by omega
  have hle : 2 * m ≤ 2 * m * m := Nat.le_mul_of_pos_right _ hm1
  omega

private theorem diagBlockB_length {p ox : Nat} (hp : 2 ≤ p) (hpe : p % 2 = 0) :
    (diagBlockB p ox).length = p * p / 2 - 1 := by
  simp only [diagBlockB, List.length_append, List.length_map, List.length_range]
  have hstars : ((List.range p).flatMap fun x =>
      ((List.range p).filter (fun y => decide (x + y ≠ p - 1 ∧ (x + y) % 2 = 1))).map
        fun y => MaxBiclique.star (ox + x) y).length = p * p / 2 - p := by
    rw [← listSum_ones, listSum_flatMap]
    have hcon : listSum (List.range p)
        (fun x => listSum (((List.range p).filter
          (fun y => decide (x + y ≠ p - 1 ∧ (x + y) % 2 = 1))).map
          fun y => MaxBiclique.star (ox + x) y) (fun _ => 1)) =
        listSum (List.range p) (fun x =>
          ((List.range p).filter (fun y => (x + y) % 2 == 1)).length - 1) := by
      apply listSum_congr; intro x hx; rw [List.mem_range] at hx
      rw [listSum_map, listSum_ones, length_filter_eq_listSum, length_filter_eq_listSum]
      have h1 : listSum (List.range p)
          (fun y => if decide (x + y ≠ p - 1 ∧ (x + y) % 2 = 1) then 1 else 0) + 1 =
          listSum (List.range p) (fun y => if (x + y) % 2 == 1 then 1 else 0) := by
        have hself := listSum_indicator_of_mem List.nodup_range (List.mem_range.mpr (by omega : p - 1 - x < p))
        have hsum_add : listSum (List.range p) (fun y =>
            (if decide (x + y ≠ p - 1 ∧ (x + y) % 2 = 1) then 1 else 0) +
            (if y = p - 1 - x then 1 else 0)) =
            listSum (List.range p) (fun y => if (x + y) % 2 == 1 then 1 else 0) := by
          apply listSum_congr; intro y _
          by_cases hy : y = p - 1 - x
          · subst hy; simp [show x + (p - 1 - x) = p - 1 by omega, show (p - 1) % 2 = 1 by omega]
          · have hne : x + y ≠ p - 1 := by omega
            by_cases hodd : (x + y) % 2 = 1 <;> simp [hy, hne, hodd]
        calc listSum (List.range p) (fun y => if decide (x + y ≠ p - 1 ∧ (x + y) % 2 = 1) then 1 else 0) + 1
            = listSum (List.range p) (fun y => if decide (x + y ≠ p - 1 ∧ (x + y) % 2 = 1) then 1 else 0) +
              listSum (List.range p) (fun y => if y = p - 1 - x then 1 else 0) := by rw [hself]
          _ = listSum (List.range p) (fun y =>
                (if decide (x + y ≠ p - 1 ∧ (x + y) % 2 = 1) then 1 else 0) +
                (if y = p - 1 - x then 1 else 0)) := (listSum_add _ _ _).symm
          _ = listSum (List.range p) (fun y => if (x + y) % 2 == 1 then 1 else 0) := hsum_add
      omega
    rw [hcon]
    have heach : ∀ x ∈ List.range p,
        ((List.range p).filter (fun y => (x + y) % 2 == 1)).length = p / 2 := by
      intro x _
      by_cases hx : x % 2 = 0
      · have hc : (List.range p).filter (fun y => (x + y) % 2 == 1) =
            (List.range p).filter (fun y => y % 2 == 1) := by
          apply List.filter_congr; intro y _
          apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
        rw [hc, filter_mod2_odd_len]
      · have hc : (List.range p).filter (fun y => (x + y) % 2 == 1) =
            (List.range p).filter (fun y => (y + 1) % 2 == 1) := by
          apply List.filter_congr; intro y _
          apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; omega
        rw [hc, filter_mod2_even_len]; omega
    rw [listSum_congr (fun x hx => by rw [heach x hx])]
    rw [listSum_congr (g := fun _ => (p / 2 - 1) * 1) (fun _ _ => by omega)]
    rw [listSum_mul_left, listSum_ones, List.length_range]
    obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m := ⟨p / 2, by omega⟩
    rw [two_m_sq_half m, Nat.mul_div_right m (by decide)]
    rw [Nat.mul_sub_right_distrib, Nat.one_mul, Nat.mul_comm m (2 * m)]
  rw [hstars]
  obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m := ⟨p / 2, by omega⟩
  rw [two_m_sq_half m]
  have hm1 : 1 ≤ m := by omega
  have hle : 2 * m ≤ 2 * m * m := Nat.le_mul_of_pos_right _ hm1
  omega

private theorem diagBlockAInner_length {p ox : Nat} (hp : 2 ≤ p) (hpe : p % 2 = 0) :
    (diagBlockAInner p ox).length + (p / 2 - 1) = p * p / 2 - 1 := by
  have hsplit : (diagBlockA p ox).length = (diagBlockAInner p ox).length + (p / 2 - 1) := by
    simp only [diagBlockA, diagBlockAInner, List.length_append, List.length_map, List.length_range]
    have hflat : ((List.range p).flatMap fun x =>
        ((List.range p).filter (fun y => decide (x ≠ y ∧ (x + y) % 2 = 0))).map
          fun y => MaxBiclique.star (ox + x) y).length =
        ((List.range p).filter (fun y => decide (0 ≠ y ∧ (0 + y) % 2 = 0))).length +
        ((List.range (p - 1)).flatMap fun x' =>
          ((List.range p).filter (fun y => decide (x' + 1 ≠ y ∧ (x' + 1 + y) % 2 = 0))).map
            fun y => MaxBiclique.star (ox + (x' + 1)) y).length := by
      have hp_eq : p = (p - 1) + 1 := by omega
      rw [← listSum_ones, listSum_flatMap]
      conv => lhs; arg 1; rw [hp_eq]
      rw [listSum_range_succ', listSum_map, listSum_ones]
      congr 1
      rw [← listSum_ones, listSum_flatMap]
    have hx0 : ((List.range p).filter (fun y => decide (0 ≠ y ∧ (0 + y) % 2 = 0))).length =
        p / 2 - 1 := by
      have h1 : listSum (List.range p) (fun y => if decide (0 ≠ y ∧ (0 + y) % 2 = 0) = true then 1 else 0) + 1 =
          listSum (List.range p) (fun y => if ((y + 1) % 2 == 1) = true then 1 else 0) := by
        have h0 := listSum_indicator_of_mem List.nodup_range (List.mem_range.mpr (by omega : 0 < p))
        have hsum_add : listSum (List.range p) (fun y =>
            (if decide (0 ≠ y ∧ (0 + y) % 2 = 0) = true then 1 else 0) +
            (if y = 0 then 1 else 0)) =
            listSum (List.range p) (fun y => if ((y + 1) % 2 == 1) = true then 1 else 0) := by
          apply listSum_congr; intro y _
          by_cases hy0 : y = 0
          · subst hy0; simp
          · by_cases hev : y % 2 = 0
            · simp [hy0, Ne.symm hy0, hev, show (y + 1) % 2 = 1 by omega]
            · simp [hy0, Ne.symm hy0, hev, show (y + 1) % 2 ≠ 1 by omega]
        calc listSum (List.range p) (fun y => if decide (0 ≠ y ∧ (0 + y) % 2 = 0) = true then 1 else 0) + 1
            = listSum (List.range p) (fun y => if decide (0 ≠ y ∧ (0 + y) % 2 = 0) = true then 1 else 0) +
              listSum (List.range p) (fun y => if y = 0 then 1 else 0) := by rw [h0]
          _ = listSum (List.range p) (fun y =>
                (if decide (0 ≠ y ∧ (0 + y) % 2 = 0) = true then 1 else 0) +
                (if y = 0 then 1 else 0)) := (listSum_add _ _ _).symm
          _ = listSum (List.range p) (fun y => if ((y + 1) % 2 == 1) = true then 1 else 0) := hsum_add
      rw [← length_filter_eq_listSum (p := fun y => decide (0 ≠ y ∧ (0 + y) % 2 = 0)),
        ← length_filter_eq_listSum (p := fun y => (y + 1) % 2 == 1), filter_mod2_even_len] at h1
      omega
    rw [hflat, hx0]; omega
  rw [← hsplit, diagBlockA_length hp hpe]

private theorem diagBlockBInner_length {p ox : Nat} (hp : 2 ≤ p) (hpe : p % 2 = 0) :
    (diagBlockBInner p ox).length + (p / 2 - 1) = p * p / 2 - 1 := by
  have hsplit : (diagBlockB p ox).length = (diagBlockBInner p ox).length + (p / 2 - 1) := by
    simp only [diagBlockB, diagBlockBInner, List.length_append, List.length_map, List.length_range]
    have hflat : ((List.range p).flatMap fun x =>
        ((List.range p).filter (fun y => decide (x + y ≠ p - 1 ∧ (x + y) % 2 = 1))).map
          fun y => MaxBiclique.star (ox + x) y).length =
        ((List.range p).filter (fun y => decide (0 + y ≠ p - 1 ∧ (0 + y) % 2 = 1))).length +
        ((List.range (p - 1)).flatMap fun x' =>
          ((List.range p).filter (fun y =>
            decide (x' + 1 + y ≠ p - 1 ∧ (x' + 1 + y) % 2 = 1))).map
            fun y => MaxBiclique.star (ox + (x' + 1)) y).length := by
      have hp_eq : p = (p - 1) + 1 := by omega
      rw [← listSum_ones, listSum_flatMap]
      conv => lhs; arg 1; rw [hp_eq]
      rw [listSum_range_succ', listSum_map, listSum_ones]
      congr 1
      rw [← listSum_ones, listSum_flatMap]
    have hx0 : ((List.range p).filter
        (fun y => decide (0 + y ≠ p - 1 ∧ (0 + y) % 2 = 1))).length = p / 2 - 1 := by
      have h1 : listSum (List.range p)
          (fun y => if decide (0 + y ≠ p - 1 ∧ (0 + y) % 2 = 1) = true then 1 else 0) + 1 =
          listSum (List.range p) (fun y => if (y % 2 == 1) = true then 1 else 0) := by
        have hlast := listSum_indicator_of_mem List.nodup_range (List.mem_range.mpr (by omega : p - 1 < p))
        have hsum_add : listSum (List.range p) (fun y =>
            (if decide (0 + y ≠ p - 1 ∧ (0 + y) % 2 = 1) = true then 1 else 0) +
            (if y = p - 1 then 1 else 0)) =
            listSum (List.range p) (fun y => if (y % 2 == 1) = true then 1 else 0) := by
          apply listSum_congr; intro y _
          by_cases hyp : y = p - 1
          · subst hyp; simp [show (p - 1) % 2 = 1 by omega]
          · by_cases hodd : y % 2 = 1 <;> simp [hyp, hodd]
        calc listSum (List.range p) (fun y => if decide (0 + y ≠ p - 1 ∧ (0 + y) % 2 = 1) = true then 1 else 0) + 1
            = listSum (List.range p) (fun y => if decide (0 + y ≠ p - 1 ∧ (0 + y) % 2 = 1) = true then 1 else 0) +
              listSum (List.range p) (fun y => if y = p - 1 then 1 else 0) := by rw [hlast]
          _ = listSum (List.range p) (fun y =>
                (if decide (0 + y ≠ p - 1 ∧ (0 + y) % 2 = 1) = true then 1 else 0) +
                (if y = p - 1 then 1 else 0)) := (listSum_add _ _ _).symm
          _ = listSum (List.range p) (fun y => if (y % 2 == 1) = true then 1 else 0) := hsum_add
      rw [← length_filter_eq_listSum (p := fun y => decide (0 + y ≠ p - 1 ∧ (0 + y) % 2 = 1)),
        ← length_filter_eq_listSum (p := fun y => y % 2 == 1), filter_mod2_odd_len] at h1
      omega
    rw [hflat, hx0]; omega
  rw [← hsplit, diagBlockB_length hp hpe]

/-- Recursive Lemma 4 biclique cover builder starting at column `ox`, block index `idx`,
remaining `G_{p,p}` blocks `remK`, remaining `G_{p,3}` bridges `remL`, and flag `afterBridge`. -/
def lemma4Blocks (p ox idx remK remL : Nat) (afterBridge : Bool) : List MaxBiclique :=
  match remK with
  | 0 => []
  | 1 =>
    if idx % 2 = 0 then
      if afterBridge then diagBlockA p ox else diagBlockAInner p ox
    else
      if afterBridge then diagBlockB p ox else diagBlockBInner p ox
  | k' + 2 =>
    let blk :=
      if idx % 2 = 0 then
        if afterBridge then diagBlockA p ox else diagBlockAInner p ox
      else
        if afterBridge then diagBlockB p ox else diagBlockBInner p ox
    if remL > 0 then
      blk ++ g3BridgeStars p (ox + p) idx ++
        lemma4Blocks p (ox + p + 1) (idx + 1) (k' + 1) (remL - 1) true
    else
      blk ++ lemma4Blocks p (ox + p - 1) (idx + 1) (k' + 1) 0 false

private theorem lemma4Blocks_length {p ox idx remK remL : Nat} {afterBridge : Bool}
    (hp : 2 ≤ p) (hpe : p % 2 = 0) (hk : 1 ≤ remK) (hlk : remL < remK) :
    (lemma4Blocks p ox idx remK remL afterBridge).length =
      remK * (p * p / 2 - p / 2) + remL * p + (if afterBridge then p / 2 - 1 else 0) := by
  induction remK using Nat.strongRecOn generalizing ox idx remL afterBridge with
  | ind remK ih =>
    have hbaseA := diagBlockA_length (ox := ox) hp hpe
    have hbaseB := diagBlockB_length (ox := ox) hp hpe
    have hinnA := diagBlockAInner_length (ox := ox) hp hpe
    have hinnB := diagBlockBInner_length (ox := ox) hp hpe
    have hp_sub : p / 2 ≤ p * p / 2 := by
      obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m := ⟨p / 2, by omega⟩
      rw [two_m_sq_half m, Nat.mul_div_right m (by decide)]
      exact Nat.le_trans (Nat.le_mul_of_pos_left m (by decide)) (Nat.le_mul_of_pos_right (2 * m) (by omega))
    have hp_half : 1 ≤ p / 2 := by omega
    match remK with
    | 0 => omega
    | 1 =>
      have hl0 : remL = 0 := by omega
      subst hl0
      simp only [lemma4Blocks, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
      cases hpar : idx % 2 == 0 <;> cases afterBridge <;> simp_all <;> omega
    | k' + 2 =>
      simp only [lemma4Blocks]
      let blk :=
        if idx % 2 = 0 then
          if afterBridge then diagBlockA p ox else diagBlockAInner p ox
        else
          if afterBridge then diagBlockB p ox else diagBlockBInner p ox
      have hblk : blk.length = (p * p / 2 - p / 2) + (if afterBridge then p / 2 - 1 else 0) := by
        simp only [blk]; split <;> cases afterBridge <;> simp_all <;> omega
      by_cases hl0 : remL > 0
      · simp only [hl0, ↓reduceIte, List.length_append]
        have ih' := ih (k' + 1) (by omega) (ox := ox + p + 1) (idx := idx + 1)
          (remL := remL - 1) (afterBridge := true) (by omega) (by omega)
        have hg3 := g3BridgeStars_length (ox := ox + p) (par := idx) hp hpe
        rw [ih', hblk, hg3]; simp only [↓reduceIte]
        have hk_mul : (k' + 2) * (p * p / 2 - p / 2) =
            (k' + 1) * (p * p / 2 - p / 2) + (p * p / 2 - p / 2) := by
          rw [show k' + 2 = (k' + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
        have hl_mul : remL * p = (remL - 1) * p + p := by
          have : remL = (remL - 1) + 1 := by omega
          conv => lhs; rw [this, Nat.add_mul, Nat.one_mul]
        rw [hk_mul, hl_mul]; omega
      · split
        · contradiction
        simp only [List.length_append]
        have hlz : remL = 0 := by omega
        subst hlz
        have ih' := ih (k' + 1) (by omega) (ox := ox + p - 1) (idx := idx + 1)
          (remL := 0) (afterBridge := false) (by omega) (by omega)
        rw [ih', hblk]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
        have hk_mul : (k' + 2) * (p * p / 2 - p / 2) =
            (k' + 1) * (p * p / 2 - p / 2) + (p * p / 2 - p / 2) := by
          rw [show k' + 2 = (k' + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
        rw [hk_mul]; omega

private theorem diagBlock_inGrid {p q ox : Nat} (hp : 2 ≤ p) (hox : ox + p ≤ q) :
    (∀ b ∈ diagBlockA p ox, b.inGrid p q = true) ∧
    (∀ b ∈ diagBlockB p ox, b.inGrid p q = true) ∧
    (∀ b ∈ diagBlockAInner p ox, b.inGrid p q = true) ∧
    (∀ b ∈ diagBlockBInner p ox, b.inGrid p q = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb; simp only [diagBlockA, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
      List.mem_filter, decide_eq_true_eq] at hb
    rcases hb with ⟨i, hi, rfl⟩ | ⟨x, hx, y, ⟨hy, _⟩, rfl⟩ <;> simp [MaxBiclique.inGrid] <;> omega
  · intro b hb; simp only [diagBlockB, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
      List.mem_filter, decide_eq_true_eq] at hb
    rcases hb with ⟨i, hi, rfl⟩ | ⟨x, hx, y, ⟨hy, _⟩, rfl⟩ <;> simp [MaxBiclique.inGrid] <;> omega
  · intro b hb; simp only [diagBlockAInner, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
      List.mem_filter, decide_eq_true_eq] at hb
    rcases hb with ⟨i, hi, rfl⟩ | ⟨x', hx', y, ⟨hy, _⟩, rfl⟩ <;> simp [MaxBiclique.inGrid] <;> omega
  · intro b hb; simp only [diagBlockBInner, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
      List.mem_filter, decide_eq_true_eq] at hb
    rcases hb with ⟨i, hi, rfl⟩ | ⟨x', hx', y, ⟨hy, _⟩, rfl⟩ <;> simp [MaxBiclique.inGrid] <;> omega

private theorem lemma4Blocks_inGrid {p q ox idx remK remL : Nat} {afterBridge : Bool}
    (hp : 2 ≤ p) (hq : ox + remK * (p - 1) + 2 * remL + 1 ≤ q) (hk : 1 ≤ remK) (hlk : remL < remK)
    {b : MaxBiclique} (hb : b ∈ lemma4Blocks p ox idx remK remL afterBridge) :
    b.inGrid p q = true := by
  induction remK using Nat.strongRecOn generalizing ox idx remL afterBridge with
  | ind remK ih =>
    have hwidth : ox + p ≤ q := by
      have : 1 * (p - 1) ≤ remK * (p - 1) := Nat.mul_le_mul_right _ hk; omega
    have hdg := diagBlock_inGrid (ox := ox) hp hwidth
    match remK with
    | 0 => omega
    | 1 =>
      simp only [lemma4Blocks] at hb
      split at hb <;> split at hb
      · exact hdg.1 b hb
      · exact hdg.2.2.1 b hb
      · exact hdg.2.1 b hb
      · exact hdg.2.2.2 b hb
    | k' + 2 =>
      simp only [lemma4Blocks] at hb
      have hblk_in : ∀ b' ∈ (if idx % 2 = 0 then
          if afterBridge then diagBlockA p ox else diagBlockAInner p ox
        else if afterBridge then diagBlockB p ox else diagBlockBInner p ox),
          b'.inGrid p q = true := by
        intro b' hb'; split at hb' <;> split at hb'
        · exact hdg.1 b' hb'
        · exact hdg.2.2.1 b' hb'
        · exact hdg.2.1 b' hb'
        · exact hdg.2.2.2 b' hb'
      by_cases hl0 : remL > 0
      · simp only [hl0, ↓reduceIte, List.mem_append] at hb
        rcases hb with (hb1 | hb2) | hb3
        · exact hblk_in b hb1
        · have h1 : 1 * (p - 1) ≤ (k' + 1) * (p - 1) := Nat.mul_le_mul_right _ (by omega)
          have hadd : (k' + 2) * (p - 1) = (k' + 1) * (p - 1) + (p - 1) := by
            rw [show k' + 2 = (k' + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
          simp only [g3BridgeStars] at hb2
          split at hb2 <;>
            simp only [List.mem_map, List.mem_filter, List.mem_range] at hb2 <;>
            obtain ⟨y, ⟨hy, _⟩, rfl⟩ := hb2 <;>
            simp only [MaxBiclique.inGrid, decide_eq_true_eq] <;> exact ⟨by omega, hy⟩
        · have hadd : (k' + 2) * (p - 1) = (k' + 1) * (p - 1) + (p - 1) := by
            rw [show k' + 2 = (k' + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
          exact ih (k' + 1) (by omega) (ox := ox + p + 1) (idx := idx + 1) (remL := remL - 1)
            (afterBridge := true) (by omega) (by omega) (by omega) hb3
      · simp only [hl0, ↓reduceIte, List.mem_append] at hb
        rcases hb with hb1 | hb2
        · exact hblk_in b hb1
        · have hadd : (k' + 2) * (p - 1) = (k' + 1) * (p - 1) + (p - 1) := by
            rw [show k' + 2 = (k' + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
          exact ih (k' + 1) (by omega) (ox := ox + p - 1) (idx := idx + 1) (remL := 0)
            (afterBridge := false) (by omega) (by omega) (by omega) hb2

private theorem diagBlockA_covers_subgrid {p q ox : Nat} (hp : 2 ≤ p) (hox : ox + p ≤ q)
    {e : GridEdge} (he : e.inGrid p q = true)
    (hx1 : ox ≤ e.endpoints.1.1) (hx1' : e.endpoints.1.1 < ox + p)
    (hx2 : ox ≤ e.endpoints.2.1) (hx2' : e.endpoints.2.1 < ox + p) :
    ∃ b ∈ diagBlockA p ox, b.coversEdge p q e = true := by
  have hend := GridEdge.endpoints_inGrid_and_adj he
  have h1g := hend.1; have h2g := hend.2.1
  simp only [inGridVert, decide_eq_true_eq] at h1g h2g
  let x₁ := e.endpoints.1.1 - ox; let y₁ := e.endpoints.1.2
  let x₂ := e.endpoints.2.1 - ox; let y₂ := e.endpoints.2.2
  have hpar : (x₁ + y₁) % 2 = 0 ∨ (x₂ + y₂) % 2 = 0 := by
    cases e <;> simp [GridEdge.endpoints, x₁, y₁, x₂, y₂] at * <;> omega
  rcases hpar with hp1 | hp2
  · by_cases hne : x₁ ≠ y₁
    · refine ⟨.star (ox + x₁) y₁, ?_, ?_⟩
      · simp only [diagBlockA, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
          List.mem_range, decide_eq_true_eq]
        right; exact ⟨x₁, by omega, y₁, ⟨h1g.2, hne, hp1⟩, rfl⟩
      · simp [MaxBiclique.coversEdge, he, MaxBiclique.inGrid, GridEdge.incident,
          show (ox + x₁, y₁) = e.endpoints.1 by exact Prod.ext (by omega) rfl,
          show ox + x₁ < q by omega, show y₁ < p from h1g.2]
    · have hxy : x₁ = y₁ := Classical.not_not.mp hne
      refine ⟨.c4 (ox + x₁) x₁, ?_, ?_⟩
      · simp only [diagBlockA, List.mem_append, List.mem_map, List.mem_range]
        left; refine ⟨x₁, ?_, rfl⟩
        cases e <;> simp [GridEdge.endpoints, x₁, y₁] at * <;> omega
      · cases e <;> simp [GridEdge.endpoints, x₁, y₁] at * <;>
          simp [MaxBiclique.coversEdge, he, MaxBiclique.inGrid] <;> omega
  · by_cases hne : x₂ ≠ y₂
    · refine ⟨.star (ox + x₂) y₂, ?_, ?_⟩
      · simp only [diagBlockA, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
          List.mem_range, decide_eq_true_eq]
        right; exact ⟨x₂, by omega, y₂, ⟨h2g.2, hne, hp2⟩, rfl⟩
      · simp [MaxBiclique.coversEdge, he, MaxBiclique.inGrid, GridEdge.incident,
          show (ox + x₂, y₂) = e.endpoints.2 by exact Prod.ext (by omega) rfl,
          show ox + x₂ < q by omega, show y₂ < p from h2g.2]
    · have hxy : x₂ = y₂ := Classical.not_not.mp hne
      refine ⟨.c4 (ox + (x₂ - 1)) (x₂ - 1), ?_, ?_⟩
      · simp only [diagBlockA, List.mem_append, List.mem_map, List.mem_range]
        left; refine ⟨x₂ - 1, ?_, rfl⟩
        cases e <;> simp [GridEdge.endpoints, x₂, y₂] at * <;> omega
      · cases e <;> simp [GridEdge.endpoints, x₂, y₂] at * <;>
          simp [MaxBiclique.coversEdge, he, MaxBiclique.inGrid] <;> omega

private theorem diagBlockB_covers_subgrid {p q ox : Nat} (hp : 2 ≤ p) (hpe : p % 2 = 0)
    (hox : ox + p ≤ q) {e : GridEdge} (he : e.inGrid p q = true)
    (hx1 : ox ≤ e.endpoints.1.1) (hx1' : e.endpoints.1.1 < ox + p)
    (hx2 : ox ≤ e.endpoints.2.1) (hx2' : e.endpoints.2.1 < ox + p) :
    ∃ b ∈ diagBlockB p ox, b.coversEdge p q e = true := by
  have hend := GridEdge.endpoints_inGrid_and_adj he
  have h1g := hend.1; have h2g := hend.2.1
  simp only [inGridVert, decide_eq_true_eq] at h1g h2g
  let x₁ := e.endpoints.1.1 - ox; let y₁ := e.endpoints.1.2
  let x₂ := e.endpoints.2.1 - ox; let y₂ := e.endpoints.2.2
  have hpar : (x₁ + y₁) % 2 = 1 ∨ (x₂ + y₂) % 2 = 1 := by
    cases e <;> simp [GridEdge.endpoints, x₁, y₁, x₂, y₂] at * <;> omega
  rcases hpar with hp1 | hp2
  · by_cases hne : x₁ + y₁ ≠ p - 1
    · refine ⟨.star (ox + x₁) y₁, ?_, ?_⟩
      · simp only [diagBlockB, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
          List.mem_range, decide_eq_true_eq]
        right; exact ⟨x₁, by omega, y₁, ⟨h1g.2, hne, hp1⟩, rfl⟩
      · simp [MaxBiclique.coversEdge, he, MaxBiclique.inGrid, GridEdge.incident,
          show (ox + x₁, y₁) = e.endpoints.1 by exact Prod.ext (by omega) rfl,
          show ox + x₁ < q by omega, show y₁ < p from h1g.2]
    · have hsum : x₁ + y₁ = p - 1 := Classical.not_not.mp hne
      cases e with
      | horiz x y =>
        simp only [GridEdge.endpoints, x₁, y₁] at *
        refine ⟨.c4 (ox + (x - ox)) (p - 2 - (x - ox)), ?_, ?_⟩
        · simp only [diagBlockB, List.mem_append, List.mem_map, List.mem_range]
          left; exact ⟨x - ox, by omega, rfl⟩
        · simp [MaxBiclique.coversEdge, he, MaxBiclique.inGrid] <;> omega
      | vert x y =>
        simp only [GridEdge.endpoints, x₁, y₁] at *
        refine ⟨.c4 (ox + (x - ox - 1)) (p - 2 - (x - ox - 1)), ?_, ?_⟩
        · simp only [diagBlockB, List.mem_append, List.mem_map, List.mem_range]
          left; exact ⟨x - ox - 1, by omega, rfl⟩
        · simp [MaxBiclique.coversEdge, he, MaxBiclique.inGrid] <;> omega
  · by_cases hne : x₂ + y₂ ≠ p - 1
    · refine ⟨.star (ox + x₂) y₂, ?_, ?_⟩
      · simp only [diagBlockB, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
          List.mem_range, decide_eq_true_eq]
        right; exact ⟨x₂, by omega, y₂, ⟨h2g.2, hne, hp2⟩, rfl⟩
      · simp [MaxBiclique.coversEdge, he, MaxBiclique.inGrid, GridEdge.incident,
          show (ox + x₂, y₂) = e.endpoints.2 by exact Prod.ext (by omega) rfl,
          show ox + x₂ < q by omega, show y₂ < p from h2g.2]
    · have hsum : x₂ + y₂ = p - 1 := Classical.not_not.mp hne
      cases e with
      | horiz x y =>
        simp only [GridEdge.endpoints, x₂, y₂] at *
        refine ⟨.c4 (ox + (x + 1 - ox - 1)) (p - 2 - (x + 1 - ox - 1)), ?_, ?_⟩
        · simp only [diagBlockB, List.mem_append, List.mem_map, List.mem_range]
          left; exact ⟨x + 1 - ox - 1, by omega, rfl⟩
        · simp [MaxBiclique.coversEdge, he, MaxBiclique.inGrid] <;> omega
      | vert x y =>
        simp only [GridEdge.endpoints, x₂, y₂] at *
        refine ⟨.c4 (ox + (x - ox)) (p - 2 - (x - ox)), ?_, ?_⟩
        · simp only [diagBlockB, List.mem_append, List.mem_map, List.mem_range]
          left; exact ⟨x - ox, by omega, rfl⟩
        · simp [MaxBiclique.coversEdge, he, MaxBiclique.inGrid] <;> omega

private theorem lemma4Blocks_covers {p q ox idx remK remL : Nat} {afterBridge : Bool}
    (hp : 2 ≤ p) (hpe : p % 2 = 0) (hk : 1 ≤ remK) (hlk : remL < remK)
    (hq : ox + remK * (p - 1) + 2 * remL + 1 ≤ q) :
    ∀ e : GridEdge, e.inGrid p q = true →
      ox ≤ e.endpoints.1.1 → e.endpoints.1.1 ≤ ox + remK * (p - 1) + 2 * remL →
      ox ≤ e.endpoints.2.1 → e.endpoints.2.1 ≤ ox + remK * (p - 1) + 2 * remL →
      (∃ b ∈ lemma4Blocks p ox idx remK remL afterBridge, b.coversEdge p q e = true) ∨
      (afterBridge = false ∧
        ((idx % 2 = 0 ∧ ∃ y < p, y ≠ 0 ∧ y % 2 = 0 ∧
            (MaxBiclique.star ox y).coversEdge p q e = true) ∨
         (idx % 2 = 1 ∧ ∃ y < p, y ≠ p - 1 ∧ y % 2 = 1 ∧
            (MaxBiclique.star ox y).coversEdge p q e = true))) := by
  induction remK using Nat.strongRecOn generalizing ox idx remL afterBridge with
  | ind remK ih =>
    intro e he hx1 hx1' hx2 hx2'
    have hwidth : ox + p ≤ q := by
      have : 1 * (p - 1) ≤ remK * (p - 1) := Nat.mul_le_mul_right _ hk; omega
    have hcoverA_or : ∀ e', e'.inGrid p q = true →
        ox ≤ e'.endpoints.1.1 → e'.endpoints.1.1 < ox + p →
        ox ≤ e'.endpoints.2.1 → e'.endpoints.2.1 < ox + p →
        (∃ b ∈ (if afterBridge then diagBlockA p ox else diagBlockAInner p ox),
          b.coversEdge p q e' = true) ∨
        (afterBridge = false ∧
          ∃ y < p, y ≠ 0 ∧ y % 2 = 0 ∧ (MaxBiclique.star ox y).coversEdge p q e' = true) := by
      intro e' he' h1 h1' h2 h2'
      obtain ⟨b, hbm, hbc⟩ := diagBlockA_covers_subgrid hp hwidth he' h1 h1' h2 h2'
      cases afterBridge
      · simp only [Bool.false_eq_true, ↓reduceIte]
        simp only [diagBlockA, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
          List.mem_filter, decide_eq_true_eq] at hbm
        rcases hbm with ⟨i, hi, rfl⟩ | ⟨x, hx, y, ⟨hy, hne, hpar⟩, rfl⟩
        · left; refine ⟨.c4 (ox + i) i, ?_, hbc⟩
          simp only [diagBlockAInner, List.mem_append, List.mem_map, List.mem_range]
          left; exact ⟨i, hi, rfl⟩
        · cases x with
          | zero => right; exact ⟨trivial, y, hy, by omega, by omega, hbc⟩
          | succ x' =>
            left; refine ⟨.star (ox + (x' + 1)) y, ?_, hbc⟩
            simp only [diagBlockAInner, List.mem_append, List.mem_flatMap, List.mem_map,
              List.mem_filter, List.mem_range, decide_eq_true_eq]
            right; exact ⟨x', by omega, y, ⟨hy, hne, hpar⟩, rfl⟩
      · left; exact ⟨b, hbm, hbc⟩
    have hcoverB_or : ∀ e', e'.inGrid p q = true →
        ox ≤ e'.endpoints.1.1 → e'.endpoints.1.1 < ox + p →
        ox ≤ e'.endpoints.2.1 → e'.endpoints.2.1 < ox + p →
        (∃ b ∈ (if afterBridge then diagBlockB p ox else diagBlockBInner p ox),
          b.coversEdge p q e' = true) ∨
        (afterBridge = false ∧
          ∃ y < p, y ≠ p - 1 ∧ y % 2 = 1 ∧ (MaxBiclique.star ox y).coversEdge p q e' = true) := by
      intro e' he' h1 h1' h2 h2'
      obtain ⟨b, hbm, hbc⟩ := diagBlockB_covers_subgrid hp hpe hwidth he' h1 h1' h2 h2'
      cases afterBridge
      · simp only [Bool.false_eq_true, ↓reduceIte]
        simp only [diagBlockB, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
          List.mem_filter, decide_eq_true_eq] at hbm
        rcases hbm with ⟨i, hi, rfl⟩ | ⟨x, hx, y, ⟨hy, hne, hpar⟩, rfl⟩
        · left; refine ⟨.c4 (ox + i) (p - 2 - i), ?_, hbc⟩
          simp only [diagBlockBInner, List.mem_append, List.mem_map, List.mem_range]
          left; exact ⟨i, hi, rfl⟩
        · cases x with
          | zero => right; exact ⟨trivial, y, hy, by omega, by omega, hbc⟩
          | succ x' =>
            left; refine ⟨.star (ox + (x' + 1)) y, ?_, hbc⟩
            simp only [diagBlockBInner, List.mem_append, List.mem_flatMap, List.mem_map,
              List.mem_filter, List.mem_range, decide_eq_true_eq]
            right; exact ⟨x', by omega, y, ⟨hy, hne, hpar⟩, rfl⟩
      · left; exact ⟨b, hbm, hbc⟩
    match remK with
    | 0 => omega
    | 1 =>
      have hl0 : remL = 0 := by omega
      subst hl0
      simp only [Nat.one_mul, Nat.mul_zero, Nat.add_zero] at hx1' hx2'
      simp only [lemma4Blocks]
      by_cases hpar : idx % 2 = 0
      · simp only [hpar, ↓reduceIte]
        rcases hcoverA_or e he hx1 (by omega) hx2 (by omega) with h | ⟨ha, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨ha, Or.inl ⟨trivial, h⟩⟩
      · have hpar1 : idx % 2 = 1 := by omega
        simp only [hpar, ↓reduceIte]
        rcases hcoverB_or e he hx1 (by omega) hx2 (by omega) with h | ⟨ha, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨ha, Or.inr ⟨hpar1, h⟩⟩
    | k' + 2 =>
      simp only [lemma4Blocks]
      let blk :=
        if idx % 2 = 0 then
          if afterBridge then diagBlockA p ox else diagBlockAInner p ox
        else
          if afterBridge then diagBlockB p ox else diagBlockBInner p ox
      have hblk_left : ∀ e', e'.inGrid p q = true →
          ox ≤ e'.endpoints.1.1 → e'.endpoints.1.1 < ox + p →
          ox ≤ e'.endpoints.2.1 → e'.endpoints.2.1 < ox + p →
          (∃ b ∈ blk, b.coversEdge p q e' = true) ∨
          (afterBridge = false ∧
            ((idx % 2 = 0 ∧ ∃ y < p, y ≠ 0 ∧ y % 2 = 0 ∧
                (MaxBiclique.star ox y).coversEdge p q e' = true) ∨
             (idx % 2 = 1 ∧ ∃ y < p, y ≠ p - 1 ∧ y % 2 = 1 ∧
                (MaxBiclique.star ox y).coversEdge p q e' = true))) := by
        intro e' he' h1 h1' h2 h2'
        by_cases hpar : idx % 2 = 0
        · simp only [blk, hpar, ↓reduceIte]
          rcases hcoverA_or e' he' h1 h1' h2 h2' with h | ⟨ha, h⟩
          · exact Or.inl h
          · exact Or.inr ⟨ha, Or.inl ⟨trivial, h⟩⟩
        · have hpar1 : idx % 2 = 1 := by omega
          simp only [blk, hpar, ↓reduceIte]
          rcases hcoverB_or e' he' h1 h1' h2 h2' with h | ⟨ha, h⟩
          · exact Or.inl h
          · exact Or.inr ⟨ha, Or.inr ⟨hpar1, h⟩⟩
      have hmem_shared_gen : ∀ y < p,
          ((idx % 2 = 0 → y ≠ p - 1 → y % 2 = 1 → MaxBiclique.star (ox + (p - 1)) y ∈ blk) ∧
           (idx % 2 = 1 → y ≠ 0 → y % 2 = 0 → MaxBiclique.star (ox + (p - 1)) y ∈ blk)) := by
        intro y hy
        refine ⟨fun hpar hny hodd => ?_, fun hpar hny hev => ?_⟩
        · simp only [blk, hpar, ↓reduceIte]
          cases afterBridge
          · simp only [Bool.false_eq_true, ↓reduceIte, diagBlockAInner, List.mem_append,
              List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
            right; refine ⟨p - 2, by omega, y, ⟨hy, by omega, by omega⟩, ?_⟩
            rw [show p - 2 + 1 = p - 1 by omega]
          · simp only [↓reduceIte, diagBlockA, List.mem_append, List.mem_flatMap, List.mem_map,
              List.mem_filter, List.mem_range, decide_eq_true_eq]
            right; exact ⟨p - 1, by omega, y, ⟨hy, by omega, by omega⟩, rfl⟩
        · have hpar0 : ¬ (idx % 2 = 0) := by omega
          simp only [blk, hpar0, ↓reduceIte]
          cases afterBridge
          · simp only [Bool.false_eq_true, ↓reduceIte, diagBlockBInner, List.mem_append,
              List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
            right; refine ⟨p - 2, by omega, y, ⟨hy, by omega, by omega⟩, ?_⟩
            rw [show p - 2 + 1 = p - 1 by omega]
          · simp only [↓reduceIte, diagBlockB, List.mem_append, List.mem_flatMap, List.mem_map,
              List.mem_filter, List.mem_range, decide_eq_true_eq]
            right; exact ⟨p - 1, by omega, y, ⟨hy, by omega, by omega⟩, rfl⟩
      by_cases hl0 : remL > 0
      · simp only [hl0, ↓reduceIte]
        have hq_bridge : ox + p + 2 ≤ q := by
          have : 2 * (p - 1) ≤ (k' + 2) * (p - 1) := Nat.mul_le_mul_right _ (by omega)
          omega
        by_cases hin_left : e.endpoints.1.1 < ox + p ∧ e.endpoints.2.1 < ox + p
        · rcases hblk_left e he hx1 hin_left.1 hx2 hin_left.2 with ⟨b, hbm, hbc⟩ | hr
          · exact Or.inl ⟨b, by simp only [List.mem_append]; left; left; exact hbm, hbc⟩
          · exact Or.inr hr
        · by_cases hin_right : ox + p + 1 ≤ e.endpoints.1.1 ∧ ox + p + 1 ≤ e.endpoints.2.1
          · have hadd : (k' + 2) * (p - 1) = (k' + 1) * (p - 1) + (p - 1) := by
              rw [show k' + 2 = (k' + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
            have ih' := ih (k' + 1) (by omega) (ox := ox + p + 1) (idx := idx + 1)
              (remL := remL - 1) (afterBridge := true) (by omega) (by omega) (by omega)
              e he hin_right.1 (by omega) hin_right.2 (by omega)
            rcases ih' with ⟨b, hbm, hbc⟩ | ⟨hf, _⟩
            · exact Or.inl ⟨b, by simp only [List.mem_append]; right; exact hbm, hbc⟩
            · cases hf
          · have hadj := GridEdge.endpoints_inGrid_and_adj he
            have h1g := hadj.1; have h2g := hadj.2.1
            simp only [inGridVert, decide_eq_true_eq] at h1g h2g
            have hmid : e.endpoints.1.1 = ox + p ∨ e.endpoints.2.1 = ox + p := by
              cases e <;> simp [GridEdge.endpoints] at hin_left hin_right hx1 hx2 ⊢ <;> omega
            have hnext_mem : ∀ y < p,
                ((idx % 2 = 0 → y ≠ p - 1 → y % 2 = 1 →
                    MaxBiclique.star (ox + p + 1) y ∈
                      lemma4Blocks p (ox + p + 1) (idx + 1) (k' + 1) (remL - 1) true) ∧
                 (idx % 2 = 1 → y ≠ 0 → y % 2 = 0 →
                    MaxBiclique.star (ox + p + 1) y ∈
                      lemma4Blocks p (ox + p + 1) (idx + 1) (k' + 1) (remL - 1) true)) := by
              intro y hy
              have hnext_blk : ∀ (b' : MaxBiclique),
                  b' ∈ (if (idx + 1) % 2 = 0 then diagBlockA p (ox + p + 1)
                    else diagBlockB p (ox + p + 1)) →
                  b' ∈ lemma4Blocks p (ox + p + 1) (idx + 1) (k' + 1) (remL - 1) true := by
                intro b' hb'
                cases hk' : k' with
                | zero => exact hb'
                | succ m =>
                  simp only [lemma4Blocks]
                  split <;> simp only [List.mem_append]
                  · left; left; exact hb'
                  · left; exact hb'
              refine ⟨fun hpar hny hodd => hnext_blk _ ?_, fun hpar hny hev => hnext_blk _ ?_⟩
              · have hpar' : ¬ ((idx + 1) % 2 = 0) := by omega
                simp only [hpar', ↓reduceIte, diagBlockB, List.mem_append, List.mem_flatMap,
                  List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
                right; exact ⟨0, by omega, y, ⟨hy, by omega, by omega⟩, rfl⟩
              · have hpar' : (idx + 1) % 2 = 0 := by omega
                simp only [hpar', ↓reduceIte, diagBlockA, List.mem_append, List.mem_flatMap,
                  List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
                right; exact ⟨0, by omega, y, ⟨hy, by omega, by omega⟩, rfl⟩
            left
            have hg3_mem : ∀ y < p,
                ((idx % 2 = 0 → (y % 2 = 0 ∨ y = p - 1) →
                    MaxBiclique.star (ox + p) y ∈ g3BridgeStars p (ox + p) idx) ∧
                 (idx % 2 = 1 → (y % 2 = 1 ∨ y = 0) →
                    MaxBiclique.star (ox + p) y ∈ g3BridgeStars p (ox + p) idx)) := by
              intro y hy
              refine ⟨fun hpar hg => ?_, fun hpar hg => ?_⟩
              · simp only [g3BridgeStars, hpar, ↓reduceIte, List.mem_map, List.mem_filter,
                  List.mem_range, decide_eq_true_eq]; exact ⟨y, ⟨hy, hg⟩, rfl⟩
              · have hpar0 : ¬ (idx % 2 = 0) := by omega
                simp only [g3BridgeStars, hpar0, ↓reduceIte, List.mem_map, List.mem_filter,
                  List.mem_range, decide_eq_true_eq]; exact ⟨y, ⟨hy, hg⟩, rfl⟩
            rcases hmid with hm1 | hm2
            · let y := e.endpoints.1.2
              have hy : y < p := h1g.2
              by_cases hpar : idx % 2 = 0
              · by_cases hg : y % 2 = 0 ∨ y = p - 1
                · refine ⟨.star (ox + p) y, ?_, ?_⟩
                  · simp only [List.mem_append]; left; right; exact (hg3_mem y hy).1 hpar hg
                  · simp [MaxBiclique.coversEdge, he, MaxBiclique.inGrid, GridEdge.incident,
                      show (ox + p, y) = e.endpoints.1 by exact Prod.ext hm1.symm rfl,
                      show ox + p < q by omega, hy]
                · have hny : y ≠ p - 1 := fun h => hg (Or.inr h)
                  have hodd : y % 2 = 1 := by omega
                  cases e with
                  | vert vx vy =>
                    dsimp only [y, GridEdge.endpoints] at hny hodd
                    simp only [GridEdge.endpoints] at hm1 h1g h2g
                    refine ⟨.star (ox + p) (vy + 1), ?_, ?_⟩
                    · simp only [List.mem_append]; left; right
                      exact (hg3_mem (vy + 1) h2g.2).1 hpar (Or.inl (by omega))
                    · simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid,
                        GridEdge.incident, GridEdge.endpoints, hm1,
                        show ox + p < q by omega, h2g.2]
                  | horiz vx vy =>
                    dsimp only [y, GridEdge.endpoints] at hny hodd
                    simp only [GridEdge.endpoints] at hm1 h1g h2g
                    refine ⟨.star (ox + p + 1) vy, ?_, ?_⟩
                    · simp only [List.mem_append]; right
                      exact (hnext_mem vy h1g.2).1 hpar hny hodd
                    · simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid,
                        GridEdge.incident, GridEdge.endpoints,
                        show vx + 1 = ox + p + 1 by omega,
                        show ox + p + 1 < q by omega, h1g.2]
              · have hpar1 : idx % 2 = 1 := by omega
                by_cases hg : y % 2 = 1 ∨ y = 0
                · refine ⟨.star (ox + p) y, ?_, ?_⟩
                  · simp only [List.mem_append]; left; right; exact (hg3_mem y hy).2 hpar1 hg
                  · simp [MaxBiclique.coversEdge, he, MaxBiclique.inGrid, GridEdge.incident,
                      show (ox + p, y) = e.endpoints.1 by exact Prod.ext hm1.symm rfl,
                      show ox + p < q by omega, hy]
                · have hny : y ≠ 0 := fun h => hg (Or.inr h)
                  have hev : y % 2 = 0 := by omega
                  cases e with
                  | vert vx vy =>
                    dsimp only [y, GridEdge.endpoints] at hny hev
                    simp only [GridEdge.endpoints] at hm1 h1g h2g
                    refine ⟨.star (ox + p) (vy + 1), ?_, ?_⟩
                    · simp only [List.mem_append]; left; right
                      exact (hg3_mem (vy + 1) h2g.2).2 hpar1 (Or.inl (by omega))
                    · simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid,
                        GridEdge.incident, GridEdge.endpoints, hm1,
                        show ox + p < q by omega, h2g.2]
                  | horiz vx vy =>
                    dsimp only [y, GridEdge.endpoints] at hny hev
                    simp only [GridEdge.endpoints] at hm1 h1g h2g
                    refine ⟨.star (ox + p + 1) vy, ?_, ?_⟩
                    · simp only [List.mem_append]; right
                      exact (hnext_mem vy h1g.2).2 hpar1 hny hev
                    · simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid,
                        GridEdge.incident, GridEdge.endpoints,
                        show vx + 1 = ox + p + 1 by omega,
                        show ox + p + 1 < q by omega, h1g.2]
            · let y := e.endpoints.2.2
              have hy : y < p := h2g.2
              by_cases hpar : idx % 2 = 0
              · by_cases hg : y % 2 = 0 ∨ y = p - 1
                · refine ⟨.star (ox + p) y, ?_, ?_⟩
                  · simp only [List.mem_append]; left; right; exact (hg3_mem y hy).1 hpar hg
                  · simp [MaxBiclique.coversEdge, he, MaxBiclique.inGrid, GridEdge.incident,
                      show (ox + p, y) = e.endpoints.2 by exact Prod.ext hm2.symm rfl,
                      show ox + p < q by omega, hy]
                · have hny : y ≠ p - 1 := fun h => hg (Or.inr h)
                  have hodd : y % 2 = 1 := by omega
                  cases e with
                  | vert vx vy =>
                    dsimp only [y, GridEdge.endpoints] at hny hodd
                    simp only [GridEdge.endpoints] at hm2 h1g h2g
                    refine ⟨.star (ox + p) vy, ?_, ?_⟩
                    · simp only [List.mem_append]; left; right
                      exact (hg3_mem vy h1g.2).1 hpar (Or.inl (by omega))
                    · simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid,
                        GridEdge.incident, GridEdge.endpoints, hm2,
                        show ox + p < q by omega, h1g.2, h2g.2]
                  | horiz vx vy =>
                    dsimp only [y, GridEdge.endpoints] at hny hodd
                    simp only [GridEdge.endpoints] at hm2 h1g h2g
                    refine ⟨.star (ox + (p - 1)) vy, ?_, ?_⟩
                    · simp only [List.mem_append]; left; left
                      exact (hmem_shared_gen vy h2g.2).1 hpar hny hodd
                    · simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid,
                        GridEdge.incident, GridEdge.endpoints,
                        show vx = ox + (p - 1) by omega,
                        show ox + (p - 1) < q by omega,
                        show ox + (p - 1) + 1 < q by omega, h1g.2]
              · have hpar1 : idx % 2 = 1 := by omega
                by_cases hg : y % 2 = 1 ∨ y = 0
                · refine ⟨.star (ox + p) y, ?_, ?_⟩
                  · simp only [List.mem_append]; left; right; exact (hg3_mem y hy).2 hpar1 hg
                  · simp [MaxBiclique.coversEdge, he, MaxBiclique.inGrid, GridEdge.incident,
                      show (ox + p, y) = e.endpoints.2 by exact Prod.ext hm2.symm rfl,
                      show ox + p < q by omega, hy]
                · have hny : y ≠ 0 := fun h => hg (Or.inr h)
                  have hev : y % 2 = 0 := by omega
                  cases e with
                  | vert vx vy =>
                    dsimp only [y, GridEdge.endpoints] at hny hev
                    simp only [GridEdge.endpoints] at hm2 h1g h2g
                    refine ⟨.star (ox + p) vy, ?_, ?_⟩
                    · simp only [List.mem_append]; left; right
                      exact (hg3_mem vy h1g.2).2 hpar1 (Or.inl (by omega))
                    · simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid,
                        GridEdge.incident, GridEdge.endpoints, hm2,
                        show ox + p < q by omega, h1g.2, h2g.2]
                  | horiz vx vy =>
                    dsimp only [y, GridEdge.endpoints] at hny hev
                    simp only [GridEdge.endpoints] at hm2 h1g h2g
                    refine ⟨.star (ox + (p - 1)) vy, ?_, ?_⟩
                    · simp only [List.mem_append]; left; left
                      exact (hmem_shared_gen vy h2g.2).2 hpar1 hny hev
                    · simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid,
                        GridEdge.incident, GridEdge.endpoints,
                        show vx = ox + (p - 1) by omega,
                        show ox + (p - 1) < q by omega,
                        show ox + (p - 1) + 1 < q by omega, h1g.2]
      · simp only [hl0, ↓reduceIte]
        have hlz : remL = 0 := by omega
        subst hlz
        simp only [Nat.mul_zero, Nat.add_zero] at hx1' hx2' hq
        by_cases hin_left : e.endpoints.1.1 < ox + p ∧ e.endpoints.2.1 < ox + p
        · rcases hblk_left e he hx1 hin_left.1 hx2 hin_left.2 with ⟨b, hbm, hbc⟩ | hr
          · exact Or.inl ⟨b, by simp only [List.mem_append]; left; exact hbm, hbc⟩
          · exact Or.inr hr
        · have hadd : (k' + 2) * (p - 1) = (k' + 1) * (p - 1) + (p - 1) := by
            rw [show k' + 2 = (k' + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
          have hright1 : ox + p - 1 ≤ e.endpoints.1.1 := by
            cases e <;> simp [GridEdge.endpoints] at hin_left ⊢ <;> omega
          have hright2 : ox + p - 1 ≤ e.endpoints.2.1 := by
            cases e <;> simp [GridEdge.endpoints] at hin_left ⊢ <;> omega
          have ih' := ih (k' + 1) (by omega) (ox := ox + p - 1) (idx := idx + 1)
            (remL := 0) (afterBridge := false) (by omega) (by omega) (by omega)
            e he hright1 (by omega) hright2 (by omega)
          rcases ih' with ⟨b, hbm, hbc⟩ | ⟨_, hshared⟩
          · exact Or.inl ⟨b, by simp only [List.mem_append]; right; exact hbm, hbc⟩
          · left
            rcases hshared with ⟨hidx1, y, hy, hny, hpar_y, hcov_y⟩ |
                ⟨hidx1, y, hy, hny, hpar_y, hcov_y⟩
            · refine ⟨.star (ox + (p - 1)) y, ?_, ?_⟩
              · simp only [List.mem_append]; left
                exact (hmem_shared_gen y hy).2 (by omega) hny hpar_y
              · rwa [show ox + p - 1 = ox + (p - 1) by omega] at hcov_y
            · refine ⟨.star (ox + (p - 1)) y, ?_, ?_⟩
              · simp only [List.mem_append]; left
                exact (hmem_shared_gen y hy).1 (by omega) hny hpar_y
              · rwa [show ox + p - 1 = ox + (p - 1) by omega] at hcov_y

/-- Explicit Lemma 4 cover of `G_{p,q}` of size `p * q / 2 - 1` when `p` is even and
`q - 1 = k * (p - 1) + 2 * ℓ` with `0 ≤ ℓ < k`. -/
def lemma4Cover (p k l : Nat) : List MaxBiclique :=
  lemma4Blocks p 0 0 k l true

/-- **Lemma 4 Upper Bound:** When `p` is even (`2 ≤ p`), `ℓ < k`, and `q - 1 = k * (p - 1) + 2 * ℓ`,
`G_{p,q}` admits a biclique cover of size `p * q / 2 - 1`. -/
theorem lemma4_upper_bound {p q k l : Nat} (hp : 2 ≤ p) (hpe : p % 2 = 0)
    (hlk : l < k) (hq_eq : q - 1 = k * (p - 1) + 2 * l) :
    HasBicliqueCoverSize p q (p * q / 2 - 1) := by
  have hk1 : 1 ≤ k := by omega
  have hq_pos : q = k * (p - 1) + 2 * l + 1 := by
    have : 1 * (p - 1) ≤ k * (p - 1) := Nat.mul_le_mul_right _ hk1; omega
  let Cs := lemma4Cover p k l
  have hlen : Cs.length = p * q / 2 - 1 := by
    simp only [Cs, lemma4Cover]
    rw [lemma4Blocks_length hp hpe hk1 hlk]
    simp only [↓reduceIte]
    obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m := ⟨p / 2, by omega⟩
    have hm1 : 1 ≤ m := by omega
    have hmq_eq : 2 * m * q = 2 * (m * q) := by rw [Nat.mul_assoc]
    rw [two_m_sq_half m, Nat.mul_div_right m (by decide), hmq_eq, Nat.mul_div_right _ (by decide)]
    have h1 : 2 * m * m - m = m * (2 * m - 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      congr 1; exact Nat.mul_comm (2 * m) m
    rw [h1, hq_pos]
    have h2 : k * (m * (2 * m - 1)) = m * (k * (2 * m - 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm k m, Nat.mul_assoc]
    have h3 : l * (2 * m) = m * (2 * l) := by
      calc l * (2 * m) = (l * 2) * m := (Nat.mul_assoc l 2 m).symm
        _ = (2 * l) * m := by rw [Nat.mul_comm l 2]
        _ = m * (2 * l) := Nat.mul_comm (2 * l) m
    rw [h2, h3]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  have hin : ∀ b ∈ Cs, b.inGrid p q = true := fun b hb =>
    lemma4Blocks_inGrid hp (by omega) hk1 hlk hb
  refine ⟨Cs.attach.map (fun ⟨b, hb⟩ => b.toBiclique p q (hin b hb) (Or.inl hp)), ?_, ?_⟩
  · simp only [List.length_map, List.length_attach, hlen, Nat.le_refl]
  · intro e he
    have hend := GridEdge.endpoints_inGrid_and_adj he
    have h1g := hend.1; have h2g := hend.2.1
    simp only [inGridVert, decide_eq_true_eq] at h1g h2g
    have hcov := lemma4Blocks_covers (p := p) (q := q) (ox := 0) (idx := 0) (remK := k)
      (remL := l) (afterBridge := true) hp hpe hk1 hlk (by omega)
      e he (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega)
    rcases hcov with ⟨b, hbm, hbc⟩ | ⟨hf, _⟩
    · refine ⟨b.toBiclique p q (hin b hbm) (Or.inl hp),
        List.mem_map.mpr ⟨⟨b, hbm⟩, List.mem_attach _ _, rfl⟩, ?_⟩
      rw [MaxBiclique.toBiclique_coversEdge_iff]; exact hbc
    · cases hf

/-- **Lemma 4:** If `p` is even (`2 ≤ p`) and `q - 1 = k * (p - 1) + 2 * ℓ` with `0 ≤ ℓ < k`,
then `bc(G_{p,q}) = p * q / 2 - 1`. -/
theorem lemma4_exact_bc {p q k l : Nat} (hp : 2 ≤ p) (hpe : p % 2 = 0)
    (hlk : l < k) (hq_eq : q - 1 = k * (p - 1) + 2 * l) :
    IsBicliqueCoveringNumber p q (p * q / 2 - 1) := by
  have hk1 : 1 ≤ k := by omega
  have hle : p ≤ q := by
    have : 1 * (p - 1) ≤ k * (p - 1) := Nat.mul_le_mul_right _ hk1; omega
  refine ⟨lemma4_upper_bound hp hpe hlk hq_eq, fun m hm => ?_⟩
  have h3 := lemma3_lower_bound (by omega) hle hm
  simp only [show p % 2 ≠ 1 by omega, ↓reduceIte] at h3
  exact h3

/-! ## Section 5: Grid Transpose Symmetry and Sum Helpers -/

/-- Coordinate transpose `(x, y) ↦ (y, x)` mapping $G_{p,q}$ to $G_{q,p}$. -/
def transVert (v : GridVert) : GridVert := (v.2, v.1)

/-- Grid edge transpose swapping horizontal and vertical edges between $G_{p,q}$ and $G_{q,p}$. -/
def transGridEdge : GridEdge → GridEdge
  | .horiz x y => .vert y x
  | .vert x y => .horiz y x

/-- Transpose is an involution on `GridVert`. -/
theorem transVert_invol (v : GridVert) : transVert (transVert v) = v := by
  rcases v with ⟨_, _⟩; rfl

/-- Transpose is an involution on `GridEdge`. -/
theorem transGridEdge_invol (e : GridEdge) : transGridEdge (transGridEdge e) = e := by
  cases e <;> rfl

/-- Transpose preserves `inGridVert` with dimensions swapped. -/
theorem inGridVert_trans (p q : Nat) (v : GridVert) :
    inGridVert q p (transVert v) = inGridVert p q v := by
  rcases v with ⟨x, y⟩; simp only [transVert, inGridVert]
  by_cases h1 : x < q <;> by_cases h2 : y < p <;> simp [h1, h2]

/-- Transpose preserves `gridAdj`. -/
theorem gridAdj_trans (u v : GridVert) :
    gridAdj (transVert u) (transVert v) = gridAdj u v := by
  rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
  dsimp only [transVert, gridAdj]; rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))
  · exact Or.inl ⟨h2, h1⟩
  · exact Or.inr (Or.inl ⟨h2, h1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))
  · exact Or.inl ⟨h2, h1⟩
  · exact Or.inr (Or.inl ⟨h2, h1⟩)

/-- Transpose preserves `GridEdge.inGrid` with dimensions swapped. -/
theorem transGridEdge_inGrid (p q : Nat) (e : GridEdge) :
    (transGridEdge e).inGrid q p = e.inGrid p q := by
  cases e <;> simp [transGridEdge, GridEdge.inGrid, And.comm]

/-- Endpoints of a transposed edge are the transposed endpoints. -/
theorem transGridEdge_endpoints (e : GridEdge) :
    (transGridEdge e).endpoints = (transVert e.endpoints.1, transVert e.endpoints.2) := by
  cases e <;> rfl

/-- Transpose of a `Biclique p q` into a `Biclique q p`. -/
def transBiclique {p q : Nat} (K : Biclique p q) : Biclique q p where
  left := K.left.map transVert
  right := K.right.map transVert
  left_nonempty := fun h => K.left_nonempty (by cases hl : K.left <;> simp_all)
  right_nonempty := fun h => K.right_nonempty (by cases hr : K.right <;> simp_all)
  left_in := fun v hv => by
    rw [List.mem_map] at hv; obtain ⟨u, hu, rfl⟩ := hv
    rw [inGridVert_trans]; exact K.left_in u hu
  right_in := fun v hv => by
    rw [List.mem_map] at hv; obtain ⟨u, hu, rfl⟩ := hv
    rw [inGridVert_trans]; exact K.right_in u hu
  complete := fun u hu v hv => by
    rw [List.mem_map] at hu hv; obtain ⟨u', hu', rfl⟩ := hu; obtain ⟨v', hv', rfl⟩ := hv
    rw [gridAdj_trans]; exact K.complete u' hu' v' hv'

private theorem mem_map_transVert_iff (l : List GridVert) (v : GridVert) :
    transVert v ∈ l.map transVert ↔ v ∈ l := by
  rw [List.mem_map]; constructor
  · rintro ⟨u, hu, heq⟩; have := congrArg transVert heq
    rw [transVert_invol, transVert_invol] at this; exact this ▸ hu
  · intro hv; exact ⟨v, hv, rfl⟩

/-- `transBiclique` covers the transposed edge iff `K` covers `e`. -/
theorem transBiclique_coversEdge {p q : Nat} (K : Biclique p q) (e : GridEdge) :
    (transBiclique K).coversEdge (transGridEdge e) = K.coversEdge e := by
  simp only [Biclique.coversEdge, transGridEdge_inGrid, transGridEdge_endpoints, transBiclique,
    mem_map_transVert_iff]

/-- If $G_{p,q}$ has a biclique cover of size at most `k`, so does $G_{q,p}$. -/
theorem hasBicliqueCoverSize_transpose {p q k : Nat} :
    HasBicliqueCoverSize p q k → HasBicliqueCoverSize q p k := by
  rintro ⟨C, hlen, hcov⟩
  refine ⟨C.map transBiclique, by simp [hlen], fun e he => ?_⟩
  have he' : (transGridEdge e).inGrid p q = true := by rwa [transGridEdge_inGrid]
  obtain ⟨K, hKm, hKc⟩ := hcov (transGridEdge e) he'
  refine ⟨transBiclique K, List.mem_map.mpr ⟨K, hKm, rfl⟩, ?_⟩
  have hinv := transBiclique_coversEdge K (transGridEdge e)
  rw [transGridEdge_invol] at hinv; rw [hinv, hKc]

/-- Biclique covering number is symmetric under transposing $p$ and $q$. -/
theorem isBicliqueCoveringNumber_transpose (p q k : Nat) :
    IsBicliqueCoveringNumber p q k ↔ IsBicliqueCoveringNumber q p k := by
  constructor <;> intro ⟨h1, h2⟩ <;>
    exact ⟨hasBicliqueCoverSize_transpose h1, fun m hm => h2 m (hasBicliqueCoverSize_transpose hm)⟩

/-- Equivalence between `List.any` and existential membership. -/
theorem any_iff_exists {α : Type} (l : List α) (p : α → Bool) :
    l.any p = true ↔ ∃ x ∈ l, p x = true := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.any_cons, Bool.or_eq_true, List.mem_cons]; constructor
    · rintro (h | h); exact ⟨a, Or.inl rfl, h⟩
      obtain ⟨x, hx, hp⟩ := ih.mp h; exact ⟨x, Or.inr hx, hp⟩
    · rintro ⟨x, rfl | hx, hp⟩; exact Or.inl hp; exact Or.inr (ih.mpr ⟨x, hx, hp⟩)

/-- Bucketed weighted sum over `List.range (M + 1)` equals `listSum L f`. -/
theorem bucket_sum_range (M : Nat) (L : List Nat) (hbd : ∀ r ∈ L, r ≤ M) (f : Nat → Nat) :
    listSum (List.range (M + 1)) (fun i => f i * (L.filter (· == i)).length) = listSum L f := by
  induction L with
  | nil => simp [listSum_zero]
  | cons x t ih =>
    have hbd' : ∀ r ∈ t, r ≤ M := fun r hr => hbd r (List.mem_cons_of_mem x hr)
    have hsplit : listSum (List.range (M + 1)) (fun i => f i * ((x :: t).filter (· == i)).length) =
        listSum (List.range (M + 1)) (fun i =>
          (if i = x then f x else 0) + f i * (t.filter (· == i)).length) := by
      apply listSum_congr; intro i _; simp only [List.filter_cons]
      by_cases hxi : x = i
      · subst hxi; simp [Nat.mul_add, Nat.add_comm]
      · have hbf : (x == i) = false := by cases h : x == i <;> simp_all
        simp [hbf, Ne.symm hxi]
    have hterm : listSum (List.range (M + 1)) (fun i => if i = x then f x else 0) = f x := by
      have hind := listSum_indicator_of_mem List.nodup_range
        (List.mem_range.mpr (by have := hbd x List.mem_cons_self; omega : x < M + 1))
      have hmul : listSum (List.range (M + 1)) (fun i => if i = x then f x else 0) =
          f x * listSum (List.range (M + 1)) (fun i => if i = x then 1 else 0) := by
        rw [← listSum_mul_left]; apply listSum_congr; intro i _; split <;> simp
      rw [hmul, hind, Nat.mul_one]
    rw [hsplit, listSum_add, hterm, ih hbd', listSum_cons]

/-- True iff `acc` prepended `true`s plus `xs` contains a run of at least `3` `true`s. -/
def hasThreeConsec : Nat → List Bool → Bool
  | acc, [] => decide (3 ≤ acc)
  | acc, true :: t => hasThreeConsec (acc + 1) t
  | acc, false :: t => decide (3 ≤ acc) || hasThreeConsec 0 t

/-- Three consecutive `true` entries at `i, i+1, i+2` imply `hasThreeConsec acc ys = true`. -/
theorem hasThreeConsec_of_three (ys : List Bool) :
    ∀ acc i, i + 2 < acc + ys.length →
      (∀ k, k = i ∨ k = i + 1 ∨ k = i + 2 →
        (if k < acc then true else ys[k - acc]?.getD false) = true) →
      hasThreeConsec acc ys = true := by
  induction ys with
  | nil =>
    intro acc i hi _
    simp only [List.length_nil, Nat.add_zero] at hi; simp [hasThreeConsec]; omega
  | cons b t ih =>
    intro acc i hi ht; cases b
    · simp only [hasThreeConsec, Bool.or_eq_true, decide_eq_true_eq]
      by_cases hlt : i + 2 < acc
      · exact Or.inl (by omega)
      · have hnot : ∀ k, k = i ∨ k = i + 1 ∨ k = i + 2 → k ≠ acc := fun k hk heq => by
          have := ht k hk; rw [heq] at this; simp at this
        have hgt : acc < i := by
          have := hnot i (Or.inl rfl); have := hnot (i + 1) (Or.inr (Or.inl rfl))
          have := hnot (i + 2) (Or.inr (Or.inr rfl)); omega
        refine Or.inr (ih 0 (i - (acc + 1)) (by simp at hi; omega) fun k hk => ?_)
        have := ht (k + acc + 1) (by omega)
        simp only [show ¬(k + acc + 1 < acc) by omega, ↓reduceIte] at this
        rw [show k + acc + 1 - acc = k + 1 by omega, List.getElem?_cons_succ] at this
        simpa using this
    · simp only [hasThreeConsec]
      apply ih (acc + 1) i (by simp at hi; omega)
      intro k hk; have := ht k hk
      by_cases h1 : k < acc
      · simp [h1, show k < acc + 1 by omega] at this ⊢
      · by_cases h2 : k = acc
        · subst h2; simp [show k < k + 1 by omega]
        · simp only [h1, show ¬(k < acc + 1) by omega, ↓reduceIte] at this ⊢
          rw [show k - acc = (k - (acc + 1)) + 1 by omega, List.getElem?_cons_succ] at this
          exact this

/-- `listSum` over `l.filter p` equals the `if p a` weighted sum over `l`. -/
theorem listSum_filter {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) :
    listSum (l.filter p) f = listSum l (fun a => if p a then f a else 0) := by
  induction l with
  | nil => rfl
  | cons a t ih => cases h : p a <;> simp [List.filter, h, listSum_cons, ih]

/-- Distinct members of a `Pairwise R` list are related in at least one direction. -/
theorem pairwise_rel_of_ne {α : Type} {R : α → α → Prop} {l : List α}
    (hpw : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : R a b ∨ R b a := by
  induction l with
  | nil => cases ha
  | cons x t ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hxt, hpt⟩
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact False.elim (hne rfl)
    · exact Or.inl (hxt b hb')
    · exact Or.inr (hxt a ha')
    · exact ih hpt ha' hb'

/-- Frobenius coverability for even `p ≥ 2` and `q ≥ p * (p - 1)`. -/
theorem frobenius_threshold_nat {p q : Nat} (hp : 2 ≤ p) (hpe : p % 2 = 0)
    (hq : p * (p - 1) ≤ q) : ∃ k l : Nat, l < k ∧ q - 1 = k * (p - 1) + 2 * l := by
  by_cases hp2 : p = 2
  · subst hp2; exact ⟨q - 1, 0, by omega, by omega⟩
  · have hp4 : 4 ≤ p := by omega
    have hmul : p * (p - 1) = (p - 1) * (p - 1) + (p - 1) := by
      have h := Nat.add_mul (p - 1) 1 (p - 1); rw [Nat.one_mul, show p - 1 + 1 = p by omega] at h; exact h
    have hdiv : ((q - 1) / (p - 1)) * (p - 1) + (q - 1) % (p - 1) = q - 1 := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    have hr_lt : (q - 1) % (p - 1) < p - 1 := Nat.mod_lt _ (by omega)
    have ht_ge : p - 1 ≤ (q - 1) / (p - 1) := Classical.byContradiction fun hlt => by
      have hm : (q - 1) / (p - 1) * (p - 1) ≤ (p - 2) * (p - 1) := Nat.mul_le_mul_right _ (by omega)
      have hs := Nat.add_mul (p - 2) 1 (p - 1); rw [Nat.one_mul, show p - 2 + 1 = p - 1 by omega] at hs
      omega
    by_cases hrev : ((q - 1) % (p - 1)) % 2 = 0
    · exact ⟨(q - 1) / (p - 1), ((q - 1) % (p - 1)) / 2, by omega, by omega⟩
    · have ht_gt : p ≤ (q - 1) / (p - 1) := by
        by_cases hteq : (q - 1) / (p - 1) = p - 1
        · exfalso; rw [hteq] at hdiv; have : (q - 1) % (p - 1) = p - 2 := by omega
          omega
        · omega
      have hm := Nat.add_mul ((q - 1) / (p - 1) - 1) 1 (p - 1)
      rw [Nat.one_mul, show (q - 1) / (p - 1) - 1 + 1 = (q - 1) / (p - 1) by omega] at hm
      exact ⟨(q - 1) / (p - 1) - 1, ((q - 1) % (p - 1) + (p - 1)) / 2, by omega, by omega⟩

/-- Sharp Frobenius failure at `q = p * (p - 1) - 1` (`4 ≤ p` even). -/
theorem frobenius_sharp_sub_one {p : Nat} (hp : 4 ≤ p) (hpe : p % 2 = 0) :
    ∀ k l : Nat, l < k → p * (p - 1) - 1 - 1 ≠ k * (p - 1) + 2 * l := by
  intro k l hlk heq
  have hgt : 2 ≤ p * (p - 1) := by have := Nat.mul_le_mul hp (show 3 ≤ p - 1 by omega); omega
  by_cases hkle : k ≤ p - 2
  · have hm : k * (p - 1) ≤ (p - 2) * (p - 1) := Nat.mul_le_mul_right _ hkle
    have h1 := Nat.add_mul (p - 2) 1 (p - 1); rw [Nat.one_mul, show p - 2 + 1 = p - 1 by omega] at h1
    have h2 := Nat.add_mul (p - 1) 1 (p - 1); rw [Nat.one_mul, show p - 1 + 1 = p by omega] at h2
    omega
  · by_cases hkp1 : k = p - 1
    · subst hkp1
      have hm1 : ((p - 1) * (p - 1) + 2 * l) % 2 = 1 := by
        have hp1 : (p - 1) % 2 = 1 := by omega
        rw [Nat.add_mod, Nat.mul_mod, hp1]; simp
      have hm2 : (p * (p - 1) - 1 - 1) % 2 = 0 := by
        have hpm : (p * (p - 1)) % 2 = 0 := by rw [Nat.mul_mod, hpe]; simp
        omega
      omega
    · have := Nat.mul_le_mul_right (p - 1) (show p ≤ k by omega); omega

end PNP.GHM19GridBicliqueCore
