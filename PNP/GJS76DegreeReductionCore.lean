/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GJS76CrossoverAndDegreeGadgetCore

/-!
# Planar Degree-`4` Reduction Core (`gjsReduceDegTo4`)

This module separates the GJS (1976) planar degree-`4` vertex-splitting compiler (`gjsReduceDegTo4`)
from the crossover/planarization module so every file remains cleanly under `3,500` lines:

- `vSlots`, `gjsReduceDegTo4`: sorts edge rays around every high-degree vertex `deg G v ≥ 5`
  together with missing compass axes and replaces `v` by an `H₃` (`gjsDegSplitter3`) fan chain.
- `gjsReduceDegTo4_maxDeg`: proves `DegAtMost4 (gjsReduceDegTo4 G pos)`.
- `gjsReduceDegTo4_iff`: proves exact `3`-colorability equivalence between `G` and
  `gjsReduceDegTo4 G pos`.
- `gjsReduceDegTo4_planar`: straight-line `PlanarEmbedding` preservation under sector `L₁`-disk
  placement of the `H₃` fan rings.
-/

set_option autoImplicit false

namespace PNP.GJS76DegreeReductionCore

open PNP.GraphOrderingPrincipleCore
open PNP.GraphKColoringCNFCore
open PNP.GJS76PlanarAndDegreeGraphCore
open PNP.GJS76CrossoverAndDegreeGadgetCore

/-! ## Section 3: Planar Degree-`4` Reduction (`gjsReduceDegTo4`) -/

/-- Difference vector `b - a` on the integer grid. -/
def vecGP (a b : GridPoint) : GridPoint :=
  ⟨b.x - a.x, b.y - a.y⟩

/-- Signed `2D` cross product `a × b = a.x * b.y - a.y * b.x` of integer vectors. -/
def detGP (a b : GridPoint) : Int :=
  a.x * b.y - a.y * b.x

/-- Manhattan `L₁` norm `|a.x| + |a.y|` of an integer vector. -/
def l1NormGP (a : GridPoint) : Nat :=
  Int.natAbs a.x + Int.natAbs a.y

/-- True iff non-zero vectors `a, b` point along the exact same open ray (`det = 0` and `dot > 0`). -/
private def sameRayGP (a b : GridPoint) : Bool :=
  decide (detGP a b = 0 ∧ 0 < a.x * b.x + a.y * b.y)

/-- Half-plane predicate classifying rays in `[0, π)` (`y > 0` or `y = 0 ∧ x ≥ 0`). -/
private def upperHalfGP (a : GridPoint) : Bool :=
  decide (0 < a.y ∨ (a.y = 0 ∧ 0 ≤ a.x))

/-- Exact rational-free strict cyclic CCW ray order in `[0, 2π)` starting at `(1, 0)`. -/
private def ccwLtGP (a b : GridPoint) : Bool :=
  if upperHalfGP a != upperHalfGP b then upperHalfGP a else decide (0 < detGP a b)

/-- Insertion step for sorting a small list by boolean comparator `lt`. -/
private def insertByBool {α : Type} (lt : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if lt x y then x :: y :: ys else y :: insertByBool lt x ys

/-- Insertion sort by boolean comparator `lt`. -/
private def sortByBool {α : Type} (lt : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insertByBool lt x (sortByBool lt xs)

/-- Length preservation for `insertByBool`. -/
private theorem insertByBool_length {α : Type} (lt : α → α → Bool) (x : α) :
    ∀ xs : List α, (insertByBool lt x xs).length = xs.length + 1
  | [] => rfl
  | y :: ys => by
      unfold insertByBool
      split_ifs <;> simp only [List.length_cons, insertByBool_length lt x ys]

/-- Length preservation for `sortByBool`. -/
theorem sortByBool_length {α : Type} (lt : α → α → Bool) :
    ∀ xs : List α, (sortByBool lt xs).length = xs.length
  | [] => rfl
  | x :: xs => by
      rw [sortByBool, insertByBool_length, sortByBool_length]; rfl

/-- Membership preservation for `insertByBool`. -/
private theorem mem_insertByBool {α : Type} (lt : α → α → Bool) (x z : α) :
    ∀ xs : List α, z ∈ insertByBool lt x xs ↔ z = x ∨ z ∈ xs
  | [] => by simp only [insertByBool, List.mem_singleton, List.not_mem_nil, or_false]
  | y :: ys => by
      unfold insertByBool; split_ifs
      · simp only [List.mem_cons]
      · simp only [List.mem_cons, mem_insertByBool lt x z ys]; tauto

/-- Membership preservation for `sortByBool`. -/
theorem mem_sortByBool {α : Type} (lt : α → α → Bool) (z : α) :
    ∀ xs : List α, z ∈ sortByBool lt xs ↔ z ∈ xs
  | [] => Iff.rfl
  | x :: xs => by simp only [sortByBool, mem_insertByBool, mem_sortByBool lt z xs, List.mem_cons]

/-- Sorted CCW ray slots `(directionVector, optNeighbor)` around vertex `v` (`deg G v ≥ 5`).
Every neighbor `u ∈ nbrs G v` receives its own `some u` slot, and missing compass axes
`[(1, 0), (0, 1), (-1, 0), (0, -1)]` receive `none` slots so all consecutive angular gaps are `≤ 90°`. -/
def vSlots {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint) (v : Fin n) :
    List (GridPoint × Option (Fin n)) :=
  let nbrSlots := (nbrs G v).map fun u => (vecGP (pos v) (pos u), some u)
  let axes : List GridPoint := [⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩]
  let axSlots : List (GridPoint × Option (Fin n)) :=
    (axes.filter fun ax => !nbrSlots.any fun s => sameRayGP s.1 ax).map fun ax => (ax, none)
  sortByBool (fun a b => ccwLtGP a.1 b.1) (nbrSlots ++ axSlots)

/-- Upper bound `maxDeg G + 4` on the number of CCW slots `(vSlots G pos v).length`. -/
theorem vSlots_length_le {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint) (v : Fin n) :
    (vSlots G pos v).length ≤ maxDeg G + 4 := by
  unfold vSlots
  rw [sortByBool_length, List.length_append, List.length_map, List.length_map]
  have h1 : (nbrs G v).length ≤ maxDeg G :=
    (maxDeg_le_iff G (maxDeg G)).mp (Nat.le_refl _) v
  let axes : List GridPoint := [⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩]
  have h2 : (axes.filter fun ax => !((nbrs G v).map fun u =>
      (vecGP (pos v) (pos u), some u)).any fun s => sameRayGP s.1 ax).length ≤ 4 :=
    Nat.le_trans List.filter_sublist.length_le (by decide)
  change (nbrs G v).length + (axes.filter _).length ≤ maxDeg G + 4
  omega

/-- Lower bound: whenever `deg G v ≥ 5`, `(vSlots G pos v).length ≥ 5`. -/
theorem vSlots_length_ge_5 {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint) (v : Fin n)
    (hdeg : 5 ≤ deg G v) : 5 ≤ (vSlots G pos v).length := by
  unfold vSlots; rw [sortByBool_length, List.length_append, List.length_map]
  unfold deg at hdeg; omega

/-- Uniform block width `B := maxDeg G + 4` per vertex in `gjsReduceDegTo4`. -/
def reduceDegBlock {n : Nat} (G : GJSGraph n) : Nat :=
  maxDeg G + 4

/-- Total vertices `n + n * (7 * (maxDeg G + 4))` allocated by `gjsReduceDegTo4 G pos`. -/
def gjsReduceDegVerts {n : Nat} (G : GJSGraph n) (_pos : Fin n → GridPoint) : Nat :=
  n + n * (7 * reduceDegBlock G)

/-- Base offset of vertex `v`'s `H₃`-fan block inside `gjsReduceDegTo4`. -/
def reduceSlotBase {n : Nat} (G : GJSGraph n) (v : Fin n) : Nat :=
  n + v.val * (7 * reduceDegBlock G)

/-- Bound helper showing `reduceSlotBase G v + 7 * reduceDegBlock G ≤ gjsReduceDegVerts G pos`. -/
theorem reduceSlotBase_add_le {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint) (v : Fin n) :
    reduceSlotBase G v + 7 * reduceDegBlock G ≤ gjsReduceDegVerts G pos := by
  unfold reduceSlotBase gjsReduceDegVerts
  set S := 7 * reduceDegBlock G
  have hv : v.val + 1 ≤ n := v.isLt
  have h1 : v.val * S + S = (v.val + 1) * S := by ring
  have h2 : (v.val + 1) * S ≤ n * S := Nat.mul_le_mul_right S hv
  omega

/-- Port index `j` assigned to neighbor `u` around `v` (`0` fallback if absent). -/
def portIdxInSlots {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint) (v u : Fin n) : Nat :=
  (vSlots G pos v).findIdx fun s => s.2 == some u

private theorem findIdx_lt_of_exists {α : Type} (p : α → Bool) :
    ∀ l : List α, (∃ x ∈ l, p x = true) → l.findIdx p < l.length
  | [], ⟨_, hx, _⟩ => by cases hx
  | x :: xs, ⟨y, hy, hpy⟩ => by
      by_cases hpx : p x = true
      · simp only [List.findIdx_cons, hpx, ↓reduceIte, List.length_cons]; exact Nat.zero_lt_succ _
      · rcases List.mem_cons.mp hy with rfl | hmem
        · exact False.elim (hpx hpy)
        · have := findIdx_lt_of_exists p xs ⟨y, hmem, hpy⟩
          have hf : p x = false := Bool.eq_false_iff.mpr hpx
          simp only [List.findIdx_cons, List.length_cons, hf, Bool.false_eq_true, ↓reduceIte]
          omega

/-- When `G.adj v u = true`, `portIdxInSlots G pos v u < (vSlots G pos v).length` and hits `u`. -/
theorem portIdxInSlots_spec {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint) {v u : Fin n}
    (hadj : G.adj v u = true) :
    portIdxInSlots G pos v u < (vSlots G pos v).length ∧
      (let slots := vSlots G pos v; slots[portIdxInSlots G pos v u]?.map Prod.snd) = some (some u) := by
  let slots := vSlots G pos v
  have hu_mem : u ∈ nbrs G v := (mem_nbrs_iff G v u).mpr hadj
  have hmem : (vecGP (pos v) (pos u), some u) ∈ slots := by
    unfold slots vSlots; rw [mem_sortByBool, List.mem_append]; left
    exact List.mem_map.mpr ⟨u, hu_mem, rfl⟩
  have hex : ∃ s ∈ slots, (s.2 == some u) = true :=
    ⟨(vecGP (pos v) (pos u), some u), hmem, beq_self_eq_true (some u)⟩
  have hlt : portIdxInSlots G pos v u < slots.length := findIdx_lt_of_exists _ slots hex
  have hpred : (slots[portIdxInSlots G pos v u].2 == some u) = true :=
    List.findIdx_getElem (w := hlt)
  refine ⟨hlt, ?_⟩
  change (slots[portIdxInSlots G pos v u]?).map Prod.snd = some (some u)
  rw [List.getElem?_eq_getElem hlt]; simp only [Option.map_some]
  exact congrArg some (beq_iff_eq.mp hpred)

/-- Endpoint vertex inside `gjsReduceDegTo4 G pos` for original directed edge `(u → v)`. -/
def reduceDegEndPt {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint) (u v : Fin n) :
    Fin (gjsReduceDegVerts G pos) :=
  if _h5 : 5 ≤ deg G u then
    if _hlt : portIdxInSlots G pos u v < reduceDegBlock G then
      ⟨reduceSlotBase G u + portIdxInSlots G pos u v, by
        have := reduceSlotBase_add_le G pos u; omega⟩
    else ⟨u.val, by unfold gjsReduceDegVerts; omega⟩
  else ⟨u.val, by unfold gjsReduceDegVerts; omega⟩

/-- Maps local `H₃` vertex `i : Fin 8` of copy `t : Fin (k - 2)` around high-degree vertex `v`
into `Fin (gjsReduceDegVerts G pos)`. -/
def h3CopyVert {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint) (v : Fin n)
    (k : Nat) (hk : k ≤ reduceDegBlock G) (hk5 : 5 ≤ k) (t : Fin (k - 2)) (i : Fin 8) :
    Fin (gjsReduceDegVerts G pos) :=
  let B := reduceDegBlock G
  let base := reduceSlotBase G v
  have hle : base + 7 * B ≤ gjsReduceDegVerts G pos := reduceSlotBase_add_le G pos v
  let idx :=
    if i.val = 0 then
      if t.val = 0 then base + 0 else base + B + (t.val - 1)
    else if i.val = 1 then
      if t.val = 0 then base + 1
      else if t.val + 1 < k - 2 then base + (t.val + 1)
      else base + (k - 2)
    else if i.val = 2 then
      if t.val = 0 then base + B + 0
      else if t.val + 1 < k - 2 then base + B + t.val
      else base + (k - 1)
    else base + 2 * B + 5 * t.val + (i.val - 3)
  ⟨idx, by
    dsimp only [idx]
    split_ifs <;> have ht := t.isLt <;> have hi := i.isLt <;> omega⟩

/-- Complete sorted-pair edge list of `gjsReduceDegTo4 G pos`. -/
def reduceDegEdges {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint) :
    List (Fin (gjsReduceDegVerts G pos) × Fin (gjsReduceDegVerts G pos)) :=
  let h3Edges := (List.finRange n).flatMap fun v =>
    let k := (vSlots G pos v).length
    if h5 : 5 ≤ deg G v then
      have hk : k ≤ reduceDegBlock G := vSlots_length_le G pos v
      have hk5 : 5 ≤ k := vSlots_length_ge_5 G pos v h5
      (List.finRange (k - 2)).flatMap fun t =>
        gjsDegSplitter3Edges.map fun e =>
          (h3CopyVert G pos v k hk hk5 t e.1, h3CopyVert G pos v k hk hk5 t e.2)
    else []
  let origEdges := (orderedEdges G).map fun e =>
    (reduceDegEndPt G pos e.1 e.2, reduceDegEndPt G pos e.2 e.1)
  h3Edges ++ origEdges

/-- **Polynomial-Time Degree-`4` Reduction (`gjsReduceDegTo4`):** splits every high-degree vertex
`deg G v ≥ 5` into a linear `H₃` fan chain of size `O(deg G v)`, producing a `Δ ≤ 4` simple graph
with `O(n * (maxDeg G + 1))` vertices preserving `PlanarEmbedding` and `3`-colorability. -/
def gjsReduceDegTo4 {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint) :
    GJSGraph (gjsReduceDegVerts G pos) :=
  graphFromEdges (gjsReduceDegVerts G pos)
    ((reduceDegEdges G pos).map fun e => (e.1.val, e.2.val))

/-- Exact linear-in-`n * (maxDeg G + 4)` vertex bound (`≤ 8 * n * (n + 4)`). -/
theorem gjsReduceDegVerts_le {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint) :
    gjsReduceDegVerts G pos ≤ n + 7 * n * (maxDeg G + 4) := by
  unfold gjsReduceDegVerts reduceDegBlock
  exact Nat.le_of_eq (by ring)

/-- Injectivity of `h3CopyVert` on distinct `(v, t, i)` internal slots (`3 ≤ i`) and across distinct
vertex blocks `v₁ ≠ v₂`. -/
private theorem reduce_slot_in_block {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (v : Fin n) (k : Nat) (hk : k ≤ reduceDegBlock G) (hk5 : 5 ≤ k) (t : Fin (k - 2)) (i : Fin 8) :
    reduceSlotBase G v ≤ (h3CopyVert G pos v k hk hk5 t i).val ∧
      (h3CopyVert G pos v k hk hk5 t i).val < reduceSlotBase G v + 7 * reduceDegBlock G := by
  unfold h3CopyVert; dsimp only; split_ifs <;> have ht := t.isLt <;> have hi := i.isLt <;> omega

/-- Every `reduceDegEndPt G pos u v` lies strictly inside `u`'s block when `5 ≤ deg G u`, or at
`u.val < n` when `deg G u ≤ 4`. -/
theorem reduceDegEndPt_loc {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    {u v : Fin n} (hadj : G.adj u v = true) :
    (5 ≤ deg G u → (reduceDegEndPt G pos u v).val = reduceSlotBase G u + portIdxInSlots G pos u v ∧
      portIdxInSlots G pos u v < (vSlots G pos u).length) ∧
    (¬(5 ≤ deg G u) → (reduceDegEndPt G pos u v).val = u.val) := by
  have hspec := portIdxInSlots_spec G pos hadj
  have hle : (vSlots G pos u).length ≤ reduceDegBlock G := vSlots_length_le G pos u
  refine ⟨fun hu => ?_, fun hu => ?_⟩
  · have hlt : portIdxInSlots G pos u v < reduceDegBlock G := Nat.lt_of_lt_of_le hspec.1 hle
    exact ⟨by simp only [reduceDegEndPt, hu, hlt, ↓reduceDIte], hspec.1⟩
  · simp only [reduceDegEndPt, hu, ↓reduceDIte]

/-- Injectivity of `portIdxInSlots G pos u` across distinct neighbors `v₁ ≠ v₂` of `u`. -/
theorem portIdxInSlots_inj {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    {u v₁ v₂ : Fin n} (h1 : G.adj u v₁ = true) (h2 : G.adj u v₂ = true)
    (heq : portIdxInSlots G pos u v₁ = portIdxInSlots G pos u v₂) : v₁ = v₂ := by
  have hs1 := (portIdxInSlots_spec G pos h1).2
  have hs2 := (portIdxInSlots_spec G pos h2).2
  rw [heq] at hs1
  have : some v₁ = some v₂ := Option.some.inj (hs1.symm.trans hs2)
  exact Option.some.inj this

/-- Candidate original neighbor (`length ≤ 1`) attached to port slot `loc` of high-degree `v`. -/
private def slotOrigNbr {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (v : Fin n) (loc : Nat) : List (Fin (gjsReduceDegVerts G pos)) :=
  let slots := vSlots G pos v
  match slots[loc]?.bind Prod.snd with
  | some u => if G.adj v u then [reduceDegEndPt G pos u v] else []
  | none => []

private theorem slotOrigNbr_length_le {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (v : Fin n) (loc : Nat) : (slotOrigNbr G pos v loc).length ≤ 1 := by
  unfold slotOrigNbr; dsimp only
  let slots := vSlots G pos v
  cases slots[loc]?.bind Prod.snd with
  | none => exact Nat.zero_le 1
  | some u =>
      cases h : G.adj v u
      · simp only [h, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.zero_le]
      · simp only [h, ↓reduceIte, List.length_singleton, le_refl]

/-- Exact `2` `H₃`-internal neighbors (`deg = 2`) for port `loc < k` of high-degree `v`. -/
private def portH3Nbrs {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint) (v : Fin n)
    (k : Nat) (hk : k ≤ reduceDegBlock G) (hk5 : 5 ≤ k) (loc : Nat) (hloc : loc < k) :
    List (Fin (gjsReduceDegVerts G pos)) :=
  if h0 : loc = 0 then
    [h3CopyVert G pos v k hk hk5 ⟨0, by omega⟩ 3, h3CopyVert G pos v k hk hk5 ⟨0, by omega⟩ 6]
  else if h1 : loc = 1 then
    [h3CopyVert G pos v k hk hk5 ⟨0, by omega⟩ 4, h3CopyVert G pos v k hk hk5 ⟨0, by omega⟩ 5]
  else if hk1 : loc = k - 1 then
    [h3CopyVert G pos v k hk hk5 ⟨k - 3, by omega⟩ 4, h3CopyVert G pos v k hk hk5 ⟨k - 3, by omega⟩ 6]
  else if hk2 : loc = k - 2 then
    [h3CopyVert G pos v k hk hk5 ⟨k - 3, by omega⟩ 4, h3CopyVert G pos v k hk hk5 ⟨k - 3, by omega⟩ 5]
  else
    [h3CopyVert G pos v k hk hk5 ⟨loc - 1, by omega⟩ 4,
     h3CopyVert G pos v k hk hk5 ⟨loc - 1, by omega⟩ 5]

private theorem portH3Nbrs_length_le {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (v : Fin n) (k : Nat) (hk : k ≤ reduceDegBlock G) (hk5 : 5 ≤ k) (loc : Nat) (hloc : loc < k) :
    (portH3Nbrs G pos v k hk hk5 loc hloc).length ≤ 2 := by
  unfold portH3Nbrs; split_ifs <;> exact le_refl 2

/-- Local adjacency candidate list for a high-degree block vertex `(v, loc)`. -/
private def blockAdjCand {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (v : Fin n) (loc : Nat) : List (Fin (gjsReduceDegVerts G pos)) :=
  let B := reduceDegBlock G
  let k := (vSlots G pos v).length
  if h5 : 5 ≤ deg G v then
    have hk : k ≤ B := vSlots_length_le G pos v
    have hk5 : 5 ≤ k := vSlots_length_ge_5 G pos v h5
    if hlocB : loc < B then
      if hj : loc < k then portH3Nbrs G pos v k hk hk5 loc hj ++ slotOrigNbr G pos v loc else []
    else if hloc2B : loc < 2 * B then
      let c := loc - B
      if hc : c < k - 3 then
        [h3CopyVert G pos v k hk hk5 ⟨c, by omega⟩ 4,
         h3CopyVert G pos v k hk hk5 ⟨c, by omega⟩ 6,
         h3CopyVert G pos v k hk hk5 ⟨c + 1, by omega⟩ 3,
         h3CopyVert G pos v k hk hk5 ⟨c + 1, by omega⟩ 6]
      else []
    else
      let rel := loc - 2 * B; let t := rel / 5; let sub := rel % 5
      if ht : t < k - 2 then
        (nbrs gjsDegSplitter3 ⟨sub + 3, by omega⟩).map (h3CopyVert G pos v k hk hk5 ⟨t, ht⟩)
      else []
  else []

private theorem blockAdjCand_length_le {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (v : Fin n) (loc : Nat) : (blockAdjCand G pos v loc).length ≤ 4 := by
  unfold blockAdjCand; dsimp only; split_ifs with h5 hlocB hj hloc2B hc ht
  · rw [List.length_append]
    have hph := portH3Nbrs_length_le G pos v (vSlots G pos v).length
      (vSlots_length_le G pos v) (vSlots_length_ge_5 G pos v h5) loc hj
    have hso := slotOrigNbr_length_le G pos v loc
    omega
  · exact Nat.zero_le 4
  · exact le_refl 4
  · exact Nat.zero_le 4
  · rw [List.length_map]; exact gjsDegSplitter3_deg_bounds.1 _
  · exact Nat.zero_le 4
  · exact Nat.zero_le 4

/-- Explicit ≤4 neighbor-candidate list proving `DegAtMost4 (gjsReduceDegTo4 G pos)`. -/
private def reduceAdjCand {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (w : Fin (gjsReduceDegVerts G pos)) : List (Fin (gjsReduceDegVerts G pos)) :=
  let B := reduceDegBlock G
  if hw_lt : w.val < n then
    let u : Fin n := ⟨w.val, hw_lt⟩
    if 5 ≤ deg G u then [] else (nbrs G u).map fun v => reduceDegEndPt G pos v u
  else
    let off := w.val - n; let S := 7 * B
    let vIdx := off / S; let loc := off % S
    if hv : vIdx < n then blockAdjCand G pos ⟨vIdx, hv⟩ loc else []

/-- Every `reduceAdjCand G pos w` list has length `≤ 4`. -/
private theorem reduceAdjCand_length_le {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (w : Fin (gjsReduceDegVerts G pos)) : (reduceAdjCand G pos w).length ≤ 4 := by
  unfold reduceAdjCand; dsimp only; split_ifs with h1 h2 h3
  · exact Nat.zero_le 4
  · rw [List.length_map]; unfold deg at h2; omega
  · exact blockAdjCand_length_le G pos ⟨(w.val - n) / (7 * reduceDegBlock G), h3⟩ _
  · exact Nat.zero_le 4

/-- Arithmetic decoder for block/slot indices inside `reduceSlotBase G v + off`. -/
theorem reduce_slot_decode {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (v : Fin n) (off : Nat) (hoff : off < 7 * reduceDegBlock G)
    (hw : reduceSlotBase G v + off < gjsReduceDegVerts G pos) :
    let w : Fin (gjsReduceDegVerts G pos) := ⟨reduceSlotBase G v + off, hw⟩
    ¬(w.val < n) ∧ (w.val - n) / (7 * reduceDegBlock G) = v.val ∧
      (w.val - n) % (7 * reduceDegBlock G) = off := by
  have hB : 0 < 7 * reduceDegBlock G := by unfold reduceDegBlock; omega
  have hsub : n + v.val * (7 * reduceDegBlock G) + off - n = v.val * (7 * reduceDegBlock G) + off := by
    omega
  refine ⟨by change ¬(n + v.val * (7 * reduceDegBlock G) + off < n); omega, ?_, ?_⟩
  · change (n + v.val * (7 * reduceDegBlock G) + off - n) / (7 * reduceDegBlock G) = v.val
    rw [hsub, Nat.mul_comm v.val _, Nat.mul_add_div hB, Nat.div_eq_of_lt hoff, Nat.add_zero]
  · change (n + v.val * (7 * reduceDegBlock G) + off - n) % (7 * reduceDegBlock G) = off
    rw [hsub, Nat.mul_comm v.val _, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff]

/-- Decodes `reduceAdjCand` at any valid slot `reduceSlotBase G v + off` of high-degree `v`. -/
private theorem reduceAdjCand_at_slot {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (v : Fin n) (h5 : 5 ≤ deg G v) (off : Nat) (hoff : off < 7 * reduceDegBlock G)
    (hw : reduceSlotBase G v + off < gjsReduceDegVerts G pos) :
    let k := (vSlots G pos v).length
    have hk : k ≤ reduceDegBlock G := vSlots_length_le G pos v
    have hk5 : 5 ≤ k := vSlots_length_ge_5 G pos v h5
    reduceAdjCand G pos ⟨reduceSlotBase G v + off, hw⟩ =
      if hlocB : off < reduceDegBlock G then
        if hj : off < k then portH3Nbrs G pos v k hk hk5 off hj ++ slotOrigNbr G pos v off else []
      else if hloc2B : off < 2 * reduceDegBlock G then
        let c := off - reduceDegBlock G
        if hc : c < k - 3 then
          [h3CopyVert G pos v k hk hk5 ⟨c, by omega⟩ 4,
           h3CopyVert G pos v k hk hk5 ⟨c, by omega⟩ 6,
           h3CopyVert G pos v k hk hk5 ⟨c + 1, by omega⟩ 3,
           h3CopyVert G pos v k hk hk5 ⟨c + 1, by omega⟩ 6]
        else []
      else
        let rel := off - 2 * reduceDegBlock G; let t := rel / 5; let sub := rel % 5
        if ht : t < k - 2 then
          (nbrs gjsDegSplitter3 ⟨sub + 3, by omega⟩).map (h3CopyVert G pos v k hk hk5 ⟨t, ht⟩)
        else [] := by
  have hdec := reduce_slot_decode G pos v off hoff hw
  have hstep : reduceAdjCand G pos ⟨reduceSlotBase G v + off, hw⟩ = blockAdjCand G pos v off := by
    unfold reduceAdjCand; dsimp only
    simp only [hdec.1, ↓reduceDIte, hdec.2.1, v.isLt, hdec.2.2]
  rw [hstep]; unfold blockAdjCand; dsimp only; simp only [h5, ↓reduceDIte]

private theorem h3CopyVert_val_0 {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint) (v : Fin n)
    (k : Nat) (hk : k ≤ reduceDegBlock G) (hk5 : 5 ≤ k) (t : Fin (k - 2)) :
    (h3CopyVert G pos v k hk hk5 t 0).val =
      reduceSlotBase G v + if t.val = 0 then 0 else reduceDegBlock G + (t.val - 1) := by
  unfold h3CopyVert; dsimp only; split_ifs <;> omega

private theorem h3CopyVert_val_1 {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint) (v : Fin n)
    (k : Nat) (hk : k ≤ reduceDegBlock G) (hk5 : 5 ≤ k) (t : Fin (k - 2)) :
    (h3CopyVert G pos v k hk hk5 t 1).val = reduceSlotBase G v +
      if t.val = 0 then 1 else if t.val + 1 < k - 2 then t.val + 1 else k - 2 := by
  unfold h3CopyVert; dsimp only; split_ifs <;> omega

private theorem h3CopyVert_val_2 {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint) (v : Fin n)
    (k : Nat) (hk : k ≤ reduceDegBlock G) (hk5 : 5 ≤ k) (t : Fin (k - 2)) :
    (h3CopyVert G pos v k hk hk5 t 2).val = reduceSlotBase G v +
      if t.val = 0 then reduceDegBlock G
      else if t.val + 1 < k - 2 then reduceDegBlock G + t.val else k - 1 := by
  unfold h3CopyVert; dsimp only; split_ifs <;> omega

private theorem h3CopyVert_val_ge3 {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint) (v : Fin n)
    (k : Nat) (hk : k ≤ reduceDegBlock G) (hk5 : 5 ≤ k) (t : Fin (k - 2)) {i : Fin 8}
    (hi : 3 ≤ i.val) :
    (h3CopyVert G pos v k hk hk5 t i).val =
      reduceSlotBase G v + (2 * reduceDegBlock G + 5 * t.val + (i.val - 3)) := by
  unfold h3CopyVert; dsimp only
  simp only [show i.val ≠ 0 by omega, show i.val ≠ 1 by omega, show i.val ≠ 2 by omega, ↓reduceIte]
  omega

/-- Every `H₃`-copy edge `(a, b)` around high-degree vertex `v` maps into `reduceAdjCand`. -/
private theorem h3CopyVert_mem_reduceAdjCand {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (v : Fin n) (h5 : 5 ≤ deg G v)
    (t : Fin ((vSlots G pos v).length - 2)) (a b : Fin 8) (hab : gjsDegSplitter3.adj a b = true) :
    let k := (vSlots G pos v).length
    have hk : k ≤ reduceDegBlock G := vSlots_length_le G pos v
    have hk5 : 5 ≤ k := vSlots_length_ge_5 G pos v h5
    h3CopyVert G pos v k hk hk5 t b ∈ reduceAdjCand G pos (h3CopyVert G pos v k hk hk5 t a) := by
  intro k hk hk5
  let B := reduceDegBlock G
  let f := h3CopyVert G pos v k hk hk5
  let hv := f t
  have hgo : ∀ (a' : Fin 8) (off : Nat) (hoff : off < 7 * B)
      (heq : (hv a').val = reduceSlotBase G v + off) (hw : reduceSlotBase G v + off < gjsReduceDegVerts G pos),
      (hv b ∈
        if hlocB : off < B then
          if hj : off < k then portH3Nbrs G pos v k hk hk5 off hj ++ slotOrigNbr G pos v off else []
        else if hloc2B : off < 2 * B then
          let c := off - B
          if hc : c < k - 3 then [f ⟨c, by omega⟩ 4, f ⟨c, by omega⟩ 6, f ⟨c + 1, by omega⟩ 3, f ⟨c + 1, by omega⟩ 6]
          else []
        else
          let rel := off - 2 * B; let t' := rel / 5; let sub := rel % 5
          if ht : t' < k - 2 then (nbrs gjsDegSplitter3 ⟨sub + 3, by omega⟩).map (f ⟨t', ht⟩) else []) →
      hv b ∈ reduceAdjCand G pos (hv a') := by
    intro a' off hoff heq hw hmem
    rw [show hv a' = ⟨reduceSlotBase G v + off, hw⟩ from Fin.ext heq, reduceAdjCand_at_slot G pos v h5 off hoff hw]
    exact hmem
  have hport_step : ∀ (a' : Fin 8) (off : Nat) (hk' : off < k) (heq : (hv a').val = reduceSlotBase G v + off)
      (hmem : hv b ∈ portH3Nbrs G pos v k hk hk5 off hk'), hv b ∈ reduceAdjCand G pos (hv a') := by
    intro a' off hk' heq hmem
    refine hgo a' off (by unfold B reduceDegBlock at *; omega) heq
      (by have := reduceSlotBase_add_le G pos v; unfold B reduceDegBlock at *; omega) ?_
    simp only [show off < B by omega, hk', ↓reduceDIte, List.mem_append]; exact Or.inl hmem
  have hbridge_step : ∀ (a' : Fin 8) (c : Nat) (hc : c < k - 3)
      (heq : (hv a').val = reduceSlotBase G v + (B + c))
      (hmem : hv b ∈ [f ⟨c, by omega⟩ 4, f ⟨c, by omega⟩ 6, f ⟨c + 1, by omega⟩ 3, f ⟨c + 1, by omega⟩ 6]),
      hv b ∈ reduceAdjCand G pos (hv a') := by
    intro a' c hc heq hmem
    refine hgo a' (B + c) (by omega) heq (by have := reduceSlotBase_add_le G pos v; omega) ?_
    simp only [show ¬(B + c < B) by omega, show B + c < 2 * B by omega, show B + c - B < k - 3 by omega, ↓reduceDIte]
    simpa [Nat.add_sub_cancel_left] using hmem
  have ht_lt : t.val < k - 2 := t.isLt
  have hmem2 : ∀ {α : Type} {x y z : α}, x = y ∨ x = z → x ∈ [y, z] := fun h =>
    h.elim (fun e => e ▸ List.mem_cons_self) (fun e => e ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ 3 ≤ a.val by omega) with rfl | rfl | rfl | ha3
  · have hb36 : b = 3 ∨ b = 6 := by clear hgo hport_step hbridge_step hmem2; revert b hab; decide
    by_cases ht0 : t.val = 0
    · apply hport_step 0 0 (by omega) (by dsimp only [hv]; rw [h3CopyVert_val_0]; simp only [ht0, ↓reduceIte])
      unfold portH3Nbrs; simp only [↓reduceDIte]; dsimp only [hv, f]
      rw [show t = ⟨0, by omega⟩ from Fin.ext ht0]; exact hmem2 (hb36.imp (congrArg _) (congrArg _))
    · apply hbridge_step 0 (t.val - 1) (by omega)
        (by dsimp only [hv, B]; rw [h3CopyVert_val_0]; simp only [ht0, ↓reduceIte])
      dsimp only [hv, f]; rw [show (⟨t.val - 1 + 1, by omega⟩ : Fin (k - 2)) = t from Fin.ext (by dsimp only; omega)]
      rcases hb36 with rfl | rfl
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · have hb45 : b = 4 ∨ b = 5 := by clear hgo hport_step hbridge_step hmem2; revert b hab; decide
    by_cases ht0 : t.val = 0
    · apply hport_step 1 1 (by omega) (by dsimp only [hv]; rw [h3CopyVert_val_1]; simp only [ht0, ↓reduceIte])
      unfold portH3Nbrs; simp only [show ¬(1 = 0) by decide, ↓reduceDIte]; dsimp only [hv, f]
      rw [show t = ⟨0, by omega⟩ from Fin.ext ht0]; exact hmem2 (hb45.imp (congrArg _) (congrArg _))
    · by_cases htl : t.val + 1 < k - 2
      · apply hport_step 1 (t.val + 1) (by omega)
          (by dsimp only [hv]; rw [h3CopyVert_val_1]; simp only [ht0, htl, ↓reduceIte])
        unfold portH3Nbrs; dsimp only [hv, f]
        simp only [show t.val + 1 ≠ 0 by omega, show t.val + 1 ≠ 1 by omega, show t.val + 1 ≠ k - 1 by omega,
          show t.val + 1 ≠ k - 2 by omega, ↓reduceDIte, show (⟨t.val + 1 - 1, by omega⟩ : Fin (k - 2)) = t from rfl]
        exact hmem2 (hb45.imp (congrArg _) (congrArg _))
      · apply hport_step 1 (k - 2) (by omega)
          (by dsimp only [hv]; rw [h3CopyVert_val_1]; simp only [ht0, htl, ↓reduceIte])
        unfold portH3Nbrs; dsimp only [hv, f]
        simp only [show k - 2 ≠ 0 by omega, show k - 2 ≠ 1 by omega, show k - 2 ≠ k - 1 by omega, ↓reduceDIte,
          show (⟨k - 3, by omega⟩ : Fin (k - 2)) = t from Fin.ext (by dsimp only; omega)]
        exact hmem2 (hb45.imp (congrArg _) (congrArg _))
  · have hb46 : b = 4 ∨ b = 6 := by clear hgo hport_step hbridge_step hmem2; revert b hab; decide
    by_cases ht0 : t.val = 0
    · apply hbridge_step 2 0 (by omega)
        (by dsimp only [hv, B]; rw [h3CopyVert_val_2]; simp only [ht0, ↓reduceIte, Nat.add_zero])
      dsimp only [hv]; rw [show (⟨0, by omega⟩ : Fin (k - 2)) = t from Fin.ext ht0.symm]
      rcases hb46 with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
    · by_cases htl : t.val + 1 < k - 2
      · apply hbridge_step 2 t.val (by omega)
          (by dsimp only [hv, B]; rw [h3CopyVert_val_2]; simp only [ht0, htl, ↓reduceIte])
        dsimp only [hv]; rw [show (⟨t.val, by omega⟩ : Fin (k - 2)) = t from rfl]
        rcases hb46 with rfl | rfl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ List.mem_cons_self
      · apply hport_step 2 (k - 1) (by omega)
          (by dsimp only [hv]; rw [h3CopyVert_val_2]; simp only [ht0, htl, ↓reduceIte])
        unfold portH3Nbrs; dsimp only [hv, f]
        simp only [show k - 1 ≠ 0 by omega, show k - 1 ≠ 1 by omega, ↓reduceDIte,
          show (⟨k - 3, by omega⟩ : Fin (k - 2)) = t from Fin.ext (by dsimp only; omega)]
        exact hmem2 (hb46.imp (congrArg _) (congrArg _))
  · apply hgo a (2 * B + 5 * t.val + (a.val - 3)) (by omega)
      (by dsimp only [hv, B]; exact h3CopyVert_val_ge3 G pos v k hk hk5 t ha3)
      (by have := reduceSlotBase_add_le G pos v; omega)
    have hsub : 2 * B + 5 * t.val + (a.val - 3) - 2 * B = 5 * t.val + (a.val - 3) := by omega
    have hdiv5 : (5 * t.val + (a.val - 3)) / 5 = t.val := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hmod5 : (5 * t.val + (a.val - 3)) % 5 = a.val - 3 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [show ¬(2 * B + 5 * t.val + (a.val - 3) < B) by omega,
      show ¬(2 * B + 5 * t.val + (a.val - 3) < 2 * B) by omega,
      hsub, hdiv5, ht_lt, hmod5, ↓reduceDIte, List.mem_map]
    refine ⟨b, (mem_nbrs_iff gjsDegSplitter3 _ b).mpr ?_, rfl⟩
    rw [show (⟨a.val - 3 + 3, by omega⟩ : Fin 8) = a from Fin.ext (by dsimp only; omega)]; exact hab

/-- Every edge endpoint `z` adjacent to `w` in `gjsReduceDegTo4 G pos` belongs to `reduceAdjCand`. -/
private theorem mem_reduceAdjCand_of_adj {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    {w z : Fin (gjsReduceDegVerts G pos)} (hadj : (gjsReduceDegTo4 G pos).adj w z = true) :
    z ∈ reduceAdjCand G pos w := by
  obtain ⟨_, p, hp, hdir⟩ := (graphFromEdges_adj_true _ w z).mp hadj
  rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
  have hedge : e = (w, z) ∨ e = (z, w) := hdir.elim
    (fun h => Or.inl (Prod.ext (Fin.ext h.1) (Fin.ext h.2)))
    (fun h => Or.inr (Prod.ext (Fin.ext h.1) (Fin.ext h.2)))
  unfold reduceDegEdges at he
  simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at he
  rcases he with ⟨v, hvv⟩ | ⟨oe, hoe, hpe⟩
  · by_cases h5 : 5 ≤ deg G v
    · simp only [h5, ↓reduceDIte, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hvv
      obtain ⟨t, q, hq, hqe⟩ := hvv
      have hadj_q : gjsDegSplitter3.adj q.1 q.2 = true := by
        have hlt := of_decide_eq_true (List.all_eq_true.mp (by decide :
          gjsDegSplitter3Edges.all (fun x => decide (x.1.val < x.2.val)) = true) q hq)
        exact (graphFromEdges_adj_true _ q.1 q.2).mpr
          ⟨Fin.ne_of_lt hlt, (q.1.val, q.2.val), List.mem_map.mpr ⟨q, hq, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      let k := (vSlots G pos v).length
      have hk := vSlots_length_le G pos v; have hk5 := vSlots_length_ge_5 G pos v h5
      obtain ⟨a, b, hab_adj, hwa, hzb⟩ : ∃ a b : Fin 8, gjsDegSplitter3.adj a b = true ∧
          h3CopyVert G pos v k hk hk5 t a = w ∧ h3CopyVert G pos v k hk hk5 t b = z := by
        rcases hedge with h1 | h2
        · rw [h1] at hqe; exact ⟨q.1, q.2, hadj_q, congrArg Prod.fst hqe, congrArg Prod.snd hqe⟩
        · rw [h2] at hqe
          exact ⟨q.2, q.1, gjsDegSplitter3.symm q.1 q.2 ▸ hadj_q, congrArg Prod.snd hqe, congrArg Prod.fst hqe⟩
      subst hwa hzb; exact h3CopyVert_mem_reduceAdjCand G pos v h5 t a b hab_adj
    · simp only [h5, ↓reduceDIte, List.not_mem_nil] at hvv
  · have hadj_oe : G.adj oe.1 oe.2 = true := ((mem_orderedEdges_iff G oe.1 oe.2).mp hoe).2
    obtain ⟨u, u', hadj_uu', rfl, rfl⟩ : ∃ u u' : Fin n, G.adj u u' = true ∧
        reduceDegEndPt G pos u u' = w ∧ reduceDegEndPt G pos u' u = z := by
      rcases hedge with h1 | h2
      · rw [← hpe] at h1; exact ⟨oe.1, oe.2, hadj_oe, congrArg Prod.fst h1, congrArg Prod.snd h1⟩
      · rw [← hpe] at h2
        exact ⟨oe.2, oe.1, G.symm oe.1 oe.2 ▸ hadj_oe, congrArg Prod.snd h2, congrArg Prod.fst h2⟩
    have hloc := reduceDegEndPt_loc G pos hadj_uu'
    by_cases h5 : 5 ≤ deg G u
    · obtain ⟨hw_eq, hp_lt⟩ := hloc.1 h5
      have hltB : portIdxInSlots G pos u u' < reduceDegBlock G :=
        Nat.lt_of_lt_of_le hp_lt (vSlots_length_le G pos u)
      rw [show reduceDegEndPt G pos u u' = ⟨reduceSlotBase G u + portIdxInSlots G pos u u',
          by rw [← hw_eq]; exact (reduceDegEndPt _ _ _ _).isLt⟩ from Fin.ext hw_eq,
        reduceAdjCand_at_slot G pos u h5 (portIdxInSlots G pos u u') (by unfold reduceDegBlock at *; omega) _]
      simp only [hltB, hp_lt, ↓reduceDIte, List.mem_append]; right
      unfold slotOrigNbr; dsimp only; let slots := vSlots G pos u
      change reduceDegEndPt G pos u' u ∈ match (slots[portIdxInSlots G pos u u']?).bind Prod.snd with
        | some u => if G.adj _ u then [reduceDegEndPt G pos u _] else [] | none => []
      have hspec := (portIdxInSlots_spec G pos hadj_uu').2
      cases hget : slots[portIdxInSlots G pos u u']? with
      | none => simp only [slots, hget, Option.map_none] at hspec; cases hspec
      | some p =>
        have hp2 : p.2 = some u' := by
          simp only [slots, hget, Option.map_some, Option.some.injEq] at hspec; exact hspec
        simp only [hp2, Option.bind_some, hadj_uu', ↓reduceIte, List.mem_singleton]
    · rw [show reduceDegEndPt G pos u u' = ⟨u.val, by unfold gjsReduceDegVerts; omega⟩ from Fin.ext (hloc.2 h5)]
      unfold reduceAdjCand; dsimp only; simp only [u.isLt, ↓reduceDIte, h5, ↓reduceIte, List.mem_map]
      exact ⟨u', (mem_nbrs_iff G u u').mpr hadj_uu', rfl⟩

/-- **Degree-4 Bound (`gjsReduceDegTo4_maxDeg`):** every vertex of `gjsReduceDegTo4 G pos` has
degree at most `4` (`DegAtMost4`). -/
theorem gjsReduceDegTo4_maxDeg {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint) :
    DegAtMost4 (gjsReduceDegTo4 G pos) := fun w =>
  Nat.le_trans (List.Nodup.length_le_of_subset ((List.nodup_finRange _).filter _)
    (fun _ hz => mem_reduceAdjCand_of_adj G pos ((mem_nbrs_iff _ w _).mp hz)))
    (reduceAdjCand_length_le G pos w)

/-- Lifts a proper `3`-coloring `c` of `G` across all `H₃` fan chains of `gjsReduceDegTo4 G pos`. -/
private def reduceDegColorMap {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (c : Fin n → Fin 3) (w : Fin (gjsReduceDegVerts G pos)) : Fin 3 :=
  if hw : w.val < n then c ⟨w.val, hw⟩
  else
    let off := w.val - n; let S := 7 * reduceDegBlock G
    let vIdx := off / S; let loc := off % S
    if hv : vIdx < n then
      if loc < 2 * reduceDegBlock G then c ⟨vIdx, hv⟩
      else gjsDegSplitter3Witness0Arr[(loc - 2 * reduceDegBlock G) % 5 + 3]'(by omega) + c ⟨vIdx, hv⟩
    else 0

/-- Evaluates `reduceDegColorMap` on every local `H₃` vertex `h3CopyVert`. -/
private theorem reduceDegColorMap_h3 {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (c : Fin n → Fin 3) (v : Fin n) (k : Nat) (hk : k ≤ reduceDegBlock G) (hk5 : 5 ≤ k)
    (t : Fin (k - 2)) (i : Fin 8) :
    reduceDegColorMap G pos c (h3CopyVert G pos v k hk hk5 t i) =
      gjsDegSplitter3Witness0Arr[i.val] + c v := by
  have ht_lt := t.isLt
  by_cases hi3 : i.val < 3
  · have hi012 : i = 0 ∨ i = 1 ∨ i = 2 := by
      rcases i with ⟨iv, _⟩; change iv < 3 at hi3
      rcases (show iv = 0 ∨ iv = 1 ∨ iv = 2 by omega) with rfl | rfl | rfl <;> simp
    let off :=
      if i.val = 0 then (if t.val = 0 then 0 else reduceDegBlock G + (t.val - 1))
      else if i.val = 1 then (if t.val = 0 then 1 else if t.val + 1 < k - 2 then t.val + 1 else k - 2)
      else (if t.val = 0 then reduceDegBlock G else if t.val + 1 < k - 2 then reduceDegBlock G + t.val else k - 1)
    have hoff : off < 2 * reduceDegBlock G := by dsimp only [off]; split_ifs <;> (unfold reduceDegBlock at *; omega)
    have heq : (h3CopyVert G pos v k hk hk5 t i).val = reduceSlotBase G v + off := by
      rcases hi012 with rfl | rfl | rfl <;> unfold h3CopyVert <;> dsimp only [off] <;> split_ifs <;> omega
    have hdec := reduce_slot_decode G pos v off (by unfold reduceDegBlock at *; omega)
      (heq ▸ (h3CopyVert _ _ _ _ _ _ _ _).isLt)
    rcases hw : h3CopyVert G pos v k hk hk5 t i with ⟨wv, hwv⟩
    rw [hw] at heq; dsimp only at heq; subst heq; unfold reduceDegColorMap; dsimp only
    simp only [hdec.1, ↓reduceDIte, hdec.2.1, v.isLt, hdec.2.2, hoff, ↓reduceIte, Fin.eta]
    rcases hi012 with rfl | rfl | rfl <;> exact (zero_add (c v)).symm
  · have hoff : 2 * reduceDegBlock G + 5 * t.val + (i.val - 3) < 7 * reduceDegBlock G := by omega
    have heq : (h3CopyVert G pos v k hk hk5 t i).val =
        reduceSlotBase G v + (2 * reduceDegBlock G + 5 * t.val + (i.val - 3)) :=
      h3CopyVert_val_ge3 G pos v k hk hk5 t (by omega)
    have hdec := reduce_slot_decode G pos v _ hoff (heq ▸ (h3CopyVert _ _ _ _ _ _ _ _).isLt)
    rcases hw : h3CopyVert G pos v k hk hk5 t i with ⟨wv, hwv⟩
    rw [hw] at heq; dsimp only at heq; subst heq; unfold reduceDegColorMap; dsimp only
    have hn2B : ¬(2 * reduceDegBlock G + 5 * t.val + (i.val - 3) < 2 * reduceDegBlock G) := by omega
    have hsub : 2 * reduceDegBlock G + 5 * t.val + (i.val - 3) - 2 * reduceDegBlock G =
        5 * t.val + (i.val - 3) := by omega
    have hmod : (5 * t.val + (i.val - 3)) % 5 = i.val - 3 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [hdec.1, ↓reduceDIte, hdec.2.1, v.isLt, hdec.2.2, hn2B, ↓reduceIte, hsub, hmod, Fin.eta,
      show i.val - 3 + 3 = i.val by omega]

/-- Evaluates `reduceDegColorMap` on every surviving edge endpoint `reduceDegEndPt`. -/
private theorem reduceDegColorMap_endPt {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (c : Fin n → Fin 3) {u v : Fin n} (hadj : G.adj u v = true) :
    reduceDegColorMap G pos c (reduceDegEndPt G pos u v) = c u := by
  have hloc := reduceDegEndPt_loc G pos hadj
  by_cases h5 : 5 ≤ deg G u
  · obtain ⟨hw, _⟩ := hloc.1 h5
    have hoff : portIdxInSlots G pos u v < 2 * reduceDegBlock G := by
      have := vSlots_length_le G pos u; unfold reduceDegBlock; omega
    have hdec := reduce_slot_decode G pos u _ (by omega) (hw ▸ (reduceDegEndPt _ _ _ _).isLt)
    rcases he : reduceDegEndPt G pos u v with ⟨ev, hev⟩
    rw [he] at hw; dsimp only at hw; subst hw; unfold reduceDegColorMap; dsimp only
    simp only [hdec.1, ↓reduceDIte, hdec.2.1, u.isLt, hdec.2.2, hoff, ↓reduceIte, Fin.eta]
  · have hw := hloc.2 h5
    rcases he : reduceDegEndPt G pos u v with ⟨ev, hev⟩
    rw [he] at hw; dsimp only at hw; subst hw; unfold reduceDegColorMap; dsimp only
    simp only [u.isLt, ↓reduceDIte, Fin.eta]

/-- `h3CopyVert` is injective across distinct local indices `i ≠ j` of the same `H₃` copy `t`. -/
private theorem h3CopyVert_inj {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint) (v : Fin n)
    (k : Nat) (hk : k ≤ reduceDegBlock G) (hk5 : 5 ≤ k) (t : Fin (k - 2)) {i j : Fin 8}
    (hij : i ≠ j) : h3CopyVert G pos v k hk hk5 t i ≠ h3CopyVert G pos v k hk hk5 t j := by
  intro heq
  have hveq := congrArg Fin.val heq; unfold h3CopyVert at hveq; dsimp only at hveq
  have hB : 5 ≤ reduceDegBlock G := le_trans hk5 hk; have ht := t.isLt
  split_ifs at hveq <;> exact hij (Fin.ext (by omega))

/-- **Exact `3`-Colorability Equivalence (`gjsReduceDegTo4_iff`):** `G` is `3`-colorable iff
`gjsReduceDegTo4 G pos` is `3`-colorable. -/
theorem gjsReduceDegTo4_iff {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint) :
    (∃ c : Fin n → Fin 3, IsProperKColoring G 3 c) ↔
      (∃ χ : Fin (gjsReduceDegVerts G pos) → Fin 3,
        IsProperKColoring (gjsReduceDegTo4 G pos) 3 χ) := by
  constructor
  · rintro ⟨c, hc⟩; refine ⟨reduceDegColorMap G pos c, fun w z hadj => ?_⟩
    obtain ⟨_, p, hp, hdir⟩ := (graphFromEdges_adj_true _ w z).mp hadj
    rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
    suffices hne_e : reduceDegColorMap G pos c e.1 ≠ reduceDegColorMap G pos c e.2 from hdir.elim
      (fun h => (Fin.ext h.1 : e.1 = w) ▸ (Fin.ext h.2 : e.2 = z) ▸ hne_e)
      (fun h => ((Fin.ext h.1 : e.1 = z) ▸ (Fin.ext h.2 : e.2 = w) ▸ hne_e).symm)
    unfold reduceDegEdges at he
    simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at he
    rcases he with ⟨v, hvv⟩ | ⟨oe, hoe, rfl⟩
    · by_cases h5 : 5 ≤ deg G v
      · simp only [h5, ↓reduceDIte, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hvv
        obtain ⟨t, q, hq, hqe⟩ := hvv
        have hlt := of_decide_eq_true (List.all_eq_true.mp (by decide :
          gjsDegSplitter3Edges.all (fun x => decide (x.1.val < x.2.val)) = true) q hq)
        have hne_w := gjsDegSplitter3Witness0_adj_ne q.1 q.2 ((graphFromEdges_adj_true _ q.1 q.2).mpr
          ⟨Fin.ne_of_lt hlt, (q.1.val, q.2.val), List.mem_map.mpr ⟨q, hq, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩)
        rw [← congrArg Prod.fst hqe, ← congrArg Prod.snd hqe,
          reduceDegColorMap_h3 G pos c v _ (vSlots_length_le G pos v),
          reduceDegColorMap_h3 G pos c v _ (vSlots_length_le G pos v)]
        exact fun h => hne_w (by have := congrArg (· - c v) h; rwa [add_sub_cancel_right, add_sub_cancel_right] at this)
      · simp only [h5, ↓reduceDIte, List.not_mem_nil] at hvv
    · have hadj_oe := ((mem_orderedEdges_iff G oe.1 oe.2).mp hoe).2
      rw [reduceDegColorMap_endPt G pos c hadj_oe, reduceDegColorMap_endPt G pos c (G.symm oe.1 oe.2 ▸ hadj_oe)]
      exact hc oe.1 oe.2 hadj_oe
  · rintro ⟨χ, hχ⟩
    have hslot_lt : ∀ (v : Fin n) {j : Nat}, j ≤ reduceDegBlock G →
        reduceSlotBase G v + j < gjsReduceDegVerts G pos := fun v {j} hj => by
      have := reduceSlotBase_add_le G pos v; unfold reduceDegBlock at *; omega
    let c : Fin n → Fin 3 := fun u =>
      if 5 ≤ deg G u then χ ⟨reduceSlotBase G u, hslot_lt u (Nat.zero_le _)⟩
      else χ ⟨u.val, by unfold gjsReduceDegVerts; omega⟩
    have hport_eq : ∀ (v : Fin n) (h5 : 5 ≤ deg G v) (j : Nat) (hj : j < (vSlots G pos v).length),
        χ ⟨reduceSlotBase G v + j, hslot_lt v (Nat.le_of_lt (Nat.lt_of_lt_of_le hj (vSlots_length_le G pos v)))⟩ =
          c v := by
      intro v h5; set k := (vSlots G pos v).length
      have hk : k ≤ reduceDegBlock G := vSlots_length_le G pos v
      have hk5 : 5 ≤ k := vSlots_length_ge_5 G pos v h5
      let f := h3CopyVert G pos v k hk hk5
      have hc_v : c v = χ ⟨reduceSlotBase G v + 0, hslot_lt v (Nat.zero_le _)⟩ := by
        simp only [c, h5, ↓reduceIte, Nat.add_zero]
      have hcopy : ∀ t : Fin (k - 2), χ (f t 0) = χ (f t 1) ∧ χ (f t 1) = χ (f t 2) := fun t => by
        let hv := f t
        apply gjsDegSplitter3_all_equal (fun i => χ (hv i))
        intro a b hab; apply hχ
        obtain ⟨hne_ab, p, hp, hdir⟩ := (graphFromEdges_adj_true _ a b).mp hab
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
        have hmem_e : (hv q.1, hv q.2) ∈ reduceDegEdges G pos := by
          unfold reduceDegEdges; rw [List.mem_append]; left; rw [List.mem_flatMap]
          refine ⟨v, List.mem_finRange v, ?_⟩
          simp only [h5, ↓reduceDIte, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
          exact ⟨t, q, hq, rfl⟩
        let fv := fun x => (hv x).val
        refine (graphFromEdges_adj_true _ _ _).mpr ⟨h3CopyVert_inj G pos v k hk hk5 t hne_ab, _,
          List.mem_map.mpr ⟨_, hmem_e, rfl⟩, hdir.elim
            (fun h => Or.inl ⟨congrArg fv (Fin.ext h.1), congrArg fv (Fin.ext h.2)⟩)
            (fun h => Or.inr ⟨congrArg fv (Fin.ext h.1), congrArg fv (Fin.ext h.2)⟩)⟩
      have hm_eq : ∀ t : Nat, ∀ ht : t < k - 2, χ (f ⟨t, ht⟩ 0) = c v := by
        intro t; induction t with
        | zero => intro _; rw [hc_v]
                  exact congrArg χ (Fin.ext (by dsimp only [f]; rw [h3CopyVert_val_0]; simp only [↓reduceIte]))
        | succ t ih =>
          intro ht; have ht0 : t < k - 2 := by omega
          have hstep := hcopy ⟨t, ht0⟩
          have heq_v : f ⟨t + 1, ht⟩ 0 = f ⟨t, ht0⟩ 2 := by
            apply Fin.ext; dsimp only [f]; rw [h3CopyVert_val_0, h3CopyVert_val_2]; dsimp only
            by_cases htz : t = 0 <;> simp only [Nat.succ_ne_zero, ↓reduceIte, htz, ht] <;> rfl
          rw [heq_v, ← hstep.2, ← hstep.1, ih ht0]
      intro j hj; by_cases hj0 : j = 0
      · subst hj0; exact hc_v.symm
      · have hbase_lt := hslot_lt v (Nat.le_of_lt (Nat.lt_of_lt_of_le hj hk))
        by_cases hjk : j = k - 1
        · subst hjk; have hstep := hcopy ⟨k - 3, by omega⟩
          rw [show (⟨reduceSlotBase G v + (k - 1), hbase_lt⟩ : Fin (gjsReduceDegVerts G pos)) =
              f ⟨k - 3, by omega⟩ 2 from Fin.ext (by
                dsimp only [f]; rw [h3CopyVert_val_2]; dsimp only
                simp only [show k - 3 ≠ 0 by omega, show ¬(k - 3 + 1 < k - 2) by omega, ↓reduceIte]),
            ← hstep.2, ← hstep.1, hm_eq (k - 3) (by omega)]
        · have hlt : j - 1 < k - 2 := by omega
          have hstep := hcopy ⟨j - 1, hlt⟩
          rw [show (⟨reduceSlotBase G v + j, hbase_lt⟩ : Fin (gjsReduceDegVerts G pos)) = f ⟨j - 1, hlt⟩ 1 from
              Fin.ext (by dsimp only [f]; rw [h3CopyVert_val_1]; dsimp only; split_ifs <;> omega),
            ← hstep.1, hm_eq (j - 1) hlt]
    have hc_end : ∀ {u v : Fin n} (hadj : G.adj u v = true), χ (reduceDegEndPt G pos u v) = c u := by
      intro u v hadj; have hloc := reduceDegEndPt_loc G pos hadj
      by_cases h5 : 5 ≤ deg G u
      · obtain ⟨hw, hp_lt⟩ := hloc.1 h5
        rw [show reduceDegEndPt G pos u v = ⟨reduceSlotBase G u + portIdxInSlots G pos u v,
            hslot_lt u (Nat.le_of_lt (Nat.lt_of_lt_of_le hp_lt (vSlots_length_le G pos u)))⟩ from Fin.ext hw]
        exact hport_eq u h5 _ hp_lt
      · rw [show reduceDegEndPt G pos u v = ⟨u.val, by unfold gjsReduceDegVerts; omega⟩ from Fin.ext (hloc.2 h5)]
        simp only [c, h5, ↓reduceIte]
    refine ⟨c, fun u v hadj => ?_⟩
    rw [← hc_end hadj, ← hc_end (G.symm u v ▸ hadj)]; apply hχ
    have hne_end : reduceDegEndPt G pos u v ≠ reduceDegEndPt G pos v u := by
      intro heq; have huv_ne : u ≠ v := fun h => by subst h; rw [G.irrefl] at hadj; cases hadj
      have h1 := reduceDegEndPt_loc G pos hadj; have h2 := reduceDegEndPt_loc G pos (G.symm u v ▸ hadj)
      have hv_eq := congrArg Fin.val heq
      by_cases hu5 : 5 ≤ deg G u <;> by_cases hv5 : 5 ≤ deg G v
      · obtain ⟨h1a, _⟩ := h1.1 hu5; obtain ⟨h2a, _⟩ := h2.1 hv5; rw [h1a, h2a] at hv_eq
        have hs1 := vSlots_length_le G pos u; have hs2 := vSlots_length_le G pos v
        have hmul : ∀ {x y : Nat}, x < y → (x + 1) * (7 * reduceDegBlock G) ≤ y * (7 * reduceDegBlock G) :=
          fun h => Nat.mul_le_mul_right _ h
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne huv_ne) with h | h <;>
          [have hm := hmul h; have hm := hmul h] <;>
          (rw [Nat.add_mul, Nat.one_mul] at hm; unfold reduceSlotBase reduceDegBlock at *; omega)
      · rw [(h1.1 hu5).1, h2.2 hv5] at hv_eq; unfold reduceSlotBase at hv_eq; have := v.isLt; omega
      · rw [h1.2 hu5, (h2.1 hv5).1] at hv_eq; unfold reduceSlotBase at hv_eq; have := u.isLt; omega
      · rw [h1.2 hu5, h2.2 hv5] at hv_eq; exact huv_ne (Fin.ext hv_eq)
    have hmem_oe : ∀ (x y : Fin n), x.val < y.val → G.adj x y = true →
        (reduceDegEndPt G pos x y, reduceDegEndPt G pos y x) ∈ reduceDegEdges G pos := fun x y hlt had => by
      unfold reduceDegEdges; rw [List.mem_append]; right; rw [List.mem_map]
      exact ⟨(x, y), (mem_orderedEdges_iff G x y).mpr ⟨hlt, had⟩, rfl⟩
    rcases Nat.lt_trichotomy u.val v.val with hlt | heq | hgt
    · exact (graphFromEdges_adj_true _ _ _).mpr
        ⟨hne_end, _, List.mem_map.mpr ⟨_, hmem_oe u v hlt hadj, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact False.elim (by have := Fin.ext heq; subst this; rw [G.irrefl] at hadj; cases hadj)
    · exact (graphFromEdges_adj_true _ _ _).mpr
        ⟨hne_end, _, List.mem_map.mpr ⟨_, hmem_oe v u hgt (G.symm u v ▸ hadj), rfl⟩, Or.inr ⟨rfl, rfl⟩⟩


/-! ## Section 4: Planar Straight-Line Embedding Preservation (`gjsReduceDegTo4_planar`) -/

/-! ### 4.1 Rational `L₁` Geometry, Segment Parametrization, & Ray-Overlap Separation -/

/-- Rational `L₁` norm `|p.x| + |p.y|` on `RatPoint`. -/
def ratL1 (p : RatPoint) : Rat :=
  |p.x| + |p.y|

/-- Difference vector `b - a` on `RatPoint`. -/
def ratVec (a b : RatPoint) : RatPoint :=
  ⟨b.x - a.x, b.y - a.y⟩

/-- Non-negativity of `ratL1`. -/
private theorem ratL1_nonneg (p : RatPoint) : 0 ≤ ratL1 p :=
  add_nonneg (abs_nonneg p.x) (abs_nonneg p.y)

/-- Triangle inequality for `ratL1`. -/
private theorem ratL1_add_le (a b : RatPoint) :
    ratL1 ⟨a.x + b.x, a.y + b.y⟩ ≤ ratL1 a + ratL1 b := by
  unfold ratL1; dsimp only
  linarith [abs_add_le a.x b.x, abs_add_le a.y b.y]

/-- Scaling law for `ratL1`. -/
theorem ratL1_smul (s : Rat) (p : RatPoint) :
    ratL1 ⟨s * p.x, s * p.y⟩ = |s| * ratL1 p := by
  unfold ratL1; dsimp only; rw [abs_mul, abs_mul, mul_add]

private theorem ratL1_convex_bnd (O a b : RatPoint) {s : Rat} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ratL1 (ratVec O ⟨(1 - s) * a.x + s * b.x, (1 - s) * a.y + s * b.y⟩) ≤
      (1 - s) * ratL1 (ratVec O a) + s * ratL1 (ratVec O b) := by
  have habs : ∀ u v o : Rat, |(1 - s) * u + s * v - o| ≤ (1 - s) * |u - o| + s * |v - o| := fun u v o => by
    rw [show (1 - s) * u + s * v - o = (1 - s) * (u - o) + s * (v - o) by ring]
    calc |(1 - s) * (u - o) + s * (v - o)|
        ≤ |(1 - s) * (u - o)| + |s * (v - o)| := abs_add_le _ _
      _ = (1 - s) * |u - o| + s * |v - o| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs1), abs_of_nonneg hs0]
  unfold ratL1 ratVec; dsimp only; linarith [habs a.x b.x O.x, habs a.y b.y O.y]

/-- Convex combination preserves `L₁` distance bounds from `O`. -/
theorem ratL1_convex_le (O a b : RatPoint) {s R : Rat} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ha : ratL1 (ratVec O a) ≤ R) (hb : ratL1 (ratVec O b) ≤ R) :
    ratL1 (ratVec O ⟨(1 - s) * a.x + s * b.x, (1 - s) * a.y + s * b.y⟩) ≤ R := by
  have h1 := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hs1)
  have h2 := mul_le_mul_of_nonneg_left hb hs0
  have h5 : (1 - s) * R + s * R = R := by ring
  linarith [ratL1_convex_bnd O a b hs0 hs1]

/-- Strict convex combination `L₁` bound when one endpoint is strictly `< R` (`s < 1` or `b < R`). -/
private theorem ratL1_convex_lt_of_left_lt (O a b : RatPoint) {s R : Rat}
    (hs0 : 0 ≤ s) (hs1 : s < 1) (ha : ratL1 (ratVec O a) < R) (hb : ratL1 (ratVec O b) ≤ R) :
    ratL1 (ratVec O ⟨(1 - s) * a.x + s * b.x, (1 - s) * a.y + s * b.y⟩) < R := by
  have h1 := mul_lt_mul_of_pos_left ha (sub_pos.mpr hs1)
  have h2 := mul_le_mul_of_nonneg_left hb hs0
  have h5 : (1 - s) * R + s * R = R := by ring
  linarith [ratL1_convex_bnd O a b hs0 hs1.le]

/-- If `ratOnClosedSeg a b c = true`, then `c` is a rational convex combination `(1 - t) a + t b`. -/
private theorem rat_div_mem_unit {u v : Rat}
    (h : (0 < v ∧ 0 ≤ u ∧ u ≤ v) ∨ (v < 0 ∧ v ≤ u ∧ u ≤ 0)) : 0 ≤ u / v ∧ u / v ≤ 1 := by
  rcases h with ⟨hv, hu0, huv⟩ | ⟨hv, hvu, hu0⟩
  · exact ⟨div_nonneg hu0 (le_of_lt hv), (div_le_iff₀ hv).mpr (by linarith)⟩
  · rw [← neg_div_neg_eq]
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_iff₀ (by linarith)).mpr (by linarith)⟩

private theorem rat_seg_param_axis {a b c : Rat} (hmin : min a b ≤ c) (hmax : c ≤ max a b)
    (hd : b - a ≠ 0) : let t := (c - a) / (b - a); 0 ≤ t ∧ t ≤ 1 ∧ c = (1 - t) * a + t * b := by
  intro t
  have ht := rat_div_mem_unit (u := c - a) (v := b - a) (by
    rcases lt_or_gt_of_ne hd with hlt | hgt
    · rw [min_eq_right (by linarith)] at hmin; rw [max_eq_left (by linarith)] at hmax
      exact Or.inr ⟨hlt, by linarith, by linarith⟩
    · rw [min_eq_left (by linarith)] at hmin; rw [max_eq_right (by linarith)] at hmax
      exact Or.inl ⟨hgt, by linarith, by linarith⟩)
  refine ⟨ht.1, ht.2, ?_⟩
  calc c = a + (c - a) := by ring
    _ = a + t * (b - a) := by dsimp only [t]; rw [div_mul_cancel₀ _ hd]
    _ = (1 - t) * a + t * b := by ring

/-- Expresses `ratOnClosedSeg a b c = true` as a rational convex combination parameter `t ∈ [0, 1]`. -/
theorem ratOnClosedSeg_exists_param (a b c : RatPoint)
    (hc : ratOnClosedSeg a b c = true) :
    ∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧ c.x = (1 - t) * a.x + t * b.x ∧ c.y = (1 - t) * a.y + t * b.y := by
  unfold ratOnClosedSeg at hc; simp only [decide_eq_true_eq] at hc
  rcases hc with ⟨hor, hxmin, hxmax, hymin, hymax⟩; unfold ratOrient2 at hor
  by_cases hdx : b.x - a.x = 0
  · have hxa : c.x = a.x := by
      have h1 : min a.x b.x = a.x := min_eq_left (by linarith)
      have h2 : max a.x b.x = a.x := max_eq_left (by linarith); linarith
    by_cases hdy : b.y - a.y = 0
    · have hya : c.y = a.y := by
        have h1 : min a.y b.y = a.y := min_eq_left (by linarith)
        have h2 : max a.y b.y = a.y := max_eq_left (by linarith); linarith
      refine ⟨0, le_refl 0, zero_le_one, ?_, ?_⟩ <;> linarith
    · obtain ⟨ht0, ht1, hty⟩ := rat_seg_param_axis hymin hymax hdy
      refine ⟨(c.y - a.y) / (b.y - a.y), ht0, ht1, ?_, hty⟩
      rw [show b.x = a.x by linarith]; linarith
  · obtain ⟨ht0, ht1, htx⟩ := rat_seg_param_axis hxmin hxmax hdx
    refine ⟨(c.x - a.x) / (b.x - a.x), ht0, ht1, htx, ?_⟩
    have hmul : (c.x - a.x) * (b.y - a.y) = (b.x - a.x) * (c.y - a.y) := by linarith
    have hdiv : ((c.x - a.x) / (b.x - a.x)) * (b.y - a.y) = c.y - a.y := by
      rw [div_mul_eq_mul_div, hmul, mul_div_cancel_left₀ _ hdx]
    calc c.y = a.y + (c.y - a.y) := by ring
      _ = a.y + ((c.x - a.x) / (b.x - a.x)) * (b.y - a.y) := by rw [← hdiv]
      _ = (1 - (c.x - a.x) / (b.x - a.x)) * a.y + (c.x - a.x) / (b.x - a.x) * b.y := by ring

private theorem rat_div_opp {u v : Rat} (h : (0 < u ∧ v < 0) ∨ (u < 0 ∧ 0 < v)) :
    0 ≤ u / (u - v) ∧ u / (u - v) ≤ 1 :=
  rat_div_mem_unit <| by
    rcases h with ⟨hp, hn⟩ | ⟨hn, hp⟩
    · exact Or.inl ⟨by linarith, le_of_lt hp, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith, le_of_lt hn⟩

private theorem rat_param_coord_eq {d₁ d₂ d₃ d₄ u₁ v₁ u₂ v₂ : Rat}
    (h12 : d₁ - d₂ ≠ 0) (h34 : d₃ - d₄ = -(d₁ - d₂)) (h34_ne : d₃ - d₄ ≠ 0)
    (hsum : ((d₁ - d₂) * u₁ + d₁ * (v₁ - u₁)) + ((d₃ - d₄) * u₂ + d₃ * (v₂ - u₂)) = 0) :
    (1 - d₁ / (d₁ - d₂)) * u₁ + (d₁ / (d₁ - d₂)) * v₁ =
      (1 - d₃ / (d₃ - d₄)) * u₂ + (d₃ / (d₃ - d₄)) * v₂ := by
  have h1 : (d₁ - d₂) * ((1 - d₁ / (d₁ - d₂)) * u₁ + (d₁ / (d₁ - d₂)) * v₁) =
      (d₁ - d₂) * u₁ + d₁ * (v₁ - u₁) := by
    calc (d₁ - d₂) * ((1 - d₁ / (d₁ - d₂)) * u₁ + (d₁ / (d₁ - d₂)) * v₁)
        = (d₁ - d₂) * u₁ + ((d₁ - d₂) * (d₁ / (d₁ - d₂))) * (v₁ - u₁) := by ring
      _ = (d₁ - d₂) * u₁ + d₁ * (v₁ - u₁) := by rw [mul_div_cancel₀ _ h12]
  have h2 : (d₁ - d₂) * ((1 - d₃ / (d₃ - d₄)) * u₂ + (d₃ / (d₃ - d₄)) * v₂) =
      -((d₃ - d₄) * u₂ + d₃ * (v₂ - u₂)) := by
    calc (d₁ - d₂) * ((1 - d₃ / (d₃ - d₄)) * u₂ + (d₃ / (d₃ - d₄)) * v₂)
        = -(d₃ - d₄) * ((1 - d₃ / (d₃ - d₄)) * u₂ + (d₃ / (d₃ - d₄)) * v₂) := by
          rw [← neg_eq_iff_eq_neg.mpr h34]
      _ = -((d₃ - d₄) * u₂ + ((d₃ - d₄) * (d₃ / (d₃ - d₄))) * (v₂ - u₂)) := by ring
      _ = -((d₃ - d₄) * u₂ + d₃ * (v₂ - u₂)) := by rw [mul_div_cancel₀ _ h34_ne]
  exact mul_left_cancel₀ h12 (sub_eq_zero.mp (by rw [h1, h2]; linarith))

/-- Any `ratDisjointSegsIntersect p₁ q₁ p₂ q₂ = true` yields a common convex combination point on
both segments `[p₁, q₁]` and `[p₂, q₂]`. -/
theorem ratDisjointSegsIntersect_exists_common (p₁ q₁ p₂ q₂ : RatPoint)
    (hi : ratDisjointSegsIntersect p₁ q₁ p₂ q₂ = true) :
    ∃ s t : Rat, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
      (1 - s) * p₁.x + s * q₁.x = (1 - t) * p₂.x + t * q₂.x ∧
      (1 - s) * p₁.y + s * q₁.y = (1 - t) * p₂.y + t * q₂.y := by
  unfold ratDisjointSegsIntersect at hi; dsimp only at hi
  by_cases hbox : min p₁.x q₁.x ≤ max p₂.x q₂.x ∧ min p₂.x q₂.x ≤ max p₁.x q₁.x ∧
      min p₁.y q₁.y ≤ max p₂.y q₂.y ∧ min p₂.y q₂.y ≤ max p₁.y q₁.y
  · simp only [decide_eq_true hbox, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hi
    have he0 : ∀ a b : Rat, (1 - (0 : Rat)) * a + 0 * b = a := fun a b => by ring
    have he1 : ∀ a b : Rat, (1 - (1 : Rat)) * a + 1 * b = b := fun a b => by ring
    rcases hi with (((hprop | h1) | h2) | h3) | h4
    · simp only [decide_eq_true_eq] at hprop
      set d₁ := ratOrient2 p₂ q₂ p₁; set d₂ := ratOrient2 p₂ q₂ q₁
      set d₃ := ratOrient2 p₁ q₁ p₂; set d₄ := ratOrient2 p₁ q₁ q₂
      have hdiff12 : d₁ - d₂ ≠ 0 := by rcases hprop.1 with ⟨hp, hn⟩ | ⟨hn, hp⟩ <;> linarith
      have hdiff34 : d₃ - d₄ = -(d₁ - d₂) := by unfold d₁ d₂ d₃ d₄ ratOrient2; ring
      have hdiff34_ne : d₃ - d₄ ≠ 0 := by rw [hdiff34]; exact neg_ne_zero.mpr hdiff12
      have hs := rat_div_opp hprop.1; have ht := rat_div_opp hprop.2
      refine ⟨d₁ / (d₁ - d₂), d₃ / (d₃ - d₄), hs.1, hs.2, ht.1, ht.2,
        rat_param_coord_eq hdiff12 hdiff34 hdiff34_ne (by unfold d₁ d₂ d₃ d₄ ratOrient2; ring),
        rat_param_coord_eq hdiff12 hdiff34 hdiff34_ne (by unfold d₁ d₂ d₃ d₄ ratOrient2; ring)⟩
    · obtain ⟨t, ht0, ht1, htx, hty⟩ := ratOnClosedSeg_exists_param p₂ q₂ p₁ h1
      exact ⟨0, t, le_refl 0, zero_le_one, ht0, ht1, by rw [he0, htx], by rw [he0, hty]⟩
    · obtain ⟨t, ht0, ht1, htx, hty⟩ := ratOnClosedSeg_exists_param p₂ q₂ q₁ h2
      exact ⟨1, t, zero_le_one, le_refl 1, ht0, ht1, by rw [he1, htx], by rw [he1, hty]⟩
    · obtain ⟨s, hs0, hs1, hsx, hsy⟩ := ratOnClosedSeg_exists_param p₁ q₁ p₂ h3
      exact ⟨s, 0, hs0, hs1, le_refl 0, zero_le_one, by rw [he0, hsx], by rw [he0, hsy]⟩
    · obtain ⟨s, hs0, hs1, hsx, hsy⟩ := ratOnClosedSeg_exists_param p₁ q₁ q₂ h4
      exact ⟨s, 1, hs0, hs1, zero_le_one, le_refl 1, by rw [he1, hsx], by rw [he1, hsy]⟩
  · simp only [decide_eq_false_iff_not.mpr hbox, Bool.not_false, ↓reduceIte] at hi; cases hi

/-- Any `ratSegsOverlapAtShared s a b = true` makes `a - s` a strictly positive scalar multiple of
`b - s`. -/
theorem ratSegsOverlapAtShared_pos_scale (s a b : RatPoint)
    (hov : ratSegsOverlapAtShared s a b = true) :
    ∃ l : Rat, 0 < l ∧ a.x - s.x = l * (b.x - s.x) ∧ a.y - s.y = l * (b.y - s.y) := by
  unfold ratSegsOverlapAtShared at hov
  simp only [decide_eq_true_eq] at hov
  rcases hov with ⟨hor, hdot⟩
  unfold ratOrient2 at hor
  set ax := a.x - s.x; set ay := a.y - s.y
  set bx := b.x - s.x; set by_ := b.y - s.y
  have hnorm : 0 < bx ^ 2 + by_ ^ 2 := by
    by_contra hle
    have h0 : bx ^ 2 + by_ ^ 2 ≤ 0 := not_lt.mp hle
    have hx0 : bx = 0 :=
      mul_self_eq_zero.mp (by rw [← sq]; exact le_antisymm (by linarith [sq_nonneg by_]) (sq_nonneg bx))
    have hy0 : by_ = 0 :=
      mul_self_eq_zero.mp (by rw [← sq]; exact le_antisymm (by linarith [sq_nonneg bx]) (sq_nonneg by_))
    rw [hx0, hy0] at hdot; linarith
  have hne := ne_of_gt hnorm
  refine ⟨(ax * bx + ay * by_) / (bx ^ 2 + by_ ^ 2), div_pos hdot hnorm, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff hne]
    calc ax * (bx ^ 2 + by_ ^ 2)
        = (ax * bx + ay * by_) * bx + by_ * (ax * by_ - ay * bx) := by ring
      _ = (ax * bx + ay * by_) * bx := by rw [hor]; ring
  · rw [div_mul_eq_mul_div, eq_div_iff hne]
    calc ay * (bx ^ 2 + by_ ^ 2)
        = (ax * bx + ay * by_) * by_ - bx * (ax * by_ - ay * bx) := by ring
      _ = (ax * bx + ay * by_) * by_ := by rw [hor]; ring

/-! ### 4.2 Strict CCW Ray Sorting & Compass-Quadrant Guarantees for `vSlots` -/

private theorem ccwLtGP_asym {a b : GridPoint} (h : ccwLtGP a b = true) :
    ccwLtGP b a = false := by
  unfold ccwLtGP at h ⊢
  by_cases hu : upperHalfGP a = upperHalfGP b
  · simp only [hu, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
      decide_eq_false_iff_not] at h ⊢
    have hflip : detGP b a = -detGP a b := by unfold detGP; ring
    omega
  · have h1 : (upperHalfGP a != upperHalfGP b) = true := bne_iff_ne.mpr hu
    have h2 : (upperHalfGP b != upperHalfGP a) = true := bne_iff_ne.mpr (Ne.symm hu)
    simp only [h1, h2, ↓reduceIte] at h ⊢
    cases ha : upperHalfGP a <;> cases hb : upperHalfGP b
    · exact absurd (ha.trans hb.symm) hu
    · rw [ha] at h; cases h
    · rfl
    · exact absurd (ha.trans hb.symm) hu

private theorem upperHalfGP_sign_props {p : GridPoint} (hp : p ≠ ⟨0, 0⟩) :
    (upperHalfGP p = true → 0 ≤ p.y ∧ (p.y = 0 → 0 < p.x)) ∧
    (upperHalfGP p = false → 0 ≤ -p.y ∧ (-p.y = 0 → 0 < -p.x)) := by
  constructor
  · intro h
    simp only [upperHalfGP, decide_eq_true_eq] at h
    rcases h with hy | ⟨hy0, hx0⟩
    · exact ⟨le_of_lt hy, fun h0 => absurd h0 (ne_of_gt hy)⟩
    · refine ⟨le_of_eq hy0.symm, fun _ => lt_of_le_of_ne hx0 fun h => ?_⟩
      exact hp (by rcases p with ⟨px, py⟩; exact congrArg₂ GridPoint.mk h.symm hy0)
  · intro h
    simp only [upperHalfGP, decide_eq_false_iff_not, not_or, not_and, not_lt, not_le] at h
    exact ⟨Int.neg_nonneg_of_nonpos h.1, fun h0 =>
      Int.neg_pos_of_neg (h.2 (Int.neg_eq_zero.mp h0))⟩

private theorem detGP_trans_nonneg_y {x y z : GridPoint}
    (hx : 0 ≤ x.y) (hy : 0 ≤ y.y) (hz : 0 ≤ z.y)
    (_hx0 : x.y = 0 → 0 < x.x) (hy0 : y.y = 0 → 0 < y.x) (hz0 : z.y = 0 → 0 < z.x)
    (hxy : 0 < detGP x y) (hyz : 0 < detGP y z) : 0 < detGP x z := by
  unfold detGP at hxy hyz ⊢
  have hy_pos : 0 < y.y := by
    rcases lt_or_eq_of_le hy with h | h
    · exact h
    · exfalso
      have hyx : 0 < y.x := hy0 h.symm
      rw [← h, mul_zero] at hxy
      rcases lt_or_eq_of_le hx with hx_pos | hx_eq
      · have hm : 0 < x.y * y.x := mul_pos hx_pos hyx
        linarith
      · rw [← hx_eq, zero_mul] at hxy; omega
  have hz_pos : 0 < z.y := by
    rcases lt_or_eq_of_le hz with h | h
    · exact h
    · exfalso
      have hzx : 0 < z.x := hz0 h.symm
      rw [← h, mul_zero] at hyz
      have : 0 < y.y * z.x := mul_pos hy_pos hzx
      omega
  have hid : y.y * (x.x * z.y - x.y * z.x) =
      z.y * (x.x * y.y - x.y * y.x) + x.y * (y.x * z.y - y.y * z.x) := by ring
  have hpos : 0 < z.y * (x.x * y.y - x.y * y.x) + x.y * (y.x * z.y - y.y * z.x) :=
    add_pos_of_pos_of_nonneg (mul_pos hz_pos hxy) (mul_nonneg hx (le_of_lt hyz))
  rw [← hid] at hpos
  exact pos_of_mul_pos_right hpos (le_of_lt hy_pos)

private theorem ccwLtGP_trans {a b c : GridPoint}
    (ha0 : a ≠ ⟨0, 0⟩) (hb0 : b ≠ ⟨0, 0⟩) (hc0 : c ≠ ⟨0, 0⟩)
    (hab : ccwLtGP a b = true) (hbc : ccwLtGP b c = true) :
    ccwLtGP a c = true := by
  have ha_s := upperHalfGP_sign_props ha0; have hb_s := upperHalfGP_sign_props hb0
  have hc_s := upperHalfGP_sign_props hc0; unfold ccwLtGP at hab hbc ⊢
  cases hua : upperHalfGP a <;> cases hub : upperHalfGP b <;> cases huc : upperHalfGP c
  · rw [hua, hub] at hab; rw [hub, huc] at hbc
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hab hbc ⊢
    obtain ⟨ha1, ha2⟩ := ha_s.2 hua; obtain ⟨hb1, hb2⟩ := hb_s.2 hub; obtain ⟨hc1, hc2⟩ := hc_s.2 huc
    have hneg : ∀ p q : GridPoint, detGP ⟨-p.x, -p.y⟩ ⟨-q.x, -q.y⟩ = detGP p q := fun p q => by unfold detGP; ring
    rw [← hneg a c]
    exact detGP_trans_nonneg_y ha1 hb1 hc1 ha2 hb2 hc2 (by rw [hneg]; exact hab) (by rw [hneg]; exact hbc)
  · rw [hub, huc] at hbc; cases hbc
  · rw [hua, hub] at hab; cases hab
  · rw [hua, hub] at hab; cases hab
  · rfl
  · rw [hub, huc] at hbc; cases hbc
  · rfl
  · rw [hua, hub] at hab; rw [hub, huc] at hbc
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hab hbc ⊢
    obtain ⟨ha1, ha2⟩ := ha_s.1 hua; obtain ⟨hb1, hb2⟩ := hb_s.1 hub; obtain ⟨hc1, hc2⟩ := hc_s.1 huc
    exact detGP_trans_nonneg_y ha1 hb1 hc1 ha2 hb2 hc2 hab hbc

private theorem detGP_zero_dot_pos_nonneg_y {a b : GridPoint}
    (ha : 0 ≤ a.y) (hb : 0 ≤ b.y) (ha0 : a.y = 0 → 0 < a.x) (hb0 : b.y = 0 → 0 < b.x)
    (hdet : a.x * b.y - a.y * b.x = 0) : 0 < a.x * b.x + a.y * b.y := by
  rcases lt_or_eq_of_le ha with hay | hay0
  · rcases lt_or_eq_of_le hb with hby | hby0
    · have hprod : b.y * (a.x * b.x + a.y * b.y) = a.y * (b.x ^ 2 + b.y ^ 2) := by
        rw [show b.y * (a.x * b.x + a.y * b.y) = (a.x * b.y) * b.x + a.y * b.y ^ 2 by ring,
          sub_eq_zero.mp hdet]; ring
      exact pos_of_mul_pos_right
        (hprod ▸ mul_pos hay (add_pos_of_nonneg_of_pos (sq_nonneg b.x) (sq_pos_of_pos hby))) hby.le
    · have hbx := hb0 hby0.symm; rw [← hby0, mul_zero, zero_sub, neg_eq_zero] at hdet
      have hay0' : a.y = 0 := by by_contra hne; exact absurd hdet (mul_ne_zero hne (ne_of_gt hbx))
      omega
  · have hax := ha0 hay0.symm; rw [← hay0, zero_mul, sub_zero] at hdet
    have hby0' : b.y = 0 := by by_contra hne; exact absurd hdet (mul_ne_zero (ne_of_gt hax) hne)
    rw [← hay0, hby0', mul_zero, add_zero]; exact mul_pos hax (hb0 hby0')

private theorem ccwLtGP_total_of_not_sameRay {a b : GridPoint}
    (ha0 : a ≠ ⟨0, 0⟩) (hb0 : b ≠ ⟨0, 0⟩) (hns : sameRayGP a b = false) :
    ccwLtGP a b = true ∨ ccwLtGP b a = true := by
  unfold sameRayGP at hns; simp only [decide_eq_false_iff_not, not_and, not_lt] at hns
  have ha_s := upperHalfGP_sign_props ha0
  have hb_s := upperHalfGP_sign_props hb0
  unfold ccwLtGP
  cases hua : upperHalfGP a <;> cases hub : upperHalfGP b
  · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    by_cases hdet : detGP a b = 0
    · exfalso; have hdot := hns hdet
      obtain ⟨ha1, ha2⟩ := ha_s.2 hua; obtain ⟨hb1, hb2⟩ := hb_s.2 hub
      let a' : GridPoint := ⟨-a.x, -a.y⟩; let b' : GridPoint := ⟨-b.x, -b.y⟩
      have hdet' : a'.x * b'.y - a'.y * b'.x = 0 := by unfold detGP at hdet; dsimp only [a', b']; linarith
      have hpos := detGP_zero_dot_pos_nonneg_y ha1 hb1 ha2 hb2 hdet'
      have heq : a'.x * b'.x + a'.y * b'.y = a.x * b.x + a.y * b.y := by dsimp only [a', b']; ring
      omega
    · have hflip : detGP b a = -detGP a b := by unfold detGP; ring
      omega
  · right; rfl
  · left; rfl
  · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    by_cases hdet : detGP a b = 0
    · exfalso
      have hdot := hns hdet
      obtain ⟨ha1, ha2⟩ := ha_s.1 hua
      obtain ⟨hb1, hb2⟩ := hb_s.1 hub
      unfold detGP at hdet
      have hpos := detGP_zero_dot_pos_nonneg_y ha1 hb1 ha2 hb2 hdet
      omega
    · have hflip : detGP b a = -detGP a b := by unfold detGP; ring
      omega

private theorem insertByBool_pairwise {α : Type} (lt : α → α → Bool) (P : α → Prop) (R : α → α → Prop)
    (htrans : ∀ {a b c}, P a → P b → P c → lt a b = true → lt b c = true → lt a c = true)
    (htot : ∀ {a b}, P a → P b → R a b → lt a b = true ∨ lt b a = true) :
    ∀ (x : α) (xs : List α), P x → (∀ y ∈ xs, P y) → (∀ y ∈ xs, R x y) →
      List.Pairwise (fun a b => lt a b = true) xs →
      List.Pairwise (fun a b => lt a b = true) (insertByBool lt x xs)
  | x, [], _, _, _, _ => List.pairwise_singleton _ _
  | x, y :: ys, hx, hys, hRxs, hp => by
      have hy : P y := hys y List.mem_cons_self
      have hys' : ∀ z ∈ ys, P z := fun z hz => hys z (List.mem_cons_of_mem y hz)
      have hRys : ∀ z ∈ ys, R x z := fun z hz => hRxs z (List.mem_cons_of_mem y hz)
      obtain ⟨hylt, hp_ys⟩ := List.pairwise_cons.mp hp
      unfold insertByBool
      split_ifs with hxy
      · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, hp⟩
        rcases List.mem_cons.mp hz with rfl | hzy
        · exact hxy
        · exact htrans hx hy (hys' z hzy) hxy (hylt z hzy)
      · have hyx : lt y x = true :=
          (htot hx hy (hRxs y List.mem_cons_self)).elim (fun h => absurd h hxy) id
        refine List.pairwise_cons.mpr
          ⟨fun z hz => ?_, insertByBool_pairwise lt P R htrans htot x ys hx hys' hRys hp_ys⟩
        rw [mem_insertByBool] at hz
        rcases hz with rfl | hzy
        · exact hyx
        · exact hylt z hzy

private theorem sortByBool_pairwise {α : Type} (lt : α → α → Bool) (P : α → Prop) (R : α → α → Prop)
    (htrans : ∀ {a b c}, P a → P b → P c → lt a b = true → lt b c = true → lt a c = true)
    (htot : ∀ {a b}, P a → P b → R a b → lt a b = true ∨ lt b a = true) :
    ∀ xs : List α, (∀ x ∈ xs, P x) → List.Pairwise R xs →
      List.Pairwise (fun a b => lt a b = true) (sortByBool lt xs)
  | [], _, _ => List.Pairwise.nil
  | x :: xs, hP, hR => by
      obtain ⟨hx_rel, hRxs⟩ := List.pairwise_cons.mp hR
      have hPx : P x := hP x List.mem_cons_self
      have hPxs : ∀ y ∈ xs, P y := fun y hy => hP y (List.mem_cons_of_mem x hy)
      have hPs : ∀ y ∈ sortByBool lt xs, P y := fun y hy => hPxs y ((mem_sortByBool lt y xs).mp hy)
      have hRs : ∀ y ∈ sortByBool lt xs, R x y := fun y hy => hx_rel y ((mem_sortByBool lt y xs).mp hy)
      exact insertByBool_pairwise lt P R htrans htot x (sortByBool lt xs) hPx hPs hRs
        (sortByBool_pairwise lt P R htrans htot xs hPxs hRxs)

/-- Membership and distinctness of ordered pairs produced by `allUnorderedPairs`. -/
theorem mem_allUnorderedPairs_ne {α : Type} :
    ∀ (xs : List α) (p : α × α), p ∈ allUnorderedPairs xs → xs.Nodup →
      p.1 ∈ xs ∧ p.2 ∈ xs ∧ p.1 ≠ p.2
  | [], _, hp, _ => by cases hp
  | x :: xs, p, hp, hnd => by
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
      unfold allUnorderedPairs at hp; rw [List.mem_append] at hp
      rcases hp with hm | htail
      · rw [List.mem_map] at hm; rcases hm with ⟨y, hy, rfl⟩
        exact ⟨List.mem_cons_self, List.mem_cons_of_mem x hy,
          fun h => hx (Eq.subst (motive := fun z => z ∈ xs) h.symm hy)⟩
      · obtain ⟨h1, h2, hne⟩ := mem_allUnorderedPairs_ne xs p htail hxs
        exact ⟨List.mem_cons_of_mem x h1, List.mem_cons_of_mem x h2, hne⟩

private theorem mem_allUnorderedPairs_of_ne {α : Type} :
    ∀ (xs : List α) {a b : α}, a ∈ xs → b ∈ xs → a ≠ b →
      (a, b) ∈ allUnorderedPairs xs ∨ (b, a) ∈ allUnorderedPairs xs
  | [], _, _, ha, _, _ => by cases ha
  | x :: xs, a, b, ha, hb, hab => by
      unfold allUnorderedPairs; rw [List.mem_append, List.mem_append]
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · exact False.elim (hab rfl)
      · exact Or.inl (Or.inl (List.mem_map.mpr ⟨b, hb', rfl⟩))
      · exact Or.inr (Or.inl (List.mem_map.mpr ⟨a, ha', rfl⟩))
      · rcases mem_allUnorderedPairs_of_ne xs ha' hb' hab with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)

private theorem segsOverlapAtShared_symm (s a b : GridPoint) :
    segsOverlapAtShared s a b = segsOverlapAtShared s b a := by
  unfold segsOverlapAtShared orient2
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
  constructor <;> rintro ⟨ho, hd⟩ <;> exact ⟨by linarith, by linarith⟩

private theorem disjointSegsIntersect_symm (p₁ q₁ p₂ q₂ : GridPoint) :
    disjointSegsIntersect p₁ q₁ p₂ q₂ = disjointSegsIntersect p₂ q₂ p₁ q₁ := by
  have hbox :
      (min p₁.x q₁.x ≤ max p₂.x q₂.x ∧ min p₂.x q₂.x ≤ max p₁.x q₁.x ∧
       min p₁.y q₁.y ≤ max p₂.y q₂.y ∧ min p₂.y q₂.y ≤ max p₁.y q₁.y) ↔
      (min p₂.x q₂.x ≤ max p₁.x q₁.x ∧ min p₁.x q₁.x ≤ max p₂.x q₂.x ∧
       min p₂.y q₂.y ≤ max p₁.y q₁.y ∧ min p₁.y q₁.y ≤ max p₂.y q₂.y) := by tauto
  unfold disjointSegsIntersect; dsimp only
  by_cases hb : min p₁.x q₁.x ≤ max p₂.x q₂.x ∧ min p₂.x q₂.x ≤ max p₁.x q₁.x ∧
      min p₁.y q₁.y ≤ max p₂.y q₂.y ∧ min p₂.y q₂.y ≤ max p₁.y q₁.y
  · simp only [decide_eq_true hb, decide_eq_true (hbox.mp hb), Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, decide_eq_true_eq]
    constructor <;> rintro ((((hp | h1) | h2) | h3) | h4)
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hp.2, hp.1⟩)))
    · exact Or.inl (Or.inr h1)
    · exact Or.inr h2
    · exact Or.inl (Or.inl (Or.inl (Or.inr h3)))
    · exact Or.inl (Or.inl (Or.inr h4))
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hp.2, hp.1⟩)))
    · exact Or.inl (Or.inr h1)
    · exact Or.inr h2
    · exact Or.inl (Or.inl (Or.inl (Or.inr h3)))
    · exact Or.inl (Or.inl (Or.inr h4))
  · have hb2 : ¬(min p₂.x q₂.x ≤ max p₁.x q₁.x ∧ min p₁.x q₁.x ≤ max p₂.x q₂.x ∧
        min p₂.y q₂.y ≤ max p₁.y q₁.y ∧ min p₁.y q₁.y ≤ max p₂.y q₂.y) := fun h2 => hb (hbox.mpr h2)
    simp only [decide_eq_false_iff_not.mpr hb, decide_eq_false_iff_not.mpr hb2, Bool.not_false, ↓reduceIte]

/-- Two distinct edges of a `crossingCount G pos = 0` graph satisfy `edgesIntersect pos e₁ e₂ = false`. -/
theorem edgesIntersect_false_of_crossingZero {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (hzero : crossingCount G pos = 0) {e₁ e₂ : Fin n × Fin n}
    (he₁ : e₁ ∈ orderedEdges G) (he₂ : e₂ ∈ orderedEdges G) (hne : e₁ ≠ e₂) :
    edgesIntersect pos e₁ e₂ = false := by
  have hord1 : e₁.1.val < e₁.2.val := ((mem_orderedEdges_iff G e₁.1 e₁.2).mp he₁).1
  have hord2 : e₂.1.val < e₂.2.val := ((mem_orderedEdges_iff G e₂.1 e₂.2).mp he₂).1
  unfold crossingCount at hzero; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at hzero
  rcases mem_allUnorderedPairs_of_ne (orderedEdges G) he₁ he₂ hne with h12 | h21
  · exact Bool.eq_false_iff.mpr (hzero (e₁, e₂) h12)
  · have hf := Bool.eq_false_iff.mpr (hzero (e₂, e₁) h21)
    have hsym : edgesIntersect pos e₁ e₂ = edgesIntersect pos e₂ e₁ := by
      rcases e₁ with ⟨a₁, b₁⟩; rcases e₂ with ⟨a₂, b₂⟩; dsimp only at hord1 hord2
      unfold edgesIntersect; simp only [beq_iff_eq]
      by_cases h11 : a₁ = a₂
      · subst h11; simp only [↓reduceIte]; rw [segsOverlapAtShared_symm]
      · by_cases h12' : a₁ = b₂
        · have h21_ne : a₂ ≠ b₁ := fun h => by
            have := congrArg Fin.val h12'; have := congrArg Fin.val h; omega
          have hb2a2 : b₂ ≠ a₂ := (Fin.ne_of_lt hord2).symm
          subst h12'; simp only [hb2a2, hb2a2.symm, h21_ne, ↓reduceIte]; rw [segsOverlapAtShared_symm]
        · by_cases h21' : b₁ = a₂
          · have h22_ne : a₂ ≠ a₁ := fun h => h11 h.symm
            subst h21'; simp only [h11, h12', h22_ne, ↓reduceIte]; rw [segsOverlapAtShared_symm]
          · by_cases h22 : b₁ = b₂
            · subst h22
              simp only [h11, h12', h21', show ¬(a₂ = a₁) from fun h => h11 h.symm,
                show ¬(b₁ = a₁) from fun h => h12' h.symm,
                show ¬(a₂ = b₁) from fun h => h21' h.symm, ↓reduceIte]
              rw [segsOverlapAtShared_symm]
            · simp only [h11, h12', h21', h22, show ¬(a₂ = a₁) from fun h => h11 h.symm,
                show ¬(b₂ = a₁) from fun h => h12' h.symm, show ¬(a₂ = b₁) from fun h => h21' h.symm,
                show ¬(b₂ = b₁) from fun h => h22 h.symm, ↓reduceIte]
              exact disjointSegsIntersect_symm _ _ _ _
    rwa [hsym]

private theorem vSlots_distinct_nbrs_not_sameRay {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (hzero : crossingCount G pos = 0) {v u₁ u₂ : Fin n}
    (h1 : G.adj v u₁ = true) (h2 : G.adj v u₂ = true) (hne : u₁ ≠ u₂) :
    sameRayGP (vecGP (pos v) (pos u₁)) (vecGP (pos v) (pos u₂)) = false := by
  have hne_self : ∀ {x : Fin n}, G.adj v x = true → v ≠ x := fun hx h => by subst h; rw [G.irrefl] at hx; cases hx
  have hv1 := hne_self h1; have hv2 := hne_self h2
  let mkE : Fin n → Fin n × Fin n := fun x => if v.val < x.val then (v, x) else (x, v)
  have he_mem : ∀ (x : Fin n), G.adj v x = true → v ≠ x → mkE x ∈ orderedEdges G := fun x hx hvx => by
    dsimp only [mkE]; split_ifs with hlt
    · exact (mem_orderedEdges_iff G v x).mpr ⟨hlt, hx⟩
    · exact (mem_orderedEdges_iff G x v).mpr ⟨by have := Fin.val_ne_of_ne hvx; omega, G.symm v x ▸ hx⟩
  have hene : mkE u₁ ≠ mkE u₂ := fun heq => by
    dsimp only [mkE] at heq; split_ifs at heq
    · exact hne (congrArg Prod.snd heq)
    · exact hv1 (congrArg Prod.snd heq).symm
    · exact hv1 (congrArg Prod.fst heq).symm
    · exact hne (congrArg Prod.fst heq)
  have hf := edgesIntersect_false_of_crossingZero G pos hzero (he_mem u₁ h1 hv1) (he_mem u₂ h2 hv2) hene
  have hs : segsOverlapAtShared (pos v) (pos u₁) (pos u₂) = false := by
    dsimp only [mkE] at hf
    by_cases hlt1 : v.val < u₁.val <;> by_cases hlt2 : v.val < u₂.val <;>
      simp only [hlt1, hlt2, ↓reduceIte] at hf <;> unfold edgesIntersect at hf <;>
      simp only [beq_iff_eq] at hf <;> split_ifs at hf <;>
      first | exact hf | rwa [segsOverlapAtShared_symm] at hf |
        exact absurd ‹_› hv1 | exact absurd ‹_› hv1.symm |
        exact absurd ‹_› hv2 | exact absurd ‹_› hv2.symm | exact absurd ‹_› hne
  unfold segsOverlapAtShared orient2 at hs; unfold sameRayGP detGP vecGP
  simpa [decide_eq_false_iff_not] using hs

private theorem sameRayGP_symm (a b : GridPoint) : sameRayGP a b = sameRayGP b a := by
  unfold sameRayGP detGP; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private theorem gridPoint_norm_pos {p : GridPoint} (hp : p ≠ ⟨0, 0⟩) : 0 < p.x ^ 2 + p.y ^ 2 := by
  by_contra hle; rcases p with ⟨x, y⟩; have h0 : x ^ 2 + y ^ 2 ≤ 0 := not_lt.mp hle
  exact hp (congrArg₂ GridPoint.mk
    (mul_self_eq_zero.mp (by rw [← sq]; exact le_antisymm (by linarith [sq_nonneg y]) (sq_nonneg x)))
    (mul_self_eq_zero.mp (by rw [← sq]; exact le_antisymm (by linarith [sq_nonneg x]) (sq_nonneg y))))

private theorem sameRayGP_trans_axes {a b ax : GridPoint} (hax : ax ≠ ⟨0, 0⟩)
    (ha : sameRayGP a ax = true) (hb : sameRayGP b ax = true) : sameRayGP a b = true := by
  unfold sameRayGP detGP at ha hb ⊢; simp only [decide_eq_true_eq] at ha hb ⊢
  have hnorm : 0 < ax.x ^ 2 + ax.y ^ 2 := gridPoint_norm_pos hax
  have hdet : (ax.x ^ 2 + ax.y ^ 2) * (a.x * b.y - a.y * b.x) = 0 := by
    rw [show (ax.x ^ 2 + ax.y ^ 2) * (a.x * b.y - a.y * b.x) =
      (a.x * ax.y - a.y * ax.x) * (b.x * ax.x + b.y * ax.y) -
      (b.x * ax.y - b.y * ax.x) * (a.x * ax.x + a.y * ax.y) by ring, ha.1, hb.1]; ring
  have hdot : 0 < (ax.x ^ 2 + ax.y ^ 2) * (a.x * b.x + a.y * b.y) := by
    rw [show (ax.x ^ 2 + ax.y ^ 2) * (a.x * b.x + a.y * b.y) =
      (a.x * ax.x + a.y * ax.y) * (b.x * ax.x + b.y * ax.y) +
      (a.x * ax.y - a.y * ax.x) * (b.x * ax.y - b.y * ax.x) by ring, ha.1, hb.1, zero_mul, add_zero]
    exact mul_pos ha.2 hb.2
  exact ⟨(Int.mul_eq_zero.mp hdet).resolve_left (ne_of_gt hnorm), pos_of_mul_pos_right hdot (le_of_lt hnorm)⟩

private theorem vSlots_pairwise_nonzero {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (hval : ValidDrawing G pos) (hzero : crossingCount G pos = 0) (v : Fin n) :
    (∀ s ∈ vSlots G pos v, s.1 ≠ ⟨0, 0⟩) ∧
      List.Pairwise (fun a b => ccwLtGP a.1 b.1 = true) (vSlots G pos v) ∧
      (∀ ax : GridPoint, ax ∈ [⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩] →
        ∃ s ∈ vSlots G pos v, sameRayGP s.1 ax = true) := by
  let nbrSlots := (nbrs G v).map fun u => (vecGP (pos v) (pos u), some u)
  let axes : List GridPoint := [⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩]
  let axSlots : List (GridPoint × Option (Fin n)) :=
    (axes.filter fun ax => !nbrSlots.any fun s => sameRayGP s.1 ax).map fun ax => (ax, none)
  have hax_nz : ∀ ax ∈ axes, ax ≠ ⟨0, 0⟩ := fun ax hmem => by
    simp only [axes, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> decide
  have hnbr_nz : ∀ s ∈ nbrSlots, s.1 ≠ ⟨0, 0⟩ := fun s hs => by
    rw [List.mem_map] at hs; rcases hs with ⟨u, hu, rfl⟩
    have hadj := (mem_nbrs_iff G v u).mp hu
    intro h0; apply hval.1 v u (fun h => by subst h; rw [G.irrefl] at hadj; cases hadj)
    have hx := congrArg GridPoint.x h0; have hy := congrArg GridPoint.y h0
    unfold vecGP at hx hy; rcases hpv : pos v with ⟨vx, vy⟩; rcases hpu : pos u with ⟨ux, uy⟩
    rw [hpv, hpu] at hx hy; simp only at hx hy; exact congrArg₂ GridPoint.mk (by omega) (by omega)
  have hall_nz : ∀ s ∈ nbrSlots ++ axSlots, s.1 ≠ ⟨0, 0⟩ := fun s hs => by
    rcases List.mem_append.mp hs with hs | hs
    · exact hnbr_nz s hs
    · rw [List.mem_map] at hs; rcases hs with ⟨ax, hax, rfl⟩; exact hax_nz ax (List.mem_filter.mp hax).1
  have hnbr_pw : List.Pairwise (fun a b => sameRayGP a.1 b.1 = false) nbrSlots := by
    rw [List.pairwise_map]
    exact ((List.nodup_finRange n).filter (G.adj v)).imp_of_mem fun {a b} ha hb hab =>
      vSlots_distinct_nbrs_not_sameRay G pos hzero ((mem_nbrs_iff G v a).mp ha) ((mem_nbrs_iff G v b).mp hb) hab
  have hax_pw : List.Pairwise (fun a b => sameRayGP a.1 b.1 = false) axSlots :=
    List.Pairwise.map _ (fun {a b} h => h) (List.Pairwise.filter _ (by decide :
      List.Pairwise (fun a b : GridPoint => sameRayGP a b = false) axes))
  have hpw_raw : List.Pairwise (fun a b => sameRayGP a.1 b.1 = false) (nbrSlots ++ axSlots) := by
    rw [List.pairwise_append]; refine ⟨hnbr_pw, hax_pw, fun a ha b hb => ?_⟩
    rw [List.mem_map] at hb; rcases hb with ⟨ax, hax, rfl⟩
    have hflt := (List.mem_filter.mp hax).2
    simp only [Bool.not_eq_true', List.any_eq_false, Bool.not_eq_true] at hflt; exact hflt a ha
  have hsorted : List.Pairwise (fun a b => ccwLtGP a.1 b.1 = true) (vSlots G pos v) := by
    unfold vSlots
    exact sortByBool_pairwise (fun a b => ccwLtGP a.1 b.1) (fun s => s.1 ≠ ⟨0, 0⟩)
      (fun a b => sameRayGP a.1 b.1 = false) (fun {a b c} ha hb hc h1 h2 => @ccwLtGP_trans a.1 b.1 c.1 ha hb hc h1 h2)
      (fun {a b} ha hb hr => ccwLtGP_total_of_not_sameRay ha hb hr) (nbrSlots ++ axSlots) hall_nz hpw_raw
  refine ⟨fun s hs => hall_nz s ((mem_sortByBool _ s _).mp hs), hsorted, fun ax hax => ?_⟩
  by_cases hany : nbrSlots.any (fun s => sameRayGP s.1 ax) = true
  · rw [List.any_eq_true] at hany; rcases hany with ⟨s, hs, hray⟩
    exact ⟨s, (mem_sortByBool _ s _).mpr (List.mem_append.mpr (Or.inl hs)), hray⟩
  · have hmem_ax : (ax, none) ∈ axSlots := by
      rw [List.mem_map]; refine ⟨ax, List.mem_filter.mpr ⟨hax, ?_⟩, rfl⟩
      simp only [Bool.not_eq_true', Bool.eq_false_iff]; exact hany
    refine ⟨(ax, none), (mem_sortByBool _ (ax, none) _).mpr (List.mem_append.mpr (Or.inr hmem_ax)), ?_⟩
    unfold sameRayGP detGP; simp only [decide_eq_true_eq]
    exact ⟨by ring, by rw [← sq, ← sq]; exact gridPoint_norm_pos (hax_nz ax hax)⟩

private theorem sameRayGP_axis_iff_e (v : GridPoint) : sameRayGP v ⟨1, 0⟩ = true ↔ v.y = 0 ∧ 0 < v.x := by
  unfold sameRayGP detGP; simp only [decide_eq_true_eq]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩
private theorem sameRayGP_axis_iff_n (v : GridPoint) : sameRayGP v ⟨0, 1⟩ = true ↔ v.x = 0 ∧ 0 < v.y := by
  unfold sameRayGP detGP; simp only [decide_eq_true_eq]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩
private theorem sameRayGP_axis_iff_w (v : GridPoint) : sameRayGP v ⟨-1, 0⟩ = true ↔ v.y = 0 ∧ v.x < 0 := by
  unfold sameRayGP detGP; simp only [decide_eq_true_eq]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩
private theorem sameRayGP_axis_iff_s (v : GridPoint) : sameRayGP v ⟨0, -1⟩ = true ↔ v.x = 0 ∧ v.y < 0 := by
  unfold sameRayGP detGP; simp only [decide_eq_true_eq]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩

private theorem upperHalfGP_of_sameRay {a ax : GridPoint} (hax : ax ≠ ⟨0, 0⟩)
    (h : sameRayGP a ax = true) : upperHalfGP a = upperHalfGP ax := by
  unfold sameRayGP detGP at h; simp only [decide_eq_true_eq] at h
  have hn : 0 < ax.x ^ 2 + ax.y ^ 2 := gridPoint_norm_pos hax; have hd : 0 < a.x * ax.x + a.y * ax.y := h.2
  have hpy : (ax.x ^ 2 + ax.y ^ 2) * a.y = (a.x * ax.x + a.y * ax.y) * ax.y := by
    rw [show (ax.x ^ 2 + ax.y ^ 2) * a.y = (a.x * ax.x + a.y * ax.y) * ax.y -
      ax.x * (a.x * ax.y - a.y * ax.x) by ring, h.1]; ring
  have hpx : (ax.x ^ 2 + ax.y ^ 2) * a.x = (a.x * ax.x + a.y * ax.y) * ax.x := by
    rw [show (ax.x ^ 2 + ax.y ^ 2) * a.x = (a.x * ax.x + a.y * ax.y) * ax.x +
      ax.y * (a.x * ax.y - a.y * ax.x) by ring, h.1]; ring
  have iff_of : ∀ u v : Int, (ax.x ^ 2 + ax.y ^ 2) * u = (a.x * ax.x + a.y * ax.y) * v →
      (0 < u ↔ 0 < v) ∧ (0 ≤ u ↔ 0 ≤ v) ∧ (u = 0 ↔ v = 0) := fun u v heq =>
    ⟨⟨fun h => pos_of_mul_pos_right (heq ▸ mul_pos hn h) hd.le,
      fun h => pos_of_mul_pos_right (heq.symm ▸ mul_pos hd h) hn.le⟩,
     ⟨fun h => nonneg_of_mul_nonneg_right (heq ▸ mul_nonneg hn.le h) hd,
      fun h => nonneg_of_mul_nonneg_right (heq.symm ▸ mul_nonneg hd.le h) hn⟩,
     ⟨fun h => (Int.mul_eq_zero.mp (by rw [← heq, h, mul_zero])).resolve_left (ne_of_gt hd),
      fun h => (Int.mul_eq_zero.mp (by rw [heq, h, mul_zero])).resolve_left (ne_of_gt hn)⟩⟩
  have hy := iff_of a.y ax.y hpy; have hx := iff_of a.x ax.x hpx
  unfold upperHalfGP; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, hy.1, hy.2.2, hx.2.1]

private theorem det_pos_iff_of_pos_mul_eq {n d u v : Int} (hn : 0 < n) (hd : 0 < d)
    (heq : n * u = d * v) : 0 < u ↔ 0 < v :=
  ⟨fun h => pos_of_mul_pos_right (heq ▸ mul_pos hn h) hd.le,
   fun h => pos_of_mul_pos_right (heq.symm ▸ mul_pos hd h) hn.le⟩

private theorem ccwLtGP_sameRay_left {a ax b : GridPoint} (hax : ax ≠ ⟨0, 0⟩)
    (h : sameRayGP a ax = true) : ccwLtGP a b = ccwLtGP ax b := by
  have hua := upperHalfGP_of_sameRay hax h
  unfold sameRayGP detGP at h; simp only [decide_eq_true_eq] at h
  have hnorm : 0 < ax.x ^ 2 + ax.y ^ 2 := gridPoint_norm_pos hax
  unfold ccwLtGP; rw [hua]; split_ifs
  · rfl
  · apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; unfold detGP
    have hid : (ax.x ^ 2 + ax.y ^ 2) * (a.x * b.y - a.y * b.x) =
        (a.x * ax.x + a.y * ax.y) * (ax.x * b.y - ax.y * b.x) := by
      calc (ax.x ^ 2 + ax.y ^ 2) * (a.x * b.y - a.y * b.x)
          = (a.x * ax.x + a.y * ax.y) * (ax.x * b.y - ax.y * b.x) +
            (b.x * ax.x + b.y * ax.y) * (a.x * ax.y - a.y * ax.x) := by ring
        _ = (a.x * ax.x + a.y * ax.y) * (ax.x * b.y - ax.y * b.x) := by rw [h.1]; ring
    exact det_pos_iff_of_pos_mul_eq hnorm h.2 hid

private theorem ccwLtGP_sameRay_right {a b bx : GridPoint} (hbx : bx ≠ ⟨0, 0⟩)
    (h : sameRayGP b bx = true) : ccwLtGP a b = ccwLtGP a bx := by
  have hua := upperHalfGP_of_sameRay hbx h
  unfold sameRayGP detGP at h; simp only [decide_eq_true_eq] at h
  have hnorm : 0 < bx.x ^ 2 + bx.y ^ 2 := gridPoint_norm_pos hbx
  unfold ccwLtGP; rw [hua]; split_ifs
  · rfl
  · apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; unfold detGP
    have hid : (bx.x ^ 2 + bx.y ^ 2) * (a.x * b.y - a.y * b.x) =
        (b.x * bx.x + b.y * bx.y) * (a.x * bx.y - a.y * bx.x) := by
      calc (bx.x ^ 2 + bx.y ^ 2) * (a.x * b.y - a.y * b.x)
          = (b.x * bx.x + b.y * bx.y) * (a.x * bx.y - a.y * bx.x) -
            (a.x * bx.x + a.y * bx.y) * (b.x * bx.y - b.y * bx.x) := by ring
        _ = (b.x * bx.x + b.y * bx.y) * (a.x * bx.y - a.y * bx.x) := by rw [h.1]; ring
    exact det_pos_iff_of_pos_mul_eq hnorm h.2 hid

/-- Unit `L₁` rational direction vector `d / (|d.x| + |d.y|)` for `d ≠ (0, 0)`. -/
def unitL1 (d : GridPoint) : RatPoint :=
  ⟨(d.x : Rat) / (l1NormGP d : Rat), (d.y : Rat) / (l1NormGP d : Rat)⟩

/-- `2D` cross product `a.x * b.y - a.y * b.x` of rational direction vectors. -/
def ratDet (a b : RatPoint) : Rat :=
  a.x * b.y - a.y * b.x

/-- Positivity of `l1NormGP d` for nonzero `d`. -/
theorem l1NormGP_pos {d : GridPoint} (hd : d ≠ ⟨0, 0⟩) : 0 < l1NormGP d := by
  rcases d with ⟨x, y⟩; unfold l1NormGP; dsimp only
  by_contra hle; exact hd (congrArg₂ GridPoint.mk (by omega) (by omega))

private theorem coe_abs_eq_natAbs (z : Int) : |(z : Rat)| = ((z.natAbs : Nat) : Rat) := by
  set k := z.natAbs
  rcases Int.natAbs_eq z with h | h
  · have hk : z = (k : Int) := h
    have hz : (z : Rat) = (k : Rat) := by rw [hk]; push_cast; rfl
    rw [hz, abs_of_nonneg (Nat.cast_nonneg k)]
  · have hk : z = -(k : Int) := h
    have hz : (z : Rat) = -(k : Rat) := by rw [hk]; push_cast; rfl
    rw [hz, abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]

private theorem ratL1_unitL1 {d : GridPoint} (hd : d ≠ ⟨0, 0⟩) : ratL1 (unitL1 d) = 1 := by
  have hp : (0 : Rat) < (l1NormGP d : Rat) := by exact_mod_cast l1NormGP_pos hd
  have hsum : |(d.x : Rat)| + |(d.y : Rat)| = (l1NormGP d : Rat) := by
    rw [coe_abs_eq_natAbs, coe_abs_eq_natAbs]; unfold l1NormGP; push_cast; rfl
  have habs_div : ∀ a : Rat, |a / (l1NormGP d : Rat)| = |a| / (l1NormGP d : Rat) := fun a => by
    rw [div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.mpr hp), ← div_eq_mul_inv]
  unfold ratL1 unitL1; dsimp only
  rw [habs_div, habs_div, ← add_div, hsum, div_self (ne_of_gt hp)]

private theorem unitL1_abs_le_one {d : GridPoint} (hd : d ≠ ⟨0, 0⟩) :
    |(unitL1 d).x| ≤ 1 ∧ |(unitL1 d).y| ≤ 1 := by
  have h1 := ratL1_unitL1 hd; unfold ratL1 at h1
  have hnx : 0 ≤ |(unitL1 d).x| := abs_nonneg _
  have hny : 0 ≤ |(unitL1 d).y| := abs_nonneg _
  exact ⟨by linarith, by linarith⟩

private theorem ratDet_unitL1 (a b : GridPoint) :
    ratDet (unitL1 a) (unitL1 b) = (detGP a b : Rat) / ((l1NormGP a : Rat) * (l1NormGP b : Rat)) := by
  unfold ratDet unitL1 detGP; push_cast; ring

private theorem ratDet_unitL1_pos {a b : GridPoint} (ha : a ≠ ⟨0, 0⟩) (hb : b ≠ ⟨0, 0⟩)
    (hdet : 0 < detGP a b) : 0 < ratDet (unitL1 a) (unitL1 b) := by
  rw [ratDet_unitL1]
  have ha' : (0 : Rat) < l1NormGP a := by exact_mod_cast l1NormGP_pos ha
  have hb' : (0 : Rat) < l1NormGP b := by exact_mod_cast l1NormGP_pos hb
  have hd' : (0 : Rat) < detGP a b := by exact_mod_cast hdet
  exact div_pos hd' (mul_pos ha' hb')

/-- Predicate stating that two grid vectors lie in the same closed quadrant (`Q1..Q4`). -/
private def SameQuadGP (a b : GridPoint) : Prop :=
  (0 ≤ a.x ∧ 0 ≤ a.y ∧ 0 ≤ b.x ∧ 0 ≤ b.y) ∨
  (a.x ≤ 0 ∧ 0 ≤ a.y ∧ b.x ≤ 0 ∧ 0 ≤ b.y) ∨
  (a.x ≤ 0 ∧ a.y ≤ 0 ∧ b.x ≤ 0 ∧ b.y ≤ 0) ∨
  (0 ≤ a.x ∧ a.y ≤ 0 ∧ 0 ≤ b.x ∧ b.y ≤ 0)

private theorem ccw_adjacent_quadrant {a b : GridPoint} (ha : a ≠ ⟨0, 0⟩) (_hb : b ≠ ⟨0, 0⟩)
    (hab : ccwLtGP a b = true)
    (hax_n : ¬(ccwLtGP a ⟨0, 1⟩ = true ∧ ccwLtGP ⟨0, 1⟩ b = true))
    (hax_w : ¬(ccwLtGP a ⟨-1, 0⟩ = true ∧ ccwLtGP ⟨-1, 0⟩ b = true))
    (hax_s : ¬(ccwLtGP a ⟨0, -1⟩ = true ∧ ccwLtGP ⟨0, -1⟩ b = true)) :
    0 < detGP a b ∧ SameQuadGP a b := by
  unfold ccwLtGP at hab hax_n hax_w hax_s
  cases hua : upperHalfGP a <;> cases hub : upperHalfGP b
  · simp only [hua, hub, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hab
    have hns : upperHalfGP (⟨0, -1⟩ : GridPoint) = false := by decide
    simp only [hua, hub, hns, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
      not_and, not_lt] at hax_s
    simp only [upperHalfGP, decide_eq_false_iff_not, not_or, not_and, not_lt, not_le] at hua hub
    unfold detGP at hab hax_s ⊢; dsimp only at hax_s
    refine ⟨hab, ?_⟩
    by_cases h1 : 0 < a.x * (-1) - a.y * 0
    · have hbx_le : b.x ≤ 0 := by have := hax_s h1; omega
      have hax_le : a.x ≤ 0 := by
        by_contra hgt; have hax_p : 0 < a.x := by omega
        rcases lt_or_eq_of_le hua.1 with han | ha0
        · rcases lt_or_eq_of_le hub.1 with hbn | hb0
          · have := mul_pos hax_p (Int.neg_pos_of_neg hbn)
            have := mul_nonneg_of_nonpos_of_nonpos hua.1 hbx_le; linarith
          · have hbxn : b.x < 0 := hub.2 hb0
            have := Int.mul_pos_of_neg_of_neg han hbxn; rw [hb0, mul_zero, zero_sub] at hab; linarith
        · have := hua.2 ha0; omega
      exact Or.inr (Or.inr (Or.inl ⟨hax_le, hua.1, hbx_le, hub.1⟩))
    · have hax_nn : 0 ≤ a.x := by omega
      have hbx_nn : 0 ≤ b.x := by
        by_contra hlt; have hbx_n : b.x < 0 := by omega
        rcases lt_or_eq_of_le hub.1 with hbn | hb0
        · rcases lt_or_eq_of_le hua.1 with han | ha0
          · have := mul_nonneg hax_nn (Int.neg_nonneg_of_nonpos hub.1)
            have := Int.mul_pos_of_neg_of_neg han hbx_n; linarith
          · have haxn : a.x < 0 := hua.2 ha0; omega
        · have hbxn := hub.2 hb0; rw [hb0, mul_zero, zero_sub] at hab
          have han : a.y < 0 := by rcases lt_or_eq_of_le hua.1 with h | h; exact h; have := hua.2 h; omega
          have := Int.mul_pos_of_neg_of_neg han hbx_n; linarith
      exact Or.inr (Or.inr (Or.inr ⟨hax_nn, hua.1, hbx_nn, hub.1⟩))
  · simp only [hua, hub] at hab; cases hab
  · have hnn : upperHalfGP (⟨0, 1⟩ : GridPoint) = true := by decide
    have hnw : upperHalfGP (⟨-1, 0⟩ : GridPoint) = false := by decide
    simp only [hua, hub, hnn, bne_self_eq_false, Bool.false_eq_true, Bool.true_bne, Bool.not_false,
      ↓reduceIte, not_and, decide_eq_true_eq, not_true_eq_false, imp_false, not_lt] at hax_n
    simp only [hua, hub, hnw, bne_self_eq_false, Bool.false_eq_true, Bool.true_bne, Bool.not_false,
      ↓reduceIte, not_and, decide_eq_true_eq, true_implies, not_lt] at hax_w
    simp only [upperHalfGP, decide_eq_true_eq] at hua
    simp only [upperHalfGP, decide_eq_false_iff_not, not_or, not_and, not_lt, not_le] at hub
    unfold detGP at hax_n hax_w ⊢; dsimp only at hax_n hax_w
    have hax_le : a.x ≤ 0 := by omega
    have hay_pos : 0 < a.y := by
      rcases hua with h | ⟨ha0, hax⟩
      · exact h
      · exfalso; have hax0 : a.x = 0 := by omega
        exact ha (by rcases a with ⟨ax, ay⟩; exact congrArg₂ GridPoint.mk hax0 ha0)
    have hby0 : b.y = 0 := by omega
    have hbx_neg : b.x < 0 := hub.2 hby0
    rw [hby0, mul_zero, zero_sub]
    exact ⟨Int.neg_pos_of_neg (Int.mul_neg_of_pos_of_neg hay_pos hbx_neg),
      Or.inr (Or.inl ⟨hax_le, le_of_lt hay_pos, le_of_lt hbx_neg, le_of_eq hby0.symm⟩)⟩
  · simp only [hua, hub, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hab
    have hns : upperHalfGP (⟨0, 1⟩ : GridPoint) = true := by decide
    simp only [hua, hub, hns, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
      not_and, not_lt] at hax_n
    simp only [upperHalfGP, decide_eq_true_eq] at hua hub
    unfold detGP at hab hax_n ⊢; dsimp only at hax_n
    have hay_nn : 0 ≤ a.y := by rcases hua with h | ⟨h0, _⟩ <;> omega
    have hby_nn : 0 ≤ b.y := by rcases hub with h | ⟨h0, _⟩ <;> omega
    refine ⟨hab, ?_⟩
    by_cases h1 : 0 < a.x
    · exact Or.inl ⟨by omega, hay_nn, by omega, hby_nn⟩
    · have hax_le : a.x ≤ 0 := by omega
      have hbx_le : b.x ≤ 0 := by
        by_contra hgt; have hbx_p : 0 < b.x := by omega
        rcases hua with ha_pos | ⟨ha0, _⟩
        · have := mul_nonneg (Int.neg_nonneg_of_nonpos hax_le) hby_nn
          have := mul_pos ha_pos hbx_p
          rw [show a.x * b.y - a.y * b.x = -((-a.x) * b.y + a.y * b.x) by ring] at hab; linarith
        · have hax0 : a.x = 0 := by omega
          exact ha (by rcases a with ⟨ax, ay⟩; exact congrArg₂ GridPoint.mk hax0 ha0)
      exact Or.inr (Or.inl ⟨hax_le, hay_nn, hbx_le, hby_nn⟩)

private def SameQuadRat (u v : RatPoint) : Prop :=
  (0 ≤ u.x ∧ 0 ≤ u.y ∧ 0 ≤ v.x ∧ 0 ≤ v.y) ∨
  (u.x ≤ 0 ∧ 0 ≤ u.y ∧ v.x ≤ 0 ∧ 0 ≤ v.y) ∨
  (u.x ≤ 0 ∧ u.y ≤ 0 ∧ v.x ≤ 0 ∧ v.y ≤ 0) ∨
  (0 ≤ u.x ∧ u.y ≤ 0 ∧ 0 ≤ v.x ∧ v.y ≤ 0)

private theorem sameQuadGP_unitL1 {a b : GridPoint} (ha : a ≠ ⟨0, 0⟩) (hb : b ≠ ⟨0, 0⟩)
    (hq : SameQuadGP a b) : SameQuadRat (unitL1 a) (unitL1 b) := by
  have ha' : (0 : Rat) < l1NormGP a := by exact_mod_cast l1NormGP_pos ha
  have hb' : (0 : Rat) < l1NormGP b := by exact_mod_cast l1NormGP_pos hb
  unfold unitL1 SameQuadRat; dsimp only
  rcases hq with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨div_nonneg (by exact_mod_cast h1) ha'.le, div_nonneg (by exact_mod_cast h2) ha'.le,
      div_nonneg (by exact_mod_cast h3) hb'.le, div_nonneg (by exact_mod_cast h4) hb'.le⟩
  · exact Or.inr (Or.inl ⟨div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h1) ha'.le,
      div_nonneg (by exact_mod_cast h2) ha'.le,
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h3) hb'.le,
      div_nonneg (by exact_mod_cast h4) hb'.le⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h1) ha'.le,
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h2) ha'.le,
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h3) hb'.le,
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h4) hb'.le⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨div_nonneg (by exact_mod_cast h1) ha'.le,
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h2) ha'.le,
      div_nonneg (by exact_mod_cast h3) hb'.le,
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h4) hb'.le⟩))

private theorem quad_l1_q1 {ux uy vx vy : Rat}
    (hu : ux + uy = 1) (hv : vx + vy = 1) (hdet : 0 ≤ ux * vy - uy * vx) :
    |ux - vx| + |uy - vy| = 2 * (ux * vy - uy * vx) := by
  have hd : ux * vy - uy * vx = ux - vx := by
    have h1 : uy = 1 - ux := by linarith
    have h2 : vy = 1 - vx := by linarith
    rw [h1, h2]; ring
  have hxy : ux - vx = vy - uy := by linarith
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith

private theorem quad_l1_diff_eq_two_det {u v : RatPoint} (hu : ratL1 u = 1) (hv : ratL1 v = 1)
    (hdet : 0 ≤ ratDet u v) (hq : SameQuadRat u v) :
    |u.x - v.x| + |u.y - v.y| = 2 * ratDet u v := by
  unfold ratL1 at hu hv; unfold ratDet at hdet ⊢
  rcases hq with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · rw [abs_of_nonneg h1, abs_of_nonneg h2] at hu
    rw [abs_of_nonneg h3, abs_of_nonneg h4] at hv
    exact quad_l1_q1 hu hv hdet
  · rw [abs_of_nonpos h1, abs_of_nonneg h2] at hu
    rw [abs_of_nonpos h3, abs_of_nonneg h4] at hv
    have h := quad_l1_q1 (ux := u.y) (uy := -u.x) (vx := v.y) (vy := -v.x)
      (by linarith) (by linarith) (by linarith)
    rw [show u.y - v.y = -(v.y - u.y) by ring, abs_neg,
      show -u.x - -v.x = -(u.x - v.x) by ring, abs_neg] at h
    rw [abs_sub_comm v.y u.y] at h; linarith
  · rw [abs_of_nonpos h1, abs_of_nonpos h2] at hu
    rw [abs_of_nonpos h3, abs_of_nonpos h4] at hv
    have h := quad_l1_q1 (ux := -u.x) (uy := -u.y) (vx := -v.x) (vy := -v.y)
      (by linarith) (by linarith) (by linarith)
    rw [show -u.x - -v.x = -(u.x - v.x) by ring, abs_neg,
      show -u.y - -v.y = -(u.y - v.y) by ring, abs_neg] at h
    linarith
  · rw [abs_of_nonneg h1, abs_of_nonpos h2] at hu
    rw [abs_of_nonneg h3, abs_of_nonpos h4] at hv
    have h := quad_l1_q1 (ux := -u.y) (uy := u.x) (vx := -v.y) (vy := v.x)
      (by linarith) (by linarith) (by linarith)
    rw [show -u.y - -v.y = -(u.y - v.y) by ring, abs_neg] at h
    linarith

private theorem vSlots_first_east {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (hval : ValidDrawing G pos) (hzero : crossingCount G pos = 0) (v : Fin n) :
    let slots := vSlots G pos v
    1 ≤ slots.length ∧
      (∀ hk : 0 < slots.length, slots[0].1.y = 0 ∧ 0 < slots[0].1.x) ∧
      (∀ (j : Nat) (hj : j < slots.length), 0 < j → ¬(slots[j].1.y = 0 ∧ 0 < slots[j].1.x)) := by
  intro slots
  obtain ⟨hnz, hpw, haxes⟩ := vSlots_pairwise_nonzero G pos hval hzero v
  obtain ⟨s₀, hs₀, hray₀⟩ := haxes ⟨1, 0⟩ List.mem_cons_self
  have h1 : 1 ≤ slots.length := List.length_pos_of_mem hs₀
  obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hs₀
  have hp_ea : slots[p].1.y = 0 ∧ 0 < slots[p].1.x := (sameRayGP_axis_iff_e _).mp hray₀
  have hp0 : p = 0 := by
    by_contra hpz
    have hlt : ccwLtGP slots[0].1 slots[p].1 = true :=
      List.pairwise_iff_getElem.mp hpw 0 p (by omega) hp (by omega)
    rw [ccwLtGP_sameRay_right (by decide) hray₀] at hlt
    have hua : upperHalfGP (⟨1, 0⟩ : GridPoint) = true := by decide
    have ha0 := hnz slots[0] (List.getElem_mem _)
    unfold ccwLtGP at hlt; rw [hua] at hlt
    cases h0 : upperHalfGP slots[0].1
    · simp only [h0, Bool.false_bne] at hlt; cases hlt
    · simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hlt
      simp only [upperHalfGP, decide_eq_true_eq] at h0
      unfold detGP at hlt; dsimp only at hlt
      rcases h0 with hy | ⟨hy0, hx0⟩ <;> omega
  subst hp0
  refine ⟨h1, fun _ => hp_ea, fun j hj hj0 ⟨hy, hx⟩ => ?_⟩
  have hlt : ccwLtGP slots[0].1 slots[j].1 = true :=
    List.pairwise_iff_getElem.mp hpw 0 j (by omega) hj hj0
  have he1 : sameRayGP slots[0].1 ⟨1, 0⟩ = true := (sameRayGP_axis_iff_e _).mpr hp_ea
  have he2 : sameRayGP slots[j].1 ⟨1, 0⟩ = true := (sameRayGP_axis_iff_e _).mpr ⟨hy, hx⟩
  rw [ccwLtGP_sameRay_left (by decide) he1, ccwLtGP_sameRay_right (by decide) he2] at hlt
  revert hlt; decide

private theorem vSlots_consec_quadrant {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (hval : ValidDrawing G pos) (hzero : crossingCount G pos = 0) (v : Fin n)
    (j : Nat) (hj : j + 1 < (vSlots G pos v).length) :
    let slots := vSlots G pos v
    0 < detGP slots[j].1 slots[j + 1].1 ∧ SameQuadGP slots[j].1 slots[j + 1].1 := by
  intro slots
  obtain ⟨hnz, hpw, haxes⟩ := vSlots_pairwise_nonzero G pos hval hzero v
  have ha0 := hnz slots[j] (List.getElem_mem (by omega))
  have hb0 := hnz slots[j + 1] (List.getElem_mem hj)
  have hab : ccwLtGP slots[j].1 slots[j + 1].1 = true :=
    List.pairwise_iff_getElem.mp hpw j (j + 1) (by omega) hj (by omega)
  have hno_ax : ∀ ax : GridPoint, ax ∈ [⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩] → ax ≠ ⟨0, 0⟩ →
      ¬(ccwLtGP slots[j].1 ax = true ∧ ccwLtGP ax slots[j + 1].1 = true) := by
    intro ax hmem hax_nz ⟨h1, h2⟩
    obtain ⟨s, hs, hray⟩ := haxes ax hmem
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hs
    by_cases hpj : p ≤ j
    · rcases Nat.eq_or_lt_of_le hpj with rfl | hlt
      · rw [ccwLtGP_sameRay_left hax_nz hray] at h1
        have := ccwLtGP_asym h1; rw [h1] at this; cases this
      · have hlt_p := List.pairwise_iff_getElem.mp hpw p j hp (by omega) hlt
        rw [ccwLtGP_sameRay_left hax_nz hray] at hlt_p
        have := ccwLtGP_asym hlt_p; rw [h1] at this; cases this
    · have hpj1 : j + 1 ≤ p := by omega
      rcases Nat.eq_or_lt_of_le hpj1 with hp_eq | hlt
      · have hray' : sameRayGP slots[j + 1].1 ax = true := by simpa only [hp_eq] using hray
        rw [ccwLtGP_sameRay_right hax_nz hray'] at h2
        have := ccwLtGP_asym h2; rw [h2] at this; cases this
      · have hlt_p := List.pairwise_iff_getElem.mp hpw (j + 1) p hj hp hlt
        rw [ccwLtGP_sameRay_right hax_nz hray] at hlt_p
        have := ccwLtGP_asym hlt_p; rw [h2] at this; cases this
  exact ccw_adjacent_quadrant ha0 hb0 hab
    (hno_ax ⟨0, 1⟩ (by simp) (by decide)) (hno_ax ⟨-1, 0⟩ (by simp) (by decide))
    (hno_ax ⟨0, -1⟩ (by simp) (by decide))

private theorem three_quad_det_nonneg (a b c : GridPoint)
    (hb0 : b ≠ ⟨0, 0⟩) (hab : 0 < detGP a b) (hbc : 0 < detGP b c)
    (hac : ccwLtGP a c = true) (hb_ne : ¬(b.y = 0 ∧ 0 < b.x))
    (hq1 : SameQuadGP a b) (hq2 : SameQuadGP b c) :
    0 ≤ detGP a c := by
  have mk_gp_ne : ∀ p : GridPoint, p.x = 0 → p.y = 0 → p ≠ ⟨0, 0⟩ → False := fun p hx hy hp =>
    hp (by rcases p with ⟨px, py⟩; exact congrArg₂ GridPoint.mk hx hy)
  have hsame : upperHalfGP a = upperHalfGP c → 0 ≤ a.x * c.y - a.y * c.x := fun hcc => by
    unfold ccwLtGP at hac
    simp only [hcc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hac
    unfold detGP at hac; omega
  unfold SameQuadGP at hq1 hq2; unfold detGP at hab hbc ⊢
  rcases hq1 with ⟨a1, a2, b1, b2⟩ | ⟨a1, a2, b1, b2⟩ | ⟨a1, a2, b1, b2⟩ | ⟨a1, a2, b1, b2⟩ <;>
    rcases hq2 with ⟨b1', b2', c1, c2⟩ | ⟨b1', b2', c1, c2⟩ | ⟨b1', b2', c1, c2⟩ | ⟨b1', b2', c1, c2⟩
  · refine hsame ?_
    have ha_t : upperHalfGP a = true := by
      unfold upperHalfGP; simp only [decide_eq_true_eq]
      exact if hay : 0 < a.y then Or.inl hay else Or.inr ⟨by omega, a1⟩
    have hc_t : upperHalfGP c = true := by
      unfold upperHalfGP; simp only [decide_eq_true_eq]
      exact if hcy : 0 < c.y then Or.inl hcy else Or.inr ⟨by omega, c1⟩
    exact ha_t.trans hc_t.symm
  · rw [show a.x * c.y - a.y * c.x = a.x * c.y + a.y * (-c.x) by ring]
    exact add_nonneg (mul_nonneg a1 c2) (mul_nonneg a2 (Int.neg_nonneg_of_nonpos c1))
  · exact False.elim (mk_gp_ne b (by omega) (by omega) hb0)
  · exact False.elim (hb_ne ⟨by omega, by by_contra hle; exact mk_gp_ne b (by omega) (by omega) hb0⟩)
  · exfalso; have hbx0 : b.x = 0 := by omega
    rw [hbx0, mul_zero] at hab; have := mul_nonneg_of_nonpos_of_nonpos a1 (Int.neg_nonpos_of_nonneg b2); linarith
  · by_cases hcc : upperHalfGP a = upperHalfGP c
    · exact hsame hcc
    · have ha_t : upperHalfGP a = true := by
        unfold upperHalfGP; simp only [decide_eq_true_eq]
        by_cases hay : 0 < a.y
        · exact Or.inl hay
        · exfalso; have hay0 : a.y = 0 := by omega
          rw [hay0, zero_mul] at hab; have := mul_nonneg_of_nonpos_of_nonpos a1 (Int.neg_nonpos_of_nonneg b2); linarith
      have hc_f : upperHalfGP c = false := by
        cases h : upperHalfGP c; rfl; exact absurd (ha_t.trans h.symm) hcc
      simp only [upperHalfGP, decide_eq_false_iff_not, not_or, not_and, not_lt, not_le] at hc_f
      have hcy0 : c.y = 0 := by omega
      rw [hcy0, mul_zero, zero_sub, show -(a.y * c.x) = a.y * (-c.x) by ring]
      exact mul_nonneg a2 (Int.neg_nonneg_of_nonpos (le_of_lt (hc_f.2 hcy0)))
  · rw [show a.x * c.y - a.y * c.x = a.x * c.y + a.y * (-c.x) by ring]
    exact add_nonneg (mul_nonneg_of_nonpos_of_nonpos a1 c2) (mul_nonneg a2 (Int.neg_nonneg_of_nonpos c1))
  · exact False.elim (mk_gp_ne b (by omega) (by omega) hb0)
  · exact False.elim (mk_gp_ne b (by omega) (by omega) hb0)
  · exfalso; have hby0 : b.y = 0 := by omega
    rw [hby0, mul_zero] at hab; have := mul_nonneg_of_nonpos_of_nonpos a2 b1; linarith
  · by_cases hcc : upperHalfGP a = upperHalfGP c
    · exact hsame hcc
    · have hc_f : upperHalfGP c = false := by
        unfold upperHalfGP; simp only [decide_eq_false_iff_not, not_or, not_and, not_lt, not_le]
        refine ⟨c2, fun hcy0 => ?_⟩
        by_contra hcx; have hcx0 : c.x = 0 := by omega
        rw [hcx0, hcy0, mul_zero, mul_zero, sub_zero] at hbc; omega
      have ha_t : upperHalfGP a = true := by
        cases h : upperHalfGP a; exact absurd (h.trans hc_f.symm) hcc; rfl
      simp only [upperHalfGP, decide_eq_true_eq] at ha_t
      have hay0 : a.y = 0 := by omega
      have haxn : a.x < 0 := by
        by_contra hle; have hax0 : a.x = 0 := by omega
        rw [hay0, hax0, zero_mul, zero_mul, sub_zero] at hab; omega
      rw [hay0, zero_mul, sub_zero]
      exact mul_nonneg_of_nonpos_of_nonpos (le_of_lt haxn) c2
  · rw [show a.x * c.y - a.y * c.x = a.x * c.y + (-a.y) * c.x by ring]
    exact add_nonneg (mul_nonneg_of_nonpos_of_nonpos a1 c2) (mul_nonneg (Int.neg_nonneg_of_nonpos a2) c1)
  · exact False.elim (hb_ne ⟨by omega, by by_contra hle; exact mk_gp_ne b (by omega) (by omega) hb0⟩)
  · exact False.elim (mk_gp_ne b (by omega) (by omega) hb0)
  · exfalso; have hbx0 : b.x = 0 := by omega
    rw [hbx0, mul_zero] at hab; have := mul_nonneg a1 (Int.neg_nonneg_of_nonpos b2); linarith
  · by_cases hcy0 : c.y = 0
    · rw [hcy0, mul_zero, zero_sub, show -(a.y * c.x) = (-a.y) * c.x by ring]
      exact mul_nonneg (Int.neg_nonneg_of_nonpos a2) c1
    · have hc_f : upperHalfGP c = false := by
        unfold upperHalfGP; simp only [decide_eq_false_iff_not, not_or, not_and, not_lt, not_le]
        exact ⟨c2, fun h0 => absurd h0 hcy0⟩
      by_cases hay0 : a.y = 0
      · rw [hay0, zero_mul] at hab; have := mul_nonneg a1 (Int.neg_nonneg_of_nonpos b2); linarith
      · refine hsame ?_
        have ha_f : upperHalfGP a = false := by
          unfold upperHalfGP; simp only [decide_eq_false_iff_not, not_or, not_and, not_lt, not_le]
          exact ⟨a2, fun h0 => absurd h0 hay0⟩
        exact ha_f.trans hc_f.symm

private theorem vSlots_three_det_nonneg {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (hval : ValidDrawing G pos) (hzero : crossingCount G pos = 0) (v : Fin n)
    (j : Nat) (hj : j + 2 < (vSlots G pos v).length) :
    let slots := vSlots G pos v
    0 ≤ detGP slots[j].1 slots[j + 2].1 := by
  intro slots
  obtain ⟨hnz, hpw, _⟩ := vSlots_pairwise_nonzero G pos hval hzero v
  obtain ⟨hab, hq1⟩ := vSlots_consec_quadrant G pos hval hzero v j (by omega)
  obtain ⟨hbc, hq2⟩ := vSlots_consec_quadrant G pos hval hzero v (j + 1) hj
  have hb0 := hnz slots[j + 1] (List.getElem_mem (by omega))
  have hfe := (vSlots_first_east G pos hval hzero v).2.2 (j + 1) (by omega) (by omega)
  have hlt02 : ccwLtGP slots[j].1 slots[j + 2].1 = true :=
    List.pairwise_iff_getElem.mp hpw j (j + 2) (by omega) hj (by omega)
  exact three_quad_det_nonneg slots[j].1 slots[j + 1].1 slots[j + 2].1
    hb0 hab hbc hlt02 hfe hq1 hq2

/-! ### 4.3 Rational Disk Placement (`reducePosR`) & Planar Embedding Proof -/

/-- Strict upper bound `M ≥ 1` exceeding `|(pos v).x|` and `|(pos v).y|` for all `v : Fin n`. -/
def maxAbsPos {n : Nat} (pos : Fin n → GridPoint) : Nat :=
  1 + (List.finRange n).foldl
    (fun acc v => max acc (max (pos v).x.natAbs (pos v).y.natAbs)) 0

/-- Converts an integer grid coordinate to a rational `RatPoint`. -/
def gpToRat (p : GridPoint) : RatPoint :=
  ⟨(p.x : Rat), (p.y : Rat)⟩

private theorem maxAbsPos_ge_one {n : Nat} (pos : Fin n → GridPoint) : 1 ≤ maxAbsPos pos := by
  unfold maxAbsPos; omega

/-- Strict bound `|x|, |y| < maxAbsPos pos` on every integer vertex coordinate. -/
theorem natAbs_lt_maxAbsPos {n : Nat} (pos : Fin n → GridPoint) (v : Fin n) :
    (pos v).x.natAbs < maxAbsPos pos ∧ (pos v).y.natAbs < maxAbsPos pos := by
  have hfold : ∀ (xs : List (Fin n)) (init : Nat),
      init ≤ xs.foldl (fun acc w => max acc (max (pos w).x.natAbs (pos w).y.natAbs)) init ∧
      (v ∈ xs → max (pos v).x.natAbs (pos v).y.natAbs ≤
        xs.foldl (fun acc w => max acc (max (pos w).x.natAbs (pos w).y.natAbs)) init) := by
    intro xs
    induction xs with
    | nil => intro init; exact ⟨Nat.le_refl _, fun h => by cases h⟩
    | cons y ys ih =>
        intro init
        have ih1 := ih (max init (max (pos y).x.natAbs (pos y).y.natAbs))
        refine ⟨Nat.le_trans (Nat.le_max_left _ _) ih1.1, fun hv => ?_⟩
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact Nat.le_trans (Nat.le_max_right _ _) ih1.1
        · exact ih1.2 hv'
  unfold maxAbsPos
  have hmem := (hfold (List.finRange n) 0).2 (List.mem_finRange v)
  have h1 := Nat.le_trans (Nat.le_max_left _ _) hmem
  have h2 := Nat.le_trans (Nat.le_max_right _ _) hmem
  omega

/-- Rational bound `|(pos v).x| < M` and `|(pos v).y| < M` for `M = maxAbsPos pos`. -/
theorem rat_coord_lt_maxAbsPos {n : Nat} (pos : Fin n → GridPoint) (v : Fin n) :
    |((pos v).x : Rat)| < (maxAbsPos pos : Rat) ∧
      |((pos v).y : Rat)| < (maxAbsPos pos : Rat) := by
  obtain ⟨hx, hy⟩ := natAbs_lt_maxAbsPos pos v
  rw [coe_abs_eq_natAbs, coe_abs_eq_natAbs]
  exact ⟨by exact_mod_cast hx, by exact_mod_cast hy⟩

/-- Minimum `L₁` separation `≥ 1` between any two distinct grid vertices. -/
theorem ratL1_distinct_vertices {n : Nat} (pos : Fin n → GridPoint)
    (hinj : ∀ u v, u ≠ v → pos u ≠ pos v) {u v : Fin n} (hne : u ≠ v) :
    (1 : Rat) ≤ ratL1 (ratVec (gpToRat (pos u)) (gpToRat (pos v))) := by
  have hne' := hinj u v hne
  have h1 : 1 ≤ ((pos v).x - (pos u).x).natAbs + ((pos v).y - (pos u).y).natAbs := by
    by_contra hlt
    apply hne'
    rcases hp1 : pos u with ⟨ux, uy⟩; rcases hp2 : pos v with ⟨vx, vy⟩
    rw [hp1, hp2] at hlt
    simp only at hlt
    exact congrArg₂ GridPoint.mk (by omega) (by omega)
  unfold ratL1 ratVec gpToRat; dsimp only
  have hcoe : |((pos v).x : Rat) - ((pos u).x : Rat)| +
      |((pos v).y : Rat) - ((pos u).y : Rat)| =
      ((((pos v).x - (pos u).x).natAbs + ((pos v).y - (pos u).y).natAbs : Nat) : Rat) := by
    have hs1 : ((pos v).x : Rat) - ((pos u).x : Rat) = (((pos v).x - (pos u).x : Int) : Rat) := by
      push_cast; rfl
    have hs2 : ((pos v).y : Rat) - ((pos u).y : Rat) = (((pos v).y - (pos u).y : Int) : Rat) := by
      push_cast; rfl
    rw [hs1, hs2, coe_abs_eq_natAbs, coe_abs_eq_natAbs]; push_cast; rfl
  rw [hcoe]; exact_mod_cast h1

/-- Disk radius `R := 1 / (32 * M)` around each high-degree vertex (`M = maxAbsPos pos`). -/
def reduceRadR {n : Nat} (pos : Fin n → GridPoint) : Rat :=
  1 / (32 * (maxAbsPos pos : Rat))

/-- Inner hub bridge radius `ρ := 1 / (128 * M) = R / 4`. -/
def reduceHubR {n : Nat} (pos : Fin n → GridPoint) : Rat :=
  1 / (128 * (maxAbsPos pos : Rat))

/-- Exact positivity and scaling bounds relating `reduceHubR`, `reduceRadR`, and `maxAbsPos`. -/
theorem reduceRadR_bounds {n : Nat} (pos : Fin n → GridPoint) :
    0 < reduceHubR pos ∧ 0 < reduceRadR pos ∧
      reduceHubR pos = reduceRadR pos / 4 ∧
      reduceRadR pos ≤ 1 / 32 ∧
      (maxAbsPos pos : Rat) * reduceRadR pos = 1 / 32 := by
  have hm1 : (1 : Rat) ≤ (maxAbsPos pos : Rat) := by exact_mod_cast maxAbsPos_ge_one pos
  have hm_ne : (maxAbsPos pos : Rat) ≠ 0 := by linarith
  have hm_pos : (0 : Rat) < (maxAbsPos pos : Rat) := by linarith
  unfold reduceHubR reduceRadR
  refine ⟨div_pos zero_lt_one (mul_pos (by norm_num) hm_pos),
    div_pos zero_lt_one (mul_pos (by norm_num) hm_pos), ?_, ?_, ?_⟩
  · rw [div_div]; congr 1; ring
  · rw [div_le_iff₀ (mul_pos (by norm_num) hm_pos)]; linarith
  · rw [mul_div_assoc', mul_one, mul_comm (32 : Rat), ← div_div, div_self hm_ne]

/-- Rational position of port `j` around vertex `v` (`O_v + R * unitL1(slots[j])`). -/
def portPosR {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint) (v : Fin n) (j : Nat) :
    RatPoint :=
  let slots := vSlots G pos v
  if hj : j < slots.length then
    let u := unitL1 slots[j].1
    let O := gpToRat (pos v)
    let R := reduceRadR pos
    ⟨O.x + R * u.x, O.y + R * u.y⟩
  else gpToRat (pos v)

/-- Rational position of bridge hub `M_c` (`0 ≤ c < k - 3`) between ports `c + 1` and `c + 2`. -/
def hubPosR {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint) (v : Fin n) (c : Nat) :
    RatPoint :=
  let slots := vSlots G pos v
  if hc : c + 2 < slots.length then
    let u₁ := unitL1 slots[c + 1].1
    let u₂ := unitL1 slots[c + 2].1
    let O := gpToRat (pos v)
    let ρ := reduceHubR pos
    ⟨O.x + ρ * ((u₁.x + u₂.x) / 2), O.y + ρ * ((u₁.y + u₂.y) / 2)⟩
  else gpToRat (pos v)

/-- Triangle corners `(P₀, P₁, P₂)` for copy `t` (`0 ≤ t < k - 2`) of `H₃` around vertex `v`. -/
def h3CopyTri {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint) (v : Fin n)
    (k : Nat) (t : Nat) : RatPoint × RatPoint × RatPoint :=
  let P₀ := if t = 0 then portPosR G pos v 0 else hubPosR G pos v (t - 1)
  let P₁ := if t = 0 then portPosR G pos v 1
    else if t + 1 < k - 2 then portPosR G pos v (t + 1)
    else portPosR G pos v (k - 2)
  let P₂ := if t = 0 then hubPosR G pos v 0
    else if t + 1 < k - 2 then hubPosR G pos v t
    else portPosR G pos v (k - 1)
  (P₀, P₁, P₂)

/-- Rational straight-line placement of all vertices in `gjsReduceDegTo4 G pos`. Unused padding
vertices receive distinct coordinates `(M + 10 + w.val, 0)` far outside the drawing box. -/
def reducePosR {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (w : Fin (gjsReduceDegVerts G pos)) : RatPoint :=
  let B := reduceDegBlock G
  if hw : w.val < n then
    let u : Fin n := ⟨w.val, hw⟩
    if 5 ≤ deg G u then ⟨(maxAbsPos pos + 10 + w.val : Rat), 0⟩
    else gpToRat (pos u)
  else
    let off := w.val - n; let S := 7 * B
    let vIdx := off / S; let loc := off % S
    if hv : vIdx < n then
      let v : Fin n := ⟨vIdx, hv⟩
      let k := (vSlots G pos v).length
      if 5 ≤ deg G v then
        if loc < k then portPosR G pos v loc
        else if B ≤ loc ∧ loc < B + (k - 3) then hubPosR G pos v (loc - B)
        else if 2 * B ≤ loc ∧ loc < 2 * B + 5 * (k - 2) then
          let t := (loc - 2 * B) / 5
          let i := (loc - 2 * B) % 5 + 3
          let tri := h3CopyTri G pos v k t
          if hi : i < 8 then h3AffinePos tri.1 tri.2.1 tri.2.2 ⟨i, hi⟩
          else ⟨(maxAbsPos pos + 10 + w.val : Rat), 0⟩
        else ⟨(maxAbsPos pos + 10 + w.val : Rat), 0⟩
      else ⟨(maxAbsPos pos + 10 + w.val : Rat), 0⟩
    else ⟨(maxAbsPos pos + 10 + w.val : Rat), 0⟩

/-- Evaluates `reducePosR G pos` on every local `H₃` vertex `(t, i)` to `h3AffinePos`. -/
theorem reducePosR_h3CopyVert {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (v : Fin n) (h5 : 5 ≤ deg G v) (t : Fin ((vSlots G pos v).length - 2)) (i : Fin 8) :
    let k := (vSlots G pos v).length
    have hk : k ≤ reduceDegBlock G := vSlots_length_le G pos v
    have hk5 : 5 ≤ k := vSlots_length_ge_5 G pos v h5
    let tri := h3CopyTri G pos v k t.val
    reducePosR G pos (h3CopyVert G pos v k hk hk5 t i) =
      h3AffinePos tri.1 tri.2.1 tri.2.2 i := by
  intro k hk hk5 tri
  let B := reduceDegBlock G; let hv := h3CopyVert G pos v k hk hk5 t
  have ht_lt : t.val < k - 2 := t.isLt
  have hstep : ∀ (off : Nat) (hoff : off < 7 * B) (heq : (hv i).val = reduceSlotBase G v + off),
      reducePosR G pos (hv i) =
        (if off < k then portPosR G pos v off
         else if B ≤ off ∧ off < B + (k - 3) then hubPosR G pos v (off - B)
         else if 2 * B ≤ off ∧ off < 2 * B + 5 * (k - 2) then
           let t' := (off - 2 * B) / 5; let i' := (off - 2 * B) % 5 + 3
           let tri' := h3CopyTri G pos v k t'
           if hi : i' < 8 then h3AffinePos tri'.1 tri'.2.1 tri'.2.2 ⟨i', hi⟩
           else ⟨(maxAbsPos pos + 10 + (reduceSlotBase G v + off) : Rat), 0⟩
         else ⟨(maxAbsPos pos + 10 + (reduceSlotBase G v + off) : Rat), 0⟩) := by
    intro off hoff heq
    have hw := (hv i).isLt
    have hdec := reduce_slot_decode G pos v off hoff (heq ▸ hw)
    rcases hw_eq : hv i with ⟨wv, hwv⟩
    rw [hw_eq] at heq; dsimp only at heq; subst heq; unfold reducePosR; dsimp only
    simp only [hdec.1, ↓reduceDIte, hdec.2.1, v.isLt, hdec.2.2, h5, ↓reduceIte]; push_cast; rfl
  have hports := h3AffinePos_ports tri.1 tri.2.1 tri.2.2; have hi_lt := i.isLt
  rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ 3 ≤ i.val by omega) with hi0 | hi1 | hi2 | hi3
  · have hi_eq : i = 0 := Fin.ext hi0; subst hi_eq; rw [hports.1]
    by_cases ht0 : t.val = 0
    · rw [hstep 0 (by unfold B reduceDegBlock at *; omega)
        (by dsimp only [hv]; rw [h3CopyVert_val_0]; simp only [ht0, ↓reduceIte])]
      simp only [show 0 < k by omega, ↓reduceIte]; unfold tri h3CopyTri; simp only [ht0, ↓reduceIte]
    · rw [hstep (B + (t.val - 1)) (by unfold B reduceDegBlock at *; omega)
        (by dsimp only [hv, B]; rw [h3CopyVert_val_0]; simp only [ht0, ↓reduceIte])]
      simp only [show ¬(B + (t.val - 1) < k) by omega, show B ≤ B + (t.val - 1) by omega,
        show B + (t.val - 1) < B + (k - 3) by omega, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
      unfold tri h3CopyTri; simp only [ht0, ↓reduceIte]
  · have hi_eq : i = 1 := Fin.ext hi1; subst hi_eq; rw [hports.2.1]
    by_cases ht0 : t.val = 0
    · rw [hstep 1 (by unfold B reduceDegBlock at *; omega)
        (by dsimp only [hv]; rw [h3CopyVert_val_1]; simp only [ht0, ↓reduceIte])]
      simp only [show 1 < k by omega, ↓reduceIte]; unfold tri h3CopyTri; simp only [ht0, ↓reduceIte]
    · by_cases htl : t.val + 1 < k - 2
      · rw [hstep (t.val + 1) (by unfold B reduceDegBlock at *; omega)
          (by dsimp only [hv]; rw [h3CopyVert_val_1]; simp only [ht0, htl, ↓reduceIte])]
        simp only [show t.val + 1 < k by omega, ↓reduceIte]; unfold tri h3CopyTri; simp only [ht0, htl, ↓reduceIte]
      · rw [hstep (k - 2) (by unfold B reduceDegBlock at *; omega)
          (by dsimp only [hv]; rw [h3CopyVert_val_1]; simp only [ht0, htl, ↓reduceIte])]
        simp only [show k - 2 < k by omega, ↓reduceIte]; unfold tri h3CopyTri; simp only [ht0, htl, ↓reduceIte]
  · have hi_eq : i = 2 := Fin.ext hi2; subst hi_eq; rw [hports.2.2]
    by_cases ht0 : t.val = 0
    · rw [hstep B (by unfold B reduceDegBlock at *; omega)
        (by dsimp only [hv, B]; rw [h3CopyVert_val_2]; simp only [ht0, ↓reduceIte])]
      simp only [show ¬(B < k) by omega, show B ≤ B by omega,
        show B < B + (k - 3) by omega, and_self, ↓reduceIte, Nat.sub_self]
      unfold tri h3CopyTri; simp only [ht0, ↓reduceIte]
    · by_cases htl : t.val + 1 < k - 2
      · rw [hstep (B + t.val) (by unfold B reduceDegBlock at *; omega)
          (by dsimp only [hv, B]; rw [h3CopyVert_val_2]; simp only [ht0, htl, ↓reduceIte])]
        simp only [show ¬(B + t.val < k) by omega, show B ≤ B + t.val by omega,
          show B + t.val < B + (k - 3) by omega, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
        unfold tri h3CopyTri; simp only [ht0, htl, ↓reduceIte]
      · rw [hstep (k - 1) (by unfold B reduceDegBlock at *; omega)
          (by dsimp only [hv]; rw [h3CopyVert_val_2]; simp only [ht0, htl, ↓reduceIte])]
        simp only [show k - 1 < k by omega, ↓reduceIte]; unfold tri h3CopyTri; simp only [ht0, htl, ↓reduceIte]
  · rw [hstep (2 * B + 5 * t.val + (i.val - 3)) (by omega)
      (by dsimp only [hv, B]; exact h3CopyVert_val_ge3 G pos v k hk hk5 t (by omega))]
    have hsub : 2 * B + 5 * t.val + (i.val - 3) - 2 * B = 5 * t.val + (i.val - 3) := by omega
    have hdiv : (5 * t.val + (i.val - 3)) / 5 = t.val := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hmod : (5 * t.val + (i.val - 3)) % 5 = i.val - 3 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [show ¬(2 * B + 5 * t.val + (i.val - 3) < k) by omega,
      show ¬(2 * B + 5 * t.val + (i.val - 3) < B + (k - 3)) by omega, and_false,
      show 2 * B ≤ 2 * B + 5 * t.val + (i.val - 3) by omega,
      show 2 * B + 5 * t.val + (i.val - 3) < 2 * B + 5 * (k - 2) by omega,
      and_self, ↓reduceIte, hsub, hdiv, hmod, show i.val - 3 + 3 = i.val by omega, i.isLt, ↓reduceDIte, Fin.eta]
    rfl

/-- Any `some u` slot entry in `vSlots G pos v` carries direction vector `vecGP (pos v) (pos u)`. -/
theorem vSlots_dir_of_snd_some {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (v : Fin n) (j : Nat) (hj : j < (vSlots G pos v).length) {u : Fin n}
    (hsnd : let slots := vSlots G pos v; slots[j].2 = some u) :
    let slots := vSlots G pos v; slots[j].1 = vecGP (pos v) (pos u) := by
  intro slots
  have hmem : slots[j] ∈ slots := List.getElem_mem hj
  dsimp only [slots] at hmem hsnd
  unfold vSlots at hmem
  rw [mem_sortByBool, List.mem_append] at hmem
  rcases hmem with hnbr | hax
  · rw [List.mem_map] at hnbr
    rcases hnbr with ⟨u', _, hu'⟩
    have h2 : some u' = some u := (congrArg Prod.snd hu').trans hsnd
    cases Option.some.inj h2
    exact (congrArg Prod.fst hu').symm
  · rw [List.mem_map] at hax
    rcases hax with ⟨ax, _, hax⟩
    have h2 : (none : Option (Fin n)) = some u := (congrArg Prod.snd hax).trans hsnd
    cases h2

/-- Parametrizes `reducePosR G pos (reduceDegEndPt G pos u w)` along `[gpToRat (pos u), gpToRat (pos w)]`. -/
theorem reducePosR_endPt_param {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (hval : ValidDrawing G pos) {u w : Fin n} (hadj : G.adj u w = true) :
    let O_u := gpToRat (pos u)
    let O_w := gpToRat (pos w)
    let p_u := reducePosR G pos (reduceDegEndPt G pos u w)
    let L : Rat := (l1NormGP (vecGP (pos u) (pos w)) : Rat)
    0 < L ∧ L < 4 * (maxAbsPos pos : Rat) ∧
    (∃ s : Rat, (0 ≤ s ∧ s ≤ 1 / 32) ∧
      (5 ≤ deg G u → s = reduceRadR pos / L ∧ 0 < s) ∧
      (¬(5 ≤ deg G u) → s = 0) ∧
      p_u = ⟨(1 - s) * O_u.x + s * O_w.x, (1 - s) * O_u.y + s * O_w.y⟩) := by
  intro O_u O_w p_u L
  have huw : u ≠ w := fun h => by subst h; rw [G.irrefl] at hadj; cases hadj
  have hdnz : vecGP (pos u) (pos w) ≠ ⟨0, 0⟩ := fun h => by
    apply hval.1 u w huw
    rcases h1 : pos u with ⟨ux, uy⟩; rcases h2 : pos w with ⟨wx, wy⟩
    have hx := congrArg GridPoint.x h; have hy := congrArg GridPoint.y h
    unfold vecGP at hx hy; rw [h1, h2] at hx hy; dsimp only at hx hy
    exact congrArg₂ GridPoint.mk (by omega) (by omega)
  have hLpos : 0 < L := by dsimp only [L]; exact_mod_cast l1NormGP_pos hdnz
  have hL1 : (1 : Rat) ≤ L := by dsimp only [L]; exact_mod_cast l1NormGP_pos hdnz
  have hm_lt : L < 4 * (maxAbsPos pos : Rat) := by
    have hux := natAbs_lt_maxAbsPos pos u; have hwx := natAbs_lt_maxAbsPos pos w
    have hsum : l1NormGP (vecGP (pos u) (pos w)) < 4 * maxAbsPos pos := by
      unfold l1NormGP vecGP; dsimp only; omega
    dsimp only [L]; exact_mod_cast hsum
  refine ⟨hLpos, hm_lt, ?_⟩
  have hloc := reduceDegEndPt_loc G pos hadj
  by_cases h5 : 5 ≤ deg G u
  · obtain ⟨hw_eq, hj⟩ := hloc.1 h5; set idx := portIdxInSlots G pos u w
    have hB : idx < reduceDegBlock G := Nat.lt_of_lt_of_le hj (vSlots_length_le G pos u)
    have hoff : idx < 7 * reduceDegBlock G := by unfold reduceDegBlock at *; omega
    have hdec := reduce_slot_decode G pos u idx hoff (by rw [← hw_eq]; exact (reduceDegEndPt _ _ _ _).isLt)
    have hp_port : p_u = portPosR G pos u idx := by
      change reducePosR G pos (reduceDegEndPt G pos u w) = _
      rw [show reduceDegEndPt G pos u w = ⟨reduceSlotBase G u + idx,
        by rw [← hw_eq]; exact (reduceDegEndPt _ _ _ _).isLt⟩ from Fin.ext hw_eq]
      unfold reducePosR; dsimp only; simp only [hdec.1, ↓reduceDIte, hdec.2.1, u.isLt, hdec.2.2, h5, hj, ↓reduceIte]
    have hsnd : let slots := vSlots G pos u; slots[idx].2 = some w := by
      have hspec := (portIdxInSlots_spec G pos hadj).2; dsimp only [idx] at hj hspec ⊢
      rw [List.getElem?_eq_getElem hj] at hspec; exact Option.some.inj (by simpa using hspec)
    have hdir := vSlots_dir_of_snd_some G pos u idx hj hsnd
    have hR := reduceRadR_bounds pos
    set s := reduceRadR pos / L
    refine ⟨s, ⟨div_nonneg hR.2.1.le hLpos.le, ?_⟩, fun _ => ⟨rfl, div_pos hR.2.1 hLpos⟩,
      fun hno => absurd h5 hno, ?_⟩
    · have hdiv1 : reduceRadR pos / L ≤ reduceRadR pos := by
        rw [div_le_iff₀ hLpos]
        exact le_mul_of_one_le_right hR.2.1.le hL1
      linarith [hR.2.2.2.1]
    · rw [hp_port]; unfold portPosR; simp only [hj, ↓reduceDIte]
      dsimp only at hdir; rw [hdir]; unfold unitL1 vecGP gpToRat; dsimp only
      have hcoord : ∀ u₀ w₀ : Int, (u₀ : Rat) + reduceRadR pos * (((w₀ - u₀ : Int) : Rat) / L) =
          (1 - s) * (u₀ : Rat) + s * (w₀ : Rat) := fun u₀ w₀ => by push_cast; dsimp only [s]; ring
      congr 1 <;> exact hcoord _ _
  · have hw_eq := hloc.2 h5
    refine ⟨0, ⟨le_refl 0, by norm_num⟩, fun h5' => absurd h5' h5, fun _ => rfl, ?_⟩
    have hp_orig : p_u = O_u := by
      change reducePosR G pos (reduceDegEndPt G pos u w) = O_u
      rw [show reduceDegEndPt G pos u w = ⟨u.val, by unfold gjsReduceDegVerts; omega⟩ from Fin.ext hw_eq]
      unfold reducePosR; simp only [u.isLt, ↓reduceDIte, h5, ↓reduceIte, Fin.eta]; rfl
    rw [hp_orig]; simp only [sub_zero, one_mul, zero_mul, add_zero]

/-! #### 4.3b Radius Bounds & Positive `H₃` Triangle Orientation -/

private theorem ratOrient2_shift (O a b c : RatPoint) :
    ratOrient2 ⟨O.x + a.x, O.y + a.y⟩ ⟨O.x + b.x, O.y + b.y⟩ ⟨O.x + c.x, O.y + c.y⟩ =
      ratDet a b + ratDet b c + ratDet c a := by
  unfold ratOrient2 ratDet; ring

/-- Unit `L₁` rational direction vector for the `j`-th CCW slot of `vSlots G pos v`. -/
def slotUnitL1 {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (v : Fin n) (j : Nat) : RatPoint :=
  let slots := vSlots G pos v
  if hj : j < slots.length then unitL1 slots[j].1 else ⟨1, 0⟩

/-- Exact `L₁` radius `reduceRadR pos` for every port `portPosR G pos v j`. -/
theorem portPosR_dist {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (hval : ValidDrawing G pos) (hzero : crossingCount G pos = 0) (v : Fin n)
    (j : Nat) (hj : j < (vSlots G pos v).length) :
    ratL1 (ratVec (gpToRat (pos v)) (portPosR G pos v j)) = reduceRadR pos := by
  let slots := vSlots G pos v
  have hnz := (vSlots_pairwise_nonzero G pos hval hzero v).1 _ (List.getElem_mem hj)
  have hR := reduceRadR_bounds pos
  unfold portPosR; simp only [hj, ↓reduceDIte]
  unfold ratVec ratL1 gpToRat; dsimp only
  simp only [add_sub_cancel_left]
  change ratL1 ⟨reduceRadR pos * (unitL1 slots[j].1).x,
    reduceRadR pos * (unitL1 slots[j].1).y⟩ = reduceRadR pos
  rw [ratL1_smul, abs_of_pos hR.2.1, ratL1_unitL1 hnz, mul_one]

/-- Strict `L₁` radius `< reduceRadR pos` (`≤ reduceHubR pos`) for every bridge hub `hubPosR`. -/
theorem hubPosR_dist_le {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (hval : ValidDrawing G pos) (hzero : crossingCount G pos = 0) (v : Fin n)
    (c : Nat) (hc : c + 2 < (vSlots G pos v).length) :
    ratL1 (ratVec (gpToRat (pos v)) (hubPosR G pos v c)) ≤ reduceHubR pos ∧
      ratL1 (ratVec (gpToRat (pos v)) (hubPosR G pos v c)) < reduceRadR pos := by
  let slots := vSlots G pos v
  have hc1 : c + 1 < slots.length := by dsimp only [slots]; omega
  have hnz1 := (vSlots_pairwise_nonzero G pos hval hzero v).1 _ (List.getElem_mem hc1)
  have hnz2 := (vSlots_pairwise_nonzero G pos hval hzero v).1 _ (List.getElem_mem hc)
  have hR := reduceRadR_bounds pos
  unfold hubPosR; simp only [hc, ↓reduceDIte]
  set u₁ := unitL1 slots[c + 1].1
  set u₂ := unitL1 slots[c + 2].1
  have hu1 : ratL1 u₁ = 1 := ratL1_unitL1 hnz1
  have hu2 : ratL1 u₂ = 1 := ratL1_unitL1 hnz2
  let m : RatPoint := ⟨(u₁.x + u₂.x) / 2, (u₁.y + u₂.y) / 2⟩
  have hm_le : ratL1 m ≤ 1 := by
    unfold ratL1 at hu1 hu2 ⊢; dsimp only [m]
    have h1 := abs_add_le (u₁.x / 2) (u₂.x / 2)
    have h2 := abs_add_le (u₁.y / 2) (u₂.y / 2)
    have hx : (u₁.x + u₂.x) / 2 = u₁.x / 2 + u₂.x / 2 := by ring
    have hy : (u₁.y + u₂.y) / 2 = u₁.y / 2 + u₂.y / 2 := by ring
    have hdiv : ∀ a : Rat, |a / 2| = |a| / 2 := fun a => by
      rw [div_eq_mul_inv, abs_mul, abs_of_pos (by norm_num : (0 : Rat) < 2⁻¹), ← div_eq_mul_inv]
    rw [hx, hy]; rw [hdiv, hdiv] at h1 h2; linarith
  have hdist : ratL1 (ratVec (gpToRat (pos v))
      ⟨(gpToRat (pos v)).x + reduceHubR pos * m.x,
       (gpToRat (pos v)).y + reduceHubR pos * m.y⟩) ≤ reduceHubR pos := by
    unfold ratVec; dsimp only; simp only [add_sub_cancel_left]
    rw [ratL1_smul, abs_of_pos hR.1]
    exact mul_le_of_le_one_right hR.1.le hm_le
  exact ⟨hdist, lt_of_le_of_lt hdist (by rw [hR.2.2.1]; linarith [hR.2.1])⟩

private theorem h3CopyTri_dist_bounds {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (hval : ValidDrawing G pos) (hzero : crossingCount G pos = 0) (v : Fin n)
    (h5 : 5 ≤ deg G v) (t : Nat) (ht : t < (vSlots G pos v).length - 2) :
    let k := (vSlots G pos v).length
    let tri := h3CopyTri G pos v k t
    let O := gpToRat (pos v)
    ratL1 (ratVec O tri.1) ≤ reduceRadR pos ∧
      ratL1 (ratVec O tri.2.1) ≤ reduceRadR pos ∧
      ratL1 (ratVec O tri.2.2) ≤ reduceRadR pos ∧
      (ratL1 (ratVec O tri.1) < reduceRadR pos ∨
        ratL1 (ratVec O tri.2.2) < reduceRadR pos) := by
  intro k tri O
  have hk5 : 5 ≤ k := vSlots_length_ge_5 G pos v h5
  unfold tri h3CopyTri
  by_cases ht0 : t = 0
  · simp only [ht0, ↓reduceIte]
    have h0 := portPosR_dist G pos hval hzero v 0 (by omega)
    have h1 := portPosR_dist G pos hval hzero v 1 (by omega)
    have h2 := hubPosR_dist_le G pos hval hzero v 0 (by omega)
    exact ⟨le_of_eq h0, le_of_eq h1, h2.2.le, Or.inr h2.2⟩
  · have h0 := hubPosR_dist_le G pos hval hzero v (t - 1) (by omega)
    by_cases htl : t + 1 < k - 2
    · simp only [ht0, htl, ↓reduceIte]
      have h1 := portPosR_dist G pos hval hzero v (t + 1) (by omega)
      have h2 := hubPosR_dist_le G pos hval hzero v t (by omega)
      exact ⟨h0.2.le, le_of_eq h1, h2.2.le, Or.inl h0.2⟩
    · simp only [ht0, htl, ↓reduceIte]
      have h1 := portPosR_dist G pos hval hzero v (k - 2) (by omega)
      have h2 := portPosR_dist G pos hval hzero v (k - 1) (by omega)
      exact ⟨h0.2.le, le_of_eq h1, le_of_eq h2, Or.inl h0.2⟩

private theorem h3AffinePos_convex_lt (O P₀ P₁ P₂ : RatPoint) (R w₁ w₂ : Rat)
    (hw0 : 0 < 1 - w₁ - w₂) (hw1 : 0 < w₁) (hw2 : 0 < w₂)
    (hP0 : ratL1 (ratVec O P₀) ≤ R) (hP1 : ratL1 (ratVec O P₁) ≤ R)
    (hP2 : ratL1 (ratVec O P₂) ≤ R)
    (hlt : ratL1 (ratVec O P₀) < R ∨ ratL1 (ratVec O P₂) < R) :
    ratL1 (ratVec O
      ⟨P₀.x + w₁ * (P₁.x - P₀.x) + w₂ * (P₂.x - P₀.x),
       P₀.y + w₁ * (P₁.y - P₀.y) + w₂ * (P₂.y - P₀.y)⟩) < R := by
  have hne : 1 - w₂ ≠ 0 := ne_of_gt (by linarith)
  have hs : (1 - w₂) * (1 - w₁ / (1 - w₂)) = 1 - w₁ - w₂ := by rw [mul_sub, mul_one, mul_div_cancel₀ _ hne]; ring
  have ht : (1 - w₂) * (w₁ / (1 - w₂)) = w₁ := mul_div_cancel₀ _ hne
  have hc : ∀ u₀ u₁ u₂ : Rat, u₀ + w₁ * (u₁ - u₀) + w₂ * (u₂ - u₀) =
      (1 - w₂) * ((1 - w₁ / (1 - w₂)) * u₀ + (w₁ / (1 - w₂)) * u₁) + w₂ * u₂ := fun u₀ u₁ u₂ => by
    calc u₀ + w₁ * (u₁ - u₀) + w₂ * (u₂ - u₀)
        = (1 - w₁ - w₂) * u₀ + w₁ * u₁ + w₂ * u₂ := by ring
      _ = ((1 - w₂) * (1 - w₁ / (1 - w₂))) * u₀ + ((1 - w₂) * (w₁ / (1 - w₂))) * u₁ + w₂ * u₂ := by rw [hs, ht]
      _ = _ := by ring
  rw [hc P₀.x P₁.x P₂.x, hc P₀.y P₁.y P₂.y]
  have hs0 : 0 ≤ w₁ / (1 - w₂) := div_nonneg hw1.le (by linarith)
  have hs1 : w₁ / (1 - w₂) < 1 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have hw2_lt : w₂ < 1 := by linarith
  let M : RatPoint :=
    ⟨(1 - w₁ / (1 - w₂)) * P₀.x + (w₁ / (1 - w₂)) * P₁.x,
     (1 - w₁ / (1 - w₂)) * P₀.y + (w₁ / (1 - w₂)) * P₁.y⟩
  change ratL1 (ratVec O ⟨(1 - w₂) * M.x + w₂ * P₂.x, (1 - w₂) * M.y + w₂ * P₂.y⟩) < R
  rcases hlt with hP0_lt | hP2_lt
  · have hmid : ratL1 (ratVec O M) < R :=
      ratL1_convex_lt_of_left_lt O P₀ P₁ hs0 hs1 hP0_lt hP1
    exact ratL1_convex_lt_of_left_lt O M P₂ hw2.le hw2_lt hmid hP2
  · have hmid : ratL1 (ratVec O M) ≤ R :=
      ratL1_convex_le O P₀ P₁ hs0 hs1.le hP0 hP1
    have hsw1 : (1 - w₂) * M.x + w₂ * P₂.x = (1 - (1 - w₂)) * P₂.x + (1 - w₂) * M.x := by ring
    have hsw2 : (1 - w₂) * M.y + w₂ * P₂.y = (1 - (1 - w₂)) * P₂.y + (1 - w₂) * M.y := by ring
    rw [hsw1, hsw2]
    exact ratL1_convex_lt_of_left_lt O P₂ M (by linarith) (by linarith) hP2_lt hmid

/-- Strict `L₁` radius `< reduceRadR pos` for every internal `H₃` vertex (`3 ≤ i.val`). -/
theorem h3AffinePos_dist_lt {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (hval : ValidDrawing G pos) (hzero : crossingCount G pos = 0) (v : Fin n)
    (h5 : 5 ≤ deg G v) (t : Fin ((vSlots G pos v).length - 2)) (i : Fin 8) (hi3 : 3 ≤ i.val) :
    let tri := h3CopyTri G pos v (vSlots G pos v).length t.val
    ratL1 (ratVec (gpToRat (pos v)) (h3AffinePos tri.1 tri.2.1 tri.2.2 i)) < reduceRadR pos := by
  intro tri
  have hb := h3_barycentric_weights i
  obtain ⟨hw0, hw1, hw2⟩ := hb.2.2.2 hi3
  obtain ⟨hP0, hP1, hP2, hlt⟩ := h3CopyTri_dist_bounds G pos hval hzero v h5 t.val t.isLt
  exact h3AffinePos_convex_lt (gpToRat (pos v)) tri.1 tri.2.1 tri.2.2 (reduceRadR pos)
    ((2 * ((gjsDegSplitter3Pos i).x : Rat) - ((gjsDegSplitter3Pos i).y : Rat)) / 40)
    (((gjsDegSplitter3Pos i).y : Rat) / 20) hw0 hw1 hw2 hP0 hP1 hP2 hlt

private theorem portPosR_eq_slotUnitL1 {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (v : Fin n) (j : Nat) (hj : j < (vSlots G pos v).length) :
    portPosR G pos v j =
      ⟨(gpToRat (pos v)).x + reduceRadR pos * (slotUnitL1 G pos v j).x,
       (gpToRat (pos v)).y + reduceRadR pos * (slotUnitL1 G pos v j).y⟩ := by
  unfold portPosR slotUnitL1; simp only [hj, ↓reduceDIte]

private theorem hubPosR_eq_slotUnitL1 {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (v : Fin n) (c : Nat) (hc : c + 2 < (vSlots G pos v).length) :
    hubPosR G pos v c =
      ⟨(gpToRat (pos v)).x + reduceHubR pos *
         (((slotUnitL1 G pos v (c + 1)).x + (slotUnitL1 G pos v (c + 2)).x) / 2),
       (gpToRat (pos v)).y + reduceHubR pos *
         (((slotUnitL1 G pos v (c + 1)).y + (slotUnitL1 G pos v (c + 2)).y) / 2)⟩ := by
  have hc1 : c + 1 < (vSlots G pos v).length := by omega
  unfold hubPosR slotUnitL1; simp only [hc, hc1, ↓reduceDIte]

private theorem slotUnitL1_eq {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (v : Fin n) {j : Nat} (hj : j < (vSlots G pos v).length) :
    let slots := vSlots G pos v
    slotUnitL1 G pos v j = unitL1 slots[j].1 := by
  unfold slotUnitL1; simp only [hj, ↓reduceDIte]

private theorem slotUnitL1_consec {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (hval : ValidDrawing G pos) (hzero : crossingCount G pos = 0) (v : Fin n)
    (j : Nat) (hj : j + 1 < (vSlots G pos v).length) :
    let u := slotUnitL1 G pos v j
    let w := slotUnitL1 G pos v (j + 1)
    0 < ratDet u w ∧ |u.x - w.x| + |u.y - w.y| = 2 * ratDet u w ∧
      |u.x| ≤ 1 ∧ |u.y| ≤ 1 ∧ |w.x| ≤ 1 ∧ |w.y| ≤ 1 := by
  intro u w; let slots := vSlots G pos v
  have hj0 : j < slots.length := by dsimp only [slots]; omega
  rw [show u = unitL1 slots[j].1 from slotUnitL1_eq G pos v hj0,
      show w = unitL1 slots[j + 1].1 from slotUnitL1_eq G pos v hj]
  obtain ⟨hnz, _, _⟩ := vSlots_pairwise_nonzero G pos hval hzero v
  have ha0 := hnz _ (List.getElem_mem hj0); have hb0 := hnz _ (List.getElem_mem hj)
  obtain ⟨hdet_gp, hsq⟩ := vSlots_consec_quadrant G pos hval hzero v j hj
  have hdet_r : 0 < ratDet (unitL1 slots[j].1) (unitL1 slots[j + 1].1) := ratDet_unitL1_pos ha0 hb0 hdet_gp
  have hdiff := quad_l1_diff_eq_two_det (ratL1_unitL1 ha0) (ratL1_unitL1 hb0) hdet_r.le (sameQuadGP_unitL1 ha0 hb0 hsq)
  obtain ⟨hx1, hy1⟩ := unitL1_abs_le_one ha0; obtain ⟨hx2, hy2⟩ := unitL1_abs_le_one hb0
  exact ⟨hdet_r, hdiff, hx1, hy1, hx2, hy2⟩

private theorem slotUnitL1_three_det_nonneg {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (hval : ValidDrawing G pos) (hzero : crossingCount G pos = 0) (v : Fin n)
    (j : Nat) (hj : j + 2 < (vSlots G pos v).length) :
    0 ≤ ratDet (slotUnitL1 G pos v j) (slotUnitL1 G pos v (j + 2)) := by
  let slots := vSlots G pos v; have hj0 : j < slots.length := by dsimp only [slots]; omega
  rw [slotUnitL1_eq G pos v hj0, slotUnitL1_eq G pos v hj]
  obtain ⟨hnz, _, _⟩ := vSlots_pairwise_nonzero G pos hval hzero v
  have ha_pos : (0 : Rat) < l1NormGP slots[j].1 := by exact_mod_cast l1NormGP_pos (hnz _ (List.getElem_mem hj0))
  have hc_pos : (0 : Rat) < l1NormGP slots[j + 2].1 := by exact_mod_cast l1NormGP_pos (hnz _ (List.getElem_mem hj))
  rw [ratDet_unitL1]
  exact div_nonneg (by exact_mod_cast vSlots_three_det_nonneg G pos hval hzero v j hj) (mul_pos ha_pos hc_pos).le

private theorem rat_mid_abs (m₁ m₂ : RatPoint)
    (x1 : |m₁.x| ≤ 1) (y1 : |m₁.y| ≤ 1) (x2 : |m₂.x| ≤ 1) (y2 : |m₂.y| ≤ 1) :
    |(m₁.x + m₂.x) / 2| ≤ 1 ∧ |(m₁.y + m₂.y) / 2| ≤ 1 := by
  have h1 : ∀ a b : Rat, |a| ≤ 1 → |b| ≤ 1 → |(a + b) / 2| ≤ 1 := fun a b ha hb => by
    rw [div_eq_mul_inv, abs_mul, abs_of_pos (by norm_num : (0 : Rat) < 2⁻¹), ← div_eq_mul_inv]
    linarith [abs_add_le a b]
  exact ⟨h1 _ _ x1 x2, h1 _ _ y1 y2⟩

private theorem rat_det_diff_abs_bnd (a b m : RatPoint) (hmx : |m.x| ≤ 1) (hmy : |m.y| ≤ 1) :
    |(a.x - b.x) * m.y - (a.y - b.y) * m.x| ≤ |a.x - b.x| + |a.y - b.y| := by
  calc |(a.x - b.x) * m.y - (a.y - b.y) * m.x|
      = |(a.x - b.x) * m.y + (-((a.y - b.y) * m.x))| := by rw [sub_eq_add_neg]
    _ ≤ |(a.x - b.x) * m.y| + |-((a.y - b.y) * m.x)| := abs_add_le _ _
    _ = |a.x - b.x| * |m.y| + |a.y - b.y| * |m.x| := by rw [abs_neg, abs_mul, abs_mul]
    _ ≤ |a.x - b.x| * 1 + |a.y - b.y| * 1 := by gcongr
    _ = |a.x - b.x| + |a.y - b.y| := by ring

private theorem h3TriEdge_pos_core {R d term : Rat} (hR : 0 < R) (hd : 0 < d) (ht : -2 * d ≤ term) :
    0 < R * R * d + R * (R / 4) * term := by
  have hRnn : 0 ≤ R := hR.le
  have hprod : R * (R / 4) * (-2 * d) ≤ R * (R / 4) * term :=
    mul_le_mul_of_nonneg_left ht (mul_nonneg hRnn (div_nonneg hRnn (by norm_num)))
  have h1 : R * R * d + R * (R / 4) * (-2 * d) = (R * R / 2) * d := by ring
  have h2 : 0 < (R * R / 2) * d := mul_pos (div_pos (mul_pos hR hR) (by norm_num)) hd
  linarith

private theorem ratOrient2_cyc (a b c : RatPoint) : ratOrient2 a b c = ratOrient2 c a b := by
  unfold ratOrient2; ring

private theorem h3TriEdge_orient_pos (O a b m : RatPoint) (R : Rat) (hR : 0 < R)
    (hd : 0 < ratDet a b) (hdiff : |a.x - b.x| + |a.y - b.y| = 2 * ratDet a b)
    (hmx : |m.x| ≤ 1) (hmy : |m.y| ≤ 1) :
    0 < ratOrient2 ⟨O.x + R * a.x, O.y + R * a.y⟩ ⟨O.x + R * b.x, O.y + R * b.y⟩
      ⟨O.x + (R / 4) * m.x, O.y + (R / 4) * m.y⟩ := by
  have hexp : ratOrient2 ⟨O.x + R * a.x, O.y + R * a.y⟩ ⟨O.x + R * b.x, O.y + R * b.y⟩
      ⟨O.x + (R / 4) * m.x, O.y + (R / 4) * m.y⟩ =
      R * R * ratDet a b + R * (R / 4) * ((b.x - a.x) * m.y - (b.y - a.y) * m.x) := by
    unfold ratOrient2 ratDet; ring
  rw [hexp]
  have hdiff' : |b.x - a.x| + |b.y - a.y| = 2 * ratDet a b := by
    rw [abs_sub_comm b.x a.x, abs_sub_comm b.y a.y]; exact hdiff
  have hbnd := abs_le.mp (le_trans (rat_det_diff_abs_bnd b a m hmx hmy) hdiff'.le)
  exact h3TriEdge_pos_core hR hd (by linarith [hbnd.1])

private theorem h3TriMid_orient_pos (O u₀ u₁ u₂ : RatPoint) (R : Rat) (hR : 0 < R)
    (hd01 : 0 < ratDet u₀ u₁) (hd12 : 0 < ratDet u₁ u₂) (_hd02 : 0 ≤ ratDet u₀ u₂)
    (hdiff : |u₀.x - u₁.x| + |u₀.y - u₁.y| = 2 * ratDet u₀ u₁) (hx2 : |u₂.x| ≤ 1) (hy2 : |u₂.y| ≤ 1) :
    0 < ratOrient2
      ⟨O.x + (R / 4) * ((u₀.x + u₁.x) / 2), O.y + (R / 4) * ((u₀.y + u₁.y) / 2)⟩
      ⟨O.x + R * u₁.x, O.y + R * u₁.y⟩
      ⟨O.x + (R / 4) * ((u₁.x + u₂.x) / 2), O.y + (R / 4) * ((u₁.y + u₂.y) / 2)⟩ := by
  have h02_up : ratDet u₀ u₂ ≤ 2 * ratDet u₀ u₁ + ratDet u₁ u₂ := by
    have hsplit : ratDet u₀ u₂ = ((u₀.x - u₁.x) * u₂.y - (u₀.y - u₁.y) * u₂.x) + ratDet u₁ u₂ := by
      unfold ratDet; ring
    have hle := (abs_le.mp (le_trans (rat_det_diff_abs_bnd u₀ u₁ u₂ hx2 hy2) hdiff.le)).2
    linarith
  have hexp : ratOrient2
      ⟨O.x + (R / 4) * ((u₀.x + u₁.x) / 2), O.y + (R / 4) * ((u₀.y + u₁.y) / 2)⟩
      ⟨O.x + R * u₁.x, O.y + R * u₁.y⟩
      ⟨O.x + (R / 4) * ((u₁.x + u₂.x) / 2), O.y + (R / 4) * ((u₁.y + u₂.y) / 2)⟩ =
      (R * (R / 4) / 2) * (ratDet u₀ u₁ + ratDet u₁ u₂) -
        ((R / 4) * (R / 4) / 4) * (ratDet u₀ u₁ + ratDet u₁ u₂ + ratDet u₀ u₂) := by
    unfold ratOrient2 ratDet; ring
  rw [hexp]
  have hc_nn : 0 ≤ (R / 4) * (R / 4) / 4 :=
    div_nonneg (mul_nonneg (div_nonneg hR.le (by norm_num)) (div_nonneg hR.le (by norm_num))) (by norm_num)
  have hsub_le : (R / 4) * (R / 4) / 4 * (ratDet u₀ u₁ + ratDet u₁ u₂ + ratDet u₀ u₂) ≤
      (R / 4) * (R / 4) / 4 * (3 * (ratDet u₀ u₁ + ratDet u₁ u₂)) := mul_le_mul_of_nonneg_left (by linarith) hc_nn
  have hid : (R * (R / 4) / 2) * (ratDet u₀ u₁ + ratDet u₁ u₂) -
      (R / 4) * (R / 4) / 4 * (3 * (ratDet u₀ u₁ + ratDet u₁ u₂)) =
      (5 * (R * R) / 64) * (ratDet u₀ u₁ + ratDet u₁ u₂) := by ring
  have hpos : 0 < (5 * (R * R) / 64) * (ratDet u₀ u₁ + ratDet u₁ u₂) :=
    mul_pos (div_pos (mul_pos (by norm_num) (mul_pos hR hR)) (by norm_num)) (add_pos hd01 hd12)
  linarith

/-- Every `H₃` triangle corner triple `h3CopyTri G pos v k t` is positively oriented (`0 < ratOrient2`). -/
theorem h3CopyTri_orient_pos {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (hval : ValidDrawing G pos) (hzero : crossingCount G pos = 0) (v : Fin n)
    (h5 : 5 ≤ deg G v) (t : Nat) (ht : t < (vSlots G pos v).length - 2) :
    let tri := h3CopyTri G pos v (vSlots G pos v).length t
    0 < ratOrient2 tri.1 tri.2.1 tri.2.2 := by
  intro tri
  have hk5 : 5 ≤ (vSlots G pos v).length := vSlots_length_ge_5 G pos v h5
  have hR := reduceRadR_bounds pos
  unfold tri h3CopyTri
  by_cases ht0 : t = 0
  · simp only [ht0, ↓reduceIte]
    rw [portPosR_eq_slotUnitL1 G pos v 0 (by omega), portPosR_eq_slotUnitL1 G pos v 1 (by omega),
      hubPosR_eq_slotUnitL1 G pos v 0 (by omega), hR.2.2.1]
    obtain ⟨hd01, hdiff01, _, _, hx1, hy1⟩ := slotUnitL1_consec G pos hval hzero v 0 (by omega)
    obtain ⟨_, _, _, _, hx2, hy2⟩ := slotUnitL1_consec G pos hval hzero v 1 (by omega)
    obtain ⟨hmx, hmy⟩ := rat_mid_abs _ _ hx1 hy1 hx2 hy2
    exact h3TriEdge_orient_pos (gpToRat (pos v)) (slotUnitL1 G pos v 0) (slotUnitL1 G pos v 1)
      ⟨((slotUnitL1 G pos v 1).x + (slotUnitL1 G pos v 2).x) / 2,
       ((slotUnitL1 G pos v 1).y + (slotUnitL1 G pos v 2).y) / 2⟩
      (reduceRadR pos) hR.2.1 hd01 hdiff01 hmx hmy
  · by_cases htl : t + 1 < (vSlots G pos v).length - 2
    · simp only [ht0, htl, ↓reduceIte]
      rw [hubPosR_eq_slotUnitL1 G pos v (t - 1) (by omega), portPosR_eq_slotUnitL1 G pos v (t + 1) (by omega),
        hubPosR_eq_slotUnitL1 G pos v t (by omega), hR.2.2.1]
      have ha1 : t - 1 + 1 = t := by omega
      have ha2 : t - 1 + 2 = t + 1 := by omega
      rw [ha1, ha2]
      obtain ⟨hd01, hdiff01, _, _, _, _⟩ := slotUnitL1_consec G pos hval hzero v t (by omega)
      obtain ⟨hd12, _, _, _, hx2, hy2⟩ := slotUnitL1_consec G pos hval hzero v (t + 1) (by omega)
      exact h3TriMid_orient_pos (gpToRat (pos v))
        (slotUnitL1 G pos v t) (slotUnitL1 G pos v (t + 1)) (slotUnitL1 G pos v (t + 2))
        (reduceRadR pos) hR.2.1 hd01 hd12 (slotUnitL1_three_det_nonneg G pos hval hzero v t (by omega))
        hdiff01 hx2 hy2
    · simp only [ht0, htl, ↓reduceIte]
      rw [hubPosR_eq_slotUnitL1 G pos v (t - 1) (by omega),
        portPosR_eq_slotUnitL1 G pos v ((vSlots G pos v).length - 2) (by omega),
        portPosR_eq_slotUnitL1 G pos v ((vSlots G pos v).length - 1) (by omega), hR.2.2.1, ← ratOrient2_cyc]
      have hidx1 : t - 1 + 1 = (vSlots G pos v).length - 3 := by omega
      have hidx2 : t - 1 + 2 = (vSlots G pos v).length - 2 := by omega
      have hidx3 : (vSlots G pos v).length - 2 + 1 = (vSlots G pos v).length - 1 := by omega
      have hidx4 : (vSlots G pos v).length - 3 + 1 = (vSlots G pos v).length - 2 := by omega
      rw [hidx1, hidx2]
      obtain ⟨_, _, hx0, hy0, hx1, hy1⟩ :=
        slotUnitL1_consec G pos hval hzero v ((vSlots G pos v).length - 3) (by omega)
      obtain ⟨hd12, hdiff12, _, _, _, _⟩ :=
        slotUnitL1_consec G pos hval hzero v ((vSlots G pos v).length - 2) (by omega)
      rw [hidx3] at hd12 hdiff12; rw [hidx4] at hx1 hy1
      obtain ⟨hmx, hmy⟩ := rat_mid_abs _ _ hx0 hy0 hx1 hy1
      exact h3TriEdge_orient_pos (gpToRat (pos v))
        (slotUnitL1 G pos v ((vSlots G pos v).length - 2)) (slotUnitL1 G pos v ((vSlots G pos v).length - 1))
        ⟨((slotUnitL1 G pos v ((vSlots G pos v).length - 3)).x +
            (slotUnitL1 G pos v ((vSlots G pos v).length - 2)).x) / 2,
         ((slotUnitL1 G pos v ((vSlots G pos v).length - 3)).y +
            (slotUnitL1 G pos v ((vSlots G pos v).length - 2)).y) / 2⟩
        (reduceRadR pos) hR.2.1 hd12 hdiff12 hmx hmy

/-! #### 4.3c Rational CCW Cone Order & `H₃` Wedge Separation -/

/-- Upper half-plane predicate on `RatPoint`: `y > 0 ∨ (y = 0 ∧ x ≥ 0)`. -/
def upperHalfRat (a : RatPoint) : Bool :=
  decide (0 < a.y ∨ (a.y = 0 ∧ 0 ≤ a.x))

/-- Strict cyclic CCW ray order on `ℚ² \ {0}` starting at `(1, 0)`. -/
def ccwLtRat (a b : RatPoint) : Bool :=
  if upperHalfRat a != upperHalfRat b then upperHalfRat a else decide (0 < ratDet a b)

/-- Non-strict cyclic CCW ray order on `ℚ² \ {0}` starting at `(1, 0)`. -/
def ccwLeRat (a b : RatPoint) : Bool :=
  if upperHalfRat a != upperHalfRat b then upperHalfRat a else decide (0 ≤ ratDet a b)

private theorem upperHalfRat_unitL1 {a : GridPoint} (ha : a ≠ ⟨0, 0⟩) :
    upperHalfRat (unitL1 a) = upperHalfGP a := by
  have hp : (0 : Rat) < (l1NormGP a : Rat) := by exact_mod_cast l1NormGP_pos ha
  unfold upperHalfRat upperHalfGP unitL1; dsimp only
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
  have hy_lt : 0 < (a.y : Rat) / (l1NormGP a : Rat) ↔ 0 < a.y := by
    rw [lt_div_iff₀ hp, zero_mul]; exact_mod_cast Iff.rfl
  have hy_eq : (a.y : Rat) / (l1NormGP a : Rat) = 0 ↔ a.y = 0 := by
    rw [div_eq_zero_iff, or_iff_left (ne_of_gt hp)]; exact_mod_cast Iff.rfl
  have hx_le : 0 ≤ (a.x : Rat) / (l1NormGP a : Rat) ↔ 0 ≤ a.x := by
    rw [le_div_iff₀ hp, zero_mul]; exact_mod_cast Iff.rfl
  simp only [hy_lt, hy_eq, hx_le]

private theorem ccwLtRat_unitL1 {a b : GridPoint} (ha : a ≠ ⟨0, 0⟩) (hb : b ≠ ⟨0, 0⟩) :
    ccwLtRat (unitL1 a) (unitL1 b) = ccwLtGP a b := by
  have ha' : (0 : Rat) < l1NormGP a := by exact_mod_cast l1NormGP_pos ha
  have hb' : (0 : Rat) < l1NormGP b := by exact_mod_cast l1NormGP_pos hb
  unfold ccwLtRat ccwLtGP
  rw [upperHalfRat_unitL1 ha, upperHalfRat_unitL1 hb]
  split_ifs
  · rfl
  · apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    rw [ratDet_unitL1, lt_div_iff₀ (mul_pos ha' hb'), zero_mul]
    exact_mod_cast Iff.rfl

private theorem ccwLeRat_not_lt_symm {a b : RatPoint} :
    ccwLeRat a b = true ↔ ccwLtRat b a = false := by
  unfold ccwLeRat ccwLtRat
  by_cases hu : upperHalfRat a = upperHalfRat b
  · simp only [hu, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
      decide_eq_false_iff_not]
    have hflip : ratDet b a = -ratDet a b := by unfold ratDet; ring
    exact ⟨fun h hlt => by linarith, fun h => by linarith⟩
  · have h1 : (upperHalfRat a != upperHalfRat b) = true := bne_iff_ne.mpr hu
    have h2 : (upperHalfRat b != upperHalfRat a) = true := bne_iff_ne.mpr (Ne.symm hu)
    simp only [h1, h2, ↓reduceIte]
    cases ha : upperHalfRat a <;> cases hb : upperHalfRat b
    · exact absurd (ha.trans hb.symm) hu
    · exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
    · exact absurd (ha.trans hb.symm) hu

private theorem ccwLtRat_not_le_symm {a b : RatPoint} :
    ccwLtRat a b = true ↔ ccwLeRat b a = false :=
  ⟨fun h => Bool.eq_false_iff.mpr fun h' => absurd h (Bool.eq_false_iff.mp (ccwLeRat_not_lt_symm.mp h')),
   fun h => by cases hc : ccwLtRat a b; exact False.elim (Bool.eq_false_iff.mp h (ccwLeRat_not_lt_symm.mpr hc)); rfl⟩

private theorem upperHalfRat_sign_props {p : RatPoint} (hp : p ≠ ⟨0, 0⟩) :
    (upperHalfRat p = true → 0 ≤ p.y ∧ (p.y = 0 → 0 < p.x)) ∧
    (upperHalfRat p = false → 0 ≤ -p.y ∧ (-p.y = 0 → 0 < -p.x)) := by
  constructor
  · intro h
    simp only [upperHalfRat, decide_eq_true_eq] at h
    rcases h with hy | ⟨hy0, hx0⟩
    · exact ⟨le_of_lt hy, fun h0 => absurd h0 (ne_of_gt hy)⟩
    · refine ⟨le_of_eq hy0.symm, fun _ => lt_of_le_of_ne hx0 fun h => ?_⟩
      exact hp (by rcases p with ⟨px, py⟩; exact congrArg₂ RatPoint.mk h.symm hy0)
  · intro h
    simp only [upperHalfRat, decide_eq_false_iff_not, not_or, not_and, not_lt, not_le] at h
    exact ⟨neg_nonneg.mpr h.1, fun h0 => neg_pos.mpr (h.2 (neg_eq_zero.mp h0))⟩

private theorem ratDet_le_trans_nonneg_y {x y z : RatPoint}
    (hx : 0 ≤ x.y) (hy : 0 ≤ y.y) (hz : 0 ≤ z.y)
    (hx0 : x.y = 0 → 0 < x.x) (hy0 : y.y = 0 → 0 < y.x)
    (hxy : 0 ≤ ratDet x y) (hyz : 0 ≤ ratDet y z) : 0 ≤ ratDet x z := by
  unfold ratDet at hxy hyz ⊢
  rcases lt_or_eq_of_le hy with hy_pos | hy_eq
  · have hid : y.y * (x.x * z.y - x.y * z.x) =
        z.y * (x.x * y.y - x.y * y.x) + x.y * (y.x * z.y - y.y * z.x) := by ring
    have hp : 0 ≤ z.y * (x.x * y.y - x.y * y.x) + x.y * (y.x * z.y - y.y * z.x) :=
      add_nonneg (mul_nonneg hz hxy) (mul_nonneg hx hyz)
    exact nonneg_of_mul_nonneg_right (hid ▸ hp) hy_pos
  · have hyx_pos := hy0 hy_eq.symm
    rw [← hy_eq, mul_zero] at hxy
    have hx_le : x.y ≤ 0 := by
      by_contra hlt; have := mul_pos (lt_of_not_ge hlt) hyx_pos; linarith
    have hx_eq : x.y = 0 := le_antisymm hx_le hx
    rw [hx_eq, zero_mul, sub_zero]
    exact mul_nonneg (le_of_lt (hx0 hx_eq)) hz

/-- Transitivity of `ccwLeRat` on nonzero rational vectors. -/
theorem ccwLeRat_trans {a b c : RatPoint}
    (ha0 : a ≠ ⟨0, 0⟩) (hb0 : b ≠ ⟨0, 0⟩) (hc0 : c ≠ ⟨0, 0⟩)
    (hab : ccwLeRat a b = true) (hbc : ccwLeRat b c = true) :
    ccwLeRat a c = true := by
  have ha_s := upperHalfRat_sign_props ha0; have hb_s := upperHalfRat_sign_props hb0
  have hc_s := upperHalfRat_sign_props hc0; unfold ccwLeRat at hab hbc ⊢
  cases hua : upperHalfRat a <;> cases hub : upperHalfRat b <;> cases huc : upperHalfRat c
  · rw [hua, hub] at hab; rw [hub, huc] at hbc
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hab hbc ⊢
    obtain ⟨ha1, ha2⟩ := ha_s.2 hua; obtain ⟨hb1, hb2⟩ := hb_s.2 hub; obtain ⟨hc1, _⟩ := hc_s.2 huc
    have hneg : ∀ p q : RatPoint, ratDet ⟨-p.x, -p.y⟩ ⟨-q.x, -q.y⟩ = ratDet p q := fun p q => by unfold ratDet; ring
    rw [← hneg a c]
    exact ratDet_le_trans_nonneg_y ha1 hb1 hc1 ha2 hb2 (by rw [hneg]; exact hab) (by rw [hneg]; exact hbc)
  · rw [hub, huc] at hbc; cases hbc
  · rw [hua, hub] at hab; cases hab
  · rw [hua, hub] at hab; cases hab
  · rfl
  · rw [hub, huc] at hbc; cases hbc
  · rfl
  · rw [hua, hub] at hab; rw [hub, huc] at hbc
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hab hbc ⊢
    obtain ⟨ha1, ha2⟩ := ha_s.1 hua; obtain ⟨hb1, hb2⟩ := hb_s.1 hub; obtain ⟨hc1, _⟩ := hc_s.1 huc
    exact ratDet_le_trans_nonneg_y ha1 hb1 hc1 ha2 hb2 hab hbc

/-- Mixed transitivity `ccwLeRat a b` and `ccwLtRat b c` implies `ccwLtRat a c`. -/
theorem ccwLeRat_lt_trans {a b c : RatPoint}
    (ha0 : a ≠ ⟨0, 0⟩) (hb0 : b ≠ ⟨0, 0⟩) (hc0 : c ≠ ⟨0, 0⟩)
    (hab : ccwLeRat a b = true) (hbc : ccwLtRat b c = true) :
    ccwLtRat a c = true := by
  rw [ccwLtRat_not_le_symm] at hbc ⊢
  rw [Bool.eq_false_iff] at hbc ⊢
  intro hca; exact hbc (ccwLeRat_trans hc0 ha0 hb0 hca hab)

/-- Mixed transitivity `ccwLtRat a b` and `ccwLeRat b c` implies `ccwLtRat a c`. -/
theorem ccwLtRat_le_trans {a b c : RatPoint}
    (ha0 : a ≠ ⟨0, 0⟩) (hb0 : b ≠ ⟨0, 0⟩) (hc0 : c ≠ ⟨0, 0⟩)
    (hab : ccwLtRat a b = true) (hbc : ccwLeRat b c = true) :
    ccwLtRat a c = true := by
  rw [ccwLtRat_not_le_symm] at hab ⊢
  rw [Bool.eq_false_iff] at hab ⊢
  intro hca; exact hab (ccwLeRat_trans hb0 hc0 ha0 hbc hca)

private theorem ccwLtRat_imp_ccwLeRat {a b : RatPoint} (h : ccwLtRat a b = true) :
    ccwLeRat a b = true := by
  unfold ccwLtRat at h; unfold ccwLeRat
  split_ifs at h ⊢
  · exact h
  · exact decide_eq_true (le_of_lt (of_decide_eq_true h))

/-- Transitivity of strict rational CCW order `ccwLtRat`. -/
theorem ccwLtRat_trans {a b c : RatPoint}
    (ha0 : a ≠ ⟨0, 0⟩) (hb0 : b ≠ ⟨0, 0⟩) (hc0 : c ≠ ⟨0, 0⟩)
    (hab : ccwLtRat a b = true) (hbc : ccwLtRat b c = true) :
    ccwLtRat a c = true :=
  ccwLtRat_le_trans ha0 hb0 hc0 hab (ccwLtRat_imp_ccwLeRat hbc)

private theorem conv_ccw_between (a b : RatPoint) (α β : Rat)
    (ha : a ≠ ⟨0, 0⟩) (hb : b ≠ ⟨0, 0⟩) (hdet : 0 < ratDet a b)
    (hccw : ccwLtRat a b = true) (hb_ne : ¬(b.y = 0 ∧ 0 < b.x))
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : 0 < α + β) :
    let z : RatPoint := ⟨α * a.x + β * b.x, α * a.y + β * b.y⟩
    z ≠ ⟨0, 0⟩ ∧ ccwLeRat a z = true ∧ ccwLeRat z b = true ∧
      (0 < β → ccwLtRat a z = true ∧ ¬(z.y = 0 ∧ 0 < z.x)) ∧
      (0 < α → ccwLtRat z b = true) := by
  intro z
  have hda : ratDet a z = β * ratDet a b := by unfold z ratDet; ring
  have hdb : ratDet z b = α * ratDet a b := by unfold z ratDet; ring
  have hnz : z ≠ ⟨0, 0⟩ := by
    intro hz
    have h0a : ratDet a z = 0 := by rw [hz]; unfold ratDet; ring
    have h0b : ratDet z b = 0 := by rw [hz]; unfold ratDet; ring
    have hba : α * ratDet a b + β * ratDet a b = 0 := by linarith
    have hpos : 0 < (α + β) * ratDet a b := mul_pos hsum hdet
    linarith
  have hdaz_nn : 0 ≤ ratDet a z := by rw [hda]; exact mul_nonneg hβ hdet.le
  have hdzb_nn : 0 ≤ ratDet z b := by rw [hdb]; exact mul_nonneg hα hdet.le
  have hdaz_pos : 0 < β → 0 < ratDet a z := fun h => by rw [hda]; exact mul_pos h hdet
  have hdzb_pos : 0 < α → 0 < ratDet z b := fun h => by rw [hdb]; exact mul_pos h hdet
  refine ⟨hnz, ?_⟩
  unfold ccwLtRat at hccw
  cases hua : upperHalfRat a <;> cases hub : upperHalfRat b
  · simp only [hua, hub, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hccw
    have hua' := (upperHalfRat_sign_props ha).2 hua; have hub' := (upperHalfRat_sign_props hb).2 hub
    have hay_le : a.y ≤ 0 := neg_nonneg.mp hua'.1; have hby_le : b.y ≤ 0 := neg_nonneg.mp hub'.1
    have hax_neg : a.y = 0 → a.x < 0 := fun h0 => neg_pos.mp (hua'.2 (neg_eq_zero.mpr h0))
    have hbx_neg : b.y = 0 → b.x < 0 := fun h0 => neg_pos.mp (hub'.2 (neg_eq_zero.mpr h0))
    have huz : upperHalfRat z = false := by
      unfold upperHalfRat; simp only [decide_eq_false_iff_not, not_or, not_and, not_lt, not_le]
      refine ⟨add_nonpos (mul_nonpos_of_nonneg_of_nonpos hα hay_le) (mul_nonpos_of_nonneg_of_nonpos hβ hby_le),
        fun hzy0 => ?_⟩
      have ha_nn : α * a.y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα hay_le
      have hb_nn : β * b.y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ hby_le
      change α * a.y + β * b.y = 0 at hzy0; change α * a.x + β * b.x < 0
      rcases eq_or_ne α 0 with rfl | ha_ne
      · have hβp : 0 < β := lt_of_le_of_ne hβ (Ne.symm (by linarith))
        have hb0 : b.y = 0 := (mul_eq_zero.mp (by linarith)).resolve_left (ne_of_gt hβp)
        rw [zero_mul, zero_add]; exact mul_neg_of_pos_of_neg hβp (hbx_neg hb0)
      · rcases eq_or_ne β 0 with rfl | hb_ne'
        · have hαp : 0 < α := lt_of_le_of_ne hα (Ne.symm ha_ne)
          have ha0 : a.y = 0 := (mul_eq_zero.mp (by linarith)).resolve_left (ne_of_gt hαp)
          rw [zero_mul, add_zero]; exact mul_neg_of_pos_of_neg hαp (hax_neg ha0)
        · have ha0 : a.y = 0 := (mul_eq_zero.mp (by linarith)).resolve_left ha_ne
          have hb0 : b.y = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hb_ne'
          unfold ratDet at hdet; rw [ha0, hb0] at hdet; linarith
    have hz_ne : ¬(z.y = 0 ∧ 0 < z.x) := fun ⟨hy, hx⟩ => by
      have huz' := huz; simp only [upperHalfRat, decide_eq_false_iff_not, not_or, not_and, not_lt, not_le] at huz'
      linarith [huz'.2 hy]
    simp only [ccwLeRat, ccwLtRat, hua, hub, huz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      decide_eq_true_eq]
    exact ⟨hdaz_nn, hdzb_nn, fun hβp => ⟨hdaz_pos hβp, hz_ne⟩, hdzb_pos⟩
  · simp only [hua, hub, Bool.false_bne, ↓reduceIte] at hccw; cases hccw
  · have hua' := (upperHalfRat_sign_props ha).1 hua; have hub' := (upperHalfRat_sign_props hb).2 hub
    have hby_le : b.y ≤ 0 := neg_nonneg.mp hub'.1
    have ha_y : 0 < a.y := by
      rcases lt_or_eq_of_le hua'.1 with h | ha0; exact h
      have hax_p := hua'.2 ha0.symm; unfold ratDet at hdet; rw [← ha0, zero_mul] at hdet
      have hby_p : 0 < b.y := pos_of_mul_pos_right (by linarith) hax_p.le; linarith
    have hz_ne : 0 < β → ¬(z.y = 0 ∧ 0 < z.x) := fun hβp ⟨hzy, hzx⟩ => by
      have h1 : 0 < ratDet a z := hdaz_pos hβp; unfold ratDet at h1; rw [hzy, mul_zero, zero_sub] at h1
      have := mul_pos ha_y hzx; linarith
    cases huz : upperHalfRat z <;> simp only [ccwLeRat, ccwLtRat, hua, hub, huz, bne_self_eq_false,
      Bool.false_eq_true, Bool.true_bne, Bool.not_false, ↓reduceIte, decide_eq_true_eq]
    · exact ⟨trivial, hdzb_nn, fun hβp => ⟨trivial, hz_ne hβp⟩, hdzb_pos⟩
    · exact ⟨hdaz_nn, trivial, fun hβp => ⟨hdaz_pos hβp, hz_ne hβp⟩, fun _ => trivial⟩
  · simp only [hua, hub, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hccw
    have hua' := (upperHalfRat_sign_props ha).1 hua; have hub' := (upperHalfRat_sign_props hb).1 hub
    have hb_y : 0 < b.y := by
      rcases lt_or_eq_of_le hub'.1 with h | hy0; exact h; exact absurd ⟨hy0.symm, hub'.2 hy0.symm⟩ hb_ne
    have huz : upperHalfRat z = true := by
      unfold upperHalfRat; simp only [decide_eq_true_eq]
      rcases lt_or_eq_of_le (add_nonneg (mul_nonneg hα hua'.1) (mul_nonneg hβ hb_y.le)) with hp | h0
      · exact Or.inl hp
      · right; refine ⟨h0.symm, ?_⟩
        have hzy0 : α * a.y + β * b.y = 0 := h0.symm
        have hbnz : β * b.y = 0 := by have := mul_nonneg hα hua'.1; have := mul_nonneg hβ hb_y.le; linarith
        have hβ0 : β = 0 := (mul_eq_zero.mp hbnz).resolve_right (ne_of_gt hb_y)
        have ha0 : a.y = 0 := (mul_eq_zero.mp (by rw [hβ0, zero_mul, add_zero] at hzy0; exact hzy0)).resolve_left
          (ne_of_gt (lt_of_le_of_ne hα (Ne.symm (by linarith))))
        change 0 ≤ α * a.x + β * b.x; rw [hβ0, zero_mul, add_zero]; exact mul_nonneg hα (hua'.2 ha0).le
    simp only [ccwLeRat, ccwLtRat, hua, hub, huz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      decide_eq_true_eq]
    exact ⟨hdaz_nn, hdzb_nn, fun hβp => ⟨hdaz_pos hβp, fun ⟨hy0, _⟩ => by
      linarith [add_pos_of_nonneg_of_pos (mul_nonneg hα hua'.1) (mul_pos hβp hb_y)]⟩, hdzb_pos⟩

/-- Cramer's rule wedge containment: nonnegative boundary determinants characterize CCW wedge membership. -/
theorem in_wedge_of_det (L R z : RatPoint) (hLR : 0 < ratDet L R)
    (hLz : 0 ≤ ratDet L z) (hzR : 0 ≤ ratDet z R) (hsum : 0 < ratDet L z + ratDet z R)
    (hccw : ccwLtRat L R = true) (hL0 : L ≠ ⟨0, 0⟩) (hR0 : R ≠ ⟨0, 0⟩)
    (hR_ne : ¬(R.y = 0 ∧ 0 < R.x)) :
    z ≠ ⟨0, 0⟩ ∧ ccwLeRat L z = true ∧ ccwLeRat z R = true ∧
      (0 < ratDet L z → ccwLtRat L z = true) ∧ (0 < ratDet z R → ccwLtRat z R = true) := by
  have hne : ratDet L R ≠ 0 := ne_of_gt hLR
  set α : Rat := ratDet z R / ratDet L R
  set β : Rat := ratDet L z / ratDet L R
  have hz_eq : z = ⟨α * L.x + β * R.x, α * L.y + β * R.y⟩ := by
    have hcx : α * L.x + β * R.x = (ratDet z R * L.x + ratDet L z * R.x) / ratDet L R := by
      dsimp only [α, β]; ring
    have hcy : α * L.y + β * R.y = (ratDet z R * L.y + ratDet L z * R.y) / ratDet L R := by
      dsimp only [α, β]; ring
    have hid1 : ratDet z R * L.x + ratDet L z * R.x = z.x * ratDet L R := by
      unfold ratDet; ring
    have hid2 : ratDet z R * L.y + ratDet L z * R.y = z.y * ratDet L R := by
      unfold ratDet; ring
    rcases z with ⟨zx, zy⟩
    congr 1
    · rw [hcx, hid1]; exact (mul_div_cancel_right₀ zx hne).symm
    · rw [hcy, hid2]; exact (mul_div_cancel_right₀ zy hne).symm
  have hb := conv_ccw_between L R α β hL0 hR0 hLR hccw hR_ne
    (div_nonneg hzR hLR.le) (div_nonneg hLz hLR.le)
    (by dsimp only [α, β]; rw [← add_div]; exact div_pos (by linarith) hLR)
  rw [← hz_eq] at hb
  exact ⟨hb.1, hb.2.1, hb.2.2.1,
    fun h => (hb.2.2.2.1 (div_pos h hLR)).1,
    fun h => hb.2.2.2.2 (div_pos h hLR)⟩

/-- Midpoint bisector ray direction between adjacent slots `c + 1` and `c + 2`. -/
def midSlotVec {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (v : Fin n) (c : Nat) : RatPoint :=
  ⟨((slotUnitL1 G pos v (c + 1)).x + (slotUnitL1 G pos v (c + 2)).x) / 2,
   ((slotUnitL1 G pos v (c + 1)).y + (slotUnitL1 G pos v (c + 2)).y) / 2⟩

/-- Left bounding ray `L_t` of copy `t` around high-degree vertex `v`. -/
def wedgeL {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (v : Fin n) (t : Nat) : RatPoint :=
  if t = 0 then slotUnitL1 G pos v 0 else midSlotVec G pos v (t - 1)

/-- Right bounding ray `R_t` of copy `t` around high-degree vertex `v`. -/
def wedgeR {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (v : Fin n) (k t : Nat) : RatPoint :=
  if t + 1 < k - 2 then midSlotVec G pos v t else slotUnitL1 G pos v (k - 1)

private theorem slotUnitL1_nz_ccw {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (hval : ValidDrawing G pos) (hzero : crossingCount G pos = 0) (v : Fin n) :
    (∀ j, j < (vSlots G pos v).length →
      slotUnitL1 G pos v j ≠ ⟨0, 0⟩ ∧
      (0 < j → ¬((slotUnitL1 G pos v j).y = 0 ∧ 0 < (slotUnitL1 G pos v j).x))) ∧
    (∀ j₁ j₂, j₁ < j₂ → j₂ < (vSlots G pos v).length →
      ccwLtRat (slotUnitL1 G pos v j₁) (slotUnitL1 G pos v j₂) = true) := by
  let slots := vSlots G pos v
  obtain ⟨hnz, hpw, _⟩ := vSlots_pairwise_nonzero G pos hval hzero v
  have hfe := (vSlots_first_east G pos hval hzero v).2.2
  have hunit_nz : ∀ a : GridPoint, a ≠ ⟨0, 0⟩ → unitL1 a ≠ ⟨0, 0⟩ := fun a ha heq => by
    have h1 := ratL1_unitL1 ha
    rw [heq] at h1; unfold ratL1 at h1; dsimp only at h1
    rw [abs_zero, add_zero] at h1; exact absurd h1 zero_ne_one
  refine ⟨fun j hj => ?_, fun j₁ j₂ hlt hj2 => ?_⟩
  · have ha := hnz _ (List.getElem_mem hj)
    rw [slotUnitL1_eq G pos v hj]
    refine ⟨hunit_nz _ ha, fun hj0 ⟨hy, hx⟩ => ?_⟩
    have hp := (l1NormGP_pos ha)
    have hnorm : (0 : Rat) < l1NormGP slots[j].1 := by exact_mod_cast hp
    unfold unitL1 at hy hx; dsimp only at hy hx
    have hy0 : slots[j].1.y = 0 := by
      have : ((slots[j].1.y : Rat) / (l1NormGP slots[j].1 : Rat)) * (l1NormGP slots[j].1 : Rat) = 0 := by
        rw [hy, zero_mul]
      rw [div_mul_cancel₀ _ (ne_of_gt hnorm)] at this; exact_mod_cast this
    have hx0 : 0 < slots[j].1.x := by
      have hx' : 0 < (slots[j].1.x : Rat) := by
        have := mul_pos hx hnorm; rwa [div_mul_cancel₀ _ (ne_of_gt hnorm)] at this
      exact_mod_cast hx'
    exact hfe j hj hj0 ⟨hy0, hx0⟩
  · have hj1 : j₁ < slots.length := by dsimp only [slots]; omega
    rw [slotUnitL1_eq G pos v hj1, slotUnitL1_eq G pos v hj2,
      ccwLtRat_unitL1 (hnz _ (List.getElem_mem hj1)) (hnz _ (List.getElem_mem hj2))]
    exact List.pairwise_iff_getElem.mp hpw j₁ j₂ hj1 hj2 hlt

private theorem midSlotVec_props {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (hval : ValidDrawing G pos) (hzero : crossingCount G pos = 0) (v : Fin n)
    (c : Nat) (hc : c + 2 < (vSlots G pos v).length) :
    let m := midSlotVec G pos v c
    m ≠ ⟨0, 0⟩ ∧ ¬(m.y = 0 ∧ 0 < m.x) ∧
      ccwLtRat (slotUnitL1 G pos v (c + 1)) m = true ∧
      ccwLtRat m (slotUnitL1 G pos v (c + 2)) = true ∧
      0 < ratDet (slotUnitL1 G pos v (c + 1)) m ∧
      0 < ratDet m (slotUnitL1 G pos v (c + 2)) := by
  intro m; let su := slotUnitL1 G pos v
  obtain ⟨hpnz, hpccw⟩ := slotUnitL1_nz_ccw G pos hval hzero v
  have h1 := hpnz (c + 1) (by omega); have h2 := hpnz (c + 2) (by omega)
  have hccw := hpccw (c + 1) (c + 2) (by omega) hc
  have hdet := (slotUnitL1_consec G pos hval hzero v (c + 1) hc).1
  have hb := conv_ccw_between (su (c + 1)) (su (c + 2))
    (1 / 2) (1 / 2) h1.1 h2.1 hdet hccw (h2.2 (by omega)) (by norm_num) (by norm_num) (by norm_num)
  have hm_eq : m = ⟨(1 / 2) * (su (c + 1)).x + (1 / 2) * (su (c + 2)).x,
      (1 / 2) * (su (c + 1)).y + (1 / 2) * (su (c + 2)).y⟩ := by
    unfold m su midSlotVec; congr 1 <;> ring
  rw [hm_eq]
  have hd1_eq : ratDet (su (c + 1)) m = ratDet (su (c + 1)) (su (c + 2)) / 2 := by
    unfold m su midSlotVec ratDet; ring
  have hd2_eq : ratDet m (su (c + 2)) = ratDet (su (c + 1)) (su (c + 2)) / 2 := by
    unfold m su midSlotVec ratDet; ring
  refine ⟨hb.1, (hb.2.2.2.1 (by norm_num)).2, (hb.2.2.2.1 (by norm_num)).1,
    hb.2.2.2.2 (by norm_num), ?_, ?_⟩
  · rw [← hm_eq, hd1_eq]; exact div_pos hdet (by norm_num)
  · rw [← hm_eq, hd2_eq]; exact div_pos hdet (by norm_num)

/-- Strict CCW ordering of wedge boundary rays `L_t < R_t` and non-decreasing chain order `R_{t₁} ≤ L_{t₂}`. -/
theorem wedge_order_props {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (hval : ValidDrawing G pos) (hzero : crossingCount G pos = 0) (v : Fin n)
    (h5 : 5 ≤ deg G v) :
    let k := (vSlots G pos v).length
    (∀ t, t < k - 2 →
      let L := wedgeL G pos v t; let R := wedgeR G pos v k t
      L ≠ ⟨0, 0⟩ ∧ R ≠ ⟨0, 0⟩ ∧ ¬(R.y = 0 ∧ 0 < R.x) ∧
      0 < ratDet L R ∧ ccwLtRat L R = true) ∧
    (∀ t₁ t₂, t₁ < t₂ → t₂ < k - 2 →
      ccwLeRat (wedgeR G pos v k t₁) (wedgeL G pos v t₂) = true ∧
      (t₁ + 1 < t₂ → ccwLtRat (wedgeR G pos v k t₁) (wedgeL G pos v t₂) = true)) := by
  intro k; let su := slotUnitL1 G pos v; let ms := midSlotVec G pos v
  have hk5 : 5 ≤ k := vSlots_length_ge_5 G pos v h5
  obtain ⟨hpnz, hpccw⟩ := slotUnitL1_nz_ccw G pos hval hzero v
  have hmid_ccw_lt : ∀ c₁ c₂, c₁ < c₂ → c₂ + 2 < k → ccwLtRat (ms c₁) (ms c₂) = true := fun c₁ c₂ hlt hc2 => by
    have hm1 := midSlotVec_props G pos hval hzero v c₁ (by omega)
    have hm2 := midSlotVec_props G pos hval hzero v c₂ hc2
    have hmid_mid : ccwLeRat (su (c₁ + 2)) (su (c₂ + 1)) = true := by
      rcases Nat.eq_or_lt_of_le (show c₁ + 2 ≤ c₂ + 1 by omega) with heq | hlt'
      · rw [heq]; unfold ccwLeRat; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
        unfold ratDet; linarith
      · exact ccwLtRat_imp_ccwLeRat (hpccw _ _ hlt' (by omega))
    exact ccwLtRat_trans hm1.1 (hpnz (c₁ + 2) (by omega)).1 hm2.1 hm1.2.2.2.1
      (ccwLeRat_lt_trans (hpnz (c₁ + 2) (by omega)).1 (hpnz (c₂ + 1) (by omega)).1 hm2.1 hmid_mid hm2.2.2.1)
  have hsingle : ∀ t, t < k - 2 →
      let L := wedgeL G pos v t; let R := wedgeR G pos v k t
      L ≠ ⟨0, 0⟩ ∧ R ≠ ⟨0, 0⟩ ∧ ¬(R.y = 0 ∧ 0 < R.x) ∧ 0 < ratDet L R ∧ ccwLtRat L R = true := fun t ht => by
    unfold wedgeL wedgeR
    by_cases ht0 : t = 0
    · simp only [ht0, show 0 + 1 < k - 2 by omega, ↓reduceIte]
      have h0 := hpnz 0 (by omega); have h1 := hpnz 1 (by omega)
      have hm0 := midSlotVec_props G pos hval hzero v 0 (by omega)
      have hdet : 0 < ratDet (su 0) (ms 0) := by
        have hd1 := (slotUnitL1_consec G pos hval hzero v 0 (by omega)).1
        have hd2 := slotUnitL1_three_det_nonneg G pos hval hzero v 0 (by omega)
        rw [show ratDet (su 0) (ms 0) = (ratDet (su 0) (su 1) + ratDet (su 0) (su 2)) / 2 by
          unfold su ms midSlotVec ratDet; ring]; linarith
      exact ⟨h0.1, hm0.1, hm0.2.1, hdet, ccwLtRat_trans h0.1 h1.1 hm0.1 (hpccw 0 1 (by omega) (by omega)) hm0.2.2.1⟩
    · by_cases htl : t + 1 < k - 2
      · simp only [ht0, htl, ↓reduceIte]
        have hm0 := midSlotVec_props G pos hval hzero v (t - 1) (by omega)
        have hm1 := midSlotVec_props G pos hval hzero v t (by omega)
        have hdet : 0 < ratDet (ms (t - 1)) (ms t) := by
          have hd1 := (slotUnitL1_consec G pos hval hzero v t (by omega)).1
          have hd2 := (slotUnitL1_consec G pos hval hzero v (t + 1) (by omega)).1
          have hd3 := slotUnitL1_three_det_nonneg G pos hval hzero v t (by omega)
          rw [show ratDet (ms (t - 1)) (ms t) =
              (ratDet (su t) (su (t + 1)) + ratDet (su t) (su (t + 2)) + ratDet (su (t + 1)) (su (t + 2))) / 4 by
            unfold su ms midSlotVec ratDet; rw [show t - 1 + 1 = t by omega, show t - 1 + 2 = t + 1 by omega]; ring]
          linarith
        exact ⟨hm0.1, hm1.1, hm1.2.1, hdet, hmid_ccw_lt (t - 1) t (by omega) (by omega)⟩
      · simp only [ht0, htl, ↓reduceIte]
        have hm := midSlotVec_props G pos hval hzero v (t - 1) (by omega); have hl := hpnz (k - 1) (by omega)
        have hdet : 0 < ratDet (ms (t - 1)) (su (k - 1)) := by
          have hd1 := (slotUnitL1_consec G pos hval hzero v (k - 2) (by omega)).1
          have hd2 := slotUnitL1_three_det_nonneg G pos hval hzero v (k - 3) (by omega)
          rw [show k - 2 + 1 = k - 1 by omega] at hd1; rw [show k - 3 + 2 = k - 1 by omega] at hd2
          rw [show ratDet (ms (t - 1)) (su (k - 1)) =
              (ratDet (su (k - 3)) (su (k - 1)) + ratDet (su (k - 2)) (su (k - 1))) / 2 by
            unfold su ms midSlotVec ratDet
            rw [show t - 1 + 1 = k - 3 by omega, show t - 1 + 2 = k - 2 by omega]; ring]
          linarith
        have hccw_end := ccwLtRat_trans hm.1 (hpnz (k - 2) (by omega)).1 hl.1
          (by rw [← show t - 1 + 2 = k - 2 by omega]; exact hm.2.2.2.1)
          (hpccw (k - 2) (k - 1) (by omega) (by omega))
        exact ⟨hm.1, hl.1, hl.2 (by omega), hdet, hccw_end⟩
  refine ⟨hsingle, fun t₁ t₂ h12 ht2 => ?_⟩
  unfold wedgeR wedgeL; simp only [show t₁ + 1 < k - 2 by omega, show t₂ ≠ 0 by omega, ↓reduceIte]
  rcases Nat.eq_or_lt_of_le (show t₁ ≤ t₂ - 1 by omega) with heq | hlt
  · rw [heq]; refine ⟨?_, fun h => by omega⟩
    unfold ccwLeRat; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    unfold ratDet; linarith
  · have hccw := hmid_ccw_lt t₁ (t₂ - 1) hlt (by omega)
    exact ⟨ccwLtRat_imp_ccwLeRat hccw, fun _ => hccw⟩

private theorem hubPosR_eq_midSlotVec {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (v : Fin n) (c : Nat) (hc : c + 2 < (vSlots G pos v).length) :
    hubPosR G pos v c =
      ⟨(gpToRat (pos v)).x + reduceHubR pos * (midSlotVec G pos v c).x,
       (gpToRat (pos v)).y + reduceHubR pos * (midSlotVec G pos v c).y⟩ := by
  have hc1 : c + 1 < (vSlots G pos v).length := by omega
  unfold hubPosR midSlotVec slotUnitL1
  simp only [hc, hc1, ↓reduceDIte]

private theorem ratDet_scale_self_l (s : Rat) (A : RatPoint) :
    ratDet ⟨s * A.x, s * A.y⟩ A = 0 := by unfold ratDet; ring

private theorem ratDet_scale_self_r (s : Rat) (A : RatPoint) :
    ratDet A ⟨s * A.x, s * A.y⟩ = 0 := by unfold ratDet; ring

private theorem ratDet_scale_pos_l {s : Rat} {A B : RatPoint} (hs : 0 < s) (hd : 0 < ratDet A B) :
    0 < ratDet ⟨s * A.x, s * A.y⟩ B := by
  rw [show ratDet ⟨s * A.x, s * A.y⟩ B = s * ratDet A B by unfold ratDet; ring]; exact mul_pos hs hd

private theorem ratDet_scale_pos_r {s : Rat} {A B : RatPoint} (hs : 0 < s) (hd : 0 < ratDet A B) :
    0 < ratDet A ⟨s * B.x, s * B.y⟩ := by
  rw [show ratDet A ⟨s * B.x, s * B.y⟩ = s * ratDet A B by unfold ratDet; ring]; exact mul_pos hs hd

/-- Boundary wedge determinant signs for the three triangle corners of `h3CopyTri G pos v k t`. -/
theorem h3CopyTri_wedge_dets {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (hval : ValidDrawing G pos) (hzero : crossingCount G pos = 0) (v : Fin n)
    (h5 : 5 ≤ deg G v) (t : Nat) (ht : t < (vSlots G pos v).length - 2) :
    let k := (vSlots G pos v).length
    let tri := h3CopyTri G pos v k t
    let O := gpToRat (pos v)
    let L := wedgeL G pos v t; let R := wedgeR G pos v k t
    let c₀ := ratVec O tri.1; let c₁ := ratVec O tri.2.1; let c₂ := ratVec O tri.2.2
    ratDet L c₀ = 0 ∧ 0 < ratDet c₀ R ∧
    0 < ratDet L c₁ ∧ 0 < ratDet c₁ R ∧
    0 < ratDet L c₂ ∧ ratDet c₂ R = 0 := by
  intro k tri O L R c₀ c₁ c₂
  let su := slotUnitL1 G pos v; let ms := midSlotVec G pos v
  have hk5 : 5 ≤ k := vSlots_length_ge_5 G pos v h5
  have hR := reduceRadR_bounds pos; have hLR := (wedge_order_props G pos hval hzero v h5).1 t ht
  unfold c₀ c₁ c₂ tri h3CopyTri L R wedgeL wedgeR
  by_cases ht0 : t = 0
  · have htl : 0 + 1 < k - 2 := by omega
    have htl' : 0 + 1 < (vSlots G pos v).length - 2 := htl
    simp only [ht0, htl, ↓reduceIte]
    rw [portPosR_eq_slotUnitL1 G pos v 0 (by omega), portPosR_eq_slotUnitL1 G pos v 1 (by omega),
      hubPosR_eq_midSlotVec G pos v 0 (by omega)]
    unfold ratVec; dsimp only [O]; simp only [add_sub_cancel_left]
    have hm := midSlotVec_props G pos hval hzero v 0 (by omega)
    have hLR' : 0 < ratDet (su 0) (ms 0) := by
      have h' := hLR.2.2.2.1; unfold wedgeL wedgeR at h'; rw [ht0] at h'; simp only [↓reduceIte, htl'] at h'; exact h'
    exact ⟨ratDet_scale_self_r _ _, ratDet_scale_pos_l hR.2.1 hLR',
      ratDet_scale_pos_r hR.2.1 (slotUnitL1_consec G pos hval hzero v 0 (by omega)).1,
      ratDet_scale_pos_l hR.2.1 hm.2.2.2.2.1, ratDet_scale_pos_r hR.1 hLR', ratDet_scale_self_l _ _⟩
  · by_cases htl : t + 1 < k - 2
    · have htl' : t + 1 < (vSlots G pos v).length - 2 := htl
      simp only [ht0, htl, ↓reduceIte]
      rw [hubPosR_eq_midSlotVec G pos v (t - 1) (by omega), portPosR_eq_slotUnitL1 G pos v (t + 1) (by omega),
        hubPosR_eq_midSlotVec G pos v t (by omega)]
      unfold ratVec; dsimp only [O]; simp only [add_sub_cancel_left]
      have hm0 := midSlotVec_props G pos hval hzero v (t - 1) (by omega)
      have hm1 := midSlotVec_props G pos hval hzero v t (by omega)
      have ha1 : t - 1 + 1 = t := by omega
      have ha2 : t - 1 + 2 = t + 1 := by omega
      rw [ha1, ha2] at hm0
      have hLR' : 0 < ratDet (ms (t - 1)) (ms t) := by
        have h' := hLR.2.2.2.1; unfold wedgeL wedgeR at h'; simp only [ht0, htl', ↓reduceIte] at h'; exact h'
      exact ⟨ratDet_scale_self_r _ _, ratDet_scale_pos_l hR.1 hLR',
        ratDet_scale_pos_r hR.2.1 hm0.2.2.2.2.2, ratDet_scale_pos_l hR.2.1 hm1.2.2.2.2.1,
        ratDet_scale_pos_r hR.1 hLR', ratDet_scale_self_l _ _⟩
    · have htl' : ¬(t + 1 < (vSlots G pos v).length - 2) := htl
      simp only [ht0, htl, ↓reduceIte]
      rw [hubPosR_eq_midSlotVec G pos v (t - 1) (by omega), portPosR_eq_slotUnitL1 G pos v (k - 2) (by omega),
        portPosR_eq_slotUnitL1 G pos v (k - 1) (by omega)]
      unfold ratVec; dsimp only [O]; simp only [add_sub_cancel_left]
      have hm := midSlotVec_props G pos hval hzero v (t - 1) (by omega)
      have ha2 : t - 1 + 2 = k - 2 := by omega
      rw [ha2] at hm
      have hLR' : 0 < ratDet (ms (t - 1)) (su (k - 1)) := by
        have h' := hLR.2.2.2.1; unfold wedgeL wedgeR at h'; simp only [ht0, htl', ↓reduceIte] at h'; exact h'
      have hc1_R : 0 < ratDet (su (k - 2)) (su (k - 1)) := by
        have := (slotUnitL1_consec G pos hval hzero v (k - 2) (by omega)).1
        rwa [show k - 2 + 1 = k - 1 by omega] at this
      exact ⟨ratDet_scale_self_r _ _, ratDet_scale_pos_l hR.1 hLR',
        ratDet_scale_pos_r hR.2.1 hm.2.2.2.2.2, ratDet_scale_pos_l hR.2.1 hc1_R,
        ratDet_scale_pos_r hR.2.1 hLR', ratDet_scale_self_l _ _⟩

private theorem h3Vert_wedge_rat (w₀ w₁ w₂ d₀R d₁L d₁R d₂L : Rat)
    (hw0 : 0 ≤ w₀) (hw1 : 0 ≤ w₁) (hw2 : 0 ≤ w₂) (hsum : w₀ + w₁ + w₂ = 1)
    (h0R : 0 < d₀R) (h1L : 0 < d₁L) (h1R : 0 < d₁R) (h2L : 0 < d₂L) :
    0 ≤ w₁ * d₁L + w₂ * d₂L ∧ 0 ≤ w₀ * d₀R + w₁ * d₁R ∧
    0 < (w₁ * d₁L + w₂ * d₂L) + (w₀ * d₀R + w₁ * d₁R) := by
  have hL : 0 ≤ w₁ * d₁L + w₂ * d₂L := add_nonneg (mul_nonneg hw1 h1L.le) (mul_nonneg hw2 h2L.le)
  have hR : 0 ≤ w₀ * d₀R + w₁ * d₁R := add_nonneg (mul_nonneg hw0 h0R.le) (mul_nonneg hw1 h1R.le)
  have hgt : 0 < w₀ ∨ 0 < w₁ ∨ 0 < w₂ := by by_contra h; push Not at h; linarith
  refine ⟨hL, hR, ?_⟩
  rcases hgt with h | h | h
  · exact add_pos_of_nonneg_of_pos hL (add_pos_of_pos_of_nonneg (mul_pos h h0R) (mul_nonneg hw1 h1R.le))
  · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos h h1L) (mul_nonneg hw2 h2L.le)) hR
  · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (mul_nonneg hw1 h1L.le) (mul_pos h h2L)) hR

/-- Wedge boundary determinant bounds for all `8` vertices of `H₃` copy `t` around `v`. -/
theorem h3Vert_wedge_dets {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (hval : ValidDrawing G pos) (hzero : crossingCount G pos = 0) (v : Fin n)
    (h5 : 5 ≤ deg G v) (t : Fin ((vSlots G pos v).length - 2)) (i : Fin 8) :
    let tri := h3CopyTri G pos v (vSlots G pos v).length t.val
    let z := ratVec (gpToRat (pos v)) (h3AffinePos tri.1 tri.2.1 tri.2.2 i)
    let L := wedgeL G pos v t.val; let R := wedgeR G pos v (vSlots G pos v).length t.val
    0 ≤ ratDet L z ∧ 0 ≤ ratDet z R ∧ 0 < ratDet L z + ratDet z R ∧
      (i ≠ 0 → 0 < ratDet L z) ∧ (i ≠ 2 → 0 < ratDet z R) := by
  intro tri z L R
  obtain ⟨h0L, h0R, h1L, h1R, h2L, h2R⟩ := h3CopyTri_wedge_dets G pos hval hzero v h5 t.val t.isLt
  set O := gpToRat (pos v)
  set c₀ := ratVec O tri.1; set c₁ := ratVec O tri.2.1; set c₂ := ratVec O tri.2.2
  have hb := h3_barycentric_weights i
  set w₂ : Rat := ((gjsDegSplitter3Pos i).y : Rat) / 20
  set w₁ : Rat := (2 * ((gjsDegSplitter3Pos i).x : Rat) - ((gjsDegSplitter3Pos i).y : Rat)) / 40
  set w₀ : Rat := 1 - w₁ - w₂
  obtain ⟨hw0, hw1, hw2, hw_strict⟩ := hb
  change 0 ≤ w₀ at hw0; change 0 ≤ w₁ at hw1; change 0 ≤ w₂ at hw2
  change 3 ≤ i.val → 0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂ at hw_strict
  have hlinL : ratDet L z = w₀ * ratDet L c₀ + w₁ * ratDet L c₁ + w₂ * ratDet L c₂ := by
    unfold z h3AffinePos c₀ c₁ c₂ ratVec ratDet w₀; ring
  have hlinR : ratDet z R = w₀ * ratDet c₀ R + w₁ * ratDet c₁ R + w₂ * ratDet c₂ R := by
    unfold z h3AffinePos c₀ c₁ c₂ ratVec ratDet w₀; ring
  change ratDet L c₀ = 0 at h0L; change 0 < ratDet c₀ R at h0R
  change 0 < ratDet L c₁ at h1L; change 0 < ratDet c₁ R at h1R
  change 0 < ratDet L c₂ at h2L; change ratDet c₂ R = 0 at h2R
  rw [hlinL, hlinR, h0L, h2R, mul_zero, zero_add, mul_zero, add_zero]
  obtain ⟨hL_nn, hR_nn, hsum⟩ := h3Vert_wedge_rat w₀ w₁ w₂
    (ratDet c₀ R) (ratDet L c₁) (ratDet c₁ R) (ratDet L c₂) hw0 hw1 hw2 (by unfold w₀; ring) h0R h1L h1R h2L
  refine ⟨hL_nn, hR_nn, hsum, fun hi0 => ?_, fun hi2 => ?_⟩
  · have hi_lt := i.isLt
    rcases (show i = 1 ∨ i = 2 ∨ 3 ≤ i.val by omega) with rfl | rfl | hi3
    · have hw : w₁ = 1 ∧ w₂ = 0 := by
        unfold w₁ w₂; rw [show gjsDegSplitter3Pos 1 = ⟨20, 0⟩ by decide]; norm_num
      rw [hw.1, hw.2]; linarith
    · have hw : w₁ = 0 ∧ w₂ = 1 := by
        unfold w₁ w₂; rw [show gjsDegSplitter3Pos 2 = ⟨10, 20⟩ by decide]; norm_num
      rw [hw.1, hw.2]; linarith
    · obtain ⟨_, hw1p, _⟩ := hw_strict hi3
      exact add_pos_of_pos_of_nonneg (mul_pos hw1p h1L) (mul_nonneg hw2 h2L.le)
  · have hi_lt := i.isLt
    rcases (show i = 0 ∨ i = 1 ∨ 3 ≤ i.val by omega) with rfl | rfl | hi3
    · have hw : w₀ = 1 ∧ w₁ = 0 := by
        unfold w₀ w₁ w₂; rw [show gjsDegSplitter3Pos 0 = ⟨0, 0⟩ by decide]; norm_num
      rw [hw.1, hw.2]; linarith
    · have hw : w₀ = 0 ∧ w₁ = 1 := by
        unfold w₀ w₁ w₂; rw [show gjsDegSplitter3Pos 1 = ⟨20, 0⟩ by decide]; norm_num
      rw [hw.1, hw.2]; linarith
    · obtain ⟨hw0p, _, _⟩ := hw_strict hi3
      exact add_pos_of_pos_of_nonneg (mul_pos hw0p h0R) (mul_nonneg hw1 h1R.le)

private theorem h3Seg_wedge_side {s x y : Rat} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ (1 - s) * x + s * y ∧ ((0 < x ∧ 0 < y) → 0 < (1 - s) * x + s * y) ∧
      (0 < s ∧ 0 < y → 0 < (1 - s) * x + s * y) ∧ (s < 1 ∧ 0 < x → 0 < (1 - s) * x + s * y) := by
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  refine ⟨add_nonneg (mul_nonneg h1s hx) (mul_nonneg hs0 hy), ?_, ?_, ?_⟩
  · rintro ⟨hxp, hyp⟩
    rcases lt_or_eq_of_le hs0 with hsp | rfl
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h1s hx) (mul_pos hsp hyp)
    · rw [sub_zero, one_mul, zero_mul, add_zero]; exact hxp
  · rintro ⟨hsp, hyp⟩; exact add_pos_of_nonneg_of_pos (mul_nonneg h1s hx) (mul_pos hsp hyp)
  · rintro ⟨hsl, hxp⟩; exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hsl) hxp) (mul_nonneg hs0 hy)

/-- Convex-combination wedge determinant bounds for any point on an `H₃` edge `(a, b)` inside copy `t`. -/
theorem h3Seg_wedge_dets {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (hval : ValidDrawing G pos) (hzero : crossingCount G pos = 0) (v : Fin n)
    (h5 : 5 ≤ deg G v) (t : Fin ((vSlots G pos v).length - 2)) (a b : Fin 8)
    (_hab : gjsDegSplitter3.adj a b = true) (s : Rat) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let tri := h3CopyTri G pos v (vSlots G pos v).length t.val
    let A := h3AffinePos tri.1 tri.2.1 tri.2.2 a
    let B := h3AffinePos tri.1 tri.2.1 tri.2.2 b
    let z := ratVec (gpToRat (pos v)) ⟨(1 - s) * A.x + s * B.x, (1 - s) * A.y + s * B.y⟩
    let L := wedgeL G pos v t.val; let R := wedgeR G pos v (vSlots G pos v).length t.val
    0 ≤ ratDet L z ∧ 0 ≤ ratDet z R ∧ 0 < ratDet L z + ratDet z R ∧
      ((a ≠ 0 ∧ b ≠ 0) ∨ (0 < s ∧ b ≠ 0) ∨ (s < 1 ∧ a ≠ 0) → 0 < ratDet L z) ∧
      ((a ≠ 2 ∧ b ≠ 2) ∨ (0 < s ∧ b ≠ 2) ∨ (s < 1 ∧ a ≠ 2) → 0 < ratDet z R) := by
  intro tri A B z L R
  have ha := h3Vert_wedge_dets G pos hval hzero v h5 t a
  have hb := h3Vert_wedge_dets G pos hval hzero v h5 t b
  set za := ratVec (gpToRat (pos v)) A; set zb := ratVec (gpToRat (pos v)) B
  have hlinL : ratDet L z = (1 - s) * ratDet L za + s * ratDet L zb := by unfold z za zb A B ratVec ratDet; ring
  have hlinR : ratDet z R = (1 - s) * ratDet za R + s * ratDet zb R := by unfold z za zb A B ratVec ratDet; ring
  rw [hlinL, hlinR]
  have hL_side := h3Seg_wedge_side hs0 hs1 ha.1 hb.1
  have hR_side := h3Seg_wedge_side hs0 hs1 ha.2.1 hb.2.1
  have hsum : 0 < ((1 - s) * ratDet L za + s * ratDet L zb) + ((1 - s) * ratDet za R + s * ratDet zb R) := by
    rw [show ((1 - s) * ratDet L za + s * ratDet L zb) + ((1 - s) * ratDet za R + s * ratDet zb R) =
      (1 - s) * (ratDet L za + ratDet za R) + s * (ratDet L zb + ratDet zb R) by ring]
    exact (h3Seg_wedge_side hs0 hs1 (add_nonneg ha.1 ha.2.1) (add_nonneg hb.1 hb.2.1)).2.1 ⟨ha.2.2.1, hb.2.2.1⟩
  refine ⟨hL_side.1, hR_side.1, hsum, ?_, ?_⟩
  · rintro (⟨ha0, hb0⟩ | ⟨hsp, hb0⟩ | ⟨hsl, ha0⟩)
    · exact hL_side.2.1 ⟨ha.2.2.2.1 ha0, hb.2.2.2.1 hb0⟩
    · exact hL_side.2.2.1 ⟨hsp, hb.2.2.2.1 hb0⟩
    · exact hL_side.2.2.2 ⟨hsl, ha.2.2.2.1 ha0⟩
  · rintro (⟨ha2, hb2⟩ | ⟨hsp, hb2⟩ | ⟨hsl, ha2⟩)
    · exact hR_side.2.1 ⟨ha.2.2.2.2 ha2, hb.2.2.2.2 hb2⟩
    · exact hR_side.2.2.1 ⟨hsp, hb.2.2.2.2 hb2⟩
    · exact hR_side.2.2.2 ⟨hsl, ha.2.2.2.2 ha2⟩

end PNP.GJS76DegreeReductionCore
