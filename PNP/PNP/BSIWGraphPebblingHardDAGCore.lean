/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GalesiThapenGameUpperBoundsAndSearch

/-!
# Index DAGs, Valiant Depth Reduction, and Black Pebbling for Tree-vs-DAG Resolution

This module provides the graph-theoretic layer used by the Ben-Sasson–Impagliazzo–Wigderson
(BSIW, *Combinatorica* 24(4):585–603, 2004, `doi:10.1007/s00493-004-0036-5`) comparison of
tree-like and general (DAG-like) resolution.

1. **Index DAGs (`IdxDAG`).** A DAG on the vertex set `{0, …, size - 1}` whose predecessor lists
   point to strictly smaller indices. Both resolution refutations (`DAGResProof`, see the
   simulation module) and pebbling DAGs (`PebDAG`, via `pebToIdxDAG`) are index DAGs.
2. **Cut heights (`IsCutHeight`).** A pair `(K, ht)` where `K` is a set of *cut* vertices and
   `ht` is a height function bounded by `D` that strictly increases along every edge whose tail
   is not cut. Any path that avoids `K` (except possibly at its last vertex) has fewer than `D`
   edges, so `(K, ht)` certifies that removing `K` reduces the depth below `D`.
3. **Valiant depth reduction (`valiant_depth_reduction`).** For every index DAG with
   `size ≤ 2 ^ r` and every `s ≤ r`, there is a cut set `K` with
   `K.card * (r - s + 1) ≤ s * edges.card` together with a cut height bounded by `2 ^ (r - s)`.
   The proof is Valiant's edge-type argument: label each edge by the highest bit in which the
   heights of its endpoints differ, delete the least frequent type, and contract that bit.
   The initial height is the vertex index itself, so no longest-path computation is needed.
4. **Black pebbling.** For the published `BlackPebTrace` of a `PebDAG`, the topological strategy
   pebbles every vertex in index order using `numVerts` pebbles (`topoBlackPebTrace`).
5. **Hard-to-pebble families (`HardBlackPebblingFamily`).** The Paul–Tarjan–Celoni (1977)
   construction of `n`-vertex fan-in-2 DAGs with black pebbling price `Ω(n / log n)` is recorded
   as an explicit hypothesis structure. **Honest scope:** this module does *not* construct such
   DAGs (the construction uses superconcentrators), and it does *not* formalize the
   Hopcroft–Paul–Valiant `O(S / log S)` pebbling upper bound; the depth-reduction lemma above is
   the separator statement that the tree-like simulation actually consumes.

## References

- Eli Ben-Sasson, Russell Impagliazzo, and Avi Wigderson (2004), *Near optimal separation of
  tree-like and general resolution*, Combinatorica 24(4), 585–603.
- Leslie G. Valiant (1977), *Graph-theoretic arguments in low-level complexity*, MFCS 1977,
  LNCS 53, 162–176.
- Wolfgang J. Paul, Robert E. Tarjan, and James R. Celoni (1977), *Space bounds for a game on
  graphs*, Math. Systems Theory 10, 239–251.
- John Hopcroft, Wolfgang Paul, and Leslie Valiant (1977), *On time versus space*, J. ACM 24(2),
  332–337.
-/

namespace PNP

namespace BSIWGraphPebblingHardDAGCore

open PNP.GalesiThapenGameUpperBoundsAndSearch

/-! ## Section 1: Index DAGs and their edge sets -/

/-- A DAG on the vertices `0, …, size - 1` presented by predecessor lists that point to strictly
smaller indices (so the index order is a topological order). -/
structure IdxDAG where
  -- Number of vertices.
  size : Nat
  -- Predecessor (premise) list of each vertex; ignored for indices `≥ size`.
  preds : Nat → List Nat
  -- Topological ordering: every predecessor of an in-range vertex has a smaller index.
  pred_lt : ∀ v, v < size → ∀ u ∈ preds v, u < v

/-- The finite edge set `{(u, v) | v < size, u ∈ preds v}` of an index DAG. -/
def IdxDAG.edges (G : IdxDAG) : Finset (Nat × Nat) :=
  (Finset.range G.size).biUnion (fun v => ((G.preds v).map (fun u => (u, v))).toFinset)

/-- Membership in `IdxDAG.edges`: an edge `(u, v)` has `v` in range and `u` among the
predecessors of `v`. -/
theorem IdxDAG.mem_edges (G : IdxDAG) (e : Nat × Nat) :
    e ∈ G.edges ↔ e.2 < G.size ∧ e.1 ∈ G.preds e.2 := by
  obtain ⟨u, v⟩ := e
  simp only [IdxDAG.edges, Finset.mem_biUnion, Finset.mem_range, List.mem_toFinset,
    List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨w, hw, x, hx, rfl, rfl⟩
    exact ⟨hw, hx⟩
  · rintro ⟨hv, hu⟩
    exact ⟨v, hv, u, hu, rfl, rfl⟩

/-- If every vertex has at most `d` predecessors, the DAG has at most `d * size` edges. -/
theorem IdxDAG.card_edges_le (G : IdxDAG) (d : Nat) (hdeg : ∀ v, (G.preds v).length ≤ d) :
    G.edges.card ≤ d * G.size := by
  unfold IdxDAG.edges
  refine le_trans Finset.card_biUnion_le ?_
  have hterm : ∀ v ∈ Finset.range G.size,
      (((G.preds v).map (fun u => (u, v))).toFinset).card ≤ d := by
    intro v _
    refine le_trans (List.toFinset_card_le _) ?_
    rw [List.length_map]
    exact hdeg v
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm]

/-! ## Section 2: Cut heights -/

/-- `IsCutHeight G K D ht`: the height function `ht` is bounded by `D` and strictly increases
along every edge `(u, v)` whose tail `u` is not a cut vertex. Equivalently, after deleting the
outgoing edges of the cut set `K`, every path has fewer than `D` edges. -/
def IsCutHeight (G : IdxDAG) (K : Finset Nat) (D : Nat) (ht : Nat → Nat) : Prop :=
  (∀ v, ht v < D) ∧ ∀ v, v < G.size → ∀ u ∈ G.preds v, u ∉ K → ht u < ht v

/-- The identity height (index order) is a cut height with empty cut set and bound `size`
(when `size ≥ 1`), or any bound `D ≥ size` with `D ≥ 1`. -/
theorem isCutHeight_index (G : IdxDAG) (D : Nat) (hD : G.size ≤ D) (hD1 : 1 ≤ D) :
    IsCutHeight G ∅ D (fun v => if v < G.size then v else 0) := by
  refine ⟨fun v => ?_, fun v hv u hu _ => ?_⟩
  · by_cases h : v < G.size
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte]; omega
  · have hlt := G.pred_lt v hv u hu
    have hu' : u < G.size := by omega
    simp only [hu', hv, ↓reduceIte]
    exact hlt

/-- Enlarging the cut set preserves the cut-height property. -/
theorem IsCutHeight.mono_cut {G : IdxDAG} {K K' : Finset Nat} {D : Nat} {ht : Nat → Nat}
    (h : IsCutHeight G K D ht) (hsub : K ⊆ K') : IsCutHeight G K' D ht :=
  ⟨h.1, fun v hv u hu hK' => h.2 v hv u hu (fun hK => hK' (hsub hK))⟩

/-- Enlarging the bound preserves the cut-height property. -/
theorem IsCutHeight.mono_bound {G : IdxDAG} {K : Finset Nat} {D D' : Nat} {ht : Nat → Nat}
    (h : IsCutHeight G K D ht) (hD : D ≤ D') : IsCutHeight G K D' ht :=
  ⟨fun v => lt_of_lt_of_le (h.1 v) hD, h.2⟩

/-! ## Section 3: Bit arithmetic for Valiant's edge types -/

/-- Delete bit `i` of `a`: keep the bits below `i` and shift the bits above `i` down by one. -/
def delBit (i a : Nat) : Nat :=
  a / 2 ^ (i + 1) * 2 ^ i + a % 2 ^ i

/-- Deleting one bit of an `(m + 1)`-bit number yields an `m`-bit number. -/
theorem delBit_lt {i a m : Nat} (ha : a < 2 ^ (m + 1)) (hi : i < m + 1) :
    delBit i a < 2 ^ m := by
  unfold delBit
  have hpow : 2 ^ (m + 1) = 2 ^ (i + 1) * 2 ^ (m - i) := by
    rw [← pow_add]; congr 1; omega
  have hq : a / 2 ^ (i + 1) < 2 ^ (m - i) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    rw [hpow] at ha
    linarith [Nat.mul_comm (2 ^ (i + 1)) (2 ^ (m - i))]
  have hmod : a % 2 ^ i < 2 ^ i := Nat.mod_lt _ (by positivity)
  have hm : 2 ^ m = 2 ^ (m - i) * 2 ^ i := by
    rw [← pow_add]; congr 1; omega
  have hstep : a / 2 ^ (i + 1) * 2 ^ i + 2 ^ i ≤ 2 ^ (m - i) * 2 ^ i := by
    have : (a / 2 ^ (i + 1) + 1) * 2 ^ i ≤ 2 ^ (m - i) * 2 ^ i :=
      Nat.mul_le_mul_right _ hq
    linarith
  omega

/-- If two numbers agree after dividing by `2 ^ j`, they agree after dividing by any larger
power `2 ^ c` with `j ≤ c`. -/
theorem div_pow_eq_of_le {a b j c : Nat} (hjc : j ≤ c) (h : a / 2 ^ j = b / 2 ^ j) :
    a / 2 ^ c = b / 2 ^ c := by
  have hc : 2 ^ c = 2 ^ j * 2 ^ (c - j) := by rw [← pow_add]; congr 1; omega
  rw [hc, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

/-- The edge type of a pair `a < b`: the least `i` with `a / 2 ^ (i + 1) = b / 2 ^ (i + 1)`,
i.e. the position of the highest bit in which `a` and `b` differ. -/
def edgeType (a b : Nat) : Nat :=
  Nat.find (p := fun i => a / 2 ^ (i + 1) = b / 2 ^ (i + 1))
    ⟨a + b, by
      have ha : a < 2 ^ (a + b + 1) := by
        have := Nat.lt_two_pow_self (n := a + b + 1); omega
      have hb : b < 2 ^ (a + b + 1) := by
        have := Nat.lt_two_pow_self (n := a + b + 1); omega
      rw [Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb]⟩

/-- The defining equation of `edgeType`: the quotients agree above the type bit. -/
theorem edgeType_spec (a b : Nat) :
    a / 2 ^ (edgeType a b + 1) = b / 2 ^ (edgeType a b + 1) :=
  Nat.find_spec (p := fun i => a / 2 ^ (i + 1) = b / 2 ^ (i + 1)) _

/-- Minimality of `edgeType`: below the type bit the quotients still differ. -/
theorem edgeType_min {a b j : Nat} (hj : j < edgeType a b) :
    a / 2 ^ (j + 1) ≠ b / 2 ^ (j + 1) :=
  Nat.find_min (p := fun i => a / 2 ^ (i + 1) = b / 2 ^ (i + 1)) _ hj

/-- The edge type of two `m`-bit numbers `a < b` is a bit position `< m`. -/
theorem edgeType_lt {a b m : Nat} (hab : a < b) (hb : b < 2 ^ m) : edgeType a b < m := by
  rcases m with _ | m
  · simp only [pow_zero] at hb; omega
  · have ha : a < 2 ^ (m + 1) := by omega
    have hfind : a / 2 ^ (m + 1) = b / 2 ^ (m + 1) := by
      rw [Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb]
    have := Nat.find_min' (p := fun i => a / 2 ^ (i + 1) = b / 2 ^ (i + 1))
      (⟨a + b, by
        have ha' : a < 2 ^ (a + b + 1) := by
          have := Nat.lt_two_pow_self (n := a + b + 1); omega
        have hb' : b < 2 ^ (a + b + 1) := by
          have := Nat.lt_two_pow_self (n := a + b + 1); omega
        rw [Nat.div_eq_of_lt ha', Nat.div_eq_of_lt hb']⟩) hfind
    unfold edgeType
    omega

/-- **Bit contraction preserves order off the deleted type.** If `a < b` and the edge type of
`(a, b)` is not `i`, then deleting bit `i` keeps `a` strictly below `b`. -/
theorem delBit_lt_delBit {a b i : Nat} (hab : a < b) (hty : edgeType a b ≠ i) :
    delBit i a < delBit i b := by
  unfold delBit
  rcases Nat.lt_or_gt_of_ne hty with hlt | hgt
  · -- The highest differing bit lies below `i`: the high parts agree.
    have hspec := edgeType_spec a b
    have hi1 : a / 2 ^ (i + 1) = b / 2 ^ (i + 1) := div_pow_eq_of_le (by omega) hspec
    have hi0 : a / 2 ^ i = b / 2 ^ i := div_pow_eq_of_le (by omega) hspec
    have hda := Nat.div_add_mod a (2 ^ i)
    have hdb := Nat.div_add_mod b (2 ^ i)
    have hmod : a % 2 ^ i < b % 2 ^ i := by
      rw [hi0] at hda; omega
    rw [hi1]; omega
  · -- The highest differing bit lies above `i`: the high parts already differ.
    have hne := edgeType_min (a := a) (b := b) (j := i) hgt
    have hle : a / 2 ^ (i + 1) ≤ b / 2 ^ (i + 1) := Nat.div_le_div_right hab.le
    have hqlt : a / 2 ^ (i + 1) + 1 ≤ b / 2 ^ (i + 1) := by omega
    have hmod : a % 2 ^ i < 2 ^ i := Nat.mod_lt _ (by positivity)
    have hmul : (a / 2 ^ (i + 1) + 1) * 2 ^ i ≤ b / 2 ^ (i + 1) * 2 ^ i :=
      Nat.mul_le_mul_right _ hqlt
    have : (a / 2 ^ (i + 1) + 1) * 2 ^ i = a / 2 ^ (i + 1) * 2 ^ i + 2 ^ i := by ring
    omega

/-! ## Section 4: Valiant's depth-reduction lemma -/

/-- **One contraction round.** Given a cut height bounded by `2 ^ (m + 1)`, there is a bit
`i < m + 1` whose live edges (tails outside `K`) number at most `live.card / (m + 1)`;
cutting their tails and contracting bit `i` yields a cut height bounded by `2 ^ m`. -/
theorem valiant_round (G : IdxDAG) (K : Finset Nat) (m : Nat) (ht : Nat → Nat)
    (hcut : IsCutHeight G K (2 ^ (m + 1)) ht) :
    ∃ (K' : Finset Nat) (ht' : Nat → Nat), K ⊆ K' ∧
      (K'.card - K.card) * (m + 1) ≤ G.edges.card ∧ IsCutHeight G K' (2 ^ m) ht' := by
  classical
  let live : Finset (Nat × Nat) := G.edges.filter (fun e => e.1 ∉ K)
  let τ : Nat × Nat → Nat := fun e => edgeType (ht e.1) (ht e.2)
  have hlive : ∀ e ∈ live, ht e.1 < ht e.2 := by
    intro e he
    simp only [live, Finset.mem_filter, IdxDAG.mem_edges] at he
    exact hcut.2 e.2 he.1.1 e.1 he.1.2 he.2
  have hτ : ∀ e ∈ live, τ e ∈ Finset.range (m + 1) := by
    intro e he
    exact Finset.mem_range.mpr (edgeType_lt (hlive e he) (hcut.1 e.2))
  have hsum : live.card = ∑ i ∈ Finset.range (m + 1), (live.filter (fun e => τ e = i)).card :=
    Finset.card_eq_sum_card_fiberwise hτ
  have hex : ∃ i ∈ Finset.range (m + 1),
      (live.filter (fun e => τ e = i)).card * (m + 1) ≤ live.card := by
    apply Finset.exists_le_of_sum_le ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩
    rw [← Finset.sum_mul, ← hsum, Finset.sum_const, Finset.card_range, smul_eq_mul,
      Nat.mul_comm]
  obtain ⟨i, hi, hcnt⟩ := hex
  have hi' : i < m + 1 := Finset.mem_range.mp hi
  let cutNew : Finset Nat := (live.filter (fun e => τ e = i)).image Prod.fst
  refine ⟨K ∪ cutNew, fun v => delBit i (ht v), Finset.subset_union_left, ?_, ?_, ?_⟩
  · have hcard : (K ∪ cutNew).card ≤ K.card + (live.filter (fun e => τ e = i)).card :=
      le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_image_le _)
    have hlivele : live.card ≤ G.edges.card := Finset.card_filter_le _ _
    have h1 : ((K ∪ cutNew).card - K.card) * (m + 1) ≤
        (live.filter (fun e => τ e = i)).card * (m + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · intro v
    exact delBit_lt (hcut.1 v) hi'
  · intro v hv u hu hnot
    have huK : u ∉ K := fun h => hnot (Finset.mem_union_left _ h)
    have hmem : (u, v) ∈ live := by
      simp only [live, Finset.mem_filter, IdxDAG.mem_edges]
      exact ⟨⟨hv, hu⟩, huK⟩
    have hty : τ (u, v) ≠ i := by
      intro heq
      apply hnot
      apply Finset.mem_union_right
      simp only [cutNew, Finset.mem_image]
      exact ⟨(u, v), Finset.mem_filter.mpr ⟨hmem, heq⟩, rfl⟩
    exact delBit_lt_delBit (hlive (u, v) hmem) hty

/-- **Valiant depth reduction (1977), BSIW form.** For every index DAG with `size ≤ 2 ^ r` and
every `s ≤ r` there is a cut set `K` with `K.card * (r - s + 1) ≤ s * edges.card` and a cut height
bounded by `2 ^ (r - s)`: removing `K` leaves every path with fewer than `2 ^ (r - s)` edges. -/
theorem valiant_depth_reduction (G : IdxDAG) (r : Nat) (hN : G.size ≤ 2 ^ r) :
    ∀ s, s ≤ r → ∃ (K : Finset Nat) (ht : Nat → Nat),
      K.card * (r - s + 1) ≤ s * G.edges.card ∧ IsCutHeight G K (2 ^ (r - s)) ht := by
  intro s
  induction s with
  | zero =>
      intro _
      refine ⟨∅, fun v => if v < G.size then v else 0, by simp, ?_⟩
      simpa using isCutHeight_index G (2 ^ r) hN (Nat.one_le_two_pow)
  | succ s ih =>
      intro hs
      obtain ⟨K, ht, hcard, hcut⟩ := ih (by omega)
      have hpow : r - s = (r - (s + 1)) + 1 := by omega
      rw [hpow] at hcut
      obtain ⟨K', ht', hsub, hround, hcut'⟩ := valiant_round G K (r - (s + 1)) ht hcut
      refine ⟨K', ht', ?_, hcut'⟩
      have hKle : K.card ≤ K'.card := Finset.card_le_card hsub
      have hfac : r - (s + 1) + 1 ≤ r - s + 1 := by omega
      have h1 : K.card * (r - (s + 1) + 1) ≤ s * G.edges.card :=
        le_trans (Nat.mul_le_mul_left _ hfac) hcard
      have h2 : K'.card * (r - (s + 1) + 1) =
          K.card * (r - (s + 1) + 1) + (K'.card - K.card) * (r - (s + 1) + 1) := by
        rw [← Nat.add_mul]; congr 1; omega
      rw [h2, Nat.succ_mul]
      omega

/-- **Valiant depth reduction for fan-in-2 DAGs.** If every vertex has at most `2` predecessors,
then for `size ≤ 2 ^ r` and `s ≤ r` there is a cut set with
`K.card * (r - s + 1) ≤ 2 * s * size` and a cut height bounded by `2 ^ (r - s)`. -/
theorem valiant_depth_reduction_fanin2 (G : IdxDAG) (hdeg : ∀ v, (G.preds v).length ≤ 2)
    (r : Nat) (hN : G.size ≤ 2 ^ r) (s : Nat) (hs : s ≤ r) :
    ∃ (K : Finset Nat) (ht : Nat → Nat),
      K.card * (r - s + 1) ≤ 2 * s * G.size ∧ IsCutHeight G K (2 ^ (r - s)) ht := by
  obtain ⟨K, ht, hcard, hcut⟩ := valiant_depth_reduction G r hN s hs
  refine ⟨K, ht, le_trans hcard ?_, hcut⟩
  have := G.card_edges_le 2 hdeg
  calc s * G.edges.card ≤ s * (2 * G.size) := Nat.mul_le_mul_left _ this
    _ = 2 * s * G.size := by ring

/-! ## Section 5: Pebbling DAGs as index DAGs and black pebbling -/

/-- Predecessor list of a `PebDAG` vertex given by its raw index (empty for sources and for
out-of-range indices). -/
def pebPreds (G : PebDAG) (v : Nat) : List Nat :=
  if h : v < G.numVerts then
    match G.parents ⟨v, h⟩ with
    | none => []
    | some (u, w) => [u.val, w.val]
  else []

/-- Every pebbling-DAG vertex has at most two predecessors. -/
theorem pebPreds_length_le (G : PebDAG) (v : Nat) : (pebPreds G v).length ≤ 2 := by
  unfold pebPreds
  split
  · split <;> simp
  · simp

/-- View a fan-in-2 `PebDAG` as an index DAG. -/
def pebToIdxDAG (G : PebDAG) : IdxDAG where
  size := G.numVerts
  preds := pebPreds G
  pred_lt := by
    intro v hv u hu
    unfold pebPreds at hu
    simp only [hv, ↓reduceDIte] at hu
    revert hu
    split
    · simp
    · rename_i a b hpar
      intro hu
      have hac := G.acyclic ⟨v, hv⟩ a b hpar
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact hac.1
      · exact hac.2

/-- **Valiant depth reduction on pebbling DAGs.** Every `PebDAG` with `numVerts ≤ 2 ^ r` admits,
for each `s ≤ r`, a cut set of size `K.card * (r - s + 1) ≤ 2 * s * numVerts` whose removal leaves
depth below `2 ^ (r - s)`. -/
theorem pebDAG_valiant_depth_reduction (G : PebDAG) (r : Nat) (hN : G.numVerts ≤ 2 ^ r)
    (s : Nat) (hs : s ≤ r) :
    ∃ (K : Finset Nat) (ht : Nat → Nat),
      K.card * (r - s + 1) ≤ 2 * s * G.numVerts ∧
        IsCutHeight (pebToIdxDAG G) K (2 ^ (r - s)) ht :=
  valiant_depth_reduction_fanin2 (pebToIdxDAG G) (pebPreds_length_le G) r hN s hs

/-- The topological pebble configuration after `i` placements: all vertices of index `< i`. -/
def topoConfig (G : PebDAG) (i : Nat) : List (Fin G.numVerts) :=
  (List.finRange G.numVerts).filter (fun x => decide (x.val < i))

/-- Membership in a topological configuration. -/
theorem mem_topoConfig {G : PebDAG} {i : Nat} {x : Fin G.numVerts} :
    x ∈ topoConfig G i ↔ x.val < i := by
  simp [topoConfig, List.mem_filter, List.mem_finRange]

/-- A topological configuration never holds more than `numVerts` pebbles. -/
theorem topoConfig_length_le (G : PebDAG) (i : Nat) : (topoConfig G i).length ≤ G.numVerts := by
  unfold topoConfig
  exact le_trans (List.length_filter_le _ _) (by simp)

/-- The list of topological configurations `topoConfig G 0, …, topoConfig G numVerts`. -/
def topoConfigs (G : PebDAG) : List (List (Fin G.numVerts)) :=
  (List.range (G.numVerts + 1)).map (topoConfig G)

/-- Indexing into `topoConfigs`. -/
theorem topoConfigs_getElem (G : PebDAG) (i : Nat) (hi : i < (topoConfigs G).length) :
    getElem (topoConfigs G) i hi = topoConfig G i := by
  simp [topoConfigs]

/-- Length of `topoConfigs`. -/
theorem topoConfigs_length (G : PebDAG) : (topoConfigs G).length = G.numVerts + 1 := by
  simp [topoConfigs]

/-- **Topological black pebbling.** Every `PebDAG` can be black-pebbled with `numVerts` pebbles
by placing a pebble on each vertex in index order and never removing any. -/
def topoBlackPebTrace (G : PebDAG) : BlackPebTrace G G.numVerts where
  configs := topoConfigs G
  nonempty := by simp [topoConfigs]
  init_nil := by
    simp only [topoConfigs, List.range_succ_eq_map, List.map_cons, List.head_cons]
    simp [topoConfig]
  sink_final := by
    have hlast : (topoConfigs G).getLast (by simp [topoConfigs]) = topoConfig G G.numVerts := by
      simp [topoConfigs, List.getLast_map, List.getLast_range]
    rw [hlast, mem_topoConfig]
    exact G.sink.isLt
  steps_valid := by
    intro i hi
    rw [topoConfigs_length] at hi
    rw [topoConfigs_getElem, topoConfigs_getElem]
    refine BlackPebStep.place ⟨i, by omega⟩ (topoConfig_length_le G i) ?_ ?_
    · intro x hx
      rw [mem_topoConfig] at hx
      by_cases hxi : x.val = i
      · left; exact Fin.ext hxi
      · right; rw [mem_topoConfig]; omega
    · intro u w hpar
      have hac := G.acyclic ⟨i, by omega⟩ u w hpar
      exact ⟨mem_topoConfig.mpr hac.1, mem_topoConfig.mpr hac.2⟩

/-- `BlackPebblable G s`: the DAG `G` has a black pebbling using at most `s` pebbles. -/
def BlackPebblable (G : PebDAG) (s : Nat) : Prop :=
  Nonempty (BlackPebTrace G s)

/-- Every `PebDAG` is black-pebblable with `numVerts` pebbles. -/
theorem blackPebblable_numVerts (G : PebDAG) : BlackPebblable G G.numVerts :=
  ⟨topoBlackPebTrace G⟩

/-- Relax the pebble budget of a black pebbling trace from `s` to any `s' ≥ s`. -/
def relaxTrace {G : PebDAG} {s s' : Nat} (tr : BlackPebTrace G s) (hs : s ≤ s') :
    BlackPebTrace G s' where
  configs := tr.configs
  nonempty := tr.nonempty
  init_nil := tr.init_nil
  sink_final := tr.sink_final
  steps_valid := fun i hi =>
    match tr.steps_valid i hi with
    | .del hsub => .del hsub
    | .place v hlen hsub hpars => .place v (le_trans hlen hs) hsub hpars

/-- Black pebblability is monotone in the pebble budget. -/
theorem BlackPebblable.mono {G : PebDAG} {s s' : Nat} (h : BlackPebblable G s) (hs : s ≤ s') :
    BlackPebblable G s' :=
  let ⟨tr⟩ := h
  ⟨relaxTrace tr hs⟩

/-! ## Section 6: Hard-to-pebble families (hypothesis interface) -/

/-- **Paul–Tarjan–Celoni hypothesis interface.** A family `G m` of fan-in-2 pebbling DAGs with
`numVerts ≤ sizeConst * m` (and `m ≤ numVerts`) whose black pebbling price is `Ω(m / log m)`,
stated as: every black pebbling with `s` pebbles satisfies
`m ≤ pebConst * (s + 1) * (Nat.log 2 m + 1)`.

This structure records the statement of the Paul–Tarjan–Celoni (1977) theorem used by BSIW. It
is a hypothesis: no instance is constructed in this development. -/
structure HardBlackPebblingFamily where
  -- The DAG of index `m`.
  G : Nat → PebDAG
  -- Linear-size constant.
  sizeConst : Nat
  -- Pebbling lower-bound constant.
  pebConst : Nat
  -- Size upper bound.
  size_le : ∀ m, (G m).numVerts ≤ sizeConst * (m + 1)
  -- Size lower bound.
  size_ge : ∀ m, m ≤ (G m).numVerts
  -- Black pebbling price `Ω(m / log m)`.
  peb_lb : ∀ m s, BlackPebblable (G m) s → m ≤ pebConst * (s + 1) * (Nat.log 2 m + 1)

/-- Under the Paul–Tarjan–Celoni hypothesis, the trivial topological bound is matched up to a
logarithmic factor: the price is at most `numVerts ≤ sizeConst * (m + 1)` and at least
`m / (pebConst * (log m + 1)) - 1`. -/
theorem hardFamily_price_sandwich (H : HardBlackPebblingFamily) (m : Nat) :
    BlackPebblable (H.G m) (H.sizeConst * (m + 1)) ∧
    ∀ s, BlackPebblable (H.G m) s → m ≤ H.pebConst * (s + 1) * (Nat.log 2 m + 1) :=
  ⟨(blackPebblable_numVerts (H.G m)).mono (H.size_le m), H.peb_lb m⟩

/-- **Bundled core of this module.** Valiant depth reduction for all fan-in-2 index DAGs, its
`PebDAG` specialization, and topological black pebbling with `numVerts` pebbles. -/
theorem bsiw_graph_core_summary :
    (∀ (G : IdxDAG), (∀ v, (G.preds v).length ≤ 2) → ∀ r, G.size ≤ 2 ^ r → ∀ s, s ≤ r →
      ∃ (K : Finset Nat) (ht : Nat → Nat),
        K.card * (r - s + 1) ≤ 2 * s * G.size ∧ IsCutHeight G K (2 ^ (r - s)) ht) ∧
    (∀ (G : PebDAG) r, G.numVerts ≤ 2 ^ r → ∀ s, s ≤ r →
      ∃ (K : Finset Nat) (ht : Nat → Nat),
        K.card * (r - s + 1) ≤ 2 * s * G.numVerts ∧
          IsCutHeight (pebToIdxDAG G) K (2 ^ (r - s)) ht) ∧
    (∀ G : PebDAG, BlackPebblable G G.numVerts) :=
  ⟨fun G hdeg r hN s hs => valiant_depth_reduction_fanin2 G hdeg r hN s hs,
   fun G r hN s hs => pebDAG_valiant_depth_reduction G r hN s hs,
   blackPebblable_numVerts⟩

end BSIWGraphPebblingHardDAGCore

end PNP
