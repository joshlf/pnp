/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license; see LICENSE-APACHE and LICENSE-MIT.
-/
import PNP.DAGResolutionWidthSize
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod

/-!
# The `N × N` Torus Tseitin Formula, Grid Isoperimetry, and Block Coarsening

This module sets up the combinatorial side of Håstad's *On Small-Depth Frege Proofs for Tseitin
for Grids* (*J. ACM* 68(1), 2021): the two-dimensional torus graph, its Tseitin contradiction, the
isoperimetric inequality that drives every width and decision-tree lower bound on it, and the
block coarsening that groups the grid into `b × b` sub-grids.

## Main definitions

- `torus2D N hN`: the `N × N` torus as a `TseitinGraph` with `N * N` vertices and `2 * N * N`
  edges (one horizontal and one vertical edge leaving every vertex; `N ≥ 2`).
- `grid2DTseitinCNF N hN`: the Tseitin formula of `torus2D N hN` with a single odd vertex.
- `blockOf`, `blockCharge`: the coarse `m × m` block index of a vertex (`N = m * b`) and the total
  charge inside a block.

## Main results

- `grid2DTseitinCNF_unsat`, `grid2DTseitinCNF_width_le`, `torus2D_numE`: the formula is
  unsatisfiable, has clause width `≤ 4`, and has `2 * N * N` variables.
- `torus2D_connected`: the torus is connected.
- `torus2D_expansion`: every vertex set `S` with `N² / 3 < |S| ≤ 2N² / 3` has at least `N / 9`
  boundary edges.  The proof routes every pair `(x, y) ∈ S × Sᶜ` along a row and then a column;
  each such route crosses the boundary, and a boundary edge together with three coordinates
  determines the pair.
- `coarsened_charge_sum_eq_orig`: the block charges of any block partition add up to the original
  total charge, so an odd instance stays odd after coarsening.
- `block_boundary_parity`: under any assignment satisfying the fine constraints, the parity of the
  boundary edges of a block equals its block charge; this is the coarse Tseitin constraint.
-/

namespace PNP.GridTseitinBlockAndKTreeCore

open PNP.FiniteSearch PNP.PigeonholeTreeResolution PNP.DAGResolutionWidthSize

/-! ### Section 1: Coordinates on the `N × N` torus -/

/-- The successor of a coordinate on the cycle `ℤ / N`. -/
def succMod {N : Nat} (hN : 0 < N) (c : Fin N) : Fin N :=
  ⟨(c.val + 1) % N, Nat.mod_lt _ hN⟩

/-- The predecessor of a coordinate on the cycle `ℤ / N`. -/
def predMod {N : Nat} (hN : 0 < N) (c : Fin N) : Fin N :=
  ⟨(c.val + N - 1) % N, Nat.mod_lt _ hN⟩

/-- `predMod` is a left inverse of `succMod`. -/
theorem succMod_predMod {N : Nat} (hN : 0 < N) (c : Fin N) : succMod hN (predMod hN c) = c := by
  apply Fin.ext
  simp only [succMod, predMod]
  rw [Nat.mod_add_mod, show c.val + N - 1 + 1 = c.val + N by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt c.isLt]

/-- A coordinate whose successor is `c` is the predecessor of `c`. -/
theorem eq_predMod_of_succMod {N : Nat} (hN : 0 < N) {c d : Fin N} (h : succMod hN d = c) :
    d = predMod hN c := by
  subst h
  apply Fin.ext
  simp only [succMod, predMod]
  by_cases hd : d.val + 1 < N
  · rw [Nat.mod_eq_of_lt hd, show d.val + 1 + N - 1 = d.val + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt d.isLt]
  · have heq : d.val + 1 = N := by have := d.isLt; omega
    rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

/-- On a cycle of length at least `2`, no coordinate is its own successor. -/
theorem succMod_ne_self {N : Nat} (hN : 2 ≤ N) (c : Fin N) : succMod (by omega) c ≠ c := by
  intro h
  have hv := congrArg Fin.val h
  simp only [succMod] at hv
  by_cases hc : c.val + 1 < N
  · rw [Nat.mod_eq_of_lt hc] at hv; omega
  · have heq : c.val + 1 = N := by have := c.isLt; omega
    rw [heq, Nat.mod_self] at hv
    omega

/-- Iterated successor: `shiftMod c k = c + k` on the cycle `ℤ / N`. -/
def shiftMod {N : Nat} (hN : 0 < N) (c : Fin N) (k : Nat) : Fin N :=
  ⟨(c.val + k) % N, Nat.mod_lt _ hN⟩

/-- Shifting by `0` is the identity. -/
theorem shiftMod_zero {N : Nat} (hN : 0 < N) (c : Fin N) : shiftMod hN c 0 = c :=
  Fin.ext (by simp only [shiftMod, Nat.add_zero, Nat.mod_eq_of_lt c.isLt])

/-- Shifting by `k + 1` is the successor of shifting by `k`. -/
theorem shiftMod_succ {N : Nat} (hN : 0 < N) (c : Fin N) (k : Nat) :
    shiftMod hN c (k + 1) = succMod hN (shiftMod hN c k) :=
  Fin.ext (by simp only [shiftMod, succMod, Nat.mod_add_mod, Nat.add_assoc])

/-- Every coordinate `d` is reached from `c` by the shift `(d + N - c) mod N`. -/
theorem shiftMod_reach {N : Nat} (hN : 0 < N) (c d : Fin N) :
    shiftMod hN c ((d.val + N - c.val) % N) = d := by
  apply Fin.ext
  simp only [shiftMod]
  rw [Nat.add_mod_mod, show c.val + (d.val + N - c.val) = d.val + N by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt d.isLt]

/-- **Discrete crossing lemma on a cycle.**  If a predicate holds at `s` and fails at `t`, then
some coordinate `c` satisfies it while its successor does not. -/
theorem exists_succMod_cross {N : Nat} (hN : 0 < N) (P : Fin N → Prop) {s t : Fin N}
    (hs : P s) (ht : ¬ P t) : ∃ c, P c ∧ ¬ P (succMod hN c) := by
  by_contra hno
  simp only [not_exists, not_and, not_not] at hno
  have hall : ∀ k, P (shiftMod hN s k) := by
    intro k
    induction k with
    | zero => rw [shiftMod_zero]; exact hs
    | succ k ih => rw [shiftMod_succ]; exact hno _ ih
  have := hall ((t.val + N - s.val) % N)
  rw [shiftMod_reach] at this
  exact ht this

/-- Row-major vertex `(r, c)` of the `N × N` torus. -/
def tvert (N : Nat) (r c : Fin N) : Fin (N * N) :=
  ⟨r.val * N + c.val, by
    have h1 : (r.val + 1) * N ≤ N * N := Nat.mul_le_mul_right N r.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1
    have := c.isLt
    omega⟩

/-- Row coordinate of a torus vertex. -/
def trow {N : Nat} (hN : 0 < N) (v : Fin (N * N)) : Fin N :=
  ⟨v.val / N, (Nat.div_lt_iff_lt_mul hN).mpr v.isLt⟩

/-- Column coordinate of a torus vertex. -/
def tcol {N : Nat} (hN : 0 < N) (v : Fin (N * N)) : Fin N :=
  ⟨v.val % N, Nat.mod_lt _ hN⟩

/-- The row of `tvert r c` is `r`. -/
@[simp] theorem trow_tvert {N : Nat} (hN : 0 < N) (r c : Fin N) : trow hN (tvert N r c) = r := by
  apply Fin.ext
  simp only [trow, tvert]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt c.isLt, Nat.zero_add]

/-- The column of `tvert r c` is `c`. -/
@[simp] theorem tcol_tvert {N : Nat} (hN : 0 < N) (r c : Fin N) : tcol hN (tvert N r c) = c := by
  apply Fin.ext
  simp only [tcol, tvert]
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.isLt]

/-- Every vertex is recovered from its row and column. -/
theorem tvert_trow_tcol {N : Nat} (hN : 0 < N) (v : Fin (N * N)) :
    tvert N (trow hN v) (tcol hN v) = v := by
  apply Fin.ext
  simp only [tvert, trow, tcol]
  rw [Nat.mul_comm]
  exact Nat.div_add_mod v.val N

/-- `tvert` is injective in both coordinates. -/
theorem tvert_inj {N : Nat} (hN : 0 < N) {r c r' c' : Fin N} (h : tvert N r c = tvert N r' c') :
    r = r' ∧ c = c' := by
  have h1 := congrArg (trow hN) h
  have h2 := congrArg (tcol hN) h
  simp only [trow_tvert, tcol_tvert] at h1 h2
  exact ⟨h1, h2⟩

/-! ### Section 2: The torus graph and its Tseitin formula -/

/-- Number of edges of the `N × N` torus: one horizontal and one vertical edge per vertex. -/
def torusNumE (N : Nat) : Nat := 2 * (N * N)

/-- Horizontal edge from `(r, c)` to `(r, c + 1)`. -/
def hEdge (N : Nat) (r c : Fin N) : Fin (torusNumE N) :=
  ⟨(tvert N r c).val, by have := (tvert N r c).isLt; unfold torusNumE; omega⟩

/-- Vertical edge from `(r, c)` to `(r + 1, c)`. -/
def vEdge (N : Nat) (r c : Fin N) : Fin (torusNumE N) :=
  ⟨N * N + (tvert N r c).val, by have := (tvert N r c).isLt; unfold torusNumE; omega⟩

/-- Endpoints of a torus edge, decoded from its index. -/
def torusEndpoints {N : Nat} (hN : 0 < N) (e : Fin (torusNumE N)) : Fin (N * N) × Fin (N * N) :=
  if h : e.val < N * N then
    let v : Fin (N * N) := ⟨e.val, h⟩
    (v, tvert N (trow hN v) (succMod hN (tcol hN v)))
  else
    let v : Fin (N * N) := ⟨e.val - N * N, by have := e.isLt; unfold torusNumE at this; omega⟩
    (v, tvert N (succMod hN (trow hN v)) (tcol hN v))

/-- Endpoints of a horizontal edge. -/
theorem torusEndpoints_hEdge {N : Nat} (hN : 0 < N) (r c : Fin N) :
    torusEndpoints hN (hEdge N r c) = (tvert N r c, tvert N r (succMod hN c)) := by
  have hlt : (hEdge N r c).val < N * N := (tvert N r c).isLt
  simp only [torusEndpoints, hlt, ↓reduceDIte]
  have hv : (⟨(hEdge N r c).val, hlt⟩ : Fin (N * N)) = tvert N r c := rfl
  rw [hv, trow_tvert, tcol_tvert]

/-- Endpoints of a vertical edge. -/
theorem torusEndpoints_vEdge {N : Nat} (hN : 0 < N) (r c : Fin N) :
    torusEndpoints hN (vEdge N r c) = (tvert N r c, tvert N (succMod hN r) c) := by
  have hnlt : ¬ (vEdge N r c).val < N * N := by simp only [vEdge]; omega
  simp only [torusEndpoints, hnlt, ↓reduceDIte]
  have hv : (⟨(vEdge N r c).val - N * N, by simp only [vEdge]; have := (tvert N r c).isLt; omega⟩ :
      Fin (N * N)) = tvert N r c := Fin.ext (by simp only [vEdge]; omega)
  rw [hv, trow_tvert, tcol_tvert]

/-- Every torus edge is a horizontal or a vertical edge. -/
theorem torusEdge_cases {N : Nat} (hN : 0 < N) (e : Fin (torusNumE N)) :
    (∃ r c, e = hEdge N r c) ∨ (∃ r c, e = vEdge N r c) := by
  by_cases h : e.val < N * N
  · left
    let v : Fin (N * N) := ⟨e.val, h⟩
    refine ⟨trow hN v, tcol hN v, Fin.ext ?_⟩
    simp only [hEdge, tvert_trow_tcol]
    rfl
  · right
    have hlt : e.val - N * N < N * N := by have := e.isLt; unfold torusNumE at this; omega
    let v : Fin (N * N) := ⟨e.val - N * N, hlt⟩
    refine ⟨trow hN v, tcol hN v, Fin.ext ?_⟩
    simp only [vEdge, tvert_trow_tcol]
    show e.val = N * N + (e.val - N * N)
    omega

/-- `hEdge` is injective. -/
theorem hEdge_inj {N : Nat} (hN : 0 < N) {r c r' c' : Fin N} (h : hEdge N r c = hEdge N r' c') :
    r = r' ∧ c = c' :=
  tvert_inj hN (Fin.ext (by have hv := congrArg Fin.val h; simpa only [hEdge] using hv))

/-- `vEdge` is injective. -/
theorem vEdge_inj {N : Nat} (hN : 0 < N) {r c r' c' : Fin N} (h : vEdge N r c = vEdge N r' c') :
    r = r' ∧ c = c' := by
  have hv := congrArg Fin.val h
  simp only [vEdge] at hv
  exact tvert_inj hN (Fin.ext (by omega))

/-- Horizontal and vertical edges are distinct. -/
theorem hEdge_ne_vEdge {N : Nat} (r c r' c' : Fin N) : hEdge N r c ≠ vEdge N r' c' := by
  intro h
  have hv := congrArg Fin.val h
  have := (tvert N r c).isLt
  simp only [hEdge, vEdge] at hv
  omega

/-- **The `N × N` torus** (`N ≥ 2`) as a loopless Tseitin multigraph. -/
abbrev torus2D (N : Nat) (hN : 2 ≤ N) : TseitinGraph where
  numV := N * N
  numE := torusNumE N
  endpoints := torusEndpoints (by omega)
  no_self_loop := by
    intro e
    rcases torusEdge_cases (by omega) e with ⟨r, c, rfl⟩ | ⟨r, c, rfl⟩
    · rw [torusEndpoints_hEdge]
      intro h
      exact succMod_ne_self hN c (tvert_inj (by omega) h).2.symm
    · rw [torusEndpoints_vEdge]
      intro h
      exact succMod_ne_self hN r (tvert_inj (by omega) h).1.symm

/-- The torus has exactly `2 * N * N` edge variables. -/
theorem torus2D_numE (N : Nat) (hN : 2 ≤ N) : (torus2D N hN).numE = 2 * (N * N) := rfl

/-- The torus has exactly `N * N` vertices. -/
theorem torus2D_numV (N : Nat) (hN : 2 ≤ N) : (torus2D N hN).numV = N * N := rfl

/-- Canonical odd charge: vertex `0` is odd and all other vertices are even. -/
def vertexZeroCharge (G : TseitinGraph) : Fin G.numV → Bool :=
  fun v => decide (v.val = 0)

/-- On any graph with at least one vertex, `vertexZeroCharge` has odd total charge. -/
theorem vertexZeroCharge_total (G : TseitinGraph) (h0 : 0 < G.numV) :
    totalCharge G (vertexZeroCharge G) = true := by
  obtain ⟨k, hk⟩ : ∃ k, G.numV = k + 1 := ⟨G.numV - 1, by omega⟩
  have hgen : ∀ (n : Nat) (hn : n = k + 1),
      xorList (fun v : Fin n => decide (v.val = 0)) (List.finRange n) = true := by
    intro n hn
    subst hn
    rw [List.finRange_succ, xorList]
    have hz : ∀ (xs : List (Fin k)),
        xorList (fun v : Fin (k + 1) => decide (v.val = 0)) (xs.map Fin.succ) = false := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x xs ih =>
          rw [List.map_cons, xorList, ih]
          simp
    rw [hz]
    rfl
  exact hgen G.numV hk

/-- **The torus Tseitin contradiction** `grid2DTseitinCNF N hN` (odd charge at vertex `0`). -/
def grid2DTseitinCNF (N : Nat) (hN : 2 ≤ N) : CNF (torus2D N hN).numE :=
  tseitinCNF (torus2D N hN) (vertexZeroCharge (torus2D N hN))

/-- The canonical charge on the torus is odd. -/
theorem torus2D_charge_total (N : Nat) (hN : 2 ≤ N) :
    totalCharge (torus2D N hN) (vertexZeroCharge (torus2D N hN)) = true :=
  vertexZeroCharge_total _ (Nat.mul_pos (by omega) (by omega))

/-- `grid2DTseitinCNF N hN` is unsatisfiable. -/
theorem grid2DTseitinCNF_unsat (N : Nat) (hN : 2 ≤ N) : (grid2DTseitinCNF N hN).Unsatisfiable :=
  tseitinCNF_unsat _ _ (torus2D_charge_total N hN)

/-! ### Section 3: Incidence, degree, and clause width -/

/-- Membership in `incEdges G v` means that `v` is one of the two endpoints. -/
theorem mem_incEdges_iff (G : TseitinGraph) (v : Fin G.numV) (e : Fin G.numE) :
    e ∈ incEdges G v ↔ (G.endpoints e).1 = v ∨ (G.endpoints e).2 = v := by
  simp only [incEdges, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
    Bool.or_eq_true]

/-- `incEdges G v` has no duplicates. -/
theorem nodup_incEdges (G : TseitinGraph) (v : Fin G.numV) : (incEdges G v).Nodup :=
  (List.nodup_finRange G.numE).filter _

/-- The only edges at `(r, c)` are the two horizontal and the two vertical edges touching it. -/
theorem torus_incEdges_cases (N : Nat) (hN : 2 ≤ N) (r c : Fin N) (e : Fin (torus2D N hN).numE)
    (he : e ∈ incEdges (torus2D N hN) (tvert N r c)) :
    e = hEdge N r c ∨ e = hEdge N r (predMod (by omega) c) ∨ e = vEdge N r c ∨
      e = vEdge N (predMod (by omega) r) c := by
  have hN0 : 0 < N := by omega
  rw [mem_incEdges_iff] at he
  change (torusEndpoints hN0 e).1 = _ ∨ (torusEndpoints hN0 e).2 = _ at he
  rcases torusEdge_cases hN0 e with ⟨r', c', rfl⟩ | ⟨r', c', rfl⟩
  · rw [torusEndpoints_hEdge] at he
    rcases he with h | h
    · obtain ⟨rfl, rfl⟩ := tvert_inj hN0 h; exact Or.inl rfl
    · obtain ⟨rfl, h2⟩ := tvert_inj hN0 h
      rw [eq_predMod_of_succMod hN0 h2]; exact Or.inr (Or.inl rfl)
  · rw [torusEndpoints_vEdge] at he
    rcases he with h | h
    · obtain ⟨rfl, rfl⟩ := tvert_inj hN0 h; exact Or.inr (Or.inr (Or.inl rfl))
    · obtain ⟨h1, rfl⟩ := tvert_inj hN0 h
      rw [eq_predMod_of_succMod hN0 h1]; exact Or.inr (Or.inr (Or.inr rfl))

/-- Every torus vertex has degree at most `4`. -/
theorem torus2D_degree_le_four (N : Nat) (hN : 2 ≤ N) (v : Fin (torus2D N hN).numV) :
    (incEdges (torus2D N hN) v).length ≤ 4 := by
  have hN0 : 0 < N := by omega
  have hv : v = tvert N (trow hN0 v) (tcol hN0 v) := (tvert_trow_tcol hN0 v).symm
  let r := trow hN0 v
  let c := tcol hN0 v
  let L : List (Fin (torus2D N hN).numE) :=
    [hEdge N r c, hEdge N r (predMod hN0 c), vEdge N r c, vEdge N (predMod hN0 r) c]
  have hsub : (incEdges (torus2D N hN) v).toFinset ⊆ L.toFinset := by
    intro e he
    rw [List.mem_toFinset] at he ⊢
    rw [hv] at he
    rcases torus_incEdges_cases N hN r c e he with h | h | h | h <;> rw [h]
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [← List.toFinset_card_of_nodup (nodup_incEdges _ v)]
  exact (Finset.card_le_card hsub).trans (List.toFinset_card_le L)

/-- `grid2DTseitinCNF N hN` has clause width at most `4`. -/
theorem grid2DTseitinCNF_width_le (N : Nat) (hN : 2 ≤ N) : cnfWidth (grid2DTseitinCNF N hN) ≤ 4 :=
  tseitinCNF_width_le _ _ 4 (torus2D_degree_le_four N hN)

/-! ### Section 4: Connectivity -/

/-- Walking `k` steps along row `r`. -/
theorem torus_walk_row (N : Nat) (hN : 2 ≤ N) (r c : Fin N) :
    ∀ k, Walk (torus2D N hN) (tvert N r c) (tvert N r (shiftMod (by omega) c k))
  | 0 => by rw [shiftMod_zero]; exact .nil _
  | k + 1 => by
      refine walk_trans (torus_walk_row N hN r c k) (.step (hEdge N r (shiftMod (by omega) c k))
        (Or.inl ?_) (.nil _))
      rw [shiftMod_succ]
      exact torusEndpoints_hEdge _ r _

/-- Walking `k` steps along column `c`. -/
theorem torus_walk_col (N : Nat) (hN : 2 ≤ N) (r c : Fin N) :
    ∀ k, Walk (torus2D N hN) (tvert N r c) (tvert N (shiftMod (by omega) r k) c)
  | 0 => by rw [shiftMod_zero]; exact .nil _
  | k + 1 => by
      refine walk_trans (torus_walk_col N hN r c k) (.step (vEdge N (shiftMod (by omega) r k) c)
        (Or.inl ?_) (.nil _))
      rw [shiftMod_succ]
      exact torusEndpoints_vEdge _ _ c

/-- **The torus is connected.** -/
theorem torus2D_connected (N : Nat) (hN : 2 ≤ N) : IsConnected (torus2D N hN) := by
  have hN0 : 0 < N := by omega
  intro u v
  rw [← tvert_trow_tcol hN0 u, ← tvert_trow_tcol hN0 v]
  have h1 := torus_walk_row N hN (trow hN0 u) (tcol hN0 u)
    (((tcol hN0 v).val + N - (tcol hN0 u).val) % N)
  rw [shiftMod_reach] at h1
  have h2 := torus_walk_col N hN (trow hN0 u) (tcol hN0 v)
    (((trow hN0 v).val + N - (trow hN0 u).val) % N)
  rw [shiftMod_reach] at h2
  exact walk_trans h1 h2

/-! ### Section 5: Isoperimetry of the torus -/

/-- Specification of `memBool`. -/
theorem memBool_iff {α : Type} [DecidableEq α] (x : α) (xs : List α) :
    memBool x xs = true ↔ x ∈ xs := by
  simp only [memBool, List.any_eq_true, decide_eq_true_eq, exists_eq_right']

/-- An edge with one endpoint in `S` and the other outside `S` is a boundary edge. -/
theorem mem_cutEdges_of (G : TseitinGraph) (S : List (Fin G.numV)) (e : Fin G.numE)
    (h1 : (G.endpoints e).1 ∈ S) (h2 : (G.endpoints e).2 ∉ S) : e ∈ cutEdges G S := by
  have hb1 : memBool (G.endpoints e).1 S = true := (memBool_iff _ _).mpr h1
  have hb2 : memBool (G.endpoints e).2 S = false := by
    cases h : memBool (G.endpoints e).2 S
    · rfl
    · exact absurd ((memBool_iff _ _).mp h) h2
  simp only [cutEdges, List.mem_filter, List.mem_finRange, true_and, hb1, hb2]
  rfl

/-- Decoder for the isoperimetric counting argument: a boundary edge plus three coordinates
determines the routed pair `(x, y)`.  A horizontal edge in row `r` decodes `(a, b, c)` to
`((r, a), (b, c))`; a vertical edge in column `c` decodes `(a, b, c')` to `((a, b), (c', c))`. -/
def routeDecode {N : Nat} (hN : 0 < N) (p : Fin (torusNumE N) × (Fin N × Fin N × Fin N)) :
    Fin (N * N) × Fin (N * N) :=
  if h : p.1.val < N * N then
    (tvert N (trow hN ⟨p.1.val, h⟩) p.2.1, tvert N p.2.2.1 p.2.2.2)
  else
    (tvert N p.2.1 p.2.2.1, tvert N p.2.2.2
      (tcol hN ⟨p.1.val - N * N, by have := p.1.isLt; unfold torusNumE at this; omega⟩))

/-- Decoding at a horizontal edge. -/
theorem routeDecode_hEdge {N : Nat} (hN : 0 < N) (r c a b c' : Fin N) :
    routeDecode hN (hEdge N r c, (a, b, c')) = (tvert N r a, tvert N b c') := by
  have hlt : (hEdge N r c).val < N * N := (tvert N r c).isLt
  simp only [routeDecode, hlt, ↓reduceDIte]
  have hv : (⟨(hEdge N r c).val, hlt⟩ : Fin (N * N)) = tvert N r c := rfl
  rw [hv, trow_tvert]

/-- Decoding at a vertical edge. -/
theorem routeDecode_vEdge {N : Nat} (hN : 0 < N) (r c a b c' : Fin N) :
    routeDecode hN (vEdge N r c, (a, b, c')) = (tvert N a b, tvert N c' c) := by
  have hnlt : ¬ (vEdge N r c).val < N * N := by simp only [vEdge]; omega
  simp only [routeDecode, hnlt, ↓reduceDIte]
  have hv : (⟨(vEdge N r c).val - N * N, by simp only [vEdge]; have := (tvert N r c).isLt; omega⟩ :
      Fin (N * N)) = tvert N r c := Fin.ext (by simp only [vEdge]; omega)
  rw [hv, tcol_tvert]

/-- **Isoperimetric inequality for the torus.**  Every vertex set `S` with
`N² / 3 < |S| ≤ 2N² / 3` has at least `N / 9` boundary edges. -/
theorem torus2D_expansion (N : Nat) (hN : 2 ≤ N) (S : List (Fin (torus2D N hN).numV))
    (hnd : S.Nodup) (hlo : (torus2D N hN).numV / 3 < S.length)
    (hhi : S.length ≤ 2 * (torus2D N hN).numV / 3) :
    N / 9 ≤ (cutEdges (torus2D N hN) S).length := by
  have hN0 : 0 < N := by omega
  let G := torus2D N hN
  let T : Finset (Fin (N * N)) := S.toFinset
  let C : Finset (Fin (torusNumE N)) := (cutEdges G S).toFinset
  have hT : T.card = S.length := List.toFinset_card_of_nodup hnd
  have hC : C.card ≤ (cutEdges G S).length := List.toFinset_card_le _
  have hsub : T ×ˢ Tᶜ ⊆ (C ×ˢ (Finset.univ : Finset (Fin N × Fin N × Fin N))).image
      (routeDecode hN0) := by
    rintro ⟨x, y⟩ hp
    rw [Finset.mem_product, Finset.mem_compl] at hp
    have hx : x ∈ S := List.mem_toFinset.mp hp.1
    have hy : y ∉ S := fun h => hp.2 (List.mem_toFinset.mpr h)
    rw [Finset.mem_image]
    rw [← tvert_trow_tcol hN0 x] at hx ⊢
    rw [← tvert_trow_tcol hN0 y] at hy ⊢
    set x0 := trow hN0 x
    set x1 := tcol hN0 x
    set y0 := trow hN0 y
    set y1 := tcol hN0 y
    by_cases hmid : tvert N x0 y1 ∈ S
    · obtain ⟨r, hr1, hr2⟩ := exists_succMod_cross hN0 (fun r => tvert N r y1 ∈ S) hmid hy
      refine ⟨(vEdge N r y1, (x0, x1, y0)), ?_, routeDecode_vEdge hN0 r y1 x0 x1 y0⟩
      rw [Finset.mem_product]
      refine ⟨List.mem_toFinset.mpr ?_, Finset.mem_univ _⟩
      apply mem_cutEdges_of G S
      · change (torusEndpoints hN0 (vEdge N r y1)).1 ∈ S
        rw [torusEndpoints_vEdge]; exact hr1
      · change (torusEndpoints hN0 (vEdge N r y1)).2 ∉ S
        rw [torusEndpoints_vEdge]; exact hr2
    · obtain ⟨c, hc1, hc2⟩ := exists_succMod_cross hN0 (fun c => tvert N x0 c ∈ S) hx hmid
      refine ⟨(hEdge N x0 c, (x1, y0, y1)), ?_, routeDecode_hEdge hN0 x0 c x1 y0 y1⟩
      rw [Finset.mem_product]
      refine ⟨List.mem_toFinset.mpr ?_, Finset.mem_univ _⟩
      apply mem_cutEdges_of G S
      · change (torusEndpoints hN0 (hEdge N x0 c)).1 ∈ S
        rw [torusEndpoints_hEdge]; exact hc1
      · change (torusEndpoints hN0 (hEdge N x0 c)).2 ∉ S
        rw [torusEndpoints_hEdge]; exact hc2
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_product, Finset.card_product, Finset.card_compl, Fintype.card_fin, hT,
    Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin] at hcard
  have hM : 0 < N * (N * N) := Nat.mul_pos hN0 (Nat.mul_pos hN0 hN0)
  change N * N / 3 < S.length at hlo
  change S.length ≤ 2 * (N * N) / 3 at hhi
  have h3lo : N * N ≤ 3 * S.length := by omega
  have h3hi : N * N ≤ 3 * (N * N - S.length) := by omega
  have hprod : (N * N) * (N * N) ≤ 9 * (S.length * (N * N - S.length)) := by
    calc (N * N) * (N * N) ≤ (3 * S.length) * (3 * (N * N - S.length)) := Nat.mul_le_mul h3lo h3hi
      _ = 9 * (S.length * (N * N - S.length)) := by ring
  have hkey : N * (N * (N * N)) ≤ (9 * C.card) * (N * (N * N)) := by
    calc N * (N * (N * N)) = (N * N) * (N * N) := by ring
      _ ≤ 9 * (S.length * (N * N - S.length)) := hprod
      _ ≤ 9 * (C.card * (N * (N * N))) := Nat.mul_le_mul_left 9 hcard
      _ = (9 * C.card) * (N * (N * N)) := by ring
  have hle : N ≤ 9 * C.card := Nat.le_of_mul_le_mul_right hkey hM
  exact (Nat.div_le_of_le_mul hle).trans hC

/-! ### Section 6: Block coarsening -/

/-- Vertices of `G` whose block index under `key` is `B`. -/
def blockVertices (G : TseitinGraph) {K : Nat} (key : Fin G.numV → Fin K) (B : Fin K) :
    List (Fin G.numV) :=
  (List.finRange G.numV).filter fun v => decide (key v = B)

/-- Total charge inside block `B`. -/
def blockCharge (G : TseitinGraph) {K : Nat} (key : Fin G.numV → Fin K)
    (charge : Fin G.numV → Bool) (B : Fin K) : Bool :=
  xorList charge (blockVertices G key B)

/-- `xorList` over a filtered list is `xorList` of a masked function. -/
theorem xorList_filter_eq {α : Type} (f : α → Bool) (p : α → Bool) (xs : List α) :
    xorList f (xs.filter p) = xorList (fun x => if p x then f x else false) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.filter_cons]
      cases hp : p x <;> simp only [xorList, hp, Bool.false_eq_true, ↓reduceIte, ih, Bool.false_xor]

/-- `xorList` of a pointwise `xor` is the `xor` of the two `xorList`s. -/
theorem xorList_xor_eq {α : Type} (g h : α → Bool) (xs : List α) :
    xorList (fun x => xor (g x) (h x)) xs = xor (xorList g xs) (xorList h xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [xorList, ih]
      cases g x <;> cases h x <;> cases xorList g xs <;> cases xorList h xs <;> rfl

/-- The constant-`false` function has `xorList` equal to `false`. -/
theorem xorList_const_false {α : Type} (xs : List α) : xorList (fun _ => false) xs = false := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => rw [xorList, Bool.false_xor, ih]

/-- Double sums of `xor` can be exchanged. -/
theorem xorList_comm_swap {α β : Type} (f : α → β → Bool) (xs : List α) (ys : List β) :
    xorList (fun x => xorList (f x) ys) xs = xorList (fun y => xorList (fun x => f x y) xs) ys := by
  induction xs with
  | nil => exact (xorList_const_false ys).symm
  | cons x xs ih => simp only [xorList, ih, xorList_xor_eq]

/-- A parity sum of a function vanishing on the list is `false`. -/
theorem xorList_eq_false_of_forall {α : Type} (f : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, f x = false) : xorList f xs = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [xorList, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),
        Bool.false_xor]

/-- Summing a point mass over a duplicate-free list containing the point gives the mass. -/
theorem xorList_point_mass {β : Type} [DecidableEq β] (b : Bool) (k : β) (ys : List β)
    (hnd : ys.Nodup) (hk : k ∈ ys) :
    xorList (fun y => if k = y then b else false) ys = b := by
  induction ys with
  | nil => cases hk
  | cons y ys ih =>
      obtain ⟨hy, hnd'⟩ := List.nodup_cons.mp hnd
      rw [xorList]
      by_cases hky : k = y
      · subst hky
        have hz : ∀ z ∈ ys, (if k = z then b else false) = false := by
          intro z hz
          have hne : ¬ k = z := fun h => hy (by rw [h]; exact hz)
          simp only [hne, ↓reduceIte]
        rw [xorList_eq_false_of_forall _ ys hz]
        simp
      · simp only [hky, ↓reduceIte, Bool.false_xor]
        rcases List.mem_cons.mp hk with h | h
        · exact absurd h hky
        · exact ih hnd' h

/-- Regrouping a parity sum by a key function. -/
theorem xorList_regroup {α β : Type} [DecidableEq β] (f : α → Bool) (key : α → β) (xs : List α)
    (ys : List β) (hnd : ys.Nodup) (hcov : ∀ x ∈ xs, key x ∈ ys) :
    xorList (fun y => xorList f (xs.filter fun x => decide (key x = y))) ys = xorList f xs := by
  have h1 : (fun y => xorList f (xs.filter fun x => decide (key x = y))) =
      fun y => xorList (fun x => if key x = y then f x else false) xs := by
    funext y
    rw [xorList_filter_eq]
    congr 1
    funext x
    by_cases h : key x = y <;> simp [h]
  rw [h1, ← xorList_comm_swap]
  have h2 : ∀ zs : List α, (∀ x ∈ zs, key x ∈ ys) →
      xorList (fun x => xorList (fun y => if key x = y then f x else false) ys) zs =
        xorList f zs := by
    intro zs hzs
    induction zs with
    | nil => rfl
    | cons z zs ih =>
        rw [xorList, xorList, xorList_point_mass (f z) (key z) ys hnd (hzs z List.mem_cons_self),
          ih (fun x hx => hzs x (List.mem_cons_of_mem _ hx))]
  exact h2 xs hcov

/-- **Coarsening preserves the total charge.**  For any block partition `key`, the block
charges add up to the total charge of `G`; in particular, an odd instance stays odd. -/
theorem coarsened_charge_sum_eq_orig (G : TseitinGraph) {K : Nat} (key : Fin G.numV → Fin K)
    (charge : Fin G.numV → Bool) :
    xorList (blockCharge G key charge) (List.finRange K) = totalCharge G charge :=
  xorList_regroup charge key (List.finRange G.numV) (List.finRange K) (List.nodup_finRange K)
    (fun x _ => List.mem_finRange (key x))

/-- **Coarse Tseitin constraint.**  Under any assignment satisfying every fine vertex constraint,
the parity of the boundary edges of block `B` equals the block charge of `B`. -/
theorem block_boundary_parity (G : TseitinGraph) {K : Nat} (key : Fin G.numV → Fin K)
    (charge : Fin G.numV → Bool) (a : Assignment G.numE) (hsat : ∀ v, parityAt G v a = charge v)
    (B : Fin K) :
    xorList a (cutEdges G (blockVertices G key B)) = blockCharge G key charge B := by
  unfold blockCharge blockVertices
  rw [← xor_parityAt_eq_cutEdges G _ ((List.nodup_finRange _).filter _) a]
  congr 1
  funext v
  exact hsat v

/-- Coarse block index of a torus vertex when the side is `N = m * b`: the vertex `(r, c)` lies in
block `(r / b, c / b)` of the `m × m` coarse torus. -/
def torusBlockOf (m b : Nat) (hm : 0 < m) (hb : 0 < b) (v : Fin ((m * b) * (m * b))) :
    Fin (m * m) :=
  tvert m ⟨(trow (Nat.mul_pos hm hb) v).val / b,
      (Nat.div_lt_iff_lt_mul hb).mpr (trow (Nat.mul_pos hm hb) v).isLt⟩
    ⟨(tcol (Nat.mul_pos hm hb) v).val / b,
      (Nat.div_lt_iff_lt_mul hb).mpr (tcol (Nat.mul_pos hm hb) v).isLt⟩

/-- **Coarse torus charge is odd.**  Partitioning the `(m b) × (m b)` torus into `b × b` blocks,
the coarse charges on the `m × m` block torus still have odd total. -/
theorem torus_coarsened_charge_odd (m b : Nat) (hm : 0 < m) (hb : 0 < b) (hN : 2 ≤ m * b) :
    xorList (blockCharge (torus2D (m * b) hN) (torusBlockOf m b hm hb)
      (vertexZeroCharge (torus2D (m * b) hN))) (List.finRange (m * m)) = true := by
  rw [coarsened_charge_sum_eq_orig]
  exact torus2D_charge_total (m * b) hN

end PNP.GridTseitinBlockAndKTreeCore
