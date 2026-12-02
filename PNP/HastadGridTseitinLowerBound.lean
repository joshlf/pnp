/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license; see LICENSE-APACHE and LICENSE-MIT.
-/
import PNP.HastadGridTseitinSwitchingCore
import PNP.AC0FregeTseitinSeparations
import PNP.AC02FregeResXorSim
import PNP.StabbingPlanesTseitinAndPHP

/-!
# Lower and Upper Bounds for the Torus Tseitin Formula

This module proves the bounds on `grid2DTseitinCNF N hN` that frame Håstad's *On Small-Depth
Frege Proofs for Tseitin for Grids* (*J. ACM* 68(1), 2021).

## Main results

- `grid2DTseitin_dagRes_width_lb`: every DAG resolution refutation has width at least `N / 9`
  (from the isoperimetric inequality `torus2D_expansion`).
- `grid2DTseitin_treeRes_size_lb`: every tree-like resolution refutation has at least
  `2 ^ (N / 9 - 4)` leaves.
- `benSasson_torus_embedding_spec`: the bounded-degree Ben-Sasson graph `benSassonGraph n`
  embeds into the torus of side `N ≥ 3n + 3` along edge-disjoint trails, with every odd vertex
  joined to vertex `0` by a flip trail.  Crossings are harmless for Tseitin formulas: at a crossing
  vertex each of the two crossing variables occurs twice, so the parity constraint there becomes a
  tautology.
- `grid2DTseitin_ac0Frege_lower_bound`: **unconditional bounded-depth Frege lower bound.**  For
  every depth `d` there is an explicit threshold such that every depth-`d` `AC⁰`-Frege refutation of
  the `N × N` torus formula has symbol size at least `2 ^ natRoot E ((N - 3) / 3) / 1585`, where
  `E = 5 ^ (max d 2 + 5)`.  This is a size bound of the form `2 ^ (N ^ ε_d)` with `ε_d = 5 ^ -(d+7)`
  (up to constants).  The proof pulls a refutation back along the embedding above and applies the
  Ben-Sasson lower bound `ac0Frege_tseitin_exponential_lower_bound`.
- `grid2DTseitin_parity_refutation_linear`, `grid2DTseitin_ac02_poly_refutation`,
  `grid2DTseitin_sp_quasipoly`: linear-size `Res(⊕)` refutations, polynomial-size depth-`6`
  `AC⁰[2]`-Frege refutations, and quasipolynomial Stabbing Planes refutations.
- `grid2DTseitin_ac02_vs_ac0Frege_separation`: on the torus family, depth-`6` `AC⁰[2]`-Frege has
  polynomial refutations while every fixed depth of `AC⁰`-Frege needs size `2 ^ (N ^ Ω(1))`.

## Relation to Håstad's theorem

Håstad proves the sharper bound `2 ^ Ω(N ^ (1 / (58 (d + 1))))`, whose exponent decays only
linearly in `d`; that is what rules out polynomial-size refutations up to depth
`Θ(log N / log log N)`.  His proof uses a switching lemma tailored to grid restrictions, which is
not formalized here.  The bound proved here has an exponent decaying exponentially in `d`, so it
covers every fixed depth but not depths growing with `N`.  Likewise, the DAG resolution *size*
bound `2 ^ Ω(N)` for the grid is not derived: the width-to-size relation applied to the
`N / 9` width bound gives only a constant, because the formula has `Θ(N²)` variables.
-/

namespace PNP.HastadGridTseitinLowerBound

open PNP.FiniteSearch PNP.PigeonholeTreeResolution PNP.DAGResolutionWidthSize
open PNP.ParisWilkieAC0FregeIndependence PNP.AC02FregeWRPBarrier PNP.AC0FregeTseitinCore
open PNP.AC0FregePHPLowerBound PNP.AC0FregeTseitinSeparations
open PNP.GridTseitinBlockAndKTreeCore PNP.HastadGridTseitinSwitchingCore

/-! ### Section 1: Resolution width and tree-like size -/

/-- **Width lower bound.**  Every DAG resolution refutation of the torus formula has width at
least `N / 9`. -/
theorem grid2DTseitin_dagRes_width_lb (N : Nat) (hN : 2 ≤ N)
    (π : DAGResProof (grid2DTseitinCNF N hN)) : N / 9 ≤ π.width :=
  tseitin_width_ge_expansion (torus2D N hN) (vertexZeroCharge (torus2D N hN))
    (torus2D_connected N hN) (torus2D_charge_total N hN) (by change 3 ≤ N * N; nlinarith)
    (N / 9) (torus2D_expansion N hN) π

/-- **Tree-like resolution size lower bound.**  Every tree-like resolution refutation of the torus
formula has at least `2 ^ (N / 9 - 4)` leaves. -/
theorem grid2DTseitin_treeRes_size_lb (N : Nat) (hN : 2 ≤ N)
    (t : TreeResProof (grid2DTseitinCNF N hN)) : 2 ^ (N / 9 - 4) ≤ t.tree.leaves :=
  gridTseitin_treeRes_lb N hN t

/-! ### Section 2: Coordinates, edges, and straight segments on the torus -/

/-- The coordinate `k mod N`. -/
def fN {N : Nat} (hN : 2 ≤ N) (k : Nat) : Fin N := ⟨k % N, Nat.mod_lt _ (by omega)⟩

/-- Below `N`, `fN` is the identity. -/
theorem fN_val {N : Nat} (hN : 2 ≤ N) {k : Nat} (hk : k < N) : (fN hN k).val = k :=
  Nat.mod_eq_of_lt hk

/-- `fN` commutes with the successor. -/
theorem succMod_fN {N : Nat} (hN : 2 ≤ N) (h : 0 < N) (k : Nat) :
    succMod h (fN hN k) = fN hN (k + 1) :=
  Fin.ext (by simp only [succMod, fN, Nat.mod_add_mod])

/-- `fN` is periodic. -/
theorem fN_self {N : Nat} (hN : 2 ≤ N) : fN hN N = fN hN 0 :=
  Fin.ext (by simp only [fN, Nat.mod_self, Nat.zero_mod])

/-- The torus vertex `(r mod N, c mod N)`. -/
def pt {N : Nat} (hN : 2 ≤ N) (r c : Nat) : Fin (torus2D N hN).numV :=
  tvert N (fN hN r) (fN hN c)

/-- The horizontal edge leaving `(r, c)`. -/
def hE {N : Nat} (hN : 2 ≤ N) (r c : Nat) : Fin (torus2D N hN).numE :=
  hEdge N (fN hN r) (fN hN c)

/-- The vertical edge leaving `(r, c)`. -/
def vE {N : Nat} (hN : 2 ≤ N) (r c : Nat) : Fin (torus2D N hN).numE :=
  vEdge N (fN hN r) (fN hN c)

/-- Endpoints of `hE`. -/
theorem endpoints_hE {N : Nat} (hN : 2 ≤ N) (r c : Nat) :
    (torus2D N hN).endpoints (hE hN r c) = (pt hN r c, pt hN r (c + 1)) := by
  show torusEndpoints _ (hEdge N (fN hN r) (fN hN c)) = _
  rw [torusEndpoints_hEdge, succMod_fN]
  rfl

/-- Endpoints of `vE`. -/
theorem endpoints_vE {N : Nat} (hN : 2 ≤ N) (r c : Nat) :
    (torus2D N hN).endpoints (vE hN r c) = (pt hN r c, pt hN (r + 1) c) := by
  show torusEndpoints _ (vEdge N (fN hN r) (fN hN c)) = _
  rw [torusEndpoints_vEdge, succMod_fN]
  rfl

/-- Coordinates below `N` are determined by `pt`. -/
theorem pt_inj {N : Nat} (hN : 2 ≤ N) {r c r' c' : Nat} (hr : r < N) (hc : c < N)
    (hr' : r' < N) (hc' : c' < N) (h : pt hN r c = pt hN r' c') : r = r' ∧ c = c' := by
  obtain ⟨h1, h2⟩ := tvert_inj (by omega) h
  have e1 := congrArg Fin.val h1
  have e2 := congrArg Fin.val h2
  rw [fN_val hN hr, fN_val hN hr'] at e1
  rw [fN_val hN hc, fN_val hN hc'] at e2
  exact ⟨e1, e2⟩

/-- Coordinates below `N` are determined by `hE`. -/
theorem hE_inj {N : Nat} (hN : 2 ≤ N) {r c r' c' : Nat} (hr : r < N) (hc : c < N)
    (hr' : r' < N) (hc' : c' < N) (h : hE hN r c = hE hN r' c') : r = r' ∧ c = c' := by
  obtain ⟨h1, h2⟩ := hEdge_inj (by omega) h
  have e1 := congrArg Fin.val h1
  have e2 := congrArg Fin.val h2
  rw [fN_val hN hr, fN_val hN hr'] at e1
  rw [fN_val hN hc, fN_val hN hc'] at e2
  exact ⟨e1, e2⟩

/-- Coordinates below `N` are determined by `vE`. -/
theorem vE_inj {N : Nat} (hN : 2 ≤ N) {r c r' c' : Nat} (hr : r < N) (hc : c < N)
    (hr' : r' < N) (hc' : c' < N) (h : vE hN r c = vE hN r' c') : r = r' ∧ c = c' := by
  obtain ⟨h1, h2⟩ := vEdge_inj (by omega) h
  have e1 := congrArg Fin.val h1
  have e2 := congrArg Fin.val h2
  rw [fN_val hN hr, fN_val hN hr'] at e1
  rw [fN_val hN hc, fN_val hN hc'] at e2
  exact ⟨e1, e2⟩

/-- Horizontal and vertical edges differ. -/
theorem hE_ne_vE {N : Nat} (hN : 2 ≤ N) (r c r' c' : Nat) : hE hN r c ≠ vE hN r' c' :=
  hEdge_ne_vEdge _ _ _ _

/-- The horizontal segment of `k` edges starting at `(r, c)`. -/
def hSeg {N : Nat} (hN : 2 ≤ N) (r c k : Nat) : List (Fin (torus2D N hN).numE) :=
  (List.range k).map fun t => hE hN r (c + t)

/-- The vertical segment of `k` edges starting at `(r, c)`. -/
def vSeg {N : Nat} (hN : 2 ≤ N) (r c k : Nat) : List (Fin (torus2D N hN).numE) :=
  (List.range k).map fun t => vE hN (r + t) c

/-- Membership in a horizontal segment. -/
theorem mem_hSeg {N : Nat} (hN : 2 ≤ N) (r c k : Nat) (e : Fin (torus2D N hN).numE) :
    e ∈ hSeg hN r c k ↔ ∃ t < k, e = hE hN r (c + t) := by
  simp only [hSeg, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩

/-- Membership in a vertical segment. -/
theorem mem_vSeg {N : Nat} (hN : 2 ≤ N) (r c k : Nat) (e : Fin (torus2D N hN).numE) :
    e ∈ vSeg hN r c k ↔ ∃ t < k, e = vE hN (r + t) c := by
  simp only [vSeg, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩

/-- A horizontal segment is a trail from `(r, c)` to `(r, c + k)`. -/
theorem hSeg_trail {N : Nat} (hN : 2 ≤ N) (r c : Nat) :
    ∀ k, IsTrail (torus2D N hN) (pt hN r c) (hSeg hN r c k) (pt hN r (c + k))
  | 0 => by simp only [hSeg, List.range_zero, List.map_nil, Nat.add_zero]; exact .nil _
  | k + 1 => by
      have h := hSeg_trail hN r c k
      simp only [hSeg, List.range_succ, List.map_append, List.map_cons, List.map_nil] at h ⊢
      refine h.append (.cons (hE hN r (c + k)) (Or.inl ?_) (.nil _))
      rw [endpoints_hE, Nat.add_assoc]

/-- A vertical segment is a trail from `(r, c)` to `(r + k, c)`. -/
theorem vSeg_trail {N : Nat} (hN : 2 ≤ N) (r c : Nat) :
    ∀ k, IsTrail (torus2D N hN) (pt hN r c) (vSeg hN r c k) (pt hN (r + k) c)
  | 0 => by simp only [vSeg, List.range_zero, List.map_nil, Nat.add_zero]; exact .nil _
  | k + 1 => by
      have h := vSeg_trail hN r c k
      simp only [vSeg, List.range_succ, List.map_append, List.map_cons, List.map_nil] at h ⊢
      refine h.append (.cons (vE hN (r + k) c) (Or.inl ?_) (.nil _))
      rw [endpoints_vE, Nat.add_assoc]

/-- A horizontal segment inside one period has no repeated edges. -/
theorem hSeg_nodup {N : Nat} (hN : 2 ≤ N) {r c k : Nat} (hr : r < N) (hck : c + k ≤ N) :
    (hSeg hN r c k).Nodup := by
  refine List.Nodup.map_on (fun x hx y hy hxy => ?_) List.nodup_range
  rw [List.mem_range] at hx hy
  have := (hE_inj hN hr (by omega) hr (by omega) hxy).2
  omega

/-- A vertical segment inside one period has no repeated edges. -/
theorem vSeg_nodup {N : Nat} (hN : 2 ≤ N) {r c k : Nat} (hc : c < N) (hrk : r + k ≤ N) :
    (vSeg hN r c k).Nodup := by
  refine List.Nodup.map_on (fun x hx y hy hxy => ?_) List.nodup_range
  rw [List.mem_range] at hx hy
  have := (vE_inj hN (by omega) hc (by omega) hc hxy).1
  omega

/-- A horizontal followed by a vertical segment has no repeated edges. -/
theorem hSeg_append_vSeg_nodup {N : Nat} (hN : 2 ≤ N) {r c k r' c' k' : Nat} (hr : r < N)
    (hck : c + k ≤ N) (hc' : c' < N) (hrk : r' + k' ≤ N) :
    (hSeg hN r c k ++ vSeg hN r' c' k').Nodup := by
  rw [List.nodup_append]
  refine ⟨hSeg_nodup hN hr hck, vSeg_nodup hN hc' hrk, fun a ha b hb hab => ?_⟩
  obtain ⟨t, _, rfl⟩ := (mem_hSeg hN _ _ _ a).mp ha
  obtain ⟨t', _, rfl⟩ := (mem_vSeg hN _ _ _ b).mp hb
  exact hE_ne_vE hN _ _ _ _ hab

/-- A vertical followed by a horizontal segment has no repeated edges. -/
theorem vSeg_append_hSeg_nodup {N : Nat} (hN : 2 ≤ N) {r c k r' c' k' : Nat} (hc : c < N)
    (hrk : r + k ≤ N) (hr' : r' < N) (hck : c' + k' ≤ N) :
    (vSeg hN r c k ++ hSeg hN r' c' k').Nodup := by
  rw [List.nodup_append]
  refine ⟨vSeg_nodup hN hc hrk, hSeg_nodup hN hr' hck, fun a ha b hb hab => ?_⟩
  obtain ⟨t, _, rfl⟩ := (mem_vSeg hN _ _ _ a).mp ha
  obtain ⟨t', _, rfl⟩ := (mem_hSeg hN _ _ _ b).mp hb
  exact hE_ne_vE hN _ _ _ _ hab.symm

/-! ### Section 3: Embedding the Ben-Sasson graph into the torus

The pigeon vertex `P(i, j)` of `benSassonGraph n` sits at `(3i + 1, 3j + 1)` and the hole vertex
`H(i, j)` at `(3i + 2, 3j + 2)`.  Pigeon spines run along rows `3i + 1`, hole spines along columns
`3j + 2`, and the cross edge `P(i, j) — H(i, j)` takes one step down and one step right.  The odd
vertices `P(i, n - 1)` and `H(n, j)` are joined to vertex `(0, 0)` through the unused row `0`,
column `0`, and the part of the torus beyond the embedded region. -/

/-- `(a * b + k) / b = a` and `(a * b + k) % b = k` for `k < b`. -/
theorem divmod_add {a b k : Nat} (hb : 0 < b) (hk : k < b) :
    (a * b + k) / b = a ∧ (a * b + k) % b = k := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hk, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]

/-- Route of the cross edge `(i, j)`: one step down from `P(i, j)`, then one step right. -/
def crossRoute {N : Nat} (hN : 2 ≤ N) (i j : Nat) : List (Fin (torus2D N hN).numE) :=
  vSeg hN (3 * i + 1) (3 * j + 1) 1 ++ hSeg hN (3 * i + 2) (3 * j + 1) 1

/-- Route of the pigeon-spine edge `(i, j)`: three steps right along row `3i + 1`. -/
def pRoute {N : Nat} (hN : 2 ≤ N) (i j : Nat) : List (Fin (torus2D N hN).numE) :=
  hSeg hN (3 * i + 1) (3 * j + 1) 3

/-- Route of the hole-spine edge `(i, j)`: three steps down along column `3j + 2`. -/
def hRoute {N : Nat} (hN : 2 ≤ N) (i j : Nat) : List (Fin (torus2D N hN).numE) :=
  vSeg hN (3 * i + 2) (3 * j + 2) 3

/-- Route of an arbitrary edge of `benSassonGraph n`, decoded from its index. -/
def bsRoute {N : Nat} (hN : 2 ≤ N) (n : Nat) (f : Fin (bsNumE n)) :
    List (Fin (torus2D N hN).numE) :=
  if f.val < (n + 1) * n then crossRoute hN (f.val / n) (f.val % n)
  else if f.val < (n + 1) * n + (n + 1) * (n - 1) then
    pRoute hN ((f.val - (n + 1) * n) / (n - 1)) ((f.val - (n + 1) * n) % (n - 1))
  else
    hRoute hN ((f.val - (n + 1) * n - (n + 1) * (n - 1)) / n)
      ((f.val - (n + 1) * n - (n + 1) * (n - 1)) % n)

/-- Placement of the vertices of `benSassonGraph n` in the torus. -/
def bsBranch {N : Nat} (hN : 2 ≤ N) (n : Nat) (w : Fin (bsNumV n)) : Fin (torus2D N hN).numV :=
  if w.val < (n + 1) * n then pt hN (3 * (w.val / n) + 1) (3 * (w.val % n) + 1)
  else pt hN (3 * ((w.val - (n + 1) * n) / n) + 2) (3 * ((w.val - (n + 1) * n) % n) + 2)

/-- Flip trail of the odd pigeon vertex in row `i`: right to the edge of the torus, then down to
`(0, 0)` along column `0`. -/
def pFlip {N : Nat} (hN : 2 ≤ N) (n i : Nat) : List (Fin (torus2D N hN).numE) :=
  hSeg hN (3 * i + 1) (3 * n - 2) (N - (3 * n - 2)) ++ vSeg hN (3 * i + 1) 0 (N - (3 * i + 1))

/-- Flip trail of the odd hole vertex in column `j`: down to the edge of the torus, then right to
`(0, 0)` along row `0`. -/
def hFlip {N : Nat} (hN : 2 ≤ N) (n j : Nat) : List (Fin (torus2D N hN).numE) :=
  vSeg hN (3 * n + 2) (3 * j + 2) (N - (3 * n + 2)) ++ hSeg hN 0 (3 * j + 2) (N - (3 * j + 2))

/-- Flip trail of a vertex of `benSassonGraph n` (only used for odd vertices). -/
def bsFlip {N : Nat} (hN : 2 ≤ N) (n : Nat) (w : Fin (bsNumV n)) : List (Fin (torus2D N hN).numE) :=
  if w.val < (n + 1) * n then pFlip hN n (w.val / n) else hFlip hN n ((w.val - (n + 1) * n) % n)

/-- Index of a cross edge. -/
theorem bsCrossEdge_val {n : Nat} (i : Fin (n + 1)) (j : Fin n) :
    (bsCrossEdge n i j).val = i.val * n + j.val := rfl

/-- Index of a pigeon-spine edge. -/
theorem bsPSpineEdge_val {n : Nat} (i : Fin (n + 1)) (j : Fin (n - 1)) :
    (bsPSpineEdge n i j).val = (n + 1) * n + i.val * (n - 1) + j.val := rfl

/-- Index of a hole-spine edge. -/
theorem bsHSpineEdge_val {n : Nat} (i j : Fin n) :
    (bsHSpineEdge n i j).val = (n + 1) * n + (n + 1) * (n - 1) + i.val * n + j.val := rfl

/-- Route of a cross edge. -/
theorem bsRoute_cross {N : Nat} (hN : 2 ≤ N) {n : Nat} (i : Fin (n + 1)) (j : Fin n) :
    bsRoute hN n (bsCrossEdge n i j) = crossRoute hN i.val j.val := by
  have hlt : i.val * n + j.val < (n + 1) * n := bsPVert_val_lt i j
  have hpos : 0 < n := by have := j.isLt; omega
  obtain ⟨hd, hm⟩ := divmod_add (a := i.val) hpos j.isLt
  simp only [bsRoute, bsCrossEdge_val, hlt, ↓reduceIte, hd, hm]

/-- Route of a pigeon-spine edge. -/
theorem bsRoute_pSpine {N : Nat} (hN : 2 ≤ N) {n : Nat} (i : Fin (n + 1)) (j : Fin (n - 1)) :
    bsRoute hN n (bsPSpineEdge n i j) = pRoute hN i.val j.val := by
  have hi : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
  have hj : j.val < n - 1 := j.isLt
  have hmul : i.val * (n - 1) ≤ n * (n - 1) := Nat.mul_le_mul_right (n - 1) hi
  have hs : (n + 1) * (n - 1) = n * (n - 1) + (n - 1) := Nat.succ_mul n (n - 1)
  have h1 : ¬ (n + 1) * n + i.val * (n - 1) + j.val < (n + 1) * n := by omega
  have h2 : (n + 1) * n + i.val * (n - 1) + j.val < (n + 1) * n + (n + 1) * (n - 1) := by omega
  have hk : (n + 1) * n + i.val * (n - 1) + j.val - (n + 1) * n = i.val * (n - 1) + j.val := by
    omega
  obtain ⟨hd, hm⟩ := divmod_add (a := i.val) (by omega : 0 < n - 1) hj
  simp only [bsRoute, bsPSpineEdge_val, h1, h2, ↓reduceIte, hk, hd, hm]

/-- Route of a hole-spine edge. -/
theorem bsRoute_hSpine {N : Nat} (hN : 2 ≤ N) {n : Nat} (i j : Fin n) :
    bsRoute hN n (bsHSpineEdge n i j) = hRoute hN i.val j.val := by
  have hi : i.val < n := i.isLt
  have hj : j.val < n := j.isLt
  have h1 : ¬ (n + 1) * n + (n + 1) * (n - 1) + i.val * n + j.val < (n + 1) * n := by omega
  have h2 : ¬ (n + 1) * n + (n + 1) * (n - 1) + i.val * n + j.val <
      (n + 1) * n + (n + 1) * (n - 1) := by omega
  have hk : (n + 1) * n + (n + 1) * (n - 1) + i.val * n + j.val - (n + 1) * n -
      (n + 1) * (n - 1) = i.val * n + j.val := by omega
  obtain ⟨hd, hm⟩ := divmod_add (a := i.val) (by omega : 0 < n) hj
  simp only [bsRoute, bsHSpineEdge_val, h1, h2, ↓reduceIte, hk, hd, hm]

/-- Placement of a pigeon vertex. -/
theorem bsBranch_P {N : Nat} (hN : 2 ≤ N) {n : Nat} (i : Fin (n + 1)) (j : Fin n) :
    bsBranch hN n (bsPVert n i j) = pt hN (3 * i.val + 1) (3 * j.val + 1) := by
  have hlt : i.val * n + j.val < (n + 1) * n := bsPVert_val_lt i j
  obtain ⟨hd, hm⟩ := divmod_add (a := i.val) (by have := j.isLt; omega : 0 < n) j.isLt
  have hv : (bsPVert n i j).val = i.val * n + j.val := rfl
  simp only [bsBranch, hv, hlt, ↓reduceIte, hd, hm]

/-- Placement of a hole vertex. -/
theorem bsBranch_H {N : Nat} (hN : 2 ≤ N) {n : Nat} (i : Fin (n + 1)) (j : Fin n) :
    bsBranch hN n (bsHVert n i j) = pt hN (3 * i.val + 2) (3 * j.val + 2) := by
  have hv : (bsHVert n i j).val = (n + 1) * n + i.val * n + j.val := rfl
  have h1 : ¬ (n + 1) * n + i.val * n + j.val < (n + 1) * n := by omega
  have hk : (n + 1) * n + i.val * n + j.val - (n + 1) * n = i.val * n + j.val := by omega
  obtain ⟨hd, hm⟩ := divmod_add (a := i.val) (by have := j.isLt; omega : 0 < n) j.isLt
  simp only [bsBranch, hv, h1, ↓reduceIte, hk, hd, hm]

/-- Flip trail of a pigeon vertex. -/
theorem bsFlip_P {N : Nat} (hN : 2 ≤ N) {n : Nat} (i : Fin (n + 1)) (j : Fin n) :
    bsFlip hN n (bsPVert n i j) = pFlip hN n i.val := by
  have hlt : i.val * n + j.val < (n + 1) * n := bsPVert_val_lt i j
  obtain ⟨hd, _⟩ := divmod_add (a := i.val) (by have := j.isLt; omega : 0 < n) j.isLt
  have hv : (bsPVert n i j).val = i.val * n + j.val := rfl
  simp only [bsFlip, hv, hlt, ↓reduceIte, hd]

/-- Flip trail of a hole vertex. -/
theorem bsFlip_H {N : Nat} (hN : 2 ≤ N) {n : Nat} (i : Fin (n + 1)) (j : Fin n) :
    bsFlip hN n (bsHVert n i j) = hFlip hN n j.val := by
  have hv : (bsHVert n i j).val = (n + 1) * n + i.val * n + j.val := rfl
  have h1 : ¬ (n + 1) * n + i.val * n + j.val < (n + 1) * n := by omega
  have hk : (n + 1) * n + i.val * n + j.val - (n + 1) * n = i.val * n + j.val := by omega
  obtain ⟨_, hm⟩ := divmod_add (a := i.val) (by have := j.isLt; omega : 0 < n) j.isLt
  simp only [bsFlip, hv, h1, ↓reduceIte, hk, hm]

/-- Edges of a cross route. -/
theorem mem_crossRoute {N : Nat} (hN : 2 ≤ N) (i j : Nat) (e : Fin (torus2D N hN).numE) :
    e ∈ crossRoute hN i j ↔ e = vE hN (3 * i + 1) (3 * j + 1) ∨ e = hE hN (3 * i + 2) (3 * j + 1) := by
  rw [crossRoute, List.mem_append, mem_hSeg, mem_vSeg]
  constructor
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · left; rw [show t = 0 by omega, Nat.add_zero]
    · right; rw [show t = 0 by omega, Nat.add_zero]
  · rintro (rfl | rfl)
    · exact Or.inl ⟨0, by omega, by rw [Nat.add_zero]⟩
    · exact Or.inr ⟨0, by omega, by rw [Nat.add_zero]⟩

/-- Shape of the edges used by the routes of `benSassonGraph n`. -/
theorem mem_bsRoute_shape {N : Nat} (hN : 2 ≤ N) {n : Nat} (f : Fin (bsNumE n))
    (e : Fin (torus2D N hN).numE) (he : e ∈ bsRoute hN n f) :
    (∃ i ≤ n, ∃ j < n, e = vE hN (3 * i + 1) (3 * j + 1) ∨ e = hE hN (3 * i + 2) (3 * j + 1)) ∨
    (∃ i ≤ n, ∃ j, j + 1 < n ∧ ∃ t < 3, e = hE hN (3 * i + 1) (3 * j + 1 + t)) ∨
    (∃ i < n, ∃ j < n, ∃ t < 3, e = vE hN (3 * i + 2 + t) (3 * j + 2)) := by
  rcases bsEdge_cases f with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
  · rw [bsRoute_cross, mem_crossRoute] at he
    exact Or.inl ⟨i.val, by have := i.isLt; omega, j.val, j.isLt, he⟩
  · rw [bsRoute_pSpine, pRoute, mem_hSeg] at he
    exact Or.inr (Or.inl ⟨i.val, by have := i.isLt; omega, j.val, by have := j.isLt; omega, he⟩)
  · rw [bsRoute_hSpine, hRoute, mem_vSeg] at he
    exact Or.inr (Or.inr ⟨i.val, i.isLt, j.val, j.isLt, he⟩)

/-- The placement is injective. -/
theorem bsBranch_injective {N : Nat} (hN : 2 ≤ N) {n : Nat} (h3 : 3 * n + 3 ≤ N) :
    Function.Injective (bsBranch hN n) := by
  intro w w' h
  rcases bsVert_cases w with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ <;>
    rcases bsVert_cases w' with ⟨i', j', rfl⟩ | ⟨i', j', rfl⟩ <;>
    simp only [bsBranch_P, bsBranch_H] at h <;>
    have := i.isLt <;> have := j.isLt <;> have := i'.isLt <;> have := j'.isLt <;>
    obtain ⟨h1, h2⟩ := pt_inj hN (by omega) (by omega) (by omega) (by omega) h
  · rw [Fin.ext (show i.val = i'.val by omega), Fin.ext (show j.val = j'.val by omega)]
  · omega
  · omega
  · rw [Fin.ext (show i.val = i'.val by omega), Fin.ext (show j.val = j'.val by omega)]

/-- Every route is a trail between the placed endpoints, so it has endpoint parity. -/
theorem bsRoute_endParity {N : Nat} (hN : 2 ≤ N) {n : Nat} (h3 : 3 * n + 3 ≤ N)
    (f : Fin (benSassonGraph n).numE) :
    EndParity (torus2D N hN) (bsRoute hN n f) (bsBranch hN n ((benSassonGraph n).endpoints f).1)
      (bsBranch hN n ((benSassonGraph n).endpoints f).2) := by
  rcases bsEdge_cases f with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
  · rw [bsEndpoints_cross, bsRoute_cross, bsBranch_P, bsBranch_H]
    have := i.isLt; have := j.isLt
    have h1 := vSeg_trail hN (3 * i.val + 1) (3 * j.val + 1) 1
    rw [show 3 * i.val + 1 + 1 = 3 * i.val + 2 by omega] at h1
    have h2 := hSeg_trail hN (3 * i.val + 2) (3 * j.val + 1) 1
    rw [show 3 * j.val + 1 + 1 = 3 * j.val + 2 by omega] at h2
    exact (h1.append h2).endParity
      (vSeg_append_hSeg_nodup hN (by omega) (by omega) (by omega) (by omega))
  · rw [bsEndpoints_pSpine, bsRoute_pSpine, bsBranch_P, bsBranch_P]
    have := i.isLt; have := j.isLt
    have h1 := hSeg_trail hN (3 * i.val + 1) (3 * j.val + 1) 3
    rw [show 3 * j.val + 1 + 3 = 3 * (j.val + 1) + 1 by omega] at h1
    exact h1.endParity (hSeg_nodup hN (by omega) (by omega))
  · rw [bsEndpoints_hSpine, bsRoute_hSpine, bsBranch_H, bsBranch_H]
    have := i.isLt; have := j.isLt
    have h1 := vSeg_trail hN (3 * i.val + 2) (3 * j.val + 2) 3
    rw [show 3 * i.val + 2 + 3 = 3 * (i.val + 1) + 2 by omega] at h1
    exact h1.endParity (vSeg_nodup hN (by omega) (by omega))

/-- Distinct edges of `benSassonGraph n` have edge-disjoint routes. -/
theorem bsRoute_disjoint {N : Nat} (hN : 2 ≤ N) {n : Nat} (h3 : 3 * n + 3 ≤ N)
    (f f' : Fin (benSassonGraph n).numE) (e : Fin (torus2D N hN).numE)
    (hf : e ∈ bsRoute hN n f) (hf' : e ∈ bsRoute hN n f') : f = f' := by
  rcases bsEdge_cases f with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ <;>
    rcases bsEdge_cases f' with ⟨i', j', rfl⟩ | ⟨i', j', rfl⟩ | ⟨i', j', rfl⟩ <;>
    simp only [bsRoute_cross, bsRoute_pSpine, bsRoute_hSpine] at hf hf' <;>
    (first | rw [mem_crossRoute] at hf | rw [pRoute, mem_hSeg] at hf | rw [hRoute, mem_vSeg] at hf) <;>
    (first | rw [mem_crossRoute] at hf' | rw [pRoute, mem_hSeg] at hf' |
      rw [hRoute, mem_vSeg] at hf') <;>
    have := i.isLt <;> have := j.isLt <;> have := i'.isLt <;> have := j'.isLt
  · rcases hf with rfl | rfl <;> rcases hf' with h | h
    · obtain ⟨h1, h2⟩ := vE_inj hN (by omega) (by omega) (by omega) (by omega) h
      rw [Fin.ext (show i.val = i'.val by omega), Fin.ext (show j.val = j'.val by omega)]
    · exact absurd h.symm (hE_ne_vE hN _ _ _ _)
    · exact absurd h (hE_ne_vE hN _ _ _ _)
    · obtain ⟨h1, h2⟩ := hE_inj hN (by omega) (by omega) (by omega) (by omega) h
      rw [Fin.ext (show i.val = i'.val by omega), Fin.ext (show j.val = j'.val by omega)]
  · obtain ⟨t', ht', h⟩ := hf'
    rcases hf with rfl | rfl
    · exact absurd h.symm (hE_ne_vE hN _ _ _ _)
    · have := (hE_inj hN (by omega) (by omega) (by omega) (by omega) h).1; omega
  · obtain ⟨t', ht', h⟩ := hf'
    rcases hf with rfl | rfl
    · have := (vE_inj hN (by omega) (by omega) (by omega) (by omega) h).2; omega
    · exact absurd h (hE_ne_vE hN _ _ _ _)
  · obtain ⟨t, ht, rfl⟩ := hf
    rcases hf' with h | h
    · exact absurd h (hE_ne_vE hN _ _ _ _)
    · have := (hE_inj hN (by omega) (by omega) (by omega) (by omega) h).1; omega
  · obtain ⟨t, ht, rfl⟩ := hf
    obtain ⟨t', ht', h⟩ := hf'
    obtain ⟨h1, h2⟩ := hE_inj hN (by omega) (by omega) (by omega) (by omega) h
    rw [Fin.ext (show i.val = i'.val by omega), Fin.ext (show j.val = j'.val by omega)]
  · obtain ⟨t, ht, rfl⟩ := hf
    obtain ⟨t', ht', h⟩ := hf'
    exact absurd h (hE_ne_vE hN _ _ _ _)
  · obtain ⟨t, ht, rfl⟩ := hf
    rcases hf' with h | h
    · have := (vE_inj hN (by omega) (by omega) (by omega) (by omega) h).2; omega
    · exact absurd h.symm (hE_ne_vE hN _ _ _ _)
  · obtain ⟨t, ht, rfl⟩ := hf
    obtain ⟨t', ht', h⟩ := hf'
    exact absurd h.symm (hE_ne_vE hN _ _ _ _)
  · obtain ⟨t, ht, rfl⟩ := hf
    obtain ⟨t', ht', h⟩ := hf'
    obtain ⟨h1, h2⟩ := vE_inj hN (by omega) (by omega) (by omega) (by omega) h
    rw [Fin.ext (show i.val = i'.val by omega), Fin.ext (show j.val = j'.val by omega)]

/-- The sink vertex `(0, 0)` is vertex `0`. -/
theorem pt_zero_val {N : Nat} (hN : 2 ≤ N) : (pt hN 0 0).val = 0 := by
  simp only [pt, tvert, fN, Nat.zero_mod, Nat.zero_mul, Nat.add_zero]

/-- Every odd vertex has a flip trail to `(0, 0)`. -/
theorem bsFlip_endParity {N : Nat} (hN : 2 ≤ N) {n : Nat} (hn : 1 ≤ n) (h3 : 3 * n + 3 ≤ N)
    (w : Fin (benSassonGraph n).numV) (hw : benSassonCharge n w = true) :
    EndParity (torus2D N hN) (bsFlip hN n w) (bsBranch hN n w) (pt hN 0 0) := by
  rcases bsVert_cases w with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
  · rw [benSassonCharge_pVert hn] at hw
    have hj : j.val = n - 1 := of_decide_eq_true hw
    have := i.isLt
    rw [bsFlip_P, bsBranch_P, show 3 * j.val + 1 = 3 * n - 2 by omega]
    have h1 := hSeg_trail hN (3 * i.val + 1) (3 * n - 2) (N - (3 * n - 2))
    rw [show 3 * n - 2 + (N - (3 * n - 2)) = N by omega] at h1
    have h2 := vSeg_trail hN (3 * i.val + 1) 0 (N - (3 * i.val + 1))
    rw [show 3 * i.val + 1 + (N - (3 * i.val + 1)) = N by omega] at h2
    have e1 : pt hN (3 * i.val + 1) N = pt hN (3 * i.val + 1) 0 := by
      unfold pt; rw [fN_self]
    have e2 : pt hN N 0 = pt hN 0 0 := by unfold pt; rw [fN_self]
    rw [e1] at h1
    rw [e2] at h2
    exact (h1.append h2).endParity
      (hSeg_append_vSeg_nodup hN (by omega) (by omega) (by omega) (by omega))
  · rw [benSassonCharge_hVert] at hw
    have hi : i.val = n := of_decide_eq_true hw
    have := j.isLt
    rw [bsFlip_H, bsBranch_H, show 3 * i.val + 2 = 3 * n + 2 by omega]
    have h1 := vSeg_trail hN (3 * n + 2) (3 * j.val + 2) (N - (3 * n + 2))
    rw [show 3 * n + 2 + (N - (3 * n + 2)) = N by omega] at h1
    have h2 := hSeg_trail hN 0 (3 * j.val + 2) (N - (3 * j.val + 2))
    rw [show 3 * j.val + 2 + (N - (3 * j.val + 2)) = N by omega] at h2
    have e1 : pt hN N (3 * j.val + 2) = pt hN 0 (3 * j.val + 2) := by
      unfold pt; rw [fN_self]
    have e2 : pt hN 0 N = pt hN 0 0 := by unfold pt; rw [fN_self]
    rw [e1] at h1
    rw [e2] at h2
    exact (h1.append h2).endParity
      (vSeg_append_hSeg_nodup hN (by omega) (by omega) (by omega) (by omega))

/-- Flip trails avoid every route. -/
theorem bsFlip_avoids_routes {N : Nat} (hN : 2 ≤ N) {n : Nat} (hn : 1 ≤ n) (h3 : 3 * n + 3 ≤ N)
    (w : Fin (benSassonGraph n).numV) (hw : benSassonCharge n w = true)
    (e : Fin (torus2D N hN).numE) (he : e ∈ bsFlip hN n w) (f : Fin (benSassonGraph n).numE) :
    e ∉ bsRoute hN n f := by
  intro hf
  have hshape := mem_bsRoute_shape hN f e hf
  rcases bsVert_cases w with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
  · rw [benSassonCharge_pVert hn] at hw
    have hj : j.val = n - 1 := of_decide_eq_true hw
    have := i.isLt
    have := j.isLt
    rw [bsFlip_P, pFlip, List.mem_append, mem_hSeg, mem_vSeg] at he
    rcases he with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;>
      rcases hshape with ⟨i', hi', j', hj', h | h⟩ | ⟨i', hi', j', hj', t', ht', h⟩ |
        ⟨i', hi', j', hj', t', ht', h⟩ <;>
      first
        | exact hE_ne_vE hN _ _ _ _ h
        | exact hE_ne_vE hN _ _ _ _ h.symm
        | (have := hE_inj hN (by omega) (by omega) (by omega) (by omega) h; omega)
        | (have := vE_inj hN (by omega) (by omega) (by omega) (by omega) h; omega)
  · rw [benSassonCharge_hVert] at hw
    have hi : i.val = n := of_decide_eq_true hw
    have := i.isLt
    have := j.isLt
    rw [bsFlip_H, hFlip, List.mem_append, mem_hSeg, mem_vSeg] at he
    rcases he with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;>
      rcases hshape with ⟨i', hi', j', hj', h | h⟩ | ⟨i', hi', j', hj', t', ht', h⟩ |
        ⟨i', hi', j', hj', t', ht', h⟩ <;>
      first
        | exact hE_ne_vE hN _ _ _ _ h
        | exact hE_ne_vE hN _ _ _ _ h.symm
        | (have := hE_inj hN (by omega) (by omega) (by omega) (by omega) h; omega)
        | (have := vE_inj hN (by omega) (by omega) (by omega) (by omega) h; omega)

/-- **The Ben-Sasson graph embeds into the torus.**  For `n ≥ 1` and `N ≥ 3n + 3`, the trail
embedding above is a routing restriction from the torus formula `grid2DTseitinCNF N hN` to the
Ben-Sasson formula `benSassonTseitin n`. -/
theorem benSasson_torus_embedding_spec (N n : Nat) (hN : 2 ≤ N) (hn : 1 ≤ n) (h3 : 3 * n + 3 ≤ N) :
    TseitinRoutingSpec (torus2D N hN) (benSassonGraph n) (vertexZeroCharge (torus2D N hN))
      (benSassonCharge n) (trailRouteOf (H := benSassonGraph n) (bsRoute hN n))
      (trailFixOf (H := benSassonGraph n) (benSassonCharge n) (bsFlip hN n))
      (branchInv (H := benSassonGraph n) (bsBranch hN n)) := by
  have h := trailRouting_spec (torus2D N hN) (benSassonGraph n) (benSassonCharge n)
    (benSassonCharge_total_true hn) (bsBranch hN n) (bsBranch_injective hN h3) (bsRoute hN n)
    (bsRoute_endParity hN h3) (bsRoute_disjoint hN h3) (pt hN 0 0) (bsFlip hN n)
    (bsFlip_endParity hN hn h3) (bsFlip_avoids_routes hN hn h3)
  have hχ : (fun u => decide (pt hN 0 0 = u)) = vertexZeroCharge (torus2D N hN) := by
    funext u
    unfold vertexZeroCharge
    by_cases hu : u.val = 0
    · have : pt hN 0 0 = u := Fin.ext (by rw [pt_zero_val, hu])
      simp [this, hu]
    · have : pt hN 0 0 ≠ u := fun h => hu (by rw [← h, pt_zero_val])
      simp [this, hu]
  rw [hχ] at h
  exact h

/-! ### Section 4: The bounded-depth Frege lower bound -/

/-- The constant overhead of the embedding pullback. -/
theorem routingBound_four_three : routingBound 4 3 = 1585 := by
  unfold routingBound routingMaxSz; rfl

/-- **Unconditional bounded-depth Frege lower bound for the torus Tseitin formula.**
Let `d' = max d 2`, `E₀ = 5 ^ (d' + 4)`, `E = 5 ^ (d' + 5)` and `N₀ = (200 E₀²) ^ E`.  For every
torus side `N` with `N₀ ≤ (N - 3) / 3`, every depth-`d` `AC⁰`-Frege refutation `π` of
`grid2DTseitinCNF N hN` satisfies `2 ^ natRoot E ((N - 3) / 3) ≤ 1585 · |π|`. -/
theorem grid2DTseitin_ac0Frege_lower_bound (d : Nat) :
    let d' := max d 2
    let E₀ := 5 ^ (d' + 4)
    let E := 5 ^ (d' + 5)
    let N₀ := (200 * E₀ ^ 2) ^ E
    ∀ (N : Nat) (hN : 2 ≤ N), N₀ ≤ (N - 3) / 3 →
      ∀ π : AC0FregeRefutation (grid2DTseitinCNF N hN) d,
        2 ^ natRoot E ((N - 3) / 3) ≤ π.symbolSize * 1585 := by
  intro d' E₀ E N₀ N hN hN₀ π
  have hE : E ≠ 0 := by positivity
  have hE₀ : 1 ≤ E₀ := Nat.one_le_pow _ _ (by omega)
  have hN₀2 : 2 ≤ N₀ := by
    have h1 : 200 ≤ 200 * E₀ ^ 2 := by
      have : 1 ≤ E₀ ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega
    exact (by omega : 2 ≤ 200).trans (h1.trans (Nat.le_self_pow hE _))
  have hn2 : 2 ≤ (N - 3) / 3 := hN₀2.trans hN₀
  have h3 : 3 * ((N - 3) / 3) + 3 ≤ N := by omega
  obtain ⟨π', hπ'⟩ := routing_ac0Frege_pullback (torus2D N hN) (benSassonGraph ((N - 3) / 3)) _ _ _
    _ _ (benSasson_torus_embedding_spec N ((N - 3) / 3) hN (by omega) h3) 4 3
    (torus2D_degree_le_four N hN) (benSassonGraph_degree_le_three _) π
  have hlb := (ac0Frege_tseitin_exponential_lower_bound d' ((N - 3) / 3) hN₀ π').2
  rw [routingBound_four_three] at hπ'
  exact hlb.trans hπ'

/-! ### Section 5: Upper bounds -/

/-- **Linear `Res(⊕)` refutation.**  The torus formula has a parity-extended resolution
refutation with at most `2 N² + 1` lines. -/
theorem grid2DTseitin_parity_refutation_linear (N : Nat) (hN : 2 ≤ N) :
    ∃ π : ParityExtendedResProof (grid2DTseitinCNF N hN), π.size ≤ 2 * (N * N) + 1 :=
  tseitin_parity_refutation_linear _ _ (torus2D_charge_total N hN)

/-- A uniform bound on clause lengths bounds `maxCNFClauseLen`. -/
theorem maxCNFClauseLen_le_of_forall {n : Nat} {cnf : CNF n} {w : Nat}
    (h : ∀ c ∈ cnf, c.length ≤ w) : maxCNFClauseLen cnf ≤ w := by
  unfold maxCNFClauseLen
  suffices hgen : ∀ (cs : List (Clause n)) (init : Nat), init ≤ w → (∀ c ∈ cs, c.length ≤ w) →
      cs.foldl (fun m c => max m c.length) init ≤ w from hgen cnf 0 (Nat.zero_le _) h
  intro cs
  induction cs with
  | nil => intro init hi _; exact hi
  | cons c cs ih =>
      intro init hi hcs
      exact ih _ (Nat.max_le.mpr ⟨hi, hcs c List.mem_cons_self⟩)
        (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'))

/-- Clauses of the torus formula have at most `4` literals. -/
theorem grid2DTseitin_clause_length_le (N : Nat) (hN : 2 ≤ N) :
    ∀ c ∈ grid2DTseitinCNF N hN, c.length ≤ 4 := by
  intro c hc
  obtain ⟨v, hv⟩ := (mem_tseitinCNF_iff _ _ c).mp hc
  have := congrArg List.length (mem_parityClausesAux_spec _ _ c hv).1
  rw [List.length_map] at this
  rw [this]
  exact torus2D_degree_le_four N hN v

/-- **Polynomial-size depth-`6` `AC⁰[2]`-Frege refutation of the torus formula**, with at most
`4200 N⁴` lines and `10⁶ N⁶` symbols. -/
theorem grid2DTseitin_ac02_poly_refutation (N : Nat) (hN : 2 ≤ N) :
    ∃ π : AC02BoundedProof (grid2DTseitinCNF N hN) 6,
      π.proof.stepCount ≤ 4200 * N ^ 4 ∧ π.proof.symbolSize ≤ 1000000 * N ^ 6 := by
  obtain ⟨π0, hπ0⟩ := grid2DTseitin_parity_refutation_linear N hN
  obtain ⟨π, hst, hsym⟩ := ac02_p_simulates_resXor π0
  dsimp only at hst hsym
  have hw : maxCNFClauseLen (grid2DTseitinCNF N hN) ≤ 4 :=
    maxCNFClauseLen_le_of_forall (grid2DTseitin_clause_length_le N hN)
  have hE : torusNumE N = 2 * (N * N) := rfl
  generalize maxCNFClauseLen (grid2DTseitinCNF N hN) = w at hw hst hsym
  have hM : 4 ≤ N * N := Nat.mul_le_mul hN hN
  have hper : 2 ^ w * (8 * w ^ 2 + 46 * w + 20) + 20 * torusNumE N + w + 8 ≤
      5324 + 40 * (N * N) := by
    rw [hE]
    interval_cases w <;> omega
  have hsteps : π0.size * (2 ^ w * (8 * w ^ 2 + 46 * w + 20) + 20 * torusNumE N + w + 8) + 6 ≤
      4200 * N ^ 4 := by
    have h1 := Nat.mul_le_mul hπ0 hper
    have h4 : N ^ 4 = (N * N) * (N * N) := by ring
    rw [h4]
    nlinarith
  have hW : 32 * max w (2 * torusNumE N) + 280 ≤ 198 * (N * N) := by
    rw [hE]
    have : max w (2 * (2 * (N * N))) = 2 * (2 * (N * N)) := Nat.max_eq_right (by omega)
    rw [this]; omega
  refine ⟨π, hst.trans hsteps, hsym.trans ?_⟩
  have h6 : N ^ 6 = N ^ 4 * (N * N) := by ring
  have hprod := Nat.mul_le_mul hsteps hW
  have h4pos : 1 ≤ N ^ 4 := Nat.one_le_pow _ _ (by omega)
  rw [h6]
  nlinarith

/-- **Quasipolynomial Stabbing Planes refutation of the torus formula** (Beame et al.):
depth `O(log² N)` and `N ^ O(log N)` leaves. -/
theorem grid2DTseitin_sp_quasipoly (N : Nat) (hN : 2 ≤ N) :
    ∃ π : PNP.StabbingPlanes.StabbingPlanesProof (grid2DTseitinCNF N hN),
      PNP.StabbingPlanes.spDepth π ≤
        (Nat.log 2 (N * N + 1) + 2) * (Nat.log 2 (2 * (2 * (N * N)) + 1) + 1) + 4 ∧
      PNP.StabbingPlanes.spLeaves π ≤
        (2 * (2 * (N * N)) + 1) ^ (Nat.log 2 (N * N + 1) + 2) * 2 ^ 4 := by
  obtain ⟨π, h1, h2, -, -⟩ := PNP.StabbingPlanes.sp_refutes_tseitin_quasipoly (torus2D N hN)
    (vertexZeroCharge (torus2D N hN)) (torus2D_charge_total N hN) 4 (torus2D_degree_le_four N hN)
  exact ⟨π, h1, h2⟩

/-- **`AC⁰[2]`-Frege versus `AC⁰`-Frege on the torus.**  Depth-`6` `AC⁰[2]`-Frege refutes the torus
formula in polynomial size, while for every fixed depth `d` all sufficiently large instances
require `AC⁰`-Frege refutations of size `2 ^ natRoot E ((N - 3) / 3) / 1585`. -/
theorem grid2DTseitin_ac02_vs_ac0Frege_separation (d : Nat) :
    (∀ (N : Nat) (hN : 2 ≤ N), ∃ π : AC02BoundedProof (grid2DTseitinCNF N hN) 6,
      π.proof.symbolSize ≤ 1000000 * N ^ 6) ∧
    (let d' := max d 2
     let E₀ := 5 ^ (d' + 4)
     let E := 5 ^ (d' + 5)
     let N₀ := (200 * E₀ ^ 2) ^ E
     ∀ (N : Nat) (hN : 2 ≤ N), N₀ ≤ (N - 3) / 3 →
       ∀ π : AC0FregeRefutation (grid2DTseitinCNF N hN) d,
         2 ^ natRoot E ((N - 3) / 3) ≤ π.symbolSize * 1585) :=
  ⟨fun N hN => (grid2DTseitin_ac02_poly_refutation N hN).imp fun _ h => h.2,
    grid2DTseitin_ac0Frege_lower_bound d⟩

end PNP.HastadGridTseitinLowerBound
