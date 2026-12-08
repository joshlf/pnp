/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HexCrossoverPlanarMatchingCore

/-!
# Straight-Line Planar Drawing Verification (`ValidDrawing` & `crossingCount = 0`)

This module proves that the 1-page orthogonal track + `M_hex` bipartite crossover construction
`abpBipEdges A (normCrossings A)` (`PNP.HexCrossoverPlanarMatchingCore`) admits a valid,
zero-crossing integer-lattice straight-line embedding `abpPos A (normCrossings A)` over every
commutative ring `[CommRing F]`:

1. **Vertex-on-Edge Non-Collinearity (`abpRaw_no_vertex_on_edge`):**
   Every vertex `slotPos A cs isW sw` outside an edge `{e.u, e.v}` fails `onClosedSeg`.
2. **Shared-Endpoint & Disjoint-Segment Intersection Exclusion:**
   - `abpRaw_shared_u_no_overlap` and `abpRaw_shared_v_no_overlap` exclude ray collinearity at any
     shared B- or W-endpoint.
   - `abpRaw_disjoint_no_intersect` partitions all `13` `RawEdgeGeom` edge classes into `5`
     horizontal/vertical bands and verifies `disjointSegsIntersect = false` for all non-incident
     edge pairs.
3. **Planar Straight-Line Drawing Theorem (`abpBipEdges_planar`):**
   Combines `abpPos_inj`, `abpRaw_no_vertex_on_edge`, `abpRaw_shared_*`, and
   `abpRaw_disjoint_no_intersect` to certify `ValidDrawing (bipSimpleGraph ...) (abpPos ...)` and
   `crossingCount ... = 0`.

Following Flarup–Koiran–Lyaudet (*WG '07*, `doi:10.1007/978-3-540-77120-3_13`, `arXiv:0705.3751`;
*Theory Comput. Syst.* 2010, `doi:10.1007/s00224-009-9241-3`), we credit
`https://github.com/cslib-community/cslib-frontier`,
`https://github.com/kolinhuang0427/open-math-results` (`Balaji2014SkewCircuits.lean`, `@859c009a`),
`open-goat` (`GrenetMinor.lean`), and `PierreSenellart/descriptive-complexity`
(`Permanent/Minor.lean`) as related prior art.
-/

set_option autoImplicit false

namespace PNP.HexPlanarGeometryCore

open scoped BigOperators
open PNP.MahajanVinayDetCore
open PNP.GJS76PlanarAndDegreeGraphCore
open PNP.PlanarBipartiteMatchingsCore
open PNP.HexCrossoverPlanarMatchingCore

/-! ## Section 1: Geometric Interval Separation Helpers -/

private theorem crossDesc_inj_of_k_drop_i {E : Nat} {cs : List (CrossDesc E)} (hnd : cs.Nodup)
    {c₁ c₂ : Fin cs.length} (hi : cs[c₁.val].i = cs[c₂.val].i)
    (hk : cs[c₁.val].k = cs[c₂.val].k) (hd : cs[c₁.val].isDrop = cs[c₂.val].isDrop) :
    c₁ = c₂ := by
  refine (List.nodup_iff_injective_getElem.mp hnd) (a₁ := c₁) (a₂ := c₂) ?_
  dsimp only
  cases h1 : cs[c₁.val] with | mk i₁ k₁ d₁ hi₁ =>
  cases h2 : cs[c₂.val] with | mk i₂ k₂ d₂ hi₂ =>
  rw [h1] at hi hk hd
  rw [h2] at hi hk hd
  dsimp only at hi hk hd
  subst hi; subst hk; subst hd; rfl

private theorem nat_mul_sep {a b S : Nat} (h : a < b) : (a + 1) * S ≤ b * S :=
  Nat.mul_le_mul_right S h

private theorem fanOut_x_bounds {F : Type} {n : Nat} (A : NormABP F n)
    (k : Fin A.edges.length) :
    let u := A.edges[k.val].u
    let S := vertStride A.edges.length
    u + 1 < A.V ∧
    u * S + 20 ≤ edgeXp A k ∧
    edgeXp A k ≤ u * S + 10 * A.edges.length + 10 ∧
    u * S + 10 < edgeXp A k := by
  have he := A.wf A.edges[k.val] (List.getElem_mem k.isLt)
  have hk := k.isLt
  dsimp only [edgeXp]
  omega

private theorem fanIn_x_bounds {F : Type} {n : Nat} (A : NormABP F n)
    (k : Fin A.edges.length) :
    let v := A.edges[k.val].v
    let E := A.edges.length
    let S := vertStride E
    1 ≤ v ∧ v < A.V ∧
    (v - 1) * S + 10 * E + 60 ≤ edgeXq A k ∧
    edgeXq A k ≤ (v - 1) * S + 20 * E + 50 ∧
    edgeXq A k + 10 ≤ v * S := by
  have he := A.wf A.edges[k.val] (List.getElem_mem k.isLt)
  have hk := k.isLt
  have hv1 : 1 ≤ A.edges[k.val].v := by omega
  have hmul : A.edges[k.val].v * vertStride A.edges.length =
      (A.edges[k.val].v - 1) * vertStride A.edges.length + vertStride A.edges.length := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hv1]
  dsimp only [edgeXq, vertStride] at *
  omega

private theorem vert_lt_v_mul_sep {F : Type} {n : Nat} (A : NormABP F n) (v₁ v₂ : Nat)
    (h : v₁ < v₂) :
    v₁ * vertStride A.edges.length + 20 * A.edges.length + 60 ≤
      v₂ * vertStride A.edges.length := by
  have hm := nat_mul_sep (S := vertStride A.edges.length) h
  dsimp only [vertStride] at hm ⊢
  rw [Nat.add_mul, Nat.one_mul] at hm
  omega

private theorem vloop_y {F : Type} {n : Nat} (A : NormABP F n)
    (cs : List (CrossDesc A.edges.length)) (isW : Bool) (v : Fin A.V) :
    (slotPos A cs isW (.v v)).y = 0 ∧
    (slotPos A cs isW (.v v)).x =
      (v.val : Int) * vertStride A.edges.length + if isW then 10 else 0 :=
  ⟨rfl, rfl⟩

private theorem hex_port_local_facts :
    (∀ a b : Fin 3, hexGadgetGraph.adj ⟨a.val, by omega⟩ ⟨3 + b.val, by omega⟩ = true →
      ¬ (a.val = 1 ∧ b.val = 1) ∧ ¬ (a.val = 0 ∧ b.val = 0) ∧
      (a.val = 1 → b.val = 0 ∨ b.val = 2) ∧ (a.val = 0 → b.val = 1 ∨ b.val = 2) ∧
      (b.val = 1 → a.val = 0 ∨ a.val = 2) ∧ (b.val = 0 → a.val = 1 ∨ a.val = 2)) := by
  decide

private theorem one_le_V_sub_one_mul_stride {F : Type} {n : Nat} (A : NormABP F n) :
    (1 : Int) ≤ ((A.V - 1 : Nat) : Int) * vertStride A.edges.length := by
  have hV := A.hV
  exact Int.ofNat_le.mpr (Nat.mul_pos (Nat.sub_pos_of_lt (by omega)) (by dsimp only [vertStride]; omega))

private theorem seg_port_eq_of_x_eq {F : Type} {n : Nat} (A : NormABP F n)
    (cs : List (CrossDesc A.edges.length)) (isW : Bool) (k' : Fin A.edges.length) (s' : Fin 4)
    (d : Bool) (k : Fin A.edges.length) (hx : (slotPos A cs isW (.seg k' s')).x = portX A d k) :
    (decide (s'.val ≥ 2), k') = (d, k) := by
  have hb := slotPos_seg_box A cs isW k' s'
  by_contra hne
  rcases portX_sep A _ _ _ _ hne with h | h <;> omega

private theorem disjoint_of_portX_ne {F : Type} {n : Nat} (A : NormABP F n)
    {d₁ d₂ : Bool} {k₁ k₂ : Fin A.edges.length} (hne : (d₁, k₁) ≠ (d₂, k₂))
    {p₁ q₁ p₂ q₂ : GridPoint}
    (hp1 : (portX A d₁ k₁ : Int) - 3 ≤ p₁.x ∧ p₁.x ≤ (portX A d₁ k₁ : Int) + 3)
    (hq1 : (portX A d₁ k₁ : Int) - 3 ≤ q₁.x ∧ q₁.x ≤ (portX A d₁ k₁ : Int) + 3)
    (hp2 : (portX A d₂ k₂ : Int) - 3 ≤ p₂.x ∧ p₂.x ≤ (portX A d₂ k₂ : Int) + 3)
    (hq2 : (portX A d₂ k₂ : Int) - 3 ≤ q₂.x ∧ q₂.x ≤ (portX A d₂ k₂ : Int) + 3) :
    disjointSegsIntersect p₁ q₁ p₂ q₂ = false :=
  disjointSegsIntersect_of_x_disjoint _ _ _ _ (by
    rcases portX_sep A d₁ d₂ k₁ k₂ hne with h | h <;> [left; right] <;> omega)

private theorem disjoint_of_edgeY_ne {E : Nat} {i₁ i₂ : Fin E} (hne : i₁ ≠ i₂)
    {p₁ q₁ p₂ q₂ : GridPoint}
    (hp1 : (edgeY i₁.val : Int) - 3 ≤ p₁.y ∧ p₁.y ≤ (edgeY i₁.val : Int) + 3)
    (hq1 : (edgeY i₁.val : Int) - 3 ≤ q₁.y ∧ q₁.y ≤ (edgeY i₁.val : Int) + 3)
    (hp2 : (edgeY i₂.val : Int) - 3 ≤ p₂.y ∧ p₂.y ≤ (edgeY i₂.val : Int) + 3)
    (hq2 : (edgeY i₂.val : Int) - 3 ≤ q₂.y ∧ q₂.y ≤ (edgeY i₂.val : Int) + 3) :
    disjointSegsIntersect p₁ q₁ p₂ q₂ = false :=
  disjointSegsIntersect_of_y_disjoint _ _ _ _ (by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · left; have := edgeY_lt_add_20 i₁ i₂ h; omega
    · right; have := edgeY_lt_add_20 i₂ i₁ h; omega)

private theorem slotPos_hex_px_box {F : Type} {n : Nat} (A : NormABP F n)
    (cs : List (CrossDesc A.edges.length)) (isW : Bool) (c : Fin cs.length) (p : Fin 3) :
    (portX A cs[c.val].isDrop cs[c.val].k : Int) - 3 ≤ (slotPos A cs isW (.hex c p)).x ∧
    (slotPos A cs isW (.hex c p)).x ≤ (portX A cs[c.val].isDrop cs[c.val].k : Int) + 3 := by
  have hb := slotPos_hex_box A cs isW c p
  dsimp only at hb
  rw [crossX_eq_portX] at hb
  exact ⟨hb.1, hb.2.1⟩

private theorem slotPos_hex_ey_box {F : Type} {n : Nat} (A : NormABP F n)
    (cs : List (CrossDesc A.edges.length)) (isW : Bool) (c : Fin cs.length) (p : Fin 3) :
    (edgeY cs[c.val].i.val : Int) - 3 ≤ (slotPos A cs isW (.hex c p)).y ∧
    (slotPos A cs isW (.hex c p)).y ≤ (edgeY cs[c.val].i.val : Int) + 3 := by
  have hb := slotPos_hex_box A cs isW c p
  exact ⟨hb.2.2.1, hb.2.2.2.1⟩

private theorem slotPos_seg_px_box {F : Type} {n : Nat} (A : NormABP F n)
    (cs : List (CrossDesc A.edges.length)) (isW : Bool) (k : Fin A.edges.length) (s : Fin 4) :
    (portX A (decide (s.val ≥ 2)) k : Int) - 3 ≤ (slotPos A cs isW (.seg k s)).x ∧
    (slotPos A cs isW (.seg k s)).x ≤ (portX A (decide (s.val ≥ 2)) k : Int) + 3 := by
  have hb := slotPos_seg_box A cs isW k s
  exact ⟨by omega, by omega⟩

private theorem slotPos_seg12_ey_box {F : Type} {n : Nat} (A : NormABP F n)
    (cs : List (CrossDesc A.edges.length)) (isW : Bool) (k : Fin A.edges.length)
    (s : Fin 4) (hs : s.val = 1 ∨ s.val = 2) :
    (edgeY k.val : Int) - 3 ≤ (slotPos A cs isW (.seg k s)).y ∧
    (slotPos A cs isW (.seg k s)).y ≤ (edgeY k.val : Int) + 3 := by
  have hb := (slotPos_seg_box A cs isW k s).2.2.2.1 hs
  exact ⟨by omega, by omega⟩

private theorem disjoint_of_x_lt_both {p₁ q₁ p₂ q₂ : GridPoint}
    (hp : p₁.x < p₂.x) (hq : p₁.x < q₂.x) (hp' : q₁.x < p₂.x) (hq' : q₁.x < q₂.x) :
    disjointSegsIntersect p₁ q₁ p₂ q₂ = false :=
  disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inl (max_lt (lt_min hp hq) (lt_min hp' hq')))

private theorem segsOverlapAtShared_symm (s a b : GridPoint) :
    segsOverlapAtShared s a b = segsOverlapAtShared s b a := by
  dsimp only [segsOverlapAtShared]
  rw [decide_eq_decide]
  have hor (x y : GridPoint) : orient2 s x y = - orient2 s y x := by
    dsimp only [orient2]
    rw [Int.mul_comm (y.x - s.x), Int.mul_comm (y.y - s.y), Int.neg_sub]
  have hdot (x y : GridPoint) :
      (x.x - s.x) * (y.x - s.x) + (x.y - s.y) * (y.y - s.y) =
      (y.x - s.x) * (x.x - s.x) + (y.y - s.y) * (x.y - s.y) := by
    rw [Int.mul_comm (x.x - s.x), Int.mul_comm (x.y - s.y)]
  constructor <;> rintro ⟨ho, hd⟩ <;>
    exact ⟨by rw [hor] at ho; exact neg_eq_zero.mp ho, by rw [hdot]; exact hd⟩

private theorem disjointSegsIntersect_symm (p₁ q₁ p₂ q₂ : GridPoint) :
    disjointSegsIntersect p₁ q₁ p₂ q₂ = disjointSegsIntersect p₂ q₂ p₁ q₁ := by
  dsimp only [disjointSegsIntersect]
  have hbox : decide (min p₁.x q₁.x ≤ max p₂.x q₂.x ∧ min p₂.x q₂.x ≤ max p₁.x q₁.x ∧
      min p₁.y q₁.y ≤ max p₂.y q₂.y ∧ min p₂.y q₂.y ≤ max p₁.y q₁.y) =
      decide (min p₂.x q₂.x ≤ max p₁.x q₁.x ∧ min p₁.x q₁.x ≤ max p₂.x q₂.x ∧
      min p₂.y q₂.y ≤ max p₁.y q₁.y ∧ min p₁.y q₁.y ≤ max p₂.y q₂.y) := by
    rw [decide_eq_decide]; exact ⟨fun ⟨a, b, c, d⟩ => ⟨b, a, d, c⟩, fun ⟨b, a, d, c⟩ => ⟨a, b, c, d⟩⟩
  rw [hbox]
  split_ifs with hb
  · rfl
  · have hprop : decide (((orient2 p₂ q₂ p₁ > 0 ∧ orient2 p₂ q₂ q₁ < 0) ∨
        (orient2 p₂ q₂ p₁ < 0 ∧ orient2 p₂ q₂ q₁ > 0)) ∧
        ((orient2 p₁ q₁ p₂ > 0 ∧ orient2 p₁ q₁ q₂ < 0) ∨
        (orient2 p₁ q₁ p₂ < 0 ∧ orient2 p₁ q₁ q₂ > 0))) =
        decide (((orient2 p₁ q₁ p₂ > 0 ∧ orient2 p₁ q₁ q₂ < 0) ∨
        (orient2 p₁ q₁ p₂ < 0 ∧ orient2 p₁ q₁ q₂ > 0)) ∧
        ((orient2 p₂ q₂ p₁ > 0 ∧ orient2 p₂ q₂ q₁ < 0) ∨
        (orient2 p₂ q₂ p₁ < 0 ∧ orient2 p₂ q₂ q₁ > 0))) := by
      rw [decide_eq_decide]; exact ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨b, a⟩ => ⟨a, b⟩⟩
    rw [hprop]
    simp only [Bool.or_left_comm, Bool.or_comm]
private theorem slotPos_vt {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length)) (v : Fin A.V) :
    (slotPos A cs true (.v v)).x = (v.val : Int) * vertStride A.edges.length + 10 :=
  rfl

private theorem slotPos_vf {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length)) (v : Fin A.V) :
    (slotPos A cs false (.v v)).x = (v.val : Int) * vertStride A.edges.length := by
  dsimp only [slotPos]; simp

private theorem slotPos_back_fx {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length)) :
    (slotPos A cs false .back).x = ((A.V - 1 : Nat) : Int) * vertStride A.edges.length + 10 :=
  rfl

private theorem slotPos_back_tx {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length)) :
    (slotPos A cs true .back).x = 0 :=
  rfl

private theorem slotPos_seg0_x {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length)) (isW : Bool)
    (k : Fin A.edges.length) :
    (slotPos A cs isW (.seg k 0)).x = edgeXp A k := by
  cases isW <;> rfl

private theorem slotPos_seg3_x {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length)) (isW : Bool)
    (k : Fin A.edges.length) :
    (slotPos A cs isW (.seg k 3)).x = edgeXq A k := by
  cases isW <;> rfl

private theorem neg20_ne_zero : (-20 : Int) ≠ 0 := by decide
private theorem ten_ne_zero : (10 : Int) ≠ 0 := by decide
private theorem neg20_mul_ten_le : ((-20 : Int) - 0) * (10 - 0) ≤ 0 := by decide

private theorem vert_seg_dot_12_10 {a b : Int} (ha : 12 ≤ a) (hb : b = 10) :
    (a - 12) * (b - 12) ≤ 0 := by
  rw [hb]; exact Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by decide)

private theorem nat_mul_sep_int {S a b : Nat} (h : a < b) :
    (a : Int) * S + S ≤ (b : Int) * S := by
  have := nat_mul_sep (S := S) h
  rw [Nat.add_mul, Nat.one_mul] at this
  exact_mod_cast this

private theorem slotPos_hex0_x {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length)) (isW : Bool) (c : Fin cs.length) :
    (slotPos A cs isW (.hex c 0)).x = (crossX A cs[c.val] : Int) + (if isW then 3 else -3) := by
  rw [slotPos_hex_eq_add]
  cases isW <;> cases hd : cs[c.val].isDrop <;> simp [hexLocalPt]

private theorem slotPos_hex1_y {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length)) (isW : Bool) (c : Fin cs.length) :
    (slotPos A cs isW (.hex c 1)).y = (crossY A cs[c.val] : Int) +
      (if (isW != cs[c.val].isDrop) then 3 else -3) := by
  rw [slotPos_hex_eq_add]
  cases isW <;> cases hd : cs[c.val].isDrop <;> simp [hexLocalPt]

private theorem onClosedSeg_of_x_lt_both {a b c : GridPoint}
    (ha : c.x < a.x) (hb : c.x < b.x) : onClosedSeg a b c = false :=
  onClosedSeg_of_x_out a b c (Or.inl (lt_min ha hb))

private theorem onClosedSeg_of_both_lt_x {a b c : GridPoint}
    (ha : a.x < c.x) (hb : b.x < c.x) : onClosedSeg a b c = false :=
  onClosedSeg_of_x_out a b c (Or.inr (max_lt ha hb))

private theorem onClosedSeg_of_portX_ne {F : Type} {n : Nat} (A : NormABP F n)
    {d₁ d₂ : Bool} {k₁ k₂ : Fin A.edges.length} (hne : (d₁, k₁) ≠ (d₂, k₂))
    {a b c : GridPoint}
    (ha : (portX A d₁ k₁ : Int) - 3 ≤ a.x ∧ a.x ≤ (portX A d₁ k₁ : Int) + 3)
    (hb : (portX A d₁ k₁ : Int) - 3 ≤ b.x ∧ b.x ≤ (portX A d₁ k₁ : Int) + 3)
    (hc : (portX A d₂ k₂ : Int) - 3 ≤ c.x ∧ c.x ≤ (portX A d₂ k₂ : Int) + 3) :
    onClosedSeg a b c = false :=
  onClosedSeg_of_x_out _ _ _ (by
    rcases portX_sep A d₁ d₂ k₁ k₂ hne with h | h <;> [right; left] <;> omega)

private theorem onClosedSeg_of_edgeY_ne {E : Nat} {i₁ i₂ : Fin E} (hne : i₁ ≠ i₂)
    {a b c : GridPoint}
    (ha : (edgeY i₁.val : Int) - 3 ≤ a.y ∧ a.y ≤ (edgeY i₁.val : Int) + 3)
    (hb : (edgeY i₁.val : Int) - 3 ≤ b.y ∧ b.y ≤ (edgeY i₁.val : Int) + 3)
    (hc : (edgeY i₂.val : Int) - 3 ≤ c.y ∧ c.y ≤ (edgeY i₂.val : Int) + 3) :
    onClosedSeg a b c = false :=
  onClosedSeg_of_y_out _ _ _ (by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · right; have := edgeY_lt_add_20 i₁ i₂ h; omega
    · left; have := edgeY_lt_add_20 i₂ i₁ h; omega)


private theorem box_of_eq {x p : Int} (h : x = p) : p - 3 ≤ x ∧ x ≤ p + 3 := by
  subst h; exact ⟨Int.sub_le_self _ (by decide), Int.le_add_of_nonneg_right (by decide)⟩

private theorem twelve_ne_ten : (12 : Int) ≠ 10 := by decide

private theorem shiftPt_slotPos_hex {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    (isW : Bool) (c : Fin cs.length) (p : Fin 3) :
    shiftPt (-(crossX A cs[c.val] : Int)) (-(crossY A cs[c.val] : Int))
      (slotPos A cs isW (.hex c p)) =
    hexGadgetPos cs[c.val].isDrop (if isW then ⟨3 + p.val, by omega⟩ else ⟨p.val, by omega⟩) := by
  rw [slotPos_hex_eq_add]
  cases isW <;> simp [shiftPt, hexGadgetPos, show ¬ (3 + p.val < 3) by omega]

private theorem slotPos_hex1_x {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length)) (isW : Bool) (c : Fin cs.length) :
    (slotPos A cs isW (.hex c 1)).x = crossX A cs[c.val] := by
  rw [slotPos_hex_eq_add]; cases isW <;> cases cs[c.val].isDrop <;> simp [hexLocalPt]

private theorem slotPos_hex0_y {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length)) (isW : Bool) (c : Fin cs.length) :
    (slotPos A cs isW (.hex c 0)).y = crossY A cs[c.val] := by
  rw [slotPos_hex_eq_add]; cases isW <;> cases cs[c.val].isDrop <;> simp [hexLocalPt]

private theorem slotPos_hex_x_ne_of_ne1 {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    (isW : Bool) (c : Fin cs.length) {p : Fin 3} (hp : p.val ≠ 1) :
    (slotPos A cs isW (.hex c p)).x ≠ crossX A cs[c.val] := by
  rw [slotPos_hex_eq_add]
  rcases p with ⟨_ | _ | _ | _, _⟩
  · cases isW <;> cases cs[c.val].isDrop <;> simp [hexLocalPt]
  · exact absurd rfl hp
  · cases isW <;> cases cs[c.val].isDrop <;> simp [hexLocalPt]
  · omega

private theorem slotPos_hex_y_ne_of_ne0 {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    (isW : Bool) (c : Fin cs.length) {p : Fin 3} (hp : p.val ≠ 0) :
    (slotPos A cs isW (.hex c p)).y ≠ crossY A cs[c.val] := by
  rw [slotPos_hex_eq_add]
  rcases p with ⟨_ | _ | _ | _, _⟩
  · exact absurd rfl hp
  · cases isW <;> cases cs[c.val].isDrop <;> simp [hexLocalPt]
  · cases isW <;> cases cs[c.val].isDrop <;> simp [hexLocalPt]
  · omega

private theorem hex_y_le_add2 {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    (isW : Bool) (c : Fin cs.length) (p : Fin 3) :
    (slotPos A cs isW (.hex c p)).y ≤ (crossY A cs[c.val] : Int) + 2 ∨
      (p.val = 1 ∧ cs[c.val].isDrop = !isW) := by
  by_cases hp1 : p = 1
  · subst hp1; rw [slotPos_hex1_y]
    cases isW <;> cases cs[c.val].isDrop <;>
      [ (left; dsimp; omega); (right; exact ⟨rfl, rfl⟩); (right; exact ⟨rfl, rfl⟩); (left; dsimp; omega) ]
  · rw [slotPos_hex_eq_add]
    rcases p with ⟨_ | _ | _ | _, _⟩
    · left; cases isW <;> cases cs[c.val].isDrop <;> simp only [hexLocalPt] <;> omega
    · exact absurd (Fin.ext rfl) hp1
    · left; cases isW <;> cases cs[c.val].isDrop <;>
        simp only [hexLocalPt, ↓reduceIte, Bool.false_eq_true] <;> omega
    · omega

private theorem hex_y_ge_sub2 {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    (isW : Bool) (c : Fin cs.length) (p : Fin 3) :
    (crossY A cs[c.val] : Int) - 2 ≤ (slotPos A cs isW (.hex c p)).y ∨
      (p.val = 1 ∧ cs[c.val].isDrop = isW) := by
  by_cases hp1 : p = 1
  · subst hp1; rw [slotPos_hex1_y]
    cases isW <;> cases cs[c.val].isDrop <;>
      [ (right; exact ⟨rfl, rfl⟩); (left; dsimp; omega); (left; dsimp; omega); (right; exact ⟨rfl, rfl⟩) ]
  · rw [slotPos_hex_eq_add]
    rcases p with ⟨_ | _ | _ | _, _⟩
    · left; cases isW <;> cases cs[c.val].isDrop <;> simp only [hexLocalPt] <;> omega
    · exact absurd (Fin.ext rfl) hp1
    · left; cases isW <;> cases cs[c.val].isDrop <;>
        simp only [hexLocalPt, ↓reduceIte, Bool.false_eq_true] <;> omega
    · omega

private theorem hex_x_le_add2_false {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length)) (c : Fin cs.length) (p : Fin 3) :
    (slotPos A cs false (.hex c p)).x ≤ (crossX A cs[c.val] : Int) + 2 := by
  rw [slotPos_hex_eq_add]
  rcases p with ⟨_ | _ | _ | _, _⟩ <;>
    first | omega | (cases cs[c.val].isDrop <;>
      simp only [hexLocalPt, ↓reduceIte, Bool.false_eq_true] <;> omega)

private theorem hex_x_ge_sub2_true {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length)) (c : Fin cs.length) (p : Fin 3) :
    (crossX A cs[c.val] : Int) - 2 ≤ (slotPos A cs true (.hex c p)).x := by
  rw [slotPos_hex_eq_add]
  rcases p with ⟨_ | _ | _ | _, _⟩ <;>
    first | omega | (cases cs[c.val].isDrop <;>
      simp only [hexLocalPt, ↓reduceIte, Bool.false_eq_true] <;> omega)

private theorem hex_x_le_add2_true {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length)) (c : Fin cs.length) (p : Fin 3) :
    (slotPos A cs true (.hex c p)).x ≤ (crossX A cs[c.val] : Int) + 2 ∨ p.val = 0 := by
  rw [slotPos_hex_eq_add]
  rcases p with ⟨_ | _ | _ | _, _⟩
  · right; rfl
  · left; cases cs[c.val].isDrop <;>
      simp only [hexLocalPt, ↓reduceIte, Bool.false_eq_true] <;> omega
  · left; cases cs[c.val].isDrop <;>
      simp only [hexLocalPt, ↓reduceIte, Bool.false_eq_true] <;> omega
  · omega

private theorem hex_x_ge_sub2_false {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length)) (c : Fin cs.length) (p : Fin 3) :
    (crossX A cs[c.val] : Int) - 2 ≤ (slotPos A cs false (.hex c p)).x ∨ p.val = 0 := by
  rw [slotPos_hex_eq_add]
  rcases p with ⟨_ | _ | _ | _, _⟩
  · right; rfl
  · left; cases cs[c.val].isDrop <;>
      simp only [hexLocalPt, ↓reduceIte, Bool.false_eq_true] <;> omega
  · left; cases cs[c.val].isDrop <;>
      simp only [hexLocalPt, ↓reduceIte, Bool.false_eq_true] <;> omega
  · omega

private theorem hexGadget_shared_u_internal {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    (c : Fin cs.length) (p b₁ b₂ : Fin 3) (hne : b₁ ≠ b₂)
    (ha1 : hexGadgetGraph.adj ⟨p.val, by omega⟩ ⟨3 + b₁.val, by omega⟩ = true)
    (ha2 : hexGadgetGraph.adj ⟨p.val, by omega⟩ ⟨3 + b₂.val, by omega⟩ = true) :
    segsOverlapAtShared (slotPos A cs false (.hex c p))
      (slotPos A cs true (.hex c b₁)) (slotPos A cs true (.hex c b₂)) = false := by
  have hsh : segsOverlapAtShared (slotPos A cs false (.hex c p))
      (slotPos A cs true (.hex c b₁)) (slotPos A cs true (.hex c b₂)) =
      segsOverlapAtShared (hexGadgetPos cs[c.val].isDrop ⟨p.val, by omega⟩)
        (hexGadgetPos cs[c.val].isDrop ⟨3 + b₁.val, by omega⟩)
        (hexGadgetPos cs[c.val].isDrop ⟨3 + b₂.val, by omega⟩) := by
    rw [← segsOverlapAtShared_shift (-(crossX A cs[c.val] : Int)) (-(crossY A cs[c.val] : Int))]
    congr 1 <;> exact shiftPt_slotPos_hex A cs _ c _
  rw [hsh]
  have hp_lt := p.isLt; have hb1_lt := b₁.isLt; have hb2_lt := b₂.isLt
  have hnd := (hexGadget_internal_no_hit cs[c.val].isDrop).1 ⟨p.val, by omega⟩
    ⟨3 + b₁.val, by omega⟩ ⟨p.val, by omega⟩ ⟨3 + b₂.val, by omega⟩
    ha1 ha2 (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
    (fun heq => hne (Fin.ext (by have := congrArg Fin.val (Prod.mk.inj heq).2; dsimp at this; omega)))
  simpa [edgesIntersect, beq_iff_eq, Fin.ext_iff] using hnd

private theorem hexGadget_shared_v_internal {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    (c : Fin cs.length) (p a₁ a₂ : Fin 3) (hne : a₁ ≠ a₂)
    (ha1 : hexGadgetGraph.adj ⟨a₁.val, by omega⟩ ⟨3 + p.val, by omega⟩ = true)
    (ha2 : hexGadgetGraph.adj ⟨a₂.val, by omega⟩ ⟨3 + p.val, by omega⟩ = true) :
    segsOverlapAtShared (slotPos A cs true (.hex c p))
      (slotPos A cs false (.hex c a₁)) (slotPos A cs false (.hex c a₂)) = false := by
  have hsh : segsOverlapAtShared (slotPos A cs true (.hex c p))
      (slotPos A cs false (.hex c a₁)) (slotPos A cs false (.hex c a₂)) =
      segsOverlapAtShared (hexGadgetPos cs[c.val].isDrop ⟨3 + p.val, by omega⟩)
        (hexGadgetPos cs[c.val].isDrop ⟨a₁.val, by omega⟩)
        (hexGadgetPos cs[c.val].isDrop ⟨a₂.val, by omega⟩) := by
    rw [← segsOverlapAtShared_shift (-(crossX A cs[c.val] : Int)) (-(crossY A cs[c.val] : Int))]
    congr 1 <;> exact shiftPt_slotPos_hex A cs _ c _
  rw [hsh]
  have hp_lt := p.isLt; have ha1_lt := a₁.isLt; have ha2_lt := a₂.isLt
  have hnd := (hexGadget_internal_no_hit cs[c.val].isDrop).1 ⟨a₁.val, by omega⟩
    ⟨3 + p.val, by omega⟩ ⟨a₂.val, by omega⟩ ⟨3 + p.val, by omega⟩
    ha1 ha2 (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
    (fun heq => hne (Fin.ext (by have := congrArg Fin.val (Prod.mk.inj heq).1; dsimp at this; omega)))
  have h12 : (⟨a₁.val, by omega⟩ : Fin 6) ≠ ⟨a₂.val, by omega⟩ := fun h =>
    hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; exact this))
  have h14 : (⟨a₁.val, by omega⟩ : Fin 6) ≠ ⟨3 + p.val, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  have h32 : (⟨3 + p.val, by omega⟩ : Fin 6) ≠ ⟨a₂.val, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  simpa [edgesIntersect, beq_iff_eq, h12, h14, h32] using hnd

private theorem hexGadget_disjoint_internal {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    (c : Fin cs.length) (a₁ b₁ a₂ b₂ : Fin 3) (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂)
    (hadj1 : hexGadgetGraph.adj ⟨a₁.val, by omega⟩ ⟨3 + b₁.val, by omega⟩ = true)
    (hadj2 : hexGadgetGraph.adj ⟨a₂.val, by omega⟩ ⟨3 + b₂.val, by omega⟩ = true) :
    disjointSegsIntersect (slotPos A cs false (.hex c a₁)) (slotPos A cs true (.hex c b₁))
      (slotPos A cs false (.hex c a₂)) (slotPos A cs true (.hex c b₂)) = false := by
  have hsh : disjointSegsIntersect (slotPos A cs false (.hex c a₁))
      (slotPos A cs true (.hex c b₁)) (slotPos A cs false (.hex c a₂))
      (slotPos A cs true (.hex c b₂)) =
      disjointSegsIntersect (hexGadgetPos cs[c.val].isDrop ⟨a₁.val, by omega⟩)
        (hexGadgetPos cs[c.val].isDrop ⟨3 + b₁.val, by omega⟩)
        (hexGadgetPos cs[c.val].isDrop ⟨a₂.val, by omega⟩)
        (hexGadgetPos cs[c.val].isDrop ⟨3 + b₂.val, by omega⟩) := by
    rw [← disjointSegsIntersect_shift (-(crossX A cs[c.val] : Int)) (-(crossY A cs[c.val] : Int))]
    congr 1 <;> exact shiftPt_slotPos_hex A cs _ c _
  rw [hsh]
  have hnd := (hexGadget_internal_no_hit cs[c.val].isDrop).1
    ⟨a₁.val, by omega⟩ ⟨3 + b₁.val, by omega⟩ ⟨a₂.val, by omega⟩ ⟨3 + b₂.val, by omega⟩
    hadj1 hadj2 (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
    (fun heq => ha (Fin.ext (by have := congrArg Fin.val (Prod.mk.inj heq).1; dsimp at this; omega)))
  dsimp only [edgesIntersect] at hnd
  have h1' : (⟨a₁.val, by omega⟩ : Fin 6) ≠ ⟨a₂.val, by omega⟩ := fun h =>
    ha (Fin.ext (by have := congrArg Fin.val h; dsimp at this; exact this))
  have h2' : (⟨a₁.val, by omega⟩ : Fin 6) ≠ ⟨3 + b₂.val, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  have h3' : (⟨3 + b₁.val, by omega⟩ : Fin 6) ≠ ⟨a₂.val, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  have h4' : (⟨3 + b₁.val, by omega⟩ : Fin 6) ≠ ⟨3 + b₂.val, by omega⟩ := fun h =>
    hb (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
  simpa [beq_iff_eq, h1', h2', h3', h4'] using hnd

/-! ## Section 2: Vertex-on-Edge Non-Collinearity (`abpRaw_no_vertex_on_edge`) -/

private theorem noVertex_vloop {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    {e : RawBipEdge F n A.V A.edges.length cs.length}
    (isW : Bool) (sw : SideSlot A.V A.edges.length cs.length)
    (hneU : ¬ (isW = false ∧ sw = e.u)) (hneV : ¬ (isW = true ∧ sw = e.v))
    (v : Fin A.V) (hu : e.u = .v v) (hv : e.v = .v v) :
    onClosedSeg (slotPos A cs false e.u) (slotPos A cs true e.v) (slotPos A cs isW sw) = false := by
  have hS : 60 ≤ vertStride A.edges.length := by dsimp only [vertStride]; omega
  rw [hu, hv]
  have hy0 : (slotPos A cs false (.v v)).y = 0 := rfl
  have hy1 : (slotPos A cs true (.v v)).y = 0 := rfl
  have hx0 := slotPos_vf A cs v
  have hx1 := slotPos_vt A cs v
  rcases slotPos_y_trichotomy A cs isW sw with
    ⟨_, hby⟩ | ⟨v', rfl, _⟩ | ⟨_, _, _, _, hsy | hsy⟩ | ⟨h37, _⟩
  · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by rw [hy0, hy1]; omega))
  · by_cases hv_eq : v' = v
    · subst hv_eq; cases isW
      · exact absurd ⟨rfl, hu.symm⟩ hneU
      · exact absurd ⟨rfl, hv.symm⟩ hneV
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hv_eq) with hlt | hgt
      · have hm := nat_mul_sep_int (S := vertStride A.edges.length) hlt
        cases isW
        · exact onClosedSeg_of_x_lt_both (by rw [slotPos_vf, hx0]; omega) (by rw [slotPos_vf, hx1]; omega)
        · exact onClosedSeg_of_x_lt_both (by rw [slotPos_vt, hx0]; omega) (by rw [slotPos_vt, hx1]; omega)
      · have hm := nat_mul_sep_int (S := vertStride A.edges.length) hgt
        cases isW
        · exact onClosedSeg_of_both_lt_x (by rw [hx0, slotPos_vf]; omega) (by rw [hx1, slotPos_vf]; omega)
        · exact onClosedSeg_of_both_lt_x (by rw [hx0, slotPos_vt]; omega) (by rw [hx1, slotPos_vt]; omega)
  · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by rw [hy0, hy1]; omega))
  · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by rw [hy0, hy1]; omega))
  · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by rw [hy0, hy1]; omega))

private theorem noVertex_back0 {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    {e : RawBipEdge F n A.V A.edges.length cs.length}
    (isW : Bool) (sw : SideSlot A.V A.edges.length cs.length)
    (hneU : ¬ (isW = false ∧ sw = e.u)) (hneV : ¬ (isW = true ∧ sw = e.v))
    (hu : e.u = .back) (hv : e.v = .v ⟨A.V - 1, by have := A.hV; omega⟩) :
    onClosedSeg (slotPos A cs false e.u) (slotPos A cs true e.v) (slotPos A cs isW sw) = false := by
  have hV := A.hV
  have hS : 60 ≤ vertStride A.edges.length := by dsimp only [vertStride]; omega
  rw [hu, hv]
  have hy0 : (slotPos A cs false .back).y = -20 := rfl
  have hy1 : (slotPos A cs true (.v ⟨A.V - 1, by omega⟩)).y = 0 := rfl
  have hx0 := slotPos_back_fx A cs
  have hx1 : (slotPos A cs true (.v ⟨A.V - 1, by omega⟩)).x =
      ((A.V - 1 : Nat) : Int) * vertStride A.edges.length + 10 := rfl
  rcases slotPos_y_trichotomy A cs isW sw with
    ⟨rfl, _⟩ | ⟨v', rfl, _⟩ | ⟨_, _, _, _, hsy | hsy⟩ | ⟨h37, _⟩
  · cases isW
    · exact absurd ⟨rfl, hu.symm⟩ hneU
    · have hbx := slotPos_back_tx A cs
      have hV1 := one_le_V_sub_one_mul_stride A
      exact onClosedSeg_of_x_lt_both (by rw [hbx, hx0]; omega) (by rw [hbx, hx1]; omega)
  · by_cases hv_top : v'.val = A.V - 1 ∧ isW = true
    · rcases hv_top with ⟨hvt, rfl⟩
      exact absurd ⟨rfl, by rw [hv]; congr 1; exact Fin.ext hvt⟩ hneV
    · by_cases hlt : v'.val < A.V - 1
      · have hm := nat_mul_sep_int (S := vertStride A.edges.length) hlt
        cases isW
        · exact onClosedSeg_of_x_lt_both (by rw [slotPos_vf, hx0]; omega) (by rw [slotPos_vf, hx1]; omega)
        · exact onClosedSeg_of_x_lt_both (by rw [slotPos_vt, hx0]; omega) (by rw [slotPos_vt, hx1]; omega)
      · have hveq : v'.val = A.V - 1 := by omega
        cases isW
        · exact onClosedSeg_of_x_lt_both
            (by rw [slotPos_vf, hx0, hveq]; omega) (by rw [slotPos_vf, hx1, hveq]; omega)
        · exact absurd ⟨hveq, rfl⟩ hv_top
  · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by rw [hy0, hy1]; omega))
  · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by rw [hy0, hy1]; omega))
  · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by rw [hy0, hy1]; omega))

private theorem noVertex_back2 {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    {e : RawBipEdge F n A.V A.edges.length cs.length}
    (isW : Bool) (sw : SideSlot A.V A.edges.length cs.length)
    (hneU : ¬ (isW = false ∧ sw = e.u)) (hneV : ¬ (isW = true ∧ sw = e.v))
    (hu : e.u = .v ⟨0, by have := A.hV; omega⟩) (hv : e.v = .back) :
    onClosedSeg (slotPos A cs false e.u) (slotPos A cs true e.v) (slotPos A cs isW sw) = false := by
  have hV := A.hV
  rw [hu, hv]
  have hy0 : (slotPos A cs false (.v ⟨0, by omega⟩)).y = 0 := rfl
  have hy1 : (slotPos A cs true .back).y = -20 := rfl
  have hx0 : (slotPos A cs false (.v ⟨0, by omega⟩)).x = 0 := by
    rw [slotPos_vf]; simp only [Nat.cast_zero, zero_mul]
  have hx1 := slotPos_back_tx A cs
  rcases slotPos_y_trichotomy A cs isW sw with
    ⟨rfl, _⟩ | ⟨v', rfl, _⟩ | ⟨_, _, _, _, hsy | hsy⟩ | ⟨h37, _⟩
  · cases isW
    · have hbx := slotPos_back_fx A cs
      have hV1 := one_le_V_sub_one_mul_stride A
      exact onClosedSeg_of_both_lt_x (by rw [hx0, hbx]; omega) (by rw [hx1, hbx]; omega)
    · exact absurd ⟨rfl, hv.symm⟩ hneV
  · by_cases hv0 : v'.val = 0 ∧ isW = false
    · rcases hv0 with ⟨hvz, rfl⟩
      exact absurd ⟨rfl, by rw [hu]; congr 1; exact Fin.ext hvz⟩ hneU
    · by_cases hz : v'.val = 0
      · cases isW
        · exact absurd ⟨hz, rfl⟩ hv0
        · exact onClosedSeg_of_both_lt_x
            (by rw [hx0, slotPos_vt, hz]; simp only [Nat.cast_zero, zero_mul]; omega)
            (by rw [hx1, slotPos_vt, hz]; simp only [Nat.cast_zero, zero_mul]; omega)
      · have hS : 60 ≤ vertStride A.edges.length := by dsimp only [vertStride]; omega
        have hm : vertStride A.edges.length ≤ v'.val * vertStride A.edges.length := by
          simpa [Nat.one_mul] using Nat.mul_le_mul_right (vertStride A.edges.length) (by omega : 1 ≤ v'.val)
        cases isW
        · exact onClosedSeg_of_both_lt_x (by rw [hx0, slotPos_vf]; omega) (by rw [hx1, slotPos_vf]; omega)
        · exact onClosedSeg_of_both_lt_x (by rw [hx0, slotPos_vt]; omega) (by rw [hx1, slotPos_vt]; omega)
  · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by rw [hy0, hy1]; omega))
  · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by rw [hy0, hy1]; omega))
  · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by rw [hy0, hy1]; omega))

private theorem noVertex_hex {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)} (hcs : cs = normCrossings A)
    {e : RawBipEdge F n A.V A.edges.length cs.length}
    (isW : Bool) (sw : SideSlot A.V A.edges.length cs.length)
    (hneU : ¬ (isW = false ∧ sw = e.u)) (hneV : ¬ (isW = true ∧ sw = e.v))
    (c : Fin cs.length) (a b : Fin 3)
    (hhex : hexGadgetGraph.adj ⟨a.val, by omega⟩ ⟨3 + b.val, by omega⟩ = true)
    (hu : e.u = .hex c a) (hv : e.v = .hex c b) :
    onClosedSeg (slotPos A cs false e.u) (slotPos A cs true e.v) (slotPos A cs isW sw) = false := by
  rw [hu, hv]
  have hb1 := slotPos_hex_box A cs false c a
  have hb2 := slotPos_hex_box A cs true c b
  dsimp only at hb1 hb2
  by_cases hx1 : (slotPos A cs isW sw).x < (crossX A cs[c.val] : Int) - 3
  · exact onClosedSeg_of_x_lt_both (by omega) (by omega)
  · by_cases hx2 : (crossX A cs[c.val] : Int) + 3 < (slotPos A cs isW sw).x
    · exact onClosedSeg_of_both_lt_x (by omega) (by omega)
    · by_cases hy1 : (slotPos A cs isW sw).y < (crossY A cs[c.val] : Int) - 3
      · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by omega))
      · by_cases hy2 : (crossY A cs[c.val] : Int) + 3 < (slotPos A cs isW sw).y
        · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by omega))
        · obtain ⟨p, rfl⟩ := slotPos_hex_of_box A hcs c isW sw
            (by omega) (by omega) (by omega) (by omega)
          let wIdx : Fin 6 := if isW then ⟨3 + p.val, by omega⟩ else ⟨p.val, by omega⟩
          have hne_a : wIdx ≠ ⟨a.val, by omega⟩ := fun h => by
            cases isW
            · simp only [wIdx, Bool.false_eq_true, ↓reduceIte, Fin.ext_iff] at h
              exact hneU ⟨rfl, by rw [hu]; congr 1; exact Fin.ext h⟩
            · simp only [wIdx, ↓reduceIte, Fin.ext_iff] at h; omega
          have hne_b : wIdx ≠ ⟨3 + b.val, by omega⟩ := fun h => by
            cases isW
            · simp only [wIdx, Bool.false_eq_true, ↓reduceIte, Fin.ext_iff] at h; omega
            · simp only [wIdx, ↓reduceIte, Fin.ext_iff] at h
              exact hneV ⟨rfl, by rw [hv]; congr 1; exact Fin.ext (by omega)⟩
          have hsh : onClosedSeg (slotPos A cs false (.hex c a)) (slotPos A cs true (.hex c b))
              (slotPos A cs isW (.hex c p)) =
              onClosedSeg (hexGadgetPos cs[c.val].isDrop ⟨a.val, by omega⟩)
                (hexGadgetPos cs[c.val].isDrop ⟨3 + b.val, by omega⟩)
                (hexGadgetPos cs[c.val].isDrop wIdx) := by
            rw [← onClosedSeg_shift (-(crossX A cs[c.val] : Int)) (-(crossY A cs[c.val] : Int))]
            congr 1
            · exact shiftPt_slotPos_hex A cs false c a
            · exact shiftPt_slotPos_hex A cs true c b
            · exact shiftPt_slotPos_hex A cs isW c p
          rw [hsh]
          exact (hexGadget_internal_no_hit cs[c.val].isDrop).2 ⟨a.val, by omega⟩ ⟨3 + b.val, by omega⟩
            wIdx hhex (Fin.lt_def.mpr (by dsimp; omega)) hne_a hne_b

private theorem noVertex_fanOut {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    {e : RawBipEdge F n A.V A.edges.length cs.length}
    (isW : Bool) (sw : SideSlot A.V A.edges.length cs.length)
    (hneU : ¬ (isW = false ∧ sw = e.u)) (hneV : ¬ (isW = true ∧ sw = e.v))
    (k : Fin A.edges.length) (u : Fin A.V) (hk : u.val = A.edges[k.val].u)
    (hu : e.u = .seg k 0) (hv : e.v = .v u) :
    onClosedSeg (slotPos A cs false e.u) (slotPos A cs true e.v) (slotPos A cs isW sw) = false := by
  have hS : 60 ≤ vertStride A.edges.length := by dsimp only [vertStride]; omega
  rw [hu, hv]
  have hfb := fanOut_x_bounds A k
  have hux : (u.val : Int) * vertStride A.edges.length + 10 < edgeXp A k := by
    rw [hk]; exact Int.ofNat_lt.mpr hfb.2.2.2
  have hax : (slotPos A cs false (.seg k 0)).x = edgeXp A k := rfl
  have hay : (slotPos A cs false (.seg k 0)).y = 10 := rfl
  have hbx := slotPos_vt A cs u
  have hby : (slotPos A cs true (.v u)).y = 0 := rfl
  rcases slotPos_y_trichotomy A cs isW sw with
    ⟨_, hwy⟩ | ⟨v', rfl, hvy⟩ | ⟨k', s', rfl, hs03, _⟩ | ⟨h37, _⟩
  · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by rw [hay, hby]; omega))
  · by_cases hx : (slotPos A cs isW (.v v')).x = (u.val : Int) * vertStride A.edges.length + 10
    · have hv_eq : v' = u := by
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h1 <;>
          (have hm := nat_mul_sep_int (S := vertStride A.edges.length) h1
           cases isW <;> [rw [slotPos_vf] at hx; rw [slotPos_vt] at hx] <;> omega)
      subst hv_eq; cases isW
      · rw [slotPos_vf] at hx; omega
      · exact absurd ⟨rfl, hv.symm⟩ hneV
    · refine onClosedSeg_of_orient_ne _ _ _ ?_
      dsimp only [orient2]; rw [hax, hay, hbx, hby, hvy]; omega
  · by_cases hx : (slotPos A cs isW (.seg k' s')).x = edgeXp A k
    · have hport := seg_port_eq_of_x_eq A cs isW k' s' false k hx
      obtain ⟨hd', hk_eq⟩ := Prod.mk.inj hport; subst hk_eq
      rcases hs03 with hs0 | hs3
      · have hs'0 : s' = 0 := Fin.ext hs0; subst hs'0
        cases isW
        · exact absurd ⟨rfl, hu.symm⟩ hneU
        · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by
            have : (slotPos A cs true (.seg k' 0)).y = 12 := rfl
            rw [hay, hby, this]; decide))
      · exfalso; have hs2 : decide (s'.val ≥ 2) = true := decide_eq_true (by omega)
        rw [hs2] at hd'; cases hd'
    · rcases hs03 with hs0 | hs3
      · have hs'0 : s' = 0 := Fin.ext hs0; subst hs'0
        cases isW
        · refine onClosedSeg_of_orient_ne _ _ _ ?_
          have hsy0 : (slotPos A cs false (.seg k' 0)).y = 10 := rfl
          dsimp only [orient2]; rw [hax, hay, hbx, hby, hsy0]; omega
        · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by
            have : (slotPos A cs true (.seg k' 0)).y = 12 := rfl
            rw [hay, hby, this]; decide))
      · have hs'3 : s' = 3 := Fin.ext hs3; subst hs'3
        cases isW
        · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by
            have : (slotPos A cs false (.seg k' 3)).y = 12 := rfl
            rw [hay, hby, this]; decide))
        · refine onClosedSeg_of_orient_ne _ _ _ ?_
          have hsy3 : (slotPos A cs true (.seg k' 3)).y = 10 := rfl
          dsimp only [orient2]; rw [hax, hay, hbx, hby, hsy3]; omega
  · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by rw [hay, hby]; omega))

private theorem noVertex_vertSeg {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    {e : RawBipEdge F n A.V A.edges.length cs.length}
    (isW : Bool) (sw : SideSlot A.V A.edges.length cs.length)
    (hneU : ¬ (isW = false ∧ sw = e.u)) (hneV : ¬ (isW = true ∧ sw = e.v))
    (d : Bool) (k : Fin A.edges.length) (yLo yHi : Int)
    (hvs : VertSegInfo A cs e d k yLo yHi) :
    onClosedSeg (slotPos A cs false e.u) (slotPos A cs true e.v) (slotPos A cs isW sw) = false := by
  obtain ⟨hyLo, hy4, hyHi, hxu, hxv, hyuv, hskip, hLo, hHi, _⟩ := hvs
  have hy_bounds : (slotPos A cs false e.u).y ≤ yHi ∧ (slotPos A cs true e.v).y ≤ yHi ∧
      yLo ≤ (slotPos A cs false e.u).y ∧ yLo ≤ (slotPos A cs true e.v).y := by
    cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at hyuv <;> omega
  by_cases hx : (slotPos A cs isW sw).x = portX A d k
  · rcases slotPos_y_trichotomy A cs isW sw with
      ⟨_, hby⟩ | ⟨_, _, hvy⟩ | ⟨k', s', rfl, hs03, hsy⟩ |
      ⟨h37, ⟨k', s', rfl, hs12, hsy⟩ | ⟨c, p, rfl⟩⟩
    · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by omega))
    · obtain ⟨hd_eq, hk_eq⟩ := Prod.mk.inj (seg_port_eq_of_x_eq A cs isW k' s' d k hx)
      subst hk_eq
      rcases hsy with h10 | h12
      · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by omega))
      · by_cases hy_eq : yLo = 12
        · rcases d with _ | _
          · have hs0 : s' = 0 := Fin.ext (by rcases hs03 with h | h; exact h; simp [h] at hd_eq)
            subst hs0
            cases isW
            · have : (slotPos A cs false (.seg k' 0)).y = 10 := rfl; rw [this] at h12; cases h12
            · exact absurd ⟨rfl, ((hLo yLo rfl).1.mp hy_eq).symm⟩ hneV
          · have hs3 : s' = 3 := Fin.ext (by rcases hs03 with h | h; simp [h] at hd_eq; exact h)
            subst hs3
            cases isW
            · exact absurd ⟨rfl, ((hLo yLo rfl).1.mp hy_eq).symm⟩ hneU
            · have : (slotPos A cs true (.seg k' 3)).y = 10 := rfl; rw [this] at h12; cases h12
        · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by omega))
    · obtain ⟨hd_eq, hk_eq⟩ := Prod.mk.inj (seg_port_eq_of_x_eq A cs isW k' s' d k hx)
      subst hk_eq
      by_cases hy_eq : (slotPos A cs isW (.seg k' s')).y = yHi
      · have hyHi_e : yHi = (edgeY k'.val : Int) - 1 := by omega
        have hsy_e : (slotPos A cs isW (.seg k' s')).y = (edgeY k'.val : Int) - 1 := by omega
        rcases d with _ | _
        · have hs1 : s' = 1 := Fin.ext (by rcases hs12 with h | h; exact h; simp [h] at hd_eq)
          subst hs1
          cases isW
          · exact absurd ⟨rfl, ((hHi yHi rfl).1.mp hyHi_e).symm⟩ hneU
          · have : (slotPos A cs true (.seg k' 1)).y = edgeY k'.val := rfl; rw [this] at hsy_e; omega
        · have hs2 : s' = 2 := Fin.ext (by rcases hs12 with h | h; simp [h] at hd_eq; exact h)
          subst hs2
          cases isW
          · have : (slotPos A cs false (.seg k' 2)).y = edgeY k'.val := rfl; rw [this] at hsy_e; omega
          · exact absurd ⟨rfl, ((hHi yHi rfl).1.mp hyHi_e).symm⟩ hneV
      · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by omega))
    · obtain ⟨hp1, hck, hcd⟩ := hex_x_zero_of_eq_portX A cs c p isW d k hx
      have hp_eq : p = 1 := Fin.ext hp1; subst hp_eq
      have hypos : (slotPos A cs isW (.hex c 1)).y = (crossY A cs[c.val] : Int) + 3 ∨
          (slotPos A cs isW (.hex c 1)).y = (crossY A cs[c.val] : Int) - 3 := by
        rw [slotPos_hex1_y]; cases isW != cs[c.val].isDrop <;> [right; left] <;>
          [exact Int.add_neg_eq_sub; rfl]
      rcases hskip c hck hcd with hlo | hhi
      · by_cases hy_e : (slotPos A cs isW (.hex c 1)).y = yLo
        · have hyloc : yLo = (crossY A cs[c.val] : Int) + 3 := by omega
          have hyeq3 : (slotPos A cs isW (.hex c 1)).y = (crossY A cs[c.val] : Int) + 3 := by omega
          have he_end := (hLo yLo rfl).2 c hck hcd hyloc
          rw [slotPos_hex1_y, hcd] at hyeq3
          rcases d with _ | _
          · cases isW
            · exfalso; simp at hyeq3
            · simp only [Bool.false_eq_true, ↓reduceIte] at he_end
              exact absurd ⟨rfl, he_end.symm⟩ hneV
          · cases isW
            · simp only [↓reduceIte] at he_end
              exact absurd ⟨rfl, he_end.symm⟩ hneU
            · exfalso; simp at hyeq3
        · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by rcases hypos with h | h <;> omega))
      · by_cases hy_e : (slotPos A cs isW (.hex c 1)).y = yHi
        · have yhiloc : yHi = (crossY A cs[c.val] : Int) - 3 := by omega
          have hyeq3 : (slotPos A cs isW (.hex c 1)).y = (crossY A cs[c.val] : Int) - 3 := by omega
          have he_end := (hHi yHi rfl).2 c hck hcd yhiloc
          rw [slotPos_hex1_y, hcd] at hyeq3
          rcases d with _ | _
          · cases isW
            · simp only [Bool.false_eq_true, ↓reduceIte] at he_end
              exact absurd ⟨rfl, he_end.symm⟩ hneU
            · exfalso; simp at hyeq3; omega
          · cases isW
            · exfalso; simp at hyeq3; omega
            · simp only [↓reduceIte] at he_end
              exact absurd ⟨rfl, he_end.symm⟩ hneV
        · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by rcases hypos with h | h <;> omega))
  · exact onClosedSeg_of_x_out _ _ _ (by rcases lt_or_gt_of_ne hx with h | h <;> [left; right] <;> omega)

private theorem noVertex_horizTrack {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    {e : RawBipEdge F n A.V A.edges.length cs.length}
    (isW : Bool) (sw : SideSlot A.V A.edges.length cs.length)
    (hneU : ¬ (isW = false ∧ sw = e.u)) (hneV : ¬ (isW = true ∧ sw = e.v))
    (k : Fin A.edges.length) (xLo xHi : Int) (htr : HorizTrackInfo A cs e k xLo xHi) :
    onClosedSeg (slotPos A cs false e.u) (slotPos A cs true e.v) (slotPos A cs isW sw) = false := by
  obtain ⟨hxLo, hx4, hxHi, hyu, hyv, hxv, hxu, hskip, hLo, hHi, _⟩ := htr
  have hyk : 40 ≤ (edgeY k.val : Int) := by dsimp only [edgeY]; omega
  by_cases hy_eq : (slotPos A cs isW sw).y = edgeY k.val
  · rcases slotPos_y_trichotomy A cs isW sw with
      ⟨_, hby⟩ | ⟨_, _, hvy⟩ | ⟨_, _, _, _, hsy | hsy⟩ |
      ⟨_, ⟨k', s', rfl, hs12, hsy⟩ | ⟨c, p, rfl⟩⟩
    · omega
    · omega
    · omega
    · omega
    · have hk_eq : k' = k := by dsimp only [edgeY] at hsy hy_eq; exact Fin.ext (by omega)
      subst hk_eq
      rcases hs12 with hs1 | hs2
      · have hse : s' = 1 := Fin.ext hs1; subst hse
        cases isW
        · have : (slotPos A cs false (.seg k' 1)).y = (edgeY k'.val : Int) - 1 := rfl
          rw [this] at hy_eq; omega
        · by_cases hx_e : (slotPos A cs true (.seg k' 1)).x = xLo
          · exact absurd ⟨rfl, (hLo.1.mp hx_e.symm).symm⟩ hneV
          · exact onClosedSeg_of_x_out _ _ _ (Or.inl (by
              have hx1 : (slotPos A cs true (.seg k' 1)).x = (edgeXp A k' : Int) + 2 := rfl
              omega))
      · have hse : s' = 2 := Fin.ext hs2; subst hse
        cases isW
        · by_cases hx_e : (slotPos A cs false (.seg k' 2)).x = xHi
          · exact absurd ⟨rfl, (hHi.1.mp hx_e.symm).symm⟩ hneU
          · exact onClosedSeg_of_x_out _ _ _ (Or.inr (by
              have hx2 : (slotPos A cs false (.seg k' 2)).x = (edgeXq A k' : Int) - 2 := rfl
              omega))
        · have : (slotPos A cs true (.seg k' 2)).y = (edgeY k'.val : Int) - 1 := rfl
          rw [this] at hy_eq; omega
    · obtain ⟨hp0, hci⟩ := hex_y_zero_of_eq_edgeY A cs c p isW k hy_eq
      have hp_eq : p = 0 := Fin.ext hp0; subst hp_eq
      have hxpos : (slotPos A cs isW (.hex c 0)).x = (crossX A cs[c.val] : Int) + 3 ∨
          (slotPos A cs isW (.hex c 0)).x = (crossX A cs[c.val] : Int) - 3 := by
        rw [slotPos_hex0_x]
        cases isW
        · right; exact Int.add_neg_eq_sub
        · left; rfl
      rcases hskip c hci with hlo | hhi
      · by_cases hx_e : (slotPos A cs isW (.hex c 0)).x = xLo
        · have hxeq3 : (slotPos A cs isW (.hex c 0)).x = (crossX A cs[c.val] : Int) + 3 := by omega
          have he_end := hLo.2 c hci (by omega)
          rw [slotPos_hex0_x] at hxeq3
          cases isW
          · exfalso; simp at hxeq3
          · exact absurd ⟨rfl, he_end.symm⟩ hneV
        · exact onClosedSeg_of_x_out _ _ _ (Or.inl (by rcases hxpos with h | h <;> omega))
      · by_cases hx_e : (slotPos A cs isW (.hex c 0)).x = xHi
        · have hxeq3 : (slotPos A cs isW (.hex c 0)).x = (crossX A cs[c.val] : Int) - 3 := by omega
          have he_end := hHi.2 c hci (by omega)
          rw [slotPos_hex0_x] at hxeq3
          cases isW
          · exact absurd ⟨rfl, he_end.symm⟩ hneU
          · exfalso; simp at hxeq3; omega
        · exact onClosedSeg_of_x_out _ _ _ (Or.inr (by rcases hxpos with h | h <;> omega))
  · exact onClosedSeg_of_y_out _ _ _ (by rcases lt_or_gt_of_ne hy_eq with h | h <;> [left; right] <;> omega)

private theorem noVertex_fanIn {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    {e : RawBipEdge F n A.V A.edges.length cs.length}
    (isW : Bool) (sw : SideSlot A.V A.edges.length cs.length)
    (hneU : ¬ (isW = false ∧ sw = e.u)) (hneV : ¬ (isW = true ∧ sw = e.v))
    (k : Fin A.edges.length) (v : Fin A.V) (hk : v.val = A.edges[k.val].v)
    (hu : e.u = .v v) (hv : e.v = .seg k 3) :
    onClosedSeg (slotPos A cs false e.u) (slotPos A cs true e.v) (slotPos A cs isW sw) = false := by
  have hS : 60 ≤ vertStride A.edges.length := by dsimp only [vertStride]; omega
  rw [hu, hv]
  have hfb := fanIn_x_bounds A k
  have hvx : edgeXq A k + 10 ≤ v.val * vertStride A.edges.length := by rw [hk]; exact hfb.2.2.2.2
  have hax := slotPos_vf A cs v
  have hay : (slotPos A cs false (.v v)).y = 0 := rfl
  have hbx : (slotPos A cs true (.seg k 3)).x = edgeXq A k := rfl
  have hby : (slotPos A cs true (.seg k 3)).y = 10 := rfl
  rcases slotPos_y_trichotomy A cs isW sw with
    ⟨_, hwy⟩ | ⟨v', rfl, hvy⟩ | ⟨k', s', rfl, hs03, _⟩ | ⟨h37, _⟩
  · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by rw [hay, hby]; omega))
  · by_cases hx : (slotPos A cs isW (.v v')).x = (v.val : Int) * vertStride A.edges.length
    · have hv_eq : v' = v := by
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h1 <;>
          (have hm := nat_mul_sep_int (S := vertStride A.edges.length) h1
           cases isW <;> [rw [slotPos_vf] at hx; rw [slotPos_vt] at hx] <;> omega)
      subst hv_eq; cases isW
      · exact absurd ⟨rfl, hu.symm⟩ hneU
      · rw [slotPos_vt] at hx; omega
    · refine onClosedSeg_of_orient_ne _ _ _ ?_
      dsimp only [orient2]; rw [hax, hay, hbx, hby, hvy]; omega
  · by_cases hx : (slotPos A cs isW (.seg k' s')).x = edgeXq A k
    · obtain ⟨hd', hk_eq⟩ := Prod.mk.inj (seg_port_eq_of_x_eq A cs isW k' s' true k hx)
      subst hk_eq
      rcases hs03 with hs0 | hs3
      · exfalso; have hs2 : decide (s'.val ≥ 2) = false := decide_eq_false (by omega)
        rw [hs2] at hd'; cases hd'
      · have hs'3 : s' = 3 := Fin.ext hs3; subst hs'3
        cases isW
        · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by
            have : (slotPos A cs false (.seg k' 3)).y = 12 := rfl
            rw [hay, hby, this]; decide))
        · exact absurd ⟨rfl, hv.symm⟩ hneV
    · rcases hs03 with hs0 | hs3
      · have hs'0 : s' = 0 := Fin.ext hs0; subst hs'0
        cases isW
        · refine onClosedSeg_of_orient_ne _ _ _ ?_
          have hsy0 : (slotPos A cs false (.seg k' 0)).y = 10 := rfl
          dsimp only [orient2]; rw [hax, hay, hbx, hby, hsy0]; omega
        · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by
            have : (slotPos A cs true (.seg k' 0)).y = 12 := rfl
            rw [hay, hby, this]; decide))
      · have hs'3 : s' = 3 := Fin.ext hs3; subst hs'3
        cases isW
        · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by
            have : (slotPos A cs false (.seg k' 3)).y = 12 := rfl
            rw [hay, hby, this]; decide))
        · refine onClosedSeg_of_orient_ne _ _ _ ?_
          have hsy3 : (slotPos A cs true (.seg k' 3)).y = 10 := rfl
          dsimp only [orient2]; rw [hax, hay, hbx, hby, hsy3]; omega
  · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by rw [hay, hby]; omega))

/-- No vertex of `abpBipEdges A cs` lies on the closed straight segment of a non-incident edge. -/
theorem abpRaw_no_vertex_on_edge {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)} (hcs : cs = normCrossings A)
    (e : RawBipEdge F n A.V A.edges.length cs.length) (he : e ∈ abpRawEdges A cs)
    (isW : Bool) (sw : SideSlot A.V A.edges.length cs.length)
    (hneU : ¬ (isW = false ∧ sw = e.u)) (hneV : ¬ (isW = true ∧ sw = e.v)) :
    onClosedSeg (slotPos A cs false e.u) (slotPos A cs true e.v) (slotPos A cs isW sw) = false := by
  rcases rawEdgeGeom_of_mem A hcs he with
    ⟨v, _, _, hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ |
    ⟨c, a, b, hhex, hu, hv⟩ | ⟨k, u, hk, hu, hv⟩ | ⟨k, hu, hv⟩ |
    ⟨d, k, yLo, yHi, hvs⟩ | ⟨k, hu, hv⟩ | ⟨k, xLo, xHi, htr⟩ |
    ⟨k, hu, hv⟩ | ⟨k, hu, hv⟩ | ⟨k, v, hk, hu, hv⟩
  · exact noVertex_vloop A cs isW sw hneU hneV v hu hv
  · exact noVertex_back0 A cs isW sw hneU hneV hu hv
  · rw [hu, hv]
    have hy0 : (slotPos A cs false .back).y = -20 := rfl
    have hy1 : (slotPos A cs true .back).y = -20 := rfl
    rcases slotPos_y_trichotomy A cs isW sw with
      ⟨rfl, _⟩ | ⟨_, _, hvy⟩ | ⟨_, _, _, _, hsy | hsy⟩ | ⟨h37, _⟩
    · cases isW <;> [exact absurd ⟨rfl, hu.symm⟩ hneU; exact absurd ⟨rfl, hv.symm⟩ hneV]
    · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by rw [hy0, hy1]; omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by rw [hy0, hy1]; omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by rw [hy0, hy1]; omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by rw [hy0, hy1]; omega))
  · exact noVertex_back2 A cs isW sw hneU hneV hu hv
  · exact noVertex_hex A hcs isW sw hneU hneV c a b hhex hu hv
  · exact noVertex_fanOut A cs isW sw hneU hneV k u hk hu hv
  · rw [hu, hv]
    have hy0 : (slotPos A cs false (.seg k 0)).y = 10 := rfl
    have hy1 : (slotPos A cs true (.seg k 0)).y = 12 := rfl
    rcases slotPos_y_trichotomy A cs isW sw with
      ⟨_, hby⟩ | ⟨_, _, hvy⟩ | ⟨k', s', rfl, hs03, _⟩ | ⟨h37, _⟩
    · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by rw [hy0, hy1]; omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by rw [hy0, hy1]; omega))
    · by_cases hport : (decide (s'.val ≥ 2), k') = (false, k)
      · obtain ⟨hd', hk_eq⟩ := Prod.mk.inj hport; subst hk_eq
        have hs0 : s' = 0 := Fin.ext (by
          rcases hs03 with h | h; exact h
          exfalso; have : decide (s'.val ≥ 2) = true := decide_eq_true (by omega)
          rw [this] at hd'; cases hd')
        subst hs0
        cases isW <;> [exact absurd ⟨rfl, hu.symm⟩ hneU; exact absurd ⟨rfl, hv.symm⟩ hneV]
      · exact onClosedSeg_of_portX_ne A (fun h => hport h.symm)
          (slotPos_seg_px_box A cs false k 0) (slotPos_seg_px_box A cs true k 0)
          (slotPos_seg_px_box A cs isW k' s')
    · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by rw [hy0, hy1]; omega))
  · exact noVertex_vertSeg A cs isW sw hneU hneV d k yLo yHi hvs
  · rw [hu, hv]
    have hyk : 40 ≤ (edgeY k.val : Int) := by dsimp only [edgeY]; omega
    have hx0 : (slotPos A cs false (.seg k 1)).x = edgeXp A k := rfl
    have hx1 : (slotPos A cs true (.seg k 1)).x = (edgeXp A k : Int) + 2 := rfl
    have hy0 : (slotPos A cs false (.seg k 1)).y = (edgeY k.val : Int) - 1 := rfl
    have hy1 : (slotPos A cs true (.seg k 1)).y = edgeY k.val := rfl
    rcases slotPos_y_trichotomy A cs isW sw with
      ⟨_, hby⟩ | ⟨_, _, hvy⟩ | ⟨_, _, _, _, hsy | hsy⟩ |
      ⟨h37, ⟨k', s', rfl, hs12, hsy⟩ | ⟨c, p, rfl⟩⟩
    · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by rw [hy0, hy1]; omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by rw [hy0, hy1]; omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by rw [hy0, hy1]; omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by rw [hy0, hy1]; omega))
    · by_cases hk_eq : k' = k
      · subst hk_eq
        rcases hs12 with hs1 | hs2
        · have hse : s' = 1 := Fin.ext hs1; subst hse
          cases isW <;> [exact absurd ⟨rfl, hu.symm⟩ hneU; exact absurd ⟨rfl, hv.symm⟩ hneV]
        · have hse : s' = 2 := Fin.ext hs2; subst hse
          have hb := portX_sep A false true k' k' (fun h => by cases (Prod.mk.inj h).1)
          have hbx := slotPos_seg_px_box A cs isW k' 2
          have := edgeXp_lt_edgeXq A k'
          have hd2 : decide ((2 : Fin 4).val ≥ 2) = true := rfl
          rw [hd2] at hbx
          simp only [portX, Bool.false_eq_true, ↓reduceIte] at hb hbx
          exact onClosedSeg_of_both_lt_x (by rw [hx0]; omega) (by rw [hx1]; omega)
      · exact onClosedSeg_of_edgeY_ne (Ne.symm hk_eq)
          (slotPos_seg12_ey_box A cs false k 1 (Or.inl rfl))
          (slotPos_seg12_ey_box A cs true k 1 (Or.inl rfl))
          (slotPos_seg12_ey_box A cs isW k' s' hs12)
    · by_cases hport : (cs[c.val].isDrop, cs[c.val].k) = (false, k)
      · have hbx := slotPos_hex_box A cs isW c p; dsimp only at hbx
        have hdy := edgeY_lt_add_20 _ _ ((Prod.mk.inj hport).2 ▸ cs[c.val].hik)
        dsimp only [crossY] at hbx
        exact onClosedSeg_of_y_out _ _ _ (Or.inl (by rw [hy0, hy1]; omega))
      · exact onClosedSeg_of_portX_ne A (fun h => hport h.symm)
          (slotPos_seg_px_box A cs false k 1) (slotPos_seg_px_box A cs true k 1)
          (slotPos_hex_px_box A cs isW c p)
  · exact noVertex_horizTrack A cs isW sw hneU hneV k xLo xHi htr
  · rw [hu, hv]
    have hyk : 40 ≤ (edgeY k.val : Int) := by dsimp only [edgeY]; omega
    have hx0 : (slotPos A cs false (.seg k 2)).x = (edgeXq A k : Int) - 2 := rfl
    have hx1 : (slotPos A cs true (.seg k 2)).x = edgeXq A k := rfl
    have hy0 : (slotPos A cs false (.seg k 2)).y = edgeY k.val := rfl
    have hy1 : (slotPos A cs true (.seg k 2)).y = (edgeY k.val : Int) - 1 := rfl
    rcases slotPos_y_trichotomy A cs isW sw with
      ⟨_, hby⟩ | ⟨_, _, hvy⟩ | ⟨_, _, _, _, hsy | hsy⟩ |
      ⟨h37, ⟨k', s', rfl, hs12, hsy⟩ | ⟨c, p, rfl⟩⟩
    · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by rw [hy0, hy1]; omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by rw [hy0, hy1]; omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by rw [hy0, hy1]; omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by rw [hy0, hy1]; omega))
    · by_cases hk_eq : k' = k
      · subst hk_eq
        rcases hs12 with hs1 | hs2
        · have hse : s' = 1 := Fin.ext hs1; subst hse
          have hb := portX_sep A false true k' k' (fun h => by cases (Prod.mk.inj h).1)
          have hbx := slotPos_seg_px_box A cs isW k' 1
          have := edgeXp_lt_edgeXq A k'
          have hd1 : decide ((1 : Fin 4).val ≥ 2) = false := rfl
          rw [hd1] at hbx
          simp only [portX, Bool.false_eq_true, ↓reduceIte] at hb hbx
          exact onClosedSeg_of_x_lt_both (by rw [hx0]; omega) (by rw [hx1]; omega)
        · have hse : s' = 2 := Fin.ext hs2; subst hse
          cases isW <;> [exact absurd ⟨rfl, hu.symm⟩ hneU; exact absurd ⟨rfl, hv.symm⟩ hneV]
      · exact onClosedSeg_of_edgeY_ne (Ne.symm hk_eq)
          (slotPos_seg12_ey_box A cs false k 2 (Or.inr rfl))
          (slotPos_seg12_ey_box A cs true k 2 (Or.inr rfl))
          (slotPos_seg12_ey_box A cs isW k' s' hs12)
    · by_cases hport : (cs[c.val].isDrop, cs[c.val].k) = (true, k)
      · have hbx := slotPos_hex_box A cs isW c p; dsimp only at hbx
        have hdy := edgeY_lt_add_20 _ _ ((Prod.mk.inj hport).2 ▸ cs[c.val].hik)
        dsimp only [crossY] at hbx
        exact onClosedSeg_of_y_out _ _ _ (Or.inl (by rw [hy0, hy1]; omega))
      · exact onClosedSeg_of_portX_ne A (fun h => hport h.symm)
          (slotPos_seg_px_box A cs false k 2) (slotPos_seg_px_box A cs true k 2)
          (slotPos_hex_px_box A cs isW c p)
  · rw [hu, hv]
    have hy0 : (slotPos A cs false (.seg k 3)).y = 12 := rfl
    have hy1 : (slotPos A cs true (.seg k 3)).y = 10 := rfl
    rcases slotPos_y_trichotomy A cs isW sw with
      ⟨_, hby⟩ | ⟨_, _, hvy⟩ | ⟨k', s', rfl, hs03, _⟩ | ⟨h37, _⟩
    · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by rw [hy0, hy1]; omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by rw [hy0, hy1]; omega))
    · by_cases hport : (decide (s'.val ≥ 2), k') = (true, k)
      · obtain ⟨hd', hk_eq⟩ := Prod.mk.inj hport; subst hk_eq
        have hs3 : s' = 3 := Fin.ext (by rcases hs03 with h | h; simp [h] at hd'; exact h)
        subst hs3
        cases isW <;> [exact absurd ⟨rfl, hu.symm⟩ hneU; exact absurd ⟨rfl, hv.symm⟩ hneV]
      · exact onClosedSeg_of_portX_ne A (fun h => hport h.symm)
          (slotPos_seg_px_box A cs false k 3) (slotPos_seg_px_box A cs true k 3)
          (slotPos_seg_px_box A cs isW k' s')
    · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by rw [hy0, hy1]; omega))
  · exact noVertex_fanIn A cs isW sw hneU hneV k v hk hu hv
/-! ## Section 3: Shared-Endpoint Ray Separation (`segsOverlapAtShared = false`) -/

private theorem shared_u_v_ray {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length)) (u₀ : Fin A.V)
    {e : RawBipEdge F n A.V A.edges.length cs.length}
    (hg : RawEdgeGeom A cs e) (heu : e.u = .v u₀) :
    (e.v = .v u₀ ∧ (slotPos A cs true e.v).x = (slotPos A cs false (.v u₀)).x + 10 ∧
      (slotPos A cs true e.v).y = 0) ∨
    (e.v = .back ∧ (slotPos A cs true e.v).x = 0 ∧ (slotPos A cs false (.v u₀)).x = 0 ∧
      (slotPos A cs true e.v).y = -20) ∨
    (∃ k, e.v = .seg k 3 ∧ (slotPos A cs true e.v).x = edgeXq A k ∧
      (slotPos A cs true e.v).y = 10) := by
  rcases hg with
    ⟨v, _, _, hue, hve⟩ | ⟨hue, _⟩ | ⟨hue, _⟩ | ⟨hue, hve⟩ |
    ⟨_, _, _, _, hue, _⟩ | ⟨_, _, _, hue, _⟩ | ⟨_, hue, _⟩ |
    ⟨d', _, yLo', yHi', hvs⟩ | ⟨_, hue, _⟩ | ⟨k', _, _, htr⟩ |
    ⟨_, hue, _⟩ | ⟨_, hue, _⟩ | ⟨k, v, _, hue, hve⟩
  · rw [heu] at hue; left; refine ⟨by rw [← hue] at hve; exact hve, ?_, by rw [hve]; rfl⟩
    rw [hve, ← SideSlot.v.inj hue, slotPos_vt, slotPos_vf]
  · rw [heu] at hue; cases hue
  · rw [heu] at hue; cases hue
  · rw [heu] at hue; right; left
    have hu0_eq : u₀.val = 0 := congrArg Fin.val (SideSlot.v.inj hue)
    exact ⟨hve, by rw [hve]; rfl, by rw [slotPos_vf, hu0_eq]; simp only [Nat.cast_zero, zero_mul],
      by rw [hve]; rfl⟩
  · rw [heu] at hue; cases hue
  · rw [heu] at hue; cases hue
  · rw [heu] at hue; cases hue
  · exfalso; have h1 := hvs.1; have h4 := hvs.2.1; have hy := hvs.2.2.2.2.2.1
    rw [heu] at hy
    have hvy : (slotPos A cs false (.v u₀)).y = 0 := rfl
    cases d' <;> simp only [Bool.false_eq_true, ↓reduceIte, hvy] at hy <;> omega
  · rw [heu] at hue; cases hue
  · exfalso; have hyu := htr.2.2.2.1; rw [heu] at hyu
    have : 40 ≤ (edgeY k'.val : Int) := by dsimp only [edgeY]; omega
    change (0 : Int) = edgeY k'.val at hyu; omega
  · rw [heu] at hue; cases hue
  · rw [heu] at hue; cases hue
  · rw [heu] at hue; right; right
    exact ⟨k, hve, by rw [hve]; rfl, by rw [hve]; rfl⟩

private theorem shared_u_back_ray {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    {e : RawBipEdge F n A.V A.edges.length cs.length}
    (hg : RawEdgeGeom A cs e) (heu : e.u = .back) :
    (e.v = .v ⟨A.V - 1, by have := A.hV; omega⟩) ∨ (e.v = .back) := by
  rcases hg with
    ⟨_, _, _, hue, _⟩ | ⟨_, hve⟩ | ⟨_, hve⟩ | ⟨hue, _⟩ |
    ⟨_, _, _, _, hue, _⟩ | ⟨_, _, _, hue, _⟩ | ⟨_, hue, _⟩ |
    ⟨d', _, yLo', yHi', hvs⟩ | ⟨_, hue, _⟩ | ⟨k', _, _, htr⟩ |
    ⟨_, hue, _⟩ | ⟨_, hue, _⟩ | ⟨_, _, _, hue, _⟩
  · rw [heu] at hue; cases hue
  · left; exact hve
  · right; exact hve
  · rw [heu] at hue; cases hue
  · rw [heu] at hue; cases hue
  · rw [heu] at hue; cases hue
  · rw [heu] at hue; cases hue
  · exfalso; have h1 := hvs.1; have h4 := hvs.2.1; have hy := hvs.2.2.2.2.2.1
    rw [heu] at hy; have hby : (slotPos A cs false .back).y = -20 := rfl
    cases d' <;> simp only [Bool.false_eq_true, ↓reduceIte, hby] at hy <;> omega
  · rw [heu] at hue; cases hue
  · exfalso; have hyu := htr.2.2.2.1; rw [heu] at hyu
    have : 40 ≤ (edgeY k'.val : Int) := by dsimp only [edgeY]; omega
    change (-20 : Int) = edgeY k'.val at hyu; omega
  · rw [heu] at hue; cases hue
  · rw [heu] at hue; cases hue
  · rw [heu] at hue; cases hue

private theorem shared_u_seg_ray {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    (k : Fin A.edges.length) (s : Fin 4)
    {e : RawBipEdge F n A.V A.edges.length cs.length}
    (hg : RawEdgeGeom A cs e) (heu : e.u = .seg k s) :
    (s = 0 ∧
      ((e.v = .v ⟨A.edges[k.val].u, by have hw := A.wf _ (List.getElem_mem k.isLt); omega⟩ ∧
        (slotPos A cs true e.v).y = 0) ∨
       (e.v = .seg k 0 ∧ (slotPos A cs true e.v).x = edgeXp A k ∧
        (slotPos A cs true e.v).y = 12))) ∨
    (s = 1 ∧
      ((VertSegInfo A cs e false k (slotPos A cs true e.v).y ((edgeY k.val : Int) - 1)) ∨
       (e.v = .seg k 1 ∧ (slotPos A cs true e.v).x = (edgeXp A k : Int) + 2 ∧
        (slotPos A cs true e.v).y = edgeY k.val))) ∨
    (s = 2 ∧
      ((HorizTrackInfo A cs e k (slotPos A cs true e.v).x ((edgeXq A k : Int) - 2)) ∨
       (e.v = .seg k 2 ∧ (slotPos A cs true e.v).x = edgeXq A k ∧
        (slotPos A cs true e.v).y = (edgeY k.val : Int) - 1))) ∨
    (s = 3 ∧
      ((VertSegInfo A cs e true k 12 (slotPos A cs true e.v).y) ∨
       (e.v = .seg k 3 ∧ (slotPos A cs true e.v).x = edgeXq A k ∧
        (slotPos A cs true e.v).y = 10))) := by
  have hY40 : 40 ≤ (edgeY k.val : Int) := by dsimp only [edgeY]; omega
  rcases hg with
    ⟨_, _, _, hue, _⟩ | ⟨hue, _⟩ | ⟨hue, _⟩ | ⟨hue, _⟩ |
    ⟨_, _, _, _, hue, _⟩ | ⟨k', u', hku', hue, hve⟩ | ⟨k', hue, hve⟩ |
    ⟨d', k', yLo', yHi', hvs⟩ | ⟨k', hue, hve⟩ | ⟨k', xLo', xHi', htr⟩ |
    ⟨k', hue, hve⟩ | ⟨k', hue, hve⟩ | ⟨_, _, _, hue, _⟩
  · rw [heu] at hue; cases hue
  · rw [heu] at hue; cases hue
  · rw [heu] at hue; cases hue
  · rw [heu] at hue; cases hue
  · rw [heu] at hue; cases hue
  · rw [heu] at hue; obtain ⟨rfl, hs0⟩ := SideSlot.seg.inj hue
    left; refine ⟨hs0, Or.inl ⟨by rw [hve]; congr 1; exact Fin.ext hku', by rw [hve]; rfl⟩⟩
  · rw [heu] at hue; obtain ⟨rfl, hs0⟩ := SideSlot.seg.inj hue
    left; refine ⟨hs0, Or.inr ⟨hve, by rw [hve]; rfl, by rw [hve]; rfl⟩⟩
  · obtain ⟨h1, h4, h3', hxu', hxv', hy', hsk', hLo', hHi', hC'⟩ := hvs
    have hx_eq : (slotPos A cs false (.seg k s)).x = portX A d' k' := by rw [← heu]; exact hxu'
    obtain ⟨hd', hk'⟩ := Prod.mk.inj (seg_port_eq_of_x_eq A cs false k s d' k' hx_eq)
    subst hk'
    rcases d' with _ | _
    · simp only [Bool.false_eq_true, ↓reduceIte] at hy' hLo' hHi' hsk' hC'
      have h5 := hy'.2; rw [heu] at h5
      rcases s with ⟨_ | _ | _ | _ | sv, hs⟩
      · change (10 : Int) = yHi' at h5; omega
      · change (edgeY k.val : Int) - 1 = yHi' at h5
        have hhi : yHi' = (edgeY k.val : Int) - 1 := h5.symm
        have he_seg : (⟨1, hs⟩ : Fin 4) = 1 := rfl
        have hlo : (slotPos A cs true e.v).y = yLo' := hy'.1
        right; left; refine ⟨he_seg, Or.inl ?_⟩
        have hvs' : VertSegInfo A cs e false k yLo' yHi' :=
          ⟨h1, h4, h3', hxu', hxv', hy', hsk', hLo', hHi', hC'⟩
        rwa [← hlo, hhi] at hvs'
      · cases hd'
      · cases hd'
      · omega
    · simp only [↓reduceIte] at hy' hLo' hHi' hsk' hC'
      have h5 := hy'.1; rw [heu] at h5
      rcases s with ⟨_ | _ | _ | _ | sv, hs⟩
      · cases hd'
      · cases hd'
      · change (edgeY k.val : Int) = yLo' at h5; omega
      · change (12 : Int) = yLo' at h5
        have hlo : yLo' = 12 := h5.symm
        have he_seg : (⟨3, hs⟩ : Fin 4) = 3 := rfl
        have hhi : (slotPos A cs true e.v).y = yHi' := hy'.2
        right; right; right; refine ⟨he_seg, Or.inl ?_⟩
        have hvs' : VertSegInfo A cs e true k yLo' yHi' :=
          ⟨h1, h4, h3', hxu', hxv', hy', hsk', hLo', hHi', hC'⟩
        rwa [hlo, ← hhi] at hvs'
      · omega
  · rw [heu] at hue; obtain ⟨rfl, hs1⟩ := SideSlot.seg.inj hue
    right; left; refine ⟨hs1, Or.inr ⟨hve, by rw [hve]; rfl, by rw [hve]; rfl⟩⟩
  · obtain ⟨hx1, hx2, hx3, hyu', hyv', hxv', hxu', hsk', hLo', hHi', hC'⟩ := htr
    have hy_eq : (slotPos A cs false (.seg k s)).y = edgeY k'.val := by rw [← heu]; exact hyu'
    have hY40' : 40 ≤ (edgeY k'.val : Int) := by dsimp only [edgeY]; omega
    rcases s with ⟨_ | _ | _ | _ | sv, hs⟩
    · change (10 : Int) = edgeY k'.val at hy_eq; omega
    · change (edgeY k.val : Int) - 1 = edgeY k'.val at hy_eq
      exfalso
      by_cases hk : k = k'
      · subst hk; omega
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with h | h
        · have := edgeY_lt_add_20 k k' h; omega
        · have := edgeY_lt_add_20 k' k h; omega
    · change (edgeY k.val : Int) = edgeY k'.val at hy_eq
      have hkx : k' = k := Fin.ext (by dsimp only [edgeY] at hy_eq; omega)
      subst hkx
      have hx5 := hxu'; rw [heu] at hx5
      change (edgeXq A k' : Int) - 2 = xHi' at hx5
      have hxhi : xHi' = (edgeXq A k' : Int) - 2 := hx5.symm
      have hxlo : (slotPos A cs true e.v).x = xLo' := hxv'
      right; right; left; refine ⟨rfl, Or.inl ?_⟩
      have htr' : HorizTrackInfo A cs e k' xLo' xHi' :=
        ⟨hx1, hx2, hx3, hyu', hyv', hxv', hxu', hsk', hLo', hHi', hC'⟩
      rwa [← hxlo, hxhi] at htr'
    · change (12 : Int) = edgeY k'.val at hy_eq; omega
    · omega
  · rw [heu] at hue; obtain ⟨rfl, hs2⟩ := SideSlot.seg.inj hue
    right; right; left; refine ⟨hs2, Or.inr ⟨hve, by rw [hve]; rfl, by rw [hve]; rfl⟩⟩
  · rw [heu] at hue; obtain ⟨rfl, hs3⟩ := SideSlot.seg.inj hue
    right; right; right; refine ⟨hs3, Or.inr ⟨hve, by rw [hve]; rfl, by rw [hve]; rfl⟩⟩
  · rw [heu] at hue; cases hue

private theorem shared_u_hex_ray {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    (c : Fin cs.length) (p : Fin 3)
    {e : RawBipEdge F n A.V A.edges.length cs.length}
    (hg : RawEdgeGeom A cs e) (heu : e.u = .hex c p) :
    (∃ b : Fin 3, e.v = .hex c b ∧
      hexGadgetGraph.adj ⟨p.val, by omega⟩ ⟨3 + b.val, by omega⟩ = true) ∨
    (p = 1 ∧ (∃ d yLo yHi, VertSegInfo A cs e d cs[c.val].k yLo yHi ∧
      (slotPos A cs true e.v).x = crossX A cs[c.val] ∧
      (slotPos A cs true e.v).y ≠ (slotPos A cs false (.hex c 1)).y)) ∨
    (p = 0 ∧ (∃ xLo xHi, HorizTrackInfo A cs e cs[c.val].i xLo xHi ∧
      (slotPos A cs true e.v).y = crossY A cs[c.val] ∧
      (slotPos A cs true e.v).x ≠ (slotPos A cs false (.hex c 0)).x)) := by
  rcases hg with
    ⟨_, _, _, hue, _⟩ | ⟨hue, _⟩ | ⟨hue, _⟩ | ⟨hue, _⟩ |
    ⟨c', a', b', hadj, hue, hve⟩ | ⟨_, _, _, hue, _⟩ | ⟨_, hue, _⟩ |
    ⟨d', k', yLo', yHi', hvs⟩ | ⟨_, hue, _⟩ | ⟨k', xLo', xHi', htr⟩ |
    ⟨_, hue, _⟩ | ⟨_, hue, _⟩ | ⟨_, _, _, hue, _⟩
  · rw [heu] at hue; cases hue
  · rw [heu] at hue; cases hue
  · rw [heu] at hue; cases hue
  · rw [heu] at hue; cases hue
  · rw [heu] at hue; obtain ⟨rfl, rfl⟩ := SideSlot.hex.inj hue; left; exact ⟨b', hve, hadj⟩
  · rw [heu] at hue; cases hue
  · rw [heu] at hue; cases hue
  · have hx_eq := hvs.2.2.2.1; rw [heu] at hx_eq
    obtain ⟨hp1, hck, hcd⟩ := hex_x_zero_of_eq_portX A cs c p false d' k' hx_eq
    rw [← hck, ← hcd] at hvs
    have h4' := hvs.2.1
    have hy' := hvs.2.2.2.2.2.1; rw [heu] at hy'
    have hp_eq : p = 1 := Fin.ext hp1; subst hp_eq
    right; left; refine ⟨rfl, _, _, _, hvs, ?_, ?_⟩
    · rw [hvs.2.2.2.2.1]; rfl
    · cases hdrop : cs[c.val].isDrop <;> simp only [hdrop, Bool.false_eq_true, ↓reduceIte] at hy' <;> omega
  · rw [heu] at hue; cases hue
  · have hy_eq := htr.2.2.2.1; rw [heu] at hy_eq
    obtain ⟨hp0, hci⟩ := hex_y_zero_of_eq_edgeY A cs c p false k' hy_eq
    rw [← hci] at htr
    have h2' := htr.2.1
    have hxv' := htr.2.2.2.2.2.1
    have hxu' := htr.2.2.2.2.2.2.1; rw [heu] at hxu'
    have hp_eq : p = 0 := Fin.ext hp0; subst hp_eq
    right; right; refine ⟨rfl, _, _, htr, ?_, ?_⟩
    · rw [htr.2.2.2.2.1]; rfl
    · omega
  · rw [heu] at hue; cases hue
  · rw [heu] at hue; cases hue
  · rw [heu] at hue; cases hue

private theorem abpRaw_shared_u_no_overlap {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)} (hcs : cs = normCrossings A)
    {e₁ e₂ : RawBipEdge F n A.V A.edges.length cs.length}
    (he1 : e₁ ∈ abpRawEdges A cs) (he2 : e₂ ∈ abpRawEdges A cs)
    (hu : e₁.u = e₂.u) (hv : e₁.v ≠ e₂.v) :
    segsOverlapAtShared (slotPos A cs false e₁.u) (slotPos A cs true e₁.v)
      (slotPos A cs true e₂.v) = false := by
  have hg1 := rawEdgeGeom_of_mem A hcs he1
  have hg2 := rawEdgeGeom_of_mem A hcs he2
  have hS : 60 ≤ vertStride A.edges.length := by dsimp only [vertStride]; omega
  have hV := A.hV
  cases hu0 : e₁.u with
  | v u₀ =>
      have hu2 : e₂.u = .v u₀ := hu.symm.trans hu0
      have hy0 : (slotPos A cs false (.v u₀)).y = 0 := rfl
      have hx0 : (slotPos A cs false (.v u₀)).x = (u₀.val : Int) * vertStride A.edges.length :=
        slotPos_vf A cs u₀
      have h_loop_back : ∀ {ea eb : RawBipEdge F n A.V A.edges.length cs.length}
          (_ : ea.v = .v u₀) (_ : (slotPos A cs true ea.v).x = (u₀.val : Int) * vertStride A.edges.length + 10)
          (_ : (slotPos A cs true ea.v).y = 0) (_ : (slotPos A cs true eb.v).y = -20),
          segsOverlapAtShared (slotPos A cs false (.v u₀)) (slotPos A cs true ea.v)
            (slotPos A cs true eb.v) = false := fun _ hx1 hy1 hy2 =>
        segsOverlapAtShared_horiz_vs _ _ _ (by rw [hy1, hy0]) (by rw [hx1, hx0]; omega)
          (Or.inl (by rw [hy2, hy0]; exact neg20_ne_zero))
      have h_loop_fan : ∀ {ea eb : RawBipEdge F n A.V A.edges.length cs.length}
          (_ : (slotPos A cs true ea.v).x = (u₀.val : Int) * vertStride A.edges.length + 10)
          (_ : (slotPos A cs true ea.v).y = 0) (_ : (slotPos A cs true eb.v).y = 10),
          segsOverlapAtShared (slotPos A cs false (.v u₀)) (slotPos A cs true ea.v)
            (slotPos A cs true eb.v) = false := fun hx1 hy1 hy2 =>
        segsOverlapAtShared_horiz_vs _ _ _ (by rw [hy1, hy0]) (by rw [hx1, hx0]; omega)
          (Or.inl (by rw [hy2, hy0]; exact ten_ne_zero))
      have h_back_fan : ∀ {ea eb : RawBipEdge F n A.V A.edges.length cs.length}
          (_ : (slotPos A cs true ea.v).x = 0) (_ : (slotPos A cs false (.v u₀)).x = 0)
          (_ : (slotPos A cs true ea.v).y = -20) (_ : (slotPos A cs true eb.v).y = 10),
          segsOverlapAtShared (slotPos A cs false (.v u₀)) (slotPos A cs true ea.v)
            (slotPos A cs true eb.v) = false := fun hx1 hx0b hy1 hy2 =>
        segsOverlapAtShared_vert_vs _ _ _ (by rw [hx1, hx0b]) (by rw [hy1, hy0]; exact neg20_ne_zero)
          (Or.inr (by rw [hy1, hy2, hy0]; exact neg20_mul_ten_le))
      rcases shared_u_v_ray A cs u₀ hg1 hu0 with ⟨hv1, hx1, hy1⟩ | ⟨hv1, hx1, hx0b, hy1⟩ | ⟨k1, hv1, hx1, hy1⟩ <;>
      rcases shared_u_v_ray A cs u₀ hg2 hu2 with ⟨hv2, hx2, hy2⟩ | ⟨hv2, hx2, hx0b', hy2⟩ | ⟨k2, hv2, hx2, hy2⟩
      · exact absurd (hv1.trans hv2.symm) hv
      · exact h_loop_back hv1 hx1 hy1 hy2
      · exact h_loop_fan hx1 hy1 hy2
      · rw [segsOverlapAtShared_symm]; exact h_loop_back hv2 hx2 hy2 hy1
      · exact absurd (hv1.trans hv2.symm) hv
      · exact h_back_fan hx1 hx0b hy1 hy2
      · rw [segsOverlapAtShared_symm]; exact h_loop_fan hx2 hy2 hy1
      · rw [segsOverlapAtShared_symm]; exact h_back_fan hx2 hx0b' hy2 hy1
      · have hne_k : k1 ≠ k2 := fun h => hv (by rw [hv1, hv2, h])
        have hsep := portX_sep A true true k1 k2 (fun hp => hne_k (Prod.mk.inj hp).2)
        simp only [portX, ↓reduceIte] at hsep
        refine segsOverlapAtShared_of_orient_ne _ _ _ (fun h => by
          dsimp only [orient2] at h; rw [hy1, hy2, hx1, hx2, hy0, hx0] at h; omega)
  | back =>
      have hu2 : e₂.u = .back := hu.symm.trans hu0
      have hV1 := one_le_V_sub_one_mul_stride A
      have hbfy : (slotPos A cs false .back).y = -20 := rfl
      have hbty : (slotPos A cs true .back).y = -20 := rfl
      have hbx := slotPos_back_fx A cs
      have hbtx := slotPos_back_tx A cs
      have hVy : (slotPos A cs true (.v ⟨A.V - 1, by omega⟩)).y = 0 := rfl
      have hVx : (slotPos A cs true (.v ⟨A.V - 1, by omega⟩)).x =
          ((A.V - 1 : Nat) : Int) * vertStride A.edges.length + 10 := rfl
      rcases shared_u_back_ray A cs hg1 hu0 with hv1 | hv1 <;>
      rcases shared_u_back_ray A cs hg2 hu2 with hv2 | hv2
      · exact absurd (hv1.trans hv2.symm) hv
      · rw [hv1, hv2]; exact segsOverlapAtShared_vert_vs _ _ _
          (by rw [hVx, hbx]) (by rw [hVy, hbfy]; decide) (Or.inl (by rw [hbtx, hbx]; omega))
      · rw [hv1, hv2]; exact segsOverlapAtShared_horiz_vs _ _ _
          (by rw [hbty, hbfy]) (by rw [hbtx, hbx]; omega) (Or.inl (by rw [hVy, hbfy]; decide))
      · exact absurd (hv1.trans hv2.symm) hv
  | seg k s =>
      have hu2 : e₂.u = .seg k s := hu.symm.trans hu0
      have hray1 := shared_u_seg_ray A cs k s hg1 hu0
      have hray2 := shared_u_seg_ray A cs k s hg2 hu2
      rcases hray1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
      rcases hray2 with ⟨hs', h2⟩ | ⟨hs', h2⟩ | ⟨hs', h2⟩ | ⟨hs', h2⟩ <;>
      cases hs'
      · have hax : (slotPos A cs false (.seg k 0)).x = edgeXp A k := rfl
        have hay : (slotPos A cs false (.seg k 0)).y = 10 := rfl
        have hfb := fanOut_x_bounds A k
        have aux : ∀ {ea eb : RawBipEdge F n A.V A.edges.length cs.length},
            ea.v = .v ⟨A.edges[k.val].u, by have hw := A.wf _ (List.getElem_mem k.isLt); omega⟩ →
            (slotPos A cs true eb.v).x = edgeXp A k → (slotPos A cs true eb.v).y = 12 →
            segsOverlapAtShared (slotPos A cs false (.seg k 0)) (slotPos A cs true ea.v)
              (slotPos A cs true eb.v) = false := fun {ea eb} hva hxb hyb => by
          rw [segsOverlapAtShared_symm]
          exact segsOverlapAtShared_vert_vs _ _ _ (by rw [hxb, hax])
            (by rw [hyb, hay]; exact twelve_ne_ten)
            (Or.inl (by
              have : (slotPos A cs true ea.v).x =
                  (A.edges[k.val].u : Int) * vertStride A.edges.length + 10 := by
                rw [hva, slotPos_vt]
              rw [this, hax]; omega))
        rcases h1 with ⟨hv1, _⟩ | ⟨hv1, hx1, hy1⟩ <;> rcases h2 with ⟨hv2, _⟩ | ⟨hv2, hx2, hy2⟩
        · exact absurd (hv1.trans hv2.symm) hv
        · exact aux hv1 hx2 hy2
        · rw [segsOverlapAtShared_symm]; exact aux hv2 hx1 hy1
        · exact absurd (hv1.trans hv2.symm) hv
      · have aux : ∀ {ea eb : RawBipEdge F n A.V A.edges.length cs.length},
            VertSegInfo A cs ea false k (slotPos A cs true ea.v).y ((edgeY k.val : Int) - 1) →
            (slotPos A cs true eb.v).x = (edgeXp A k : Int) + 2 →
            segsOverlapAtShared (slotPos A cs false (.seg k 1)) (slotPos A cs true ea.v)
              (slotPos A cs true eb.v) = false := by
          intro ea eb hva hxb
          obtain ⟨h1', h4', h3', _, hxv', hy', _⟩ := hva
          have h_a : (slotPos A cs false (.seg k 1)).y = (edgeY k.val : Int) - 1 := rfl
          have hx_s : (slotPos A cs false (.seg k 1)).x = edgeXp A k := rfl
          exact segsOverlapAtShared_vert_vs _ _ _ (by rw [hxv', hx_s]; rfl)
            (by rw [h_a]; omega) (Or.inl (by rw [hxb, hx_s]; omega))
        rcases h1 with hv1 | ⟨hv1, hx1, _⟩ <;> rcases h2 with hv2 | ⟨hv2, hx2, _⟩
        · have hne_uv : (e₁.u, e₁.v) ≠ (e₂.u, e₂.v) := fun h => hv (Prod.mk.inj h).2
          rcases vertSeg_disjoint_of_ne A cs false k he1 he2 hne_uv hv1 hv2 with h | h <;>
            (have := hv1.1; have := hv1.2.1; have := hv2.1; have := hv2.2.1; omega)
        · exact aux hv1 hx2
        · rw [segsOverlapAtShared_symm]; exact aux hv2 hx1
        · exact absurd (hv1.trans hv2.symm) hv
      · have aux : ∀ {ea eb : RawBipEdge F n A.V A.edges.length cs.length} {xLo xHi},
            ea.u = .seg k 2 → HorizTrackInfo A cs ea k xLo xHi →
            (slotPos A cs true eb.v).y = (edgeY k.val : Int) - 1 →
            segsOverlapAtShared (slotPos A cs false (.seg k 2)) (slotPos A cs true ea.v)
              (slotPos A cs true eb.v) = false := by
          intro ea eb xLo xHi hua hta hyb
          obtain ⟨h1', h4', _, _, hyv', _, hxu', _⟩ := hta
          have hy_s : (slotPos A cs false (.seg k 2)).y = edgeY k.val := rfl
          exact segsOverlapAtShared_horiz_vs _ _ _ (by rw [hyv', hy_s])
            (by rw [hua] at hxu'; rw [hxu']; omega) (Or.inl (by rw [hyb, hy_s]; omega))
        rcases h1 with ht1 | ⟨hv1, _, hy1⟩ <;> rcases h2 with ht2 | ⟨hv2, _, hy2⟩
        · have hne_uv : (e₁.u, e₁.v) ≠ (e₂.u, e₂.v) := fun h => hv (Prod.mk.inj h).2
          rcases horizTrack_disjoint_of_ne A cs k he1 he2 hne_uv ht1 ht2 with h | h <;>
            (have := ht1.1; have := ht1.2.1; have := ht2.1; have := ht2.2.1; omega)
        · exact aux hu0 ht1 hy2
        · rw [segsOverlapAtShared_symm]; exact aux hu2 ht2 hy1
        · exact absurd (hv1.trans hv2.symm) hv
      · have aux : ∀ {ea eb : RawBipEdge F n A.V A.edges.length cs.length},
            VertSegInfo A cs ea true k 12 (slotPos A cs true ea.v).y →
            (slotPos A cs true eb.v).y = 10 →
            segsOverlapAtShared (slotPos A cs false (.seg k 3)) (slotPos A cs true ea.v)
              (slotPos A cs true eb.v) = false := by
          intro ea eb hva hyb
          obtain ⟨h1', h4', h3', _, hxv', hy', _⟩ := hva
          have h_a : (slotPos A cs false (.seg k 3)).y = 12 := rfl
          exact segsOverlapAtShared_vert_vs _ _ _ (by rw [hxv']; rfl)
            (by rw [h_a]; omega) (Or.inr (by rw [h_a]; exact vert_seg_dot_12_10 (by omega) hyb))
        rcases h1 with hv1 | ⟨hv1, _, hy1⟩ <;> rcases h2 with hv2 | ⟨hv2, _, hy2⟩
        · have hne_uv : (e₁.u, e₁.v) ≠ (e₂.u, e₂.v) := fun h => hv (Prod.mk.inj h).2
          rcases vertSeg_disjoint_of_ne A cs true k he1 he2 hne_uv hv1 hv2 with h | h <;>
            (have := hv1.1; have := hv1.2.1; have := hv2.1; have := hv2.2.1; omega)
        · exact aux hv1 hy2
        · rw [segsOverlapAtShared_symm]; exact aux hv2 hy1
        · exact absurd (hv1.trans hv2.symm) hv
  | hex c p =>
      have hu2 : e₂.u = .hex c p := hu.symm.trans hu0
      have hray1 := shared_u_hex_ray A cs c p hg1 hu0
      have hray2 := shared_u_hex_ray A cs c p hg2 hu2
      have h_vert : ∀ {b : Fin 3} {eb : RawBipEdge F n A.V A.edges.length cs.length},
          hexGadgetGraph.adj ⟨(1 : Fin 3).val, by omega⟩ ⟨3 + b.val, by omega⟩ = true →
          (slotPos A cs true eb.v).x = crossX A cs[c.val] →
          (slotPos A cs true eb.v).y ≠ (slotPos A cs false (.hex c 1)).y →
          segsOverlapAtShared (slotPos A cs false (.hex c 1))
            (slotPos A cs true (.hex c b)) (slotPos A cs true eb.v) = false := fun {b _} ha hx hy => by
        have hne1 : b.val ≠ 1 := by rcases (hex_port_local_facts 1 b ha).2.2.1 rfl with h | h <;> omega
        rw [segsOverlapAtShared_symm]
        exact segsOverlapAtShared_vert_vs _ _ _ (by rw [hx, slotPos_hex1_x]) hy
          (Or.inl (slotPos_hex_x_ne_of_ne1 A cs true c hne1))
      have h_horiz : ∀ {b : Fin 3} {eb : RawBipEdge F n A.V A.edges.length cs.length},
          hexGadgetGraph.adj ⟨(0 : Fin 3).val, by omega⟩ ⟨3 + b.val, by omega⟩ = true →
          (slotPos A cs true eb.v).y = crossY A cs[c.val] →
          (slotPos A cs true eb.v).x ≠ (slotPos A cs false (.hex c 0)).x →
          segsOverlapAtShared (slotPos A cs false (.hex c 0))
            (slotPos A cs true (.hex c b)) (slotPos A cs true eb.v) = false := fun {b _} ha hy hx => by
        have hne0 : b.val ≠ 0 := by rcases (hex_port_local_facts 0 b ha).2.2.2.1 rfl with h | h <;> omega
        rw [segsOverlapAtShared_symm]
        exact segsOverlapAtShared_horiz_vs _ _ _ (by rw [hy, slotPos_hex0_y]) hx
          (Or.inl (slotPos_hex_y_ne_of_ne0 A cs true c hne0))
      rcases hray1 with ⟨b1, hv1, ha1⟩ | ⟨rfl, d1, _, _, hv1, hx1, hy1⟩ |
          ⟨rfl, _, _, ht1, hy1, hx1⟩ <;>
      rcases hray2 with ⟨b2, hv2, ha2⟩ | ⟨hp', d2, _, _, hv2, hx2, hy2⟩ |
          ⟨hp', _, _, ht2, hy2, hx2⟩ <;>
      first | cases hp' | skip
      · rw [hv1, hv2]
        exact hexGadget_shared_u_internal A cs c p b1 b2 (fun h => hv (by rw [hv1, hv2, h])) ha1 ha2
      · rw [hv1]; exact h_vert ha1 hx2 hy2
      · rw [hv1]; exact h_horiz ha1 hy2 hx2
      · rw [hv2, segsOverlapAtShared_symm]; exact h_vert ha2 hx1 hy1
      · exfalso
        have hcd1 : d1 = cs[c.val].isDrop :=
          (hex_x_zero_of_eq_portX A cs c 1 false d1 cs[c.val].k (hu0 ▸ hv1.2.2.2.1)).2.2.symm
        have hcd2 : d2 = cs[c.val].isDrop :=
          (hex_x_zero_of_eq_portX A cs c 1 false d2 cs[c.val].k (hu2 ▸ hv2.2.2.2.1)).2.2.symm
        subst hcd1; subst hcd2
        have hne_uv : (e₁.u, e₁.v) ≠ (e₂.u, e₂.v) := fun h => hv (Prod.mk.inj h).2
        have hdis := vertSeg_disjoint_of_ne A cs cs[c.val].isDrop cs[c.val].k he1 he2 hne_uv hv1 hv2
        have hy₁ := hv1.2.2.2.2.2.1; have hy₂ := hv2.2.2.2.2.2.1
        have := hv1.1; have := hv1.2.1; have := hv2.1; have := hv2.2.1
        rw [hu0] at hy₁; rw [hu2] at hy₂
        cases hd' : cs[c.val].isDrop <;> simp only [hd', Bool.false_eq_true, ↓reduceIte] at hy₁ hy₂ <;>
          rcases hdis with h | h <;> omega
      · rw [hv2, segsOverlapAtShared_symm]; exact h_horiz ha2 hy1 hx1
      · exfalso
        have hne_uv : (e₁.u, e₁.v) ≠ (e₂.u, e₂.v) := fun h => hv (Prod.mk.inj h).2
        have hdis := horizTrack_disjoint_of_ne A cs cs[c.val].i he1 he2 hne_uv ht1 ht2
        have hx₁ := ht1.2.2.2.2.2.2.1; have hx₂ := ht2.2.2.2.2.2.2.1
        rw [hu0] at hx₁; rw [hu2] at hx₂
        have := ht1.1; have := ht1.2.1; have := ht2.1; have := ht2.2.1
        rcases hdis with h | h <;> omega

private theorem shared_v_v_ray {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length)) (v₀ : Fin A.V)
    {e : RawBipEdge F n A.V A.edges.length cs.length}
    (hg : RawEdgeGeom A cs e) (hev : e.v = .v v₀) :
    (e.u = .v v₀ ∧ (slotPos A cs false e.u).x + 10 = (slotPos A cs true (.v v₀)).x ∧
      (slotPos A cs false e.u).y = 0) ∨
    (e.u = .back ∧ (slotPos A cs false e.u).x = (slotPos A cs true (.v v₀)).x ∧
      (slotPos A cs false e.u).y = -20) ∨
    (∃ k, e.u = .seg k 0 ∧ (slotPos A cs false e.u).x = edgeXp A k ∧
      (slotPos A cs false e.u).y = 10) := by
  rcases hg with
    ⟨v, _, _, hue, hve⟩ | ⟨hue, hve⟩ | ⟨_, hve⟩ | ⟨_, hve⟩ |
    ⟨_, _, _, _, _, hve⟩ | ⟨k, u, _, hue, hve⟩ | ⟨_, _, hve⟩ |
    ⟨d', _, yLo', yHi', hvs⟩ | ⟨_, _, hve⟩ | ⟨k', _, _, htr⟩ |
    ⟨_, _, hve⟩ | ⟨_, _, hve⟩ | ⟨_, _, _, _, hve⟩
  · rw [hev] at hve; left; refine ⟨by rw [← hve] at hue; exact hue, ?_, by rw [hue]; rfl⟩
    rw [hue, ← SideSlot.v.inj hve, slotPos_vf, slotPos_vt]
  · rw [hev] at hve; right; left
    have hv0_eq : v₀.val = A.V - 1 := congrArg Fin.val (SideSlot.v.inj hve)
    exact ⟨hue, by rw [hue, slotPos_back_fx, slotPos_vt, hv0_eq], by rw [hue]; rfl⟩
  · rw [hev] at hve; cases hve
  · rw [hev] at hve; cases hve
  · rw [hev] at hve; cases hve
  · rw [hev] at hve; right; right; exact ⟨k, hue, by rw [hue]; rfl, by rw [hue]; rfl⟩
  · rw [hev] at hve; cases hve
  · exfalso; have h1 := hvs.1; have h4 := hvs.2.1; have hy := hvs.2.2.2.2.2.1
    rw [hev] at hy; have hvy : (slotPos A cs true (.v v₀)).y = 0 := rfl
    cases d' <;> simp only [Bool.false_eq_true, ↓reduceIte, hvy] at hy <;> omega
  · rw [hev] at hve; cases hve
  · exfalso; have hyv := htr.2.2.2.2.1; rw [hev] at hyv
    have : 40 ≤ (edgeY k'.val : Int) := by dsimp only [edgeY]; omega
    change (0 : Int) = edgeY k'.val at hyv; omega
  · rw [hev] at hve; cases hve
  · rw [hev] at hve; cases hve
  · rw [hev] at hve; cases hve

private theorem shared_v_back_ray {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    {e : RawBipEdge F n A.V A.edges.length cs.length}
    (hg : RawEdgeGeom A cs e) (hev : e.v = .back) :
    (e.u = .back) ∨ (e.u = .v ⟨0, by have := A.hV; omega⟩) := by
  rcases hg with
    ⟨_, _, _, _, hve⟩ | ⟨_, hve⟩ | ⟨hue, _⟩ | ⟨hue, _⟩ |
    ⟨_, _, _, _, _, hve⟩ | ⟨_, _, _, _, hve⟩ | ⟨_, _, hve⟩ |
    ⟨d', _, yLo', yHi', hvs⟩ | ⟨_, _, hve⟩ | ⟨k', _, _, htr⟩ |
    ⟨_, _, hve⟩ | ⟨_, _, hve⟩ | ⟨_, _, _, _, hve⟩
  · rw [hev] at hve; cases hve
  · rw [hev] at hve; cases hve
  · left; exact hue
  · right; exact hue
  · rw [hev] at hve; cases hve
  · rw [hev] at hve; cases hve
  · rw [hev] at hve; cases hve
  · exfalso; have h1 := hvs.1; have h4 := hvs.2.1; have hy := hvs.2.2.2.2.2.1
    rw [hev] at hy; have hby : (slotPos A cs true .back).y = -20 := rfl
    cases d' <;> simp only [Bool.false_eq_true, ↓reduceIte, hby] at hy <;> omega
  · rw [hev] at hve; cases hve
  · exfalso; have hyv := htr.2.2.2.2.1; rw [hev] at hyv
    have : 40 ≤ (edgeY k'.val : Int) := by dsimp only [edgeY]; omega
    change (-20 : Int) = edgeY k'.val at hyv; omega
  · rw [hev] at hve; cases hve
  · rw [hev] at hve; cases hve
  · rw [hev] at hve; cases hve

private theorem shared_v_seg_ray {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    (k : Fin A.edges.length) (s : Fin 4)
    {e : RawBipEdge F n A.V A.edges.length cs.length}
    (hg : RawEdgeGeom A cs e) (hev : e.v = .seg k s) :
    (s = 0 ∧
      ((VertSegInfo A cs e false k 12 (slotPos A cs false e.u).y) ∨
       (e.u = .seg k 0 ∧ (slotPos A cs false e.u).x = edgeXp A k ∧
        (slotPos A cs false e.u).y = 10))) ∨
    (s = 1 ∧
      ((HorizTrackInfo A cs e k ((edgeXp A k : Int) + 2) (slotPos A cs false e.u).x) ∨
       (e.u = .seg k 1 ∧ (slotPos A cs false e.u).x = edgeXp A k ∧
        (slotPos A cs false e.u).y = (edgeY k.val : Int) - 1))) ∨
    (s = 2 ∧
      ((VertSegInfo A cs e true k (slotPos A cs false e.u).y ((edgeY k.val : Int) - 1)) ∨
       (e.u = .seg k 2 ∧ (slotPos A cs false e.u).x = (edgeXq A k : Int) - 2 ∧
        (slotPos A cs false e.u).y = edgeY k.val))) ∨
    (s = 3 ∧
      ((e.u = .v ⟨A.edges[k.val].v, (A.wf _ (List.getElem_mem k.isLt)).2⟩ ∧
        (slotPos A cs false e.u).y = 0) ∨
       (e.u = .seg k 3 ∧ (slotPos A cs false e.u).x = edgeXq A k ∧
        (slotPos A cs false e.u).y = 12))) := by
  have hY40 : 40 ≤ (edgeY k.val : Int) := by dsimp only [edgeY]; omega
  rcases hg with
    ⟨_, _, _, _, hve⟩ | ⟨_, hve⟩ | ⟨_, hve⟩ | ⟨_, hve⟩ |
    ⟨_, _, _, _, _, hve⟩ | ⟨_, _, _, _, hve⟩ | ⟨k', hue, hve⟩ |
    ⟨d', k', yLo', yHi', hvs⟩ | ⟨k', hue, hve⟩ | ⟨k', xLo', xHi', htr⟩ |
    ⟨k', hue, hve⟩ | ⟨k', hue, hve⟩ | ⟨k', v', hkv', hue, hve⟩
  · rw [hev] at hve; cases hve
  · rw [hev] at hve; cases hve
  · rw [hev] at hve; cases hve
  · rw [hev] at hve; cases hve
  · rw [hev] at hve; cases hve
  · rw [hev] at hve; cases hve
  · rw [hev] at hve; obtain ⟨rfl, hs0⟩ := SideSlot.seg.inj hve
    left; refine ⟨hs0, Or.inr ⟨hue, by rw [hue]; rfl, by rw [hue]; rfl⟩⟩
  · obtain ⟨h1, h4, h3', hxu', hxv', hy', hsk', hLo', hHi', hC'⟩ := hvs
    have hx_eq : (slotPos A cs true (.seg k s)).x = portX A d' k' := by rw [← hev]; exact hxv'
    obtain ⟨hd', hk'⟩ := Prod.mk.inj (seg_port_eq_of_x_eq A cs true k s d' k' hx_eq)
    subst hk'
    rcases d' with _ | _
    · simp only [Bool.false_eq_true, ↓reduceIte] at hy' hLo' hHi' hsk' hC'
      have h5 := hy'.1; rw [hev] at h5
      rcases s with ⟨_ | _ | _ | _ | sv, hs⟩
      · change (12 : Int) = yLo' at h5
        have hlo : yLo' = 12 := h5.symm
        have he_seg : (⟨0, hs⟩ : Fin 4) = 0 := rfl
        have hhi : (slotPos A cs false e.u).y = yHi' := hy'.2
        left; refine ⟨he_seg, Or.inl ?_⟩
        have hvs' : VertSegInfo A cs e false k yLo' yHi' :=
          ⟨h1, h4, h3', hxu', hxv', hy', hsk', hLo', hHi', hC'⟩
        rwa [hlo, ← hhi] at hvs'
      · change (edgeY k.val : Int) = yLo' at h5; omega
      · cases hd'
      · cases hd'
      · omega
    · simp only [↓reduceIte] at hy' hLo' hHi' hsk' hC'
      have h5 := hy'.2; rw [hev] at h5
      rcases s with ⟨_ | _ | _ | _ | sv, hs⟩
      · cases hd'
      · cases hd'
      · change (edgeY k.val : Int) - 1 = yHi' at h5
        have hhi : yHi' = (edgeY k.val : Int) - 1 := h5.symm
        have he_seg : (⟨2, hs⟩ : Fin 4) = 2 := rfl
        have hlo : (slotPos A cs false e.u).y = yLo' := hy'.1
        right; right; left; refine ⟨he_seg, Or.inl ?_⟩
        have hvs' : VertSegInfo A cs e true k yLo' yHi' :=
          ⟨h1, h4, h3', hxu', hxv', hy', hsk', hLo', hHi', hC'⟩
        rwa [← hlo, hhi] at hvs'
      · change (10 : Int) = yHi' at h5; omega
      · omega
  · rw [hev] at hve; obtain ⟨rfl, hs1⟩ := SideSlot.seg.inj hve
    right; left; refine ⟨hs1, Or.inr ⟨hue, by rw [hue]; rfl, by rw [hue]; rfl⟩⟩
  · obtain ⟨hx1, hx2, hx3, hyu', hyv', hxv', hxu', hsk', hLo', hHi', hC'⟩ := htr
    have hy_eq : (slotPos A cs true (.seg k s)).y = edgeY k'.val := by rw [← hev]; exact hyv'
    have hY40' : 40 ≤ (edgeY k'.val : Int) := by dsimp only [edgeY]; omega
    rcases s with ⟨_ | _ | _ | _ | sv, hs⟩
    · change (12 : Int) = edgeY k'.val at hy_eq; omega
    · change (edgeY k.val : Int) = edgeY k'.val at hy_eq
      have hkx : k' = k := Fin.ext (by dsimp only [edgeY] at hy_eq; omega)
      subst hkx
      have hx5 := hxv'; rw [hev] at hx5
      change (edgeXp A k' : Int) + 2 = xLo' at hx5
      have hxlo : xLo' = (edgeXp A k' : Int) + 2 := hx5.symm
      have hxhi : (slotPos A cs false e.u).x = xHi' := hxu'
      right; left; refine ⟨rfl, Or.inl ?_⟩
      have htr' : HorizTrackInfo A cs e k' xLo' xHi' :=
        ⟨hx1, hx2, hx3, hyu', hyv', hxv', hxu', hsk', hLo', hHi', hC'⟩
      rwa [hxlo, ← hxhi] at htr'
    · change (edgeY k.val : Int) - 1 = edgeY k'.val at hy_eq
      exfalso
      by_cases hk : k = k'
      · subst hk; omega
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with h | h
        · have := edgeY_lt_add_20 k k' h; omega
        · have := edgeY_lt_add_20 k' k h; omega
    · change (10 : Int) = edgeY k'.val at hy_eq; omega
    · omega
  · rw [hev] at hve; obtain ⟨rfl, hs2⟩ := SideSlot.seg.inj hve
    right; right; left; refine ⟨hs2, Or.inr ⟨hue, by rw [hue]; rfl, by rw [hue]; rfl⟩⟩
  · rw [hev] at hve; obtain ⟨rfl, hs3⟩ := SideSlot.seg.inj hve
    right; right; right; refine ⟨hs3, Or.inr ⟨hue, by rw [hue]; rfl, by rw [hue]; rfl⟩⟩
  · rw [hev] at hve; obtain ⟨rfl, hs3⟩ := SideSlot.seg.inj hve
    right; right; right; refine ⟨hs3, Or.inl ⟨by
      rw [hue]; congr 1; exact Fin.ext hkv', by rw [hue]; rfl⟩⟩

private theorem shared_v_hex_ray {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    (c : Fin cs.length) (p : Fin 3)
    {e : RawBipEdge F n A.V A.edges.length cs.length}
    (hg : RawEdgeGeom A cs e) (hev : e.v = .hex c p) :
    (∃ a : Fin 3, e.u = .hex c a ∧
      hexGadgetGraph.adj ⟨a.val, by omega⟩ ⟨3 + p.val, by omega⟩ = true) ∨
    (p = 1 ∧ (∃ d yLo yHi, VertSegInfo A cs e d cs[c.val].k yLo yHi ∧
      (slotPos A cs false e.u).x = crossX A cs[c.val] ∧
      (slotPos A cs false e.u).y ≠ (slotPos A cs true (.hex c 1)).y)) ∨
    (p = 0 ∧ (∃ xLo xHi, HorizTrackInfo A cs e cs[c.val].i xLo xHi ∧
      (slotPos A cs false e.u).y = crossY A cs[c.val] ∧
      (slotPos A cs false e.u).x ≠ (slotPos A cs true (.hex c 0)).x)) := by
  rcases hg with
    ⟨_, _, _, _, hve⟩ | ⟨_, hve⟩ | ⟨_, hve⟩ | ⟨_, hve⟩ |
    ⟨c', a', b', hadj, hue, hve⟩ | ⟨_, _, _, _, hve⟩ | ⟨_, _, hve⟩ |
    ⟨d', k', yLo', yHi', hvs⟩ | ⟨_, _, hve⟩ | ⟨k', xLo', xHi', htr⟩ |
    ⟨_, _, hve⟩ | ⟨_, _, hve⟩ | ⟨_, _, _, _, hve⟩
  · rw [hev] at hve; cases hve
  · rw [hev] at hve; cases hve
  · rw [hev] at hve; cases hve
  · rw [hev] at hve; cases hve
  · rw [hev] at hve; obtain ⟨rfl, rfl⟩ := SideSlot.hex.inj hve; left; exact ⟨a', hue, hadj⟩
  · rw [hev] at hve; cases hve
  · rw [hev] at hve; cases hve
  · have hx_eq := hvs.2.2.2.2.1; rw [hev] at hx_eq
    obtain ⟨hp1, hck, hcd⟩ := hex_x_zero_of_eq_portX A cs c p true d' k' hx_eq
    rw [← hck, ← hcd] at hvs
    have h4' := hvs.2.1
    have hy' := hvs.2.2.2.2.2.1; rw [hev] at hy'
    have hp_eq : p = 1 := Fin.ext hp1; subst hp_eq
    right; left; refine ⟨rfl, _, _, _, hvs, ?_, ?_⟩
    · rw [hvs.2.2.2.1]; rfl
    · cases hdrop : cs[c.val].isDrop <;> simp only [hdrop, Bool.false_eq_true, ↓reduceIte] at hy' <;> omega
  · rw [hev] at hve; cases hve
  · have hy_eq := htr.2.2.2.2.1; rw [hev] at hy_eq
    obtain ⟨hp0, hci⟩ := hex_y_zero_of_eq_edgeY A cs c p true k' hy_eq
    rw [← hci] at htr
    have h2' := htr.2.1
    have hxu' := htr.2.2.2.2.2.2.1
    have hxv' := htr.2.2.2.2.2.1; rw [hev] at hxv'
    have hp_eq : p = 0 := Fin.ext hp0; subst hp_eq
    right; right; refine ⟨rfl, _, _, htr, ?_, ?_⟩
    · rw [htr.2.2.2.1]; rfl
    · omega
  · rw [hev] at hve; cases hve
  · rw [hev] at hve; cases hve
  · rw [hev] at hve; cases hve

private theorem abpRaw_shared_v_no_overlap {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)} (hcs : cs = normCrossings A)
    {e₁ e₂ : RawBipEdge F n A.V A.edges.length cs.length}
    (he1 : e₁ ∈ abpRawEdges A cs) (he2 : e₂ ∈ abpRawEdges A cs)
    (hv : e₁.v = e₂.v) (hu : e₁.u ≠ e₂.u) :
    segsOverlapAtShared (slotPos A cs true e₁.v) (slotPos A cs false e₁.u)
      (slotPos A cs false e₂.u) = false := by
  have hg1 := rawEdgeGeom_of_mem A hcs he1
  have hg2 := rawEdgeGeom_of_mem A hcs he2
  have hS : 60 ≤ vertStride A.edges.length := by dsimp only [vertStride]; omega
  have hV := A.hV
  cases hv0 : e₁.v with
  | v v₀ =>
      have hv2 : e₂.v = .v v₀ := hv.symm.trans hv0
      have hy0 : (slotPos A cs true (.v v₀)).y = 0 := rfl
      have hx0 : (slotPos A cs true (.v v₀)).x = (v₀.val : Int) * vertStride A.edges.length + 10 := rfl
      have h_loop_back : ∀ {ea eb : RawBipEdge F n A.V A.edges.length cs.length}
          (_ : (slotPos A cs false ea.u).x + 10 = (slotPos A cs true (.v v₀)).x)
          (_ : (slotPos A cs false ea.u).y = 0) (_ : (slotPos A cs false eb.u).y = -20),
          segsOverlapAtShared (slotPos A cs true (.v v₀)) (slotPos A cs false ea.u)
            (slotPos A cs false eb.u) = false := fun hx1 hy1 hy2 =>
        segsOverlapAtShared_horiz_vs _ _ _ (by rw [hy1, hy0]) (by omega)
          (Or.inl (by rw [hy2, hy0]; exact neg20_ne_zero))
      have h_loop_fan : ∀ {ea eb : RawBipEdge F n A.V A.edges.length cs.length}
          (_ : (slotPos A cs false ea.u).x + 10 = (slotPos A cs true (.v v₀)).x)
          (_ : (slotPos A cs false ea.u).y = 0) (_ : (slotPos A cs false eb.u).y = 10),
          segsOverlapAtShared (slotPos A cs true (.v v₀)) (slotPos A cs false ea.u)
            (slotPos A cs false eb.u) = false := fun hx1 hy1 hy2 =>
        segsOverlapAtShared_horiz_vs _ _ _ (by rw [hy1, hy0]) (by omega)
          (Or.inl (by rw [hy2, hy0]; exact ten_ne_zero))
      have h_back_fan : ∀ {ea eb : RawBipEdge F n A.V A.edges.length cs.length}
          (_ : (slotPos A cs false ea.u).x = (slotPos A cs true (.v v₀)).x)
          (_ : (slotPos A cs false ea.u).y = -20) (_ : (slotPos A cs false eb.u).y = 10),
          segsOverlapAtShared (slotPos A cs true (.v v₀)) (slotPos A cs false ea.u)
            (slotPos A cs false eb.u) = false := fun hx1 hy1 hy2 =>
        segsOverlapAtShared_vert_vs _ _ _ (by rw [hx1]) (by rw [hy1, hy0]; exact neg20_ne_zero)
          (Or.inr (by rw [hy1, hy2, hy0]; exact neg20_mul_ten_le))
      rcases shared_v_v_ray A cs v₀ hg1 hv0 with ⟨hu1, hx1, hy1⟩ | ⟨hu1, hx1, hy1⟩ | ⟨k1, hu1, hx1, hy1⟩ <;>
      rcases shared_v_v_ray A cs v₀ hg2 hv2 with ⟨hu2, hx2, hy2⟩ | ⟨hu2, hx2, hy2⟩ | ⟨k2, hu2, hx2, hy2⟩
      · exact absurd (hu1.trans hu2.symm) hu
      · exact h_loop_back hx1 hy1 hy2
      · exact h_loop_fan hx1 hy1 hy2
      · rw [segsOverlapAtShared_symm]; exact h_loop_back hx2 hy2 hy1
      · exact absurd (hu1.trans hu2.symm) hu
      · exact h_back_fan hx1 hy1 hy2
      · rw [segsOverlapAtShared_symm]; exact h_loop_fan hx2 hy2 hy1
      · rw [segsOverlapAtShared_symm]; exact h_back_fan hx2 hy2 hy1
      · have hne_k : k1 ≠ k2 := fun h => hu (by rw [hu1, hu2, h])
        have hsep := portX_sep A false false k1 k2 (fun hp => hne_k (Prod.mk.inj hp).2)
        simp only [portX, Bool.false_eq_true, ↓reduceIte] at hsep
        refine segsOverlapAtShared_of_orient_ne _ _ _ (fun h => by
          dsimp only [orient2] at h; rw [hy1, hy2, hx1, hx2, hy0, hx0] at h; omega)
  | back =>
      have hv2 : e₂.v = .back := hv.symm.trans hv0
      have hV1 := one_le_V_sub_one_mul_stride A
      have h0x : (slotPos A cs false (.v ⟨0, by omega⟩)).x = 0 := by
        rw [slotPos_vf]; simp only [Nat.cast_zero, zero_mul]
      have h0y : (slotPos A cs false (.v ⟨0, by omega⟩)).y = 0 := rfl
      have hbfy : (slotPos A cs false .back).y = -20 := rfl
      have hbty : (slotPos A cs true .back).y = -20 := rfl
      have hbx := slotPos_back_fx A cs
      have hbtx := slotPos_back_tx A cs
      rcases shared_v_back_ray A cs hg1 hv0 with hu1 | hu1 <;>
      rcases shared_v_back_ray A cs hg2 hv2 with hu2 | hu2
      · exact absurd (hu1.trans hu2.symm) hu
      · rw [hu1, hu2]; exact segsOverlapAtShared_horiz_vs _ _ _
          (by rw [hbfy, hbty]) (by rw [hbx, hbtx]; omega) (Or.inl (by rw [h0y, hbty]; decide))
      · rw [hu1, hu2]; exact segsOverlapAtShared_vert_vs _ _ _
          (by rw [h0x, hbtx]) (by rw [h0y, hbty]; decide) (Or.inl (by rw [hbx, hbtx]; omega))
      · exact absurd (hu1.trans hu2.symm) hu
  | seg k s =>
      have hv2 : e₂.v = .seg k s := hv.symm.trans hv0
      have hray1 := shared_v_seg_ray A cs k s hg1 hv0
      have hray2 := shared_v_seg_ray A cs k s hg2 hv2
      rcases hray1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
      rcases hray2 with ⟨hs', h2⟩ | ⟨hs', h2⟩ | ⟨hs', h2⟩ | ⟨hs', h2⟩ <;>
      cases hs'
      · have aux : ∀ {ea eb : RawBipEdge F n A.V A.edges.length cs.length},
            VertSegInfo A cs ea false k 12 (slotPos A cs false ea.u).y →
            (slotPos A cs false eb.u).y = 10 →
            segsOverlapAtShared (slotPos A cs true (.seg k 0)) (slotPos A cs false ea.u)
              (slotPos A cs false eb.u) = false := by
          intro ea eb hva hyb
          obtain ⟨h1', h4', h3', hxu', _, hy', _⟩ := hva
          have h_a : (slotPos A cs true (.seg k 0)).y = 12 := rfl
          exact segsOverlapAtShared_vert_vs _ _ _ (by rw [hxu']; rfl)
            (by rw [h_a]; omega) (Or.inr (by rw [h_a]; exact vert_seg_dot_12_10 (by omega) hyb))
        rcases h1 with hv1 | ⟨hu1, _, hy1⟩ <;> rcases h2 with hv2 | ⟨hu2, _, hy2⟩
        · have hne_uv : (e₁.u, e₁.v) ≠ (e₂.u, e₂.v) := fun h => hu (Prod.mk.inj h).1
          rcases vertSeg_disjoint_of_ne A cs false k he1 he2 hne_uv hv1 hv2 with h | h <;>
            (have := hv1.1; have := hv1.2.1; have := hv2.1; have := hv2.2.1; omega)
        · exact aux hv1 hy2
        · rw [segsOverlapAtShared_symm]; exact aux hv2 hy1
        · exact absurd (hu1.trans hu2.symm) hu
      · have aux : ∀ {ea eb : RawBipEdge F n A.V A.edges.length cs.length} {xLo xHi},
            ea.v = .seg k 1 → HorizTrackInfo A cs ea k xLo xHi →
            (slotPos A cs false eb.u).y = (edgeY k.val : Int) - 1 →
            segsOverlapAtShared (slotPos A cs true (.seg k 1)) (slotPos A cs false ea.u)
              (slotPos A cs false eb.u) = false := by
          intro ea eb xLo xHi hva hta hyb
          obtain ⟨h1', h4', _, hyu', _, hxv', _, _⟩ := hta
          have h_a : (slotPos A cs true (.seg k 1)).x = (edgeXp A k : Int) + 2 := rfl
          have hy_s : (slotPos A cs true (.seg k 1)).y = edgeY k.val := rfl
          exact segsOverlapAtShared_horiz_vs _ _ _ (by rw [hyu', hy_s])
            (by rw [h_a]; omega) (Or.inl (by rw [hyb, hy_s]; omega))
        rcases h1 with ht1 | ⟨hu1, _, hy1⟩ <;> rcases h2 with ht2 | ⟨hu2, _, hy2⟩
        · have hne_uv : (e₁.u, e₁.v) ≠ (e₂.u, e₂.v) := fun h => hu (Prod.mk.inj h).1
          rcases horizTrack_disjoint_of_ne A cs k he1 he2 hne_uv ht1 ht2 with h | h <;>
            (have := ht1.1; have := ht1.2.1; have := ht2.1; have := ht2.2.1; omega)
        · exact aux hv0 ht1 hy2
        · rw [segsOverlapAtShared_symm]; exact aux hv2 ht2 hy1
        · exact absurd (hu1.trans hu2.symm) hu
      · have aux : ∀ {ea eb : RawBipEdge F n A.V A.edges.length cs.length},
            VertSegInfo A cs ea true k (slotPos A cs false ea.u).y ((edgeY k.val : Int) - 1) →
            (slotPos A cs false eb.u).x = (edgeXq A k : Int) - 2 →
            segsOverlapAtShared (slotPos A cs true (.seg k 2)) (slotPos A cs false ea.u)
              (slotPos A cs false eb.u) = false := by
          intro ea eb hva hxb
          obtain ⟨h1', h4', h3', hxu', _, hy', _⟩ := hva
          have h_a : (slotPos A cs true (.seg k 2)).y = (edgeY k.val : Int) - 1 := rfl
          have hx_s : (slotPos A cs true (.seg k 2)).x = edgeXq A k := rfl
          exact segsOverlapAtShared_vert_vs _ _ _ (by rw [hxu', hx_s]; rfl)
            (by rw [h_a]; omega) (Or.inl (by rw [hxb, hx_s]; omega))
        rcases h1 with hv1 | ⟨hu1, hx1, _⟩ <;> rcases h2 with hv2 | ⟨hu2, hx2, _⟩
        · have hne_uv : (e₁.u, e₁.v) ≠ (e₂.u, e₂.v) := fun h => hu (Prod.mk.inj h).1
          rcases vertSeg_disjoint_of_ne A cs true k he1 he2 hne_uv hv1 hv2 with h | h <;>
            (have := hv1.1; have := hv1.2.1; have := hv2.1; have := hv2.2.1; omega)
        · exact aux hv1 hx2
        · rw [segsOverlapAtShared_symm]; exact aux hv2 hx1
        · exact absurd (hu1.trans hu2.symm) hu
      · have hfb := fanIn_x_bounds A k
        have hax : (slotPos A cs true (.seg k 3)).x = edgeXq A k := rfl
        have hay : (slotPos A cs true (.seg k 3)).y = 10 := rfl
        have aux : ∀ {ea eb : RawBipEdge F n A.V A.edges.length cs.length},
            ea.u = .v ⟨A.edges[k.val].v, by have hw := A.wf _ (List.getElem_mem k.isLt); omega⟩ →
            (slotPos A cs false eb.u).x = edgeXq A k → (slotPos A cs false eb.u).y = 12 →
            segsOverlapAtShared (slotPos A cs true (.seg k 3)) (slotPos A cs false ea.u)
              (slotPos A cs false eb.u) = false := fun {ea eb} hua hxb hyb => by
          rw [segsOverlapAtShared_symm]
          exact segsOverlapAtShared_vert_vs _ _ _ (by rw [hxb, hax])
            (by rw [hyb, hay]; exact twelve_ne_ten)
            (Or.inl (by
              have : (slotPos A cs false ea.u).x =
                  (A.edges[k.val].v : Int) * vertStride A.edges.length := by
                rw [hua, slotPos_vf]
              rw [this, hax]; omega))
        rcases h1 with ⟨hu1, _⟩ | ⟨hu1, hx1, hy1⟩ <;> rcases h2 with ⟨hu2, _⟩ | ⟨hu2, hx2, hy2⟩
        · exact absurd (hu1.trans hu2.symm) hu
        · exact aux hu1 hx2 hy2
        · rw [segsOverlapAtShared_symm]; exact aux hu2 hx1 hy1
        · exact absurd (hu1.trans hu2.symm) hu
  | hex c p =>
      have hv2 : e₂.v = .hex c p := hv.symm.trans hv0
      have hray1 := shared_v_hex_ray A cs c p hg1 hv0
      have hray2 := shared_v_hex_ray A cs c p hg2 hv2
      have h_vert : ∀ {a : Fin 3} {eb : RawBipEdge F n A.V A.edges.length cs.length},
          hexGadgetGraph.adj ⟨a.val, by omega⟩ ⟨3 + (1 : Fin 3).val, by omega⟩ = true →
          (slotPos A cs false eb.u).x = crossX A cs[c.val] →
          (slotPos A cs false eb.u).y ≠ (slotPos A cs true (.hex c 1)).y →
          segsOverlapAtShared (slotPos A cs true (.hex c 1))
            (slotPos A cs false (.hex c a)) (slotPos A cs false eb.u) = false := fun {a _} ha hx hy => by
        have hne1 : a.val ≠ 1 := by rcases (hex_port_local_facts a 1 ha).2.2.2.2.1 rfl with h | h <;> omega
        rw [segsOverlapAtShared_symm]
        exact segsOverlapAtShared_vert_vs _ _ _ (by rw [hx, slotPos_hex1_x]) hy
          (Or.inl (slotPos_hex_x_ne_of_ne1 A cs false c hne1))
      have h_horiz : ∀ {a : Fin 3} {eb : RawBipEdge F n A.V A.edges.length cs.length},
          hexGadgetGraph.adj ⟨a.val, by omega⟩ ⟨3 + (0 : Fin 3).val, by omega⟩ = true →
          (slotPos A cs false eb.u).y = crossY A cs[c.val] →
          (slotPos A cs false eb.u).x ≠ (slotPos A cs true (.hex c 0)).x →
          segsOverlapAtShared (slotPos A cs true (.hex c 0))
            (slotPos A cs false (.hex c a)) (slotPos A cs false eb.u) = false := fun {a _} ha hy hx => by
        have hne0 : a.val ≠ 0 := by rcases (hex_port_local_facts a 0 ha).2.2.2.2.2 rfl with h | h <;> omega
        rw [segsOverlapAtShared_symm]
        exact segsOverlapAtShared_horiz_vs _ _ _ (by rw [hy, slotPos_hex0_y]) hx
          (Or.inl (slotPos_hex_y_ne_of_ne0 A cs false c hne0))
      rcases hray1 with ⟨a1, hu1, ha1⟩ | ⟨rfl, d1, _, _, hvi1, hx1, hy1⟩ |
          ⟨rfl, _, _, ht1, hy1, hx1⟩ <;>
      rcases hray2 with ⟨a2, hu2, ha2⟩ | ⟨hp', d2, _, _, hvi2, hx2, hy2⟩ |
          ⟨hp', _, _, ht2, hy2, hx2⟩ <;>
      first | cases hp' | skip
      · rw [hu1, hu2]
        exact hexGadget_shared_v_internal A cs c p a1 a2 (fun h => hu (by rw [hu1, hu2, h])) ha1 ha2
      · rw [hu1]; exact h_vert ha1 hx2 hy2
      · rw [hu1]; exact h_horiz ha1 hy2 hx2
      · rw [hu2, segsOverlapAtShared_symm]; exact h_vert ha2 hx1 hy1
      · exfalso
        have hcd1 : d1 = cs[c.val].isDrop :=
          (hex_x_zero_of_eq_portX A cs c 1 true d1 cs[c.val].k (hv0 ▸ hvi1.2.2.2.2.1)).2.2.symm
        have hcd2 : d2 = cs[c.val].isDrop :=
          (hex_x_zero_of_eq_portX A cs c 1 true d2 cs[c.val].k (hv2 ▸ hvi2.2.2.2.2.1)).2.2.symm
        subst hcd1; subst hcd2
        have hne_uv : (e₁.u, e₁.v) ≠ (e₂.u, e₂.v) := fun h => hu (Prod.mk.inj h).1
        have hdis := vertSeg_disjoint_of_ne A cs cs[c.val].isDrop cs[c.val].k he1 he2 hne_uv hvi1 hvi2
        have hy₁ := hvi1.2.2.2.2.2.1; have hy₂ := hvi2.2.2.2.2.2.1
        have := hvi1.1; have := hvi1.2.1; have := hvi2.1; have := hvi2.2.1
        rw [hv0] at hy₁; rw [hv2] at hy₂
        cases hd' : cs[c.val].isDrop <;> simp only [hd', Bool.false_eq_true, ↓reduceIte] at hy₁ hy₂ <;>
          rcases hdis with h | h <;> omega
      · rw [hu2, segsOverlapAtShared_symm]; exact h_horiz ha2 hy1 hx1
      · exfalso
        have hne_uv : (e₁.u, e₁.v) ≠ (e₂.u, e₂.v) := fun h => hu (Prod.mk.inj h).1
        have hdis := horizTrack_disjoint_of_ne A cs cs[c.val].i he1 he2 hne_uv ht1 ht2
        have hx₁ := ht1.2.2.2.2.2.1; have hx₂ := ht2.2.2.2.2.2.1
        rw [hv0] at hx₁; rw [hv2] at hx₂
        have := ht1.1; have := ht1.2.1; have := ht2.1; have := ht2.2.1
        rcases hdis with h | h <;> omega

/-! ## Section 4: Disjoint-Endpoint Separation & Planar Drawing Theorem -/

private inductive Band0 {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    (e : RawBipEdge F n A.V A.edges.length cs.length) : Prop
  | vloop (v : Fin A.V) (hv1 : 1 ≤ v.val) (hv2 : v.val ≤ A.V - 2) (he : e.u = .v v ∧ e.v = .v v)
  | back0 (he : e.u = .back ∧ e.v = .v ⟨A.V - 1, by have := A.hV; omega⟩)
  | back1 (he : e.u = .back ∧ e.v = .back)
  | back2 (he : e.u = .v ⟨0, by have := A.hV; omega⟩ ∧ e.v = .back)

private inductive Band1 {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    (e : RawBipEdge F n A.V A.edges.length cs.length) : Prop
  | fanOut (k : Fin A.edges.length) (u : Fin A.V) (hu : u.val = A.edges[k.val].u)
      (he : e.u = .seg k 0 ∧ e.v = .v u)
  | fanIn (k : Fin A.edges.length) (v : Fin A.V) (hv : v.val = A.edges[k.val].v)
      (he : e.u = .v v ∧ e.v = .seg k 3)

private inductive Band2 {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    (e : RawBipEdge F n A.V A.edges.length cs.length) : Prop
  | seg0Self (k : Fin A.edges.length) (he : e.u = .seg k 0 ∧ e.v = .seg k 0)
  | seg3Self (k : Fin A.edges.length) (he : e.u = .seg k 3 ∧ e.v = .seg k 3)

private inductive Band4 {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length))
    (e : RawBipEdge F n A.V A.edges.length cs.length) : Prop
  | hex (c : Fin cs.length) (a b : Fin 3)
      (hhex : hexGadgetGraph.adj ⟨a.val, by omega⟩ ⟨3 + b.val, by omega⟩ = true)
      (he : e.u = .hex c a ∧ e.v = .hex c b)
  | seg1Self (k : Fin A.edges.length) (he : e.u = .seg k 1 ∧ e.v = .seg k 1)
  | horizTrack (k : Fin A.edges.length) (xLo xHi : Int) (htr : HorizTrackInfo A cs e k xLo xHi)
  | seg2Self (k : Fin A.edges.length) (he : e.u = .seg k 2 ∧ e.v = .seg k 2)

private theorem rawEdgeGeom_bands {F : Type} [CommRing F] {n : Nat}
    {A : NormABP F n} {cs : List (CrossDesc A.edges.length)}
    {e : RawBipEdge F n A.V A.edges.length cs.length} (g : RawEdgeGeom A cs e) :
    Band0 A cs e ∨ Band1 A cs e ∨ Band2 A cs e ∨
    (∃ d k yLo yHi, VertSegInfo A cs e d k yLo yHi) ∨ Band4 A cs e := by
  cases g with
  | vloop v h1 h2 he => exact Or.inl (.vloop v h1 h2 he)
  | back0 he => exact Or.inl (.back0 he)
  | back1 he => exact Or.inl (.back1 he)
  | back2 he => exact Or.inl (.back2 he)
  | fanOut k u hu he => exact Or.inr (Or.inl (.fanOut k u hu he))
  | fanIn k v hv he => exact Or.inr (Or.inl (.fanIn k v hv he))
  | seg0Self k he => exact Or.inr (Or.inr (Or.inl (.seg0Self k he)))
  | seg3Self k he => exact Or.inr (Or.inr (Or.inl (.seg3Self k he)))
  | vertSeg d k yLo yHi hvs => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, k, yLo, yHi, hvs⟩)))
  | hex c a b hhex he => exact Or.inr (Or.inr (Or.inr (Or.inr (.hex c a b hhex he))))
  | seg1Self k he => exact Or.inr (Or.inr (Or.inr (Or.inr (.seg1Self k he))))
  | horizTrack k xLo xHi htr => exact Or.inr (Or.inr (Or.inr (Or.inr (.horizTrack k xLo xHi htr))))
  | seg2Self k he => exact Or.inr (Or.inr (Or.inr (Or.inr (.seg2Self k he))))

private theorem band0_y_le {F : Type} [CommRing F] {n : Nat}
    {A : NormABP F n} {cs : List (CrossDesc A.edges.length)}
    {e : RawBipEdge F n A.V A.edges.length cs.length} (b : Band0 A cs e) :
    (slotPos A cs false e.u).y ≤ 0 ∧ (slotPos A cs true e.v).y ≤ 0 := by
  have hneg : (-20 : Int) ≤ 0 := by decide
  cases b with
  | vloop _ _ _ h => rw [h.1, h.2]; exact ⟨Int.le_refl 0, Int.le_refl 0⟩
  | back0 h => rw [h.1, h.2]; exact ⟨hneg, Int.le_refl 0⟩
  | back1 h => rw [h.1, h.2]; exact ⟨hneg, hneg⟩
  | back2 h => rw [h.1, h.2]; exact ⟨Int.le_refl 0, hneg⟩

private theorem band1_y_bounds {F : Type} [CommRing F] {n : Nat}
    {A : NormABP F n} {cs : List (CrossDesc A.edges.length)}
    {e : RawBipEdge F n A.V A.edges.length cs.length} (b : Band1 A cs e) :
    0 ≤ (slotPos A cs false e.u).y ∧ (slotPos A cs false e.u).y ≤ 10 ∧
    0 ≤ (slotPos A cs true e.v).y ∧ (slotPos A cs true e.v).y ≤ 10 := by
  have h010 : (0 : Int) ≤ 10 := by decide
  cases b with
  | fanOut _ _ _ h => rw [h.1, h.2]; exact ⟨h010, Int.le_refl 10, Int.le_refl 0, h010⟩
  | fanIn _ _ _ h => rw [h.1, h.2]; exact ⟨Int.le_refl 0, h010, h010, Int.le_refl 10⟩

private theorem band2_y_bounds {F : Type} [CommRing F] {n : Nat}
    {A : NormABP F n} {cs : List (CrossDesc A.edges.length)}
    {e : RawBipEdge F n A.V A.edges.length cs.length} (b : Band2 A cs e) :
    10 ≤ (slotPos A cs false e.u).y ∧ (slotPos A cs false e.u).y ≤ 12 ∧
    10 ≤ (slotPos A cs true e.v).y ∧ (slotPos A cs true e.v).y ≤ 12 := by
  have h1012 : (10 : Int) ≤ 12 := by decide
  cases b with
  | seg0Self _ h => rw [h.1, h.2]; exact ⟨Int.le_refl 10, h1012, h1012, Int.le_refl 12⟩
  | seg3Self _ h => rw [h.1, h.2]; exact ⟨h1012, Int.le_refl 12, Int.le_refl 10, h1012⟩

private theorem band3_y_ge {F : Type} [CommRing F] {n : Nat}
    {A : NormABP F n} {cs : List (CrossDesc A.edges.length)}
    {e : RawBipEdge F n A.V A.edges.length cs.length}
    {d : Bool} {k : Fin A.edges.length} {yLo yHi : Int}
    (hvs : VertSegInfo A cs e d k yLo yHi) :
    12 ≤ (slotPos A cs false e.u).y ∧ 12 ≤ (slotPos A cs true e.v).y := by
  have h1 := hvs.1; have h4 := hvs.2.1; have hy := hvs.2.2.2.2.2.1
  cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy <;> omega

private theorem band4_y_ge {F : Type} [CommRing F] {n : Nat}
    {A : NormABP F n} {cs : List (CrossDesc A.edges.length)}
    {e : RawBipEdge F n A.V A.edges.length cs.length} (b : Band4 A cs e) :
    37 ≤ (slotPos A cs false e.u).y ∧ 37 ≤ (slotPos A cs true e.v).y := by
  cases b with
  | hex c a b _ h =>
      rw [h.1, h.2]
      exact ⟨(slotPos_hex_box A cs false c a).2.2.2.2, (slotPos_hex_box A cs true c b).2.2.2.2⟩
  | seg1Self k h =>
      have hyk : 40 ≤ (edgeY k.val : Int) := by dsimp only [edgeY]; omega
      have hyu : (slotPos A cs false (.seg k 1)).y = (edgeY k.val : Int) - 1 := rfl
      have hyv : (slotPos A cs true (.seg k 1)).y = edgeY k.val := rfl
      rw [h.1, h.2, hyu, hyv]; exact ⟨by omega, by omega⟩
  | horizTrack k _ _ htr =>
      have hyk : 40 ≤ (edgeY k.val : Int) := by dsimp only [edgeY]; omega
      rw [htr.2.2.2.1, htr.2.2.2.2.1]; exact ⟨by omega, by omega⟩
  | seg2Self k h =>
      have hyk : 40 ≤ (edgeY k.val : Int) := by dsimp only [edgeY]; omega
      have hyu : (slotPos A cs false (.seg k 2)).y = edgeY k.val := rfl
      have hyv : (slotPos A cs true (.seg k 2)).y = (edgeY k.val : Int) - 1 := rfl
      rw [h.1, h.2, hyu, hyv]; exact ⟨by omega, by omega⟩

private theorem disjoint_b0_b0 {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)}
    {e₁ e₂ : RawBipEdge F n A.V A.edges.length cs.length}
    (b1 : Band0 A cs e₁) (b2 : Band0 A cs e₂)
    (hu : e₁.u ≠ e₂.u) (hv : e₁.v ≠ e₂.v) :
    disjointSegsIntersect (slotPos A cs false e₁.u) (slotPos A cs true e₁.v)
      (slotPos A cs false e₂.u) (slotPos A cs true e₂.v) = false := by
  have hS : 60 ≤ vertStride A.edges.length := by dsimp only [vertStride]; omega
  have hV := A.hV
  have h0x : (slotPos A cs false (.v ⟨0, by omega⟩)).x = 0 := by rw [slotPos_vf]; simp only [Nat.cast_zero, zero_mul]
  have hVx : (slotPos A cs true (.v ⟨A.V - 1, by omega⟩)).x =
      ((A.V - 1 : Nat) : Int) * vertStride A.edges.length + 10 := rfl
  have hvy : ∀ v : Fin A.V, (slotPos A cs false (.v v)).y = 0 ∧ (slotPos A cs true (.v v)).y = 0 :=
    fun _ => ⟨rfl, rfl⟩
  have hby : (slotPos A cs false .back).y = -20 ∧ (slotPos A cs true .back).y = -20 := ⟨rfl, rfl⟩
  have vloop_vs_rest : ∀ {ea eb : RawBipEdge F n A.V A.edges.length cs.length}
      (v₁ : Fin A.V) (_ : 1 ≤ v₁.val) (_ : v₁.val ≤ A.V - 2)
      (_ : ea.u = .v v₁ ∧ ea.v = .v v₁) (_ : Band0 A cs eb) (_ : ea.u ≠ eb.u),
      disjointSegsIntersect (slotPos A cs false ea.u) (slotPos A cs true ea.v)
        (slotPos A cs false eb.u) (slotPos A cs true eb.v) = false := by
    intro ea eb v₁ hv11 hv12 h1 b2' hu'
    cases b2' with
    | vloop v₂ _ _ h2 =>
        have hne : v₁ ≠ v₂ := fun h => hu' (by rw [h1.1, h2.1, h])
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have hm := nat_mul_sep (S := vertStride A.edges.length) hlt
          rw [Nat.add_mul, Nat.one_mul] at hm
          rw [h1.1, h1.2, h2.1, h2.2]
          exact disjoint_of_x_lt_both (by rw [slotPos_vf, slotPos_vf]; omega)
            (by rw [slotPos_vf, slotPos_vt]; omega)
            (by rw [slotPos_vt, slotPos_vf]; omega)
            (by rw [slotPos_vt, slotPos_vt]; omega)
        · have hm := nat_mul_sep (S := vertStride A.edges.length) hgt
          rw [Nat.add_mul, Nat.one_mul] at hm
          rw [h1.1, h1.2, h2.1, h2.2, disjointSegsIntersect_symm]
          exact disjoint_of_x_lt_both (by rw [slotPos_vf, slotPos_vf]; omega)
            (by rw [slotPos_vf, slotPos_vt]; omega)
            (by rw [slotPos_vt, slotPos_vf]; omega)
            (by rw [slotPos_vt, slotPos_vt]; omega)
    | back0 h2 =>
        have hm := nat_mul_sep (S := vertStride A.edges.length) (show v₁.val < A.V - 1 by omega)
        rw [Nat.add_mul, Nat.one_mul] at hm
        rw [h1.1, h1.2, h2.1, h2.2]
        exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inl (by
          rw [slotPos_vf, slotPos_vt, slotPos_back_fx, hVx]; omega))
    | back1 h2 =>
        rw [h1.1, h1.2, h2.1, h2.2]
        exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (Or.inr (by
          rw [(hvy v₁).1, (hvy v₁).2, hby.1, hby.2]; decide))
    | back2 h2 =>
        have hm : vertStride A.edges.length ≤ v₁.val * vertStride A.edges.length := by
          simpa [Nat.one_mul] using Nat.mul_le_mul_right _ hv11
        rw [h1.1, h1.2, h2.1, h2.2]
        exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inr (by
          rw [h0x, slotPos_back_tx, slotPos_vf, slotPos_vt]; omega))
  cases b1 with
  | vloop v₁ hv11 hv12 h1 => exact vloop_vs_rest v₁ hv11 hv12 h1 b2 hu
  | back0 h1 =>
      cases b2 with
      | vloop v₂ hv21 hv22 h2 =>
          rw [disjointSegsIntersect_symm]
          exact vloop_vs_rest v₂ hv21 hv22 h2 (.back0 h1) hu.symm
      | back0 h2 => exact absurd (h1.1.trans h2.1.symm) hu
      | back1 h2 => exact absurd (h1.1.trans h2.1.symm) hu
      | back2 h2 =>
          have hV1 := one_le_V_sub_one_mul_stride A
          rw [h1.1, h1.2, h2.1, h2.2]
          exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inr (by
            rw [slotPos_back_fx, hVx, h0x, slotPos_back_tx]; omega))
  | back1 h1 =>
      cases b2 with
      | vloop v₂ hv21 hv22 h2 =>
          rw [disjointSegsIntersect_symm]
          exact vloop_vs_rest v₂ hv21 hv22 h2 (.back1 h1) hu.symm
      | back0 h2 => exact absurd (h1.1.trans h2.1.symm) hu
      | back1 h2 => exact absurd (h1.1.trans h2.1.symm) hu
      | back2 h2 => exact absurd (h1.2.trans h2.2.symm) hv
  | back2 h1 =>
      cases b2 with
      | vloop v₂ hv21 hv22 h2 =>
          rw [disjointSegsIntersect_symm]
          exact vloop_vs_rest v₂ hv21 hv22 h2 (.back2 h1) hu.symm
      | back0 h2 =>
          have hV1 := one_le_V_sub_one_mul_stride A
          rw [h1.1, h1.2, h2.1, h2.2]
          exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inl (by
            rw [h0x, slotPos_back_tx, slotPos_back_fx, hVx]; omega))
      | back1 h2 => exact absurd (h1.2.trans h2.2.symm) hv
      | back2 h2 => exact absurd (h1.1.trans h2.1.symm) hu

private theorem disjoint_b0_b1 {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)}
    {e₁ e₂ : RawBipEdge F n A.V A.edges.length cs.length}
    (b1 : Band0 A cs e₁) (b2 : Band1 A cs e₂) (hu : e₁.u ≠ e₂.u) (hv : e₁.v ≠ e₂.v) :
    disjointSegsIntersect (slotPos A cs false e₁.u) (slotPos A cs true e₁.v)
      (slotPos A cs false e₂.u) (slotPos A cs true e₂.v) = false := by
  have hS : 60 ≤ vertStride A.edges.length := by dsimp only [vertStride]; omega
  have hV := A.hV
  have h0x : (slotPos A cs false (.v ⟨0, by omega⟩)).x = 0 := by rw [slotPos_vf]; simp only [Nat.cast_zero, zero_mul]
  have hVx : (slotPos A cs true (.v ⟨A.V - 1, by omega⟩)).x =
      ((A.V - 1 : Nat) : Int) * vertStride A.edges.length + 10 := rfl
  cases b1 with
  | vloop v₁ _ _ h1 =>
      cases b2 with
      | fanOut k₂ u₂ hk2 h2 =>
          have hne : v₁ ≠ u₂ := fun h => hv (by rw [h1.2, h2.2, h])
          have hfb := fanOut_x_bounds A k₂; rw [← hk2] at hfb
          rw [h1.1, h1.2, h2.1, h2.2]
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have hm := nat_mul_sep (S := vertStride A.edges.length) hlt
            rw [Nat.add_mul, Nat.one_mul] at hm
            exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inl (by
              rw [slotPos_vf, slotPos_vt, slotPos_seg0_x, slotPos_vt]; omega))
          · have hm := vert_lt_v_mul_sep A u₂.val v₁.val hgt
            exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inr (by
              rw [slotPos_vf, slotPos_vt, slotPos_seg0_x, slotPos_vt]; omega))
      | fanIn k₂ v₂ hk2 h2 =>
          have hne : v₁ ≠ v₂ := fun h => hu (by rw [h1.1, h2.1, h])
          have hfb := fanIn_x_bounds A k₂; rw [← hk2] at hfb
          rw [h1.1, h1.2, h2.1, h2.2]
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have hmul : v₁.val * vertStride A.edges.length ≤ (v₂.val - 1) * vertStride A.edges.length :=
              Nat.mul_le_mul_right _ (by omega)
            exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inl (by
              rw [slotPos_vf, slotPos_vt, slotPos_vf, slotPos_seg3_x]; omega))
          · have hm := nat_mul_sep (S := vertStride A.edges.length) hgt
            rw [Nat.add_mul, Nat.one_mul] at hm
            exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inr (by
              rw [slotPos_vf, slotPos_vt, slotPos_vf, slotPos_seg3_x]; omega))
  | back0 h1 =>
      cases b2 with
      | fanOut k₂ u₂ hk2 h2 =>
          have hfb := fanOut_x_bounds A k₂; rw [← hk2] at hfb
          have hm := vert_lt_v_mul_sep A u₂.val (A.V - 1) (by omega)
          rw [h1.1, h1.2, h2.1, h2.2]
          exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inr (by
            rw [slotPos_back_fx, hVx, slotPos_seg0_x, slotPos_vt]; omega))
      | fanIn k₂ v₂ hk2 h2 =>
          have hfb := fanIn_x_bounds A k₂; rw [← hk2] at hfb
          have hm : v₂.val * vertStride A.edges.length ≤ (A.V - 1) * vertStride A.edges.length :=
            Nat.mul_le_mul_right _ (by omega)
          rw [h1.1, h1.2, h2.1, h2.2]
          exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inr (by
            rw [slotPos_back_fx, hVx, slotPos_vf, slotPos_seg3_x]; omega))
  | back1 h1 =>
      have hby : (slotPos A cs false .back).y = -20 ∧ (slotPos A cs true .back).y = -20 := ⟨rfl, rfl⟩
      cases b2 with
      | fanOut k₂ u₂ _ h2 =>
          have hfy : (slotPos A cs false (.seg k₂ 0)).y = 10 ∧
              (slotPos A cs true (.v u₂)).y = 0 := ⟨rfl, rfl⟩
          rw [h1.1, h1.2, h2.1, h2.2]
          exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (Or.inl (by
            rw [hby.1, hby.2, hfy.1, hfy.2]; decide))
      | fanIn k₂ v₂ _ h2 =>
          have hfy : (slotPos A cs false (.v v₂)).y = 0 ∧
              (slotPos A cs true (.seg k₂ 3)).y = 10 := ⟨rfl, rfl⟩
          rw [h1.1, h1.2, h2.1, h2.2]
          exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (Or.inl (by
            rw [hby.1, hby.2, hfy.1, hfy.2]; decide))
  | back2 h1 =>
      cases b2 with
      | fanOut k₂ u₂ hk2 h2 =>
          have hfb := fanOut_x_bounds A k₂; rw [← hk2] at hfb
          rw [h1.1, h1.2, h2.1, h2.2]
          exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inl (by
            rw [h0x, slotPos_back_tx, slotPos_seg0_x, slotPos_vt]; omega))
      | fanIn k₂ v₂ hk2 h2 =>
          have hfb := fanIn_x_bounds A k₂; rw [← hk2] at hfb
          rw [h1.1, h1.2, h2.1, h2.2]
          exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inl (by
            rw [h0x, slotPos_back_tx, slotPos_vf, slotPos_seg3_x]; omega))

private theorem disjoint_b1_b1 {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)}
    {e₁ e₂ : RawBipEdge F n A.V A.edges.length cs.length}
    (b1 : Band1 A cs e₁) (b2 : Band1 A cs e₂) (hu : e₁.u ≠ e₂.u) (hv : e₁.v ≠ e₂.v) :
    disjointSegsIntersect (slotPos A cs false e₁.u) (slotPos A cs true e₁.v)
      (slotPos A cs false e₂.u) (slotPos A cs true e₂.v) = false := by
  have fanOut_fanIn : ∀ {ea eb : RawBipEdge F n A.V A.edges.length cs.length}
      (k₁ : Fin A.edges.length) (u₁ : Fin A.V) (_ : u₁.val = A.edges[k₁.val].u)
      (_ : ea.u = .seg k₁ 0 ∧ ea.v = .v u₁)
      (k₂ : Fin A.edges.length) (v₂ : Fin A.V) (_ : v₂.val = A.edges[k₂.val].v)
      (_ : eb.u = .v v₂ ∧ eb.v = .seg k₂ 3),
      disjointSegsIntersect (slotPos A cs false ea.u) (slotPos A cs true ea.v)
        (slotPos A cs false eb.u) (slotPos A cs true eb.v) = false := by
    intro ea eb k₁ u₁ hk1 ha k₂ v₂ hk2 hb
    have hb1 := fanOut_x_bounds A k₁; have hb2 := fanIn_x_bounds A k₂
    rw [← hk1] at hb1; rw [← hk2] at hb2
    rw [ha.1, ha.2, hb.1, hb.2]
    by_cases hlt : u₁.val ≤ v₂.val - 1
    · have hm := Nat.mul_le_mul_right (vertStride A.edges.length) hlt
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inl (by
        rw [slotPos_seg0_x, slotPos_vt, slotPos_vf, slotPos_seg3_x]; omega))
    · have hm := Nat.mul_le_mul_right (vertStride A.edges.length) (show v₂.val ≤ u₁.val by omega)
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inr (by
        rw [slotPos_seg0_x, slotPos_vt, slotPos_vf, slotPos_seg3_x]; omega))
  cases b1 with
  | fanOut k₁ u₁ hk1 h1 =>
      cases b2 with
      | fanOut k₂ u₂ hk2 h2 =>
          have hne : u₁ ≠ u₂ := fun h => hv (by rw [h1.2, h2.2, h])
          have hb1 := fanOut_x_bounds A k₁; have hb2 := fanOut_x_bounds A k₂
          rw [← hk1] at hb1; rw [← hk2] at hb2
          rw [h1.1, h1.2, h2.1, h2.2]
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have hm := vert_lt_v_mul_sep A u₁.val u₂.val hlt
            exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inl (by
              rw [slotPos_seg0_x, slotPos_vt, slotPos_seg0_x, slotPos_vt]; omega))
          · have hm := vert_lt_v_mul_sep A u₂.val u₁.val hgt
            exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inr (by
              rw [slotPos_seg0_x, slotPos_vt, slotPos_seg0_x, slotPos_vt]; omega))
      | fanIn k₂ v₂ hk2 h2 => exact fanOut_fanIn k₁ u₁ hk1 h1 k₂ v₂ hk2 h2
  | fanIn k₁ v₁ hk1 h1 =>
      cases b2 with
      | fanOut k₂ u₂ hk2 h2 =>
          rw [disjointSegsIntersect_symm]
          exact fanOut_fanIn k₂ u₂ hk2 h2 k₁ v₁ hk1 h1
      | fanIn k₂ v₂ hk2 h2 =>
          have hne : v₁ ≠ v₂ := fun h => hu (by rw [h1.1, h2.1, h])
          have hb1 := fanIn_x_bounds A k₁; have hb2 := fanIn_x_bounds A k₂
          rw [← hk1] at hb1; rw [← hk2] at hb2
          rw [h1.1, h1.2, h2.1, h2.2]
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have hm := Nat.mul_le_mul_right (vertStride A.edges.length) (show v₁.val ≤ v₂.val - 1 by omega)
            exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inl (by
              rw [slotPos_vf, slotPos_seg3_x, slotPos_vf, slotPos_seg3_x]; omega))
          · have hm := Nat.mul_le_mul_right (vertStride A.edges.length) (show v₂.val ≤ v₁.val - 1 by omega)
            exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inr (by
              rw [slotPos_vf, slotPos_seg3_x, slotPos_vf, slotPos_seg3_x]; omega))

private theorem disjoint_b1_b2 {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)}
    {e₁ e₂ : RawBipEdge F n A.V A.edges.length cs.length}
    (b1 : Band1 A cs e₁) (b2 : Band2 A cs e₂) (hu : e₁.u ≠ e₂.u) (hv : e₁.v ≠ e₂.v) :
    disjointSegsIntersect (slotPos A cs false e₁.u) (slotPos A cs true e₁.v)
      (slotPos A cs false e₂.u) (slotPos A cs true e₂.v) = false := by
  cases b1 with
  | fanOut k₁ u₁ hk1 h1 =>
      cases b2 with
      | seg0Self k₂ h2 =>
          have hne : k₁ ≠ k₂ := fun h => hu (by rw [h1.1, h2.1, h])
          have hsep := portX_sep A false false k₁ k₂ (fun hp => hne (Prod.mk.inj hp).2)
          have hb1 := fanOut_x_bounds A k₁; rw [← hk1] at hb1
          rw [h1.1, h1.2, h2.1, h2.2]
          dsimp only [slotPos, portX] at hsep ⊢
          simp only [Bool.false_eq_true, ↓reduceIte] at hsep
          exact fanOut_seg0Self_no_hit ((u₁.val : Int) * vertStride A.edges.length + 10)
            (edgeXp A k₁) (edgeXp A k₂) (by omega) (by omega)
      | seg3Self k₂ h2 =>
          have hb1 := fanOut_x_bounds A k₁; have hb2 := fanIn_x_bounds A k₂
          rw [← hk1] at hb1; rw [h1.1, h1.2, h2.1, h2.2]
          by_cases hlt : u₁.val ≤ A.edges[k₂.val].v - 1
          · have hm := Nat.mul_le_mul_right (vertStride A.edges.length) hlt
            exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inl (by
              rw [slotPos_seg0_x, slotPos_vt, slotPos_seg3_x, slotPos_seg3_x]; omega))
          · have hm := Nat.mul_le_mul_right (vertStride A.edges.length)
              (show A.edges[k₂.val].v ≤ u₁.val by omega)
            exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inr (by
              rw [slotPos_seg0_x, slotPos_vt, slotPos_seg3_x, slotPos_seg3_x]; omega))
  | fanIn k₁ v₁ hk1 h1 =>
      cases b2 with
      | seg0Self k₂ h2 =>
          have hb1 := fanIn_x_bounds A k₁; have hb2 := fanOut_x_bounds A k₂
          rw [← hk1] at hb1; rw [h1.1, h1.2, h2.1, h2.2]
          by_cases hlt : A.edges[k₂.val].u ≤ v₁.val - 1
          · have hm := Nat.mul_le_mul_right (vertStride A.edges.length) hlt
            exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inr (by
              rw [slotPos_vf, slotPos_seg3_x, slotPos_seg0_x, slotPos_seg0_x]; omega))
          · have hm := Nat.mul_le_mul_right (vertStride A.edges.length)
              (show v₁.val ≤ A.edges[k₂.val].u by omega)
            exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inl (by
              rw [slotPos_vf, slotPos_seg3_x, slotPos_seg0_x, slotPos_seg0_x]; omega))
      | seg3Self k₂ h2 =>
          have hne : k₁ ≠ k₂ := fun h => hv (by rw [h1.2, h2.2, h])
          have hsep := portX_sep A true true k₁ k₂ (fun hp => hne (Prod.mk.inj hp).2)
          have hb1 := fanIn_x_bounds A k₁; rw [← hk1] at hb1
          rw [h1.1, h1.2, h2.1, h2.2]
          dsimp only [slotPos, portX] at hsep ⊢
          simp only [↓reduceIte] at hsep
          exact fanIn_seg3Self_no_hit ((v₁.val : Int) * vertStride A.edges.length)
            (edgeXq A k₁) (edgeXq A k₂) (by omega) (by omega)

private theorem disjoint_b2_b2 {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)}
    {e₁ e₂ : RawBipEdge F n A.V A.edges.length cs.length}
    (b1 : Band2 A cs e₁) (b2 : Band2 A cs e₂) (hu : e₁.u ≠ e₂.u) :
    disjointSegsIntersect (slotPos A cs false e₁.u) (slotPos A cs true e₁.v)
      (slotPos A cs false e₂.u) (slotPos A cs true e₂.v) = false := by
  cases b1 with
  | seg0Self k₁ h1 =>
      cases b2 with
      | seg0Self k₂ h2 =>
          have hne : k₁ ≠ k₂ := fun h => hu (by rw [h1.1, h2.1, h])
          rw [h1.1, h1.2, h2.1, h2.2]
          exact disjoint_of_portX_ne A (fun hp => hne (Prod.mk.inj hp).2)
            (slotPos_seg_px_box A cs false k₁ 0) (slotPos_seg_px_box A cs true k₁ 0)
            (slotPos_seg_px_box A cs false k₂ 0) (slotPos_seg_px_box A cs true k₂ 0)
      | seg3Self k₂ h2 =>
          rw [h1.1, h1.2, h2.1, h2.2]
          exact disjoint_of_portX_ne A (fun h => by cases (Prod.mk.inj h).1)
            (slotPos_seg_px_box A cs false k₁ 0) (slotPos_seg_px_box A cs true k₁ 0)
            (slotPos_seg_px_box A cs false k₂ 3) (slotPos_seg_px_box A cs true k₂ 3)
  | seg3Self k₁ h1 =>
      cases b2 with
      | seg0Self k₂ h2 =>
          rw [h1.1, h1.2, h2.1, h2.2]
          exact disjoint_of_portX_ne A (fun h => by cases (Prod.mk.inj h).1)
            (slotPos_seg_px_box A cs false k₁ 3) (slotPos_seg_px_box A cs true k₁ 3)
            (slotPos_seg_px_box A cs false k₂ 0) (slotPos_seg_px_box A cs true k₂ 0)
      | seg3Self k₂ h2 =>
          have hne : k₁ ≠ k₂ := fun h => hu (by rw [h1.1, h2.1, h])
          rw [h1.1, h1.2, h2.1, h2.2]
          exact disjoint_of_portX_ne A (fun hp => hne (Prod.mk.inj hp).2)
            (slotPos_seg_px_box A cs false k₁ 3) (slotPos_seg_px_box A cs true k₁ 3)
            (slotPos_seg_px_box A cs false k₂ 3) (slotPos_seg_px_box A cs true k₂ 3)

private theorem disjoint_b2_b3 {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)}
    {e₁ e₂ : RawBipEdge F n A.V A.edges.length cs.length}
    (b1 : Band2 A cs e₁) {d₂ : Bool} {k₂ : Fin A.edges.length} {yLo₂ yHi₂ : Int}
    (hvs : VertSegInfo A cs e₂ d₂ k₂ yLo₂ yHi₂) (hu : e₁.u ≠ e₂.u) (hv : e₁.v ≠ e₂.v) :
    disjointSegsIntersect (slotPos A cs false e₁.u) (slotPos A cs true e₁.v)
      (slotPos A cs false e₂.u) (slotPos A cs true e₂.v) = false := by
  have hx1 := hvs.2.2.2.1; have hx2 := hvs.2.2.2.2.1
  cases b1 with
  | seg0Self k₁ h1 =>
      by_cases hport : (false, k₁) = (d₂, k₂)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hport
        have hy := hvs.2.2.2.2.2.1; simp only [Bool.false_eq_true, ↓reduceIte] at hy
        have h12 : yLo₂ ≠ 12 := fun h => hv (by
          rw [h1.2]; exact ((hvs.2.2.2.2.2.2.2.1 yLo₂ rfl).1.mp h).symm)
        have := hvs.1; have := hvs.2.1
        have hyu : (slotPos A cs false (.seg k₁ 0)).y = 10 := rfl
        have hyv : (slotPos A cs true (.seg k₁ 0)).y = 12 := rfl
        rw [h1.1, h1.2]
        exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (Or.inl (by rw [hyu, hyv]; omega))
      · rw [h1.1, h1.2]
        exact disjoint_of_portX_ne A hport
          (slotPos_seg_px_box A cs false k₁ 0) (slotPos_seg_px_box A cs true k₁ 0)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  | seg3Self k₁ h1 =>
      by_cases hport : (true, k₁) = (d₂, k₂)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hport
        have hy := hvs.2.2.2.2.2.1; simp only [↓reduceIte] at hy
        have h12 : yLo₂ ≠ 12 := fun h => hu (by
          rw [h1.1]; exact ((hvs.2.2.2.2.2.2.2.1 yLo₂ rfl).1.mp h).symm)
        have := hvs.1; have := hvs.2.1
        have hyu : (slotPos A cs false (.seg k₁ 3)).y = 12 := rfl
        have hyv : (slotPos A cs true (.seg k₁ 3)).y = 10 := rfl
        rw [h1.1, h1.2]
        exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (Or.inl (by rw [hyu, hyv]; omega))
      · rw [h1.1, h1.2]
        exact disjoint_of_portX_ne A hport
          (slotPos_seg_px_box A cs false k₁ 3) (slotPos_seg_px_box A cs true k₁ 3)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

private theorem disjoint_b3_b3 {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)}
    {e₁ e₂ : RawBipEdge F n A.V A.edges.length cs.length}
    (he1 : e₁ ∈ abpRawEdges A cs) (he2 : e₂ ∈ abpRawEdges A cs)
    {d₁ d₂ : Bool} {k₁ k₂ : Fin A.edges.length} {yLo₁ yHi₁ yLo₂ yHi₂ : Int}
    (hvs1 : VertSegInfo A cs e₁ d₁ k₁ yLo₁ yHi₁) (hvs2 : VertSegInfo A cs e₂ d₂ k₂ yLo₂ yHi₂)
    (hu : e₁.u ≠ e₂.u) :
    disjointSegsIntersect (slotPos A cs false e₁.u) (slotPos A cs true e₁.v)
      (slotPos A cs false e₂.u) (slotPos A cs true e₂.v) = false := by
  by_cases hport : (d₁, k₁) = (d₂, k₂)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hport
    have hne_uv : (e₁.u, e₁.v) ≠ (e₂.u, e₂.v) := fun h => hu (Prod.mk.inj h).1
    have hdis := vertSeg_disjoint_of_ne A cs d₁ k₁ he1 he2 hne_uv hvs1 hvs2
    have hy₁lt := hvs1.2.1; have hy₂lt := hvs2.2.1
    have h1 := hvs1.2.2.2.2.2.1; have h2 := hvs2.2.2.2.2.2.1
    exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (by
      cases d₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 <;>
        rcases hdis with h | h <;> [left; right; left; right] <;> omega)
  · have hx1u := hvs1.2.2.2.1; have hx1v := hvs1.2.2.2.2.1
    have hx2u := hvs2.2.2.2.1; have hx2v := hvs2.2.2.2.2.1
    exact disjoint_of_portX_ne A hport
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

private theorem disjoint_b3_b4 {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)} (hcs : cs = normCrossings A)
    {e₁ e₂ : RawBipEdge F n A.V A.edges.length cs.length}
    {d₁ : Bool} {k₁ : Fin A.edges.length} {yLo₁ yHi₁ : Int}
    (hvs1 : VertSegInfo A cs e₁ d₁ k₁ yLo₁ yHi₁) (b2 : Band4 A cs e₂)
    (hu : e₁.u ≠ e₂.u) (hv : e₁.v ≠ e₂.v) :
    disjointSegsIntersect (slotPos A cs false e₁.u) (slotPos A cs true e₁.v)
      (slotPos A cs false e₂.u) (slotPos A cs true e₂.v) = false := by
  have hx1u_eq := hvs1.2.2.2.1; have hx1v_eq := hvs1.2.2.2.2.1
  have hx1u := box_of_eq hx1u_eq
  have hx1v := box_of_eq hx1v_eq
  have hylt := hvs1.2.1
  have hy₁ : (slotPos A cs false e₁.u).y ≤ yHi₁ ∧ (slotPos A cs true e₁.v).y ≤ yHi₁ ∧
      yLo₁ ≤ (slotPos A cs false e₁.u).y ∧ yLo₁ ≤ (slotPos A cs true e₁.v).y := by
    have h := hvs1.2.2.2.2.2.1
    cases d₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> omega
  cases b2 with
  | hex c₂ a₂ b₂ _ h2 =>
      have hb1 := slotPos_hex_box A cs false c₂ a₂
      have hb2 := slotPos_hex_box A cs true c₂ b₂
      dsimp only at hb1 hb2
      by_cases hport : (cs[c₂.val].isDrop, cs[c₂.val].k) = (d₁, k₁)
      · obtain ⟨hd, hk⟩ := Prod.mk.inj hport
        rcases hvs1.2.2.2.2.2.2.1 c₂ hk hd with hlo | hhi
        · have hlt_slot : ∀ (isW : Bool) (p : Fin 3)
              (hne : ¬ (isW = false ∧ e₁.u = .hex c₂ p))
              (hne' : ¬ (isW = true ∧ e₁.v = .hex c₂ p)),
              (slotPos A cs isW (.hex c₂ p)).y < yLo₁ := by
            intro isW p hne hne'
            rcases hex_y_le_add2 A cs isW c₂ p with h | ⟨hp1, hdp⟩
            · omega
            · have hp_eq : p = 1 := Fin.ext hp1; subst hp_eq
              have hbox := slotPos_hex_box A cs isW c₂ 1; dsimp only at hbox
              by_cases heq : yLo₁ = (crossY A cs[c₂.val] : Int) + 3
              · have he_eq := (hvs1.2.2.2.2.2.2.2.1 yLo₁ rfl).2 c₂ hk hd heq
                rcases d₁ with _ | _ <;> cases isW <;>
                  simp only [hd, Bool.false_eq_true, ↓reduceIte] at hdp he_eq
                · cases hdp
                · exact absurd ⟨rfl, he_eq⟩ hne'
                · exact absurd ⟨rfl, he_eq⟩ hne
                · cases hdp
              · omega
          have hlt_a := hlt_slot false a₂
            (fun ⟨_, h⟩ => hu (h.trans h2.1.symm)) (fun ⟨h, _⟩ => Bool.false_ne_true h)
          have hlt_b := hlt_slot true b₂
            (fun ⟨h, _⟩ => Bool.false_ne_true h.symm) (fun ⟨_, h⟩ => hv (h.trans h2.2.symm))
          rw [h2.1, h2.2]
          exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (Or.inr (by omega))
        · have hgt_slot : ∀ (isW : Bool) (p : Fin 3)
              (hne : ¬ (isW = false ∧ e₁.u = .hex c₂ p))
              (hne' : ¬ (isW = true ∧ e₁.v = .hex c₂ p)),
              yHi₁ < (slotPos A cs isW (.hex c₂ p)).y := by
            intro isW p hne hne'
            rcases hex_y_ge_sub2 A cs isW c₂ p with h | ⟨hp1, hdp⟩
            · omega
            · have hp_eq : p = 1 := Fin.ext hp1; subst hp_eq
              have hbox := slotPos_hex_box A cs isW c₂ 1; dsimp only at hbox
              by_cases heq : yHi₁ = (crossY A cs[c₂.val] : Int) - 3
              · have he_eq := (hvs1.2.2.2.2.2.2.2.2.1 yHi₁ rfl).2 c₂ hk hd heq
                rcases d₁ with _ | _ <;> cases isW <;>
                  simp only [hd, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] at hdp he_eq
                · exact absurd ⟨rfl, he_eq⟩ hne
                · exact absurd ⟨rfl, he_eq⟩ hne'
              · omega
          have hgt_a := hgt_slot false a₂
            (fun ⟨_, h⟩ => hu (h.trans h2.1.symm)) (fun ⟨h, _⟩ => Bool.false_ne_true h)
          have hgt_b := hgt_slot true b₂
            (fun ⟨h, _⟩ => Bool.false_ne_true h.symm) (fun ⟨_, h⟩ => hv (h.trans h2.2.symm))
          rw [h2.1, h2.2]
          exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (Or.inl (by omega))
      · rw [h2.1, h2.2]
        exact disjoint_of_portX_ne A (fun h => hport h.symm) hx1u hx1v
          (slotPos_hex_px_box A cs false c₂ a₂) (slotPos_hex_px_box A cs true c₂ b₂)
  | seg1Self k₂ h2 =>
      rw [h2.1, h2.2]
      by_cases hport : (d₁, k₁) = (false, k₂)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hport
        have hhi : yHi₁ ≠ (edgeY k₁.val : Int) - 1 := fun h => hu (by
          rw [h2.1]; exact (hvs1.2.2.2.2.2.2.2.2.1 yHi₁ rfl).1.mp h)
        have := hvs1.2.2.1
        have hyu : (slotPos A cs false (.seg k₁ 1)).y = (edgeY k₁.val : Int) - 1 := rfl
        have hyv : (slotPos A cs true (.seg k₁ 1)).y = edgeY k₁.val := rfl
        exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (Or.inl (by rw [hyu, hyv]; omega))
      · exact disjoint_of_portX_ne A hport hx1u hx1v
          (slotPos_seg_px_box A cs false k₂ 1) (slotPos_seg_px_box A cs true k₂ 1)
  | horizTrack k₂ xLo₂ xHi₂ htr2 =>
      have hdis := vertSeg_horizTrack_disjoint A hcs d₁ k₁ k₂ hvs1 htr2
      have hx₂lt := htr2.2.1
      have hy₂u := htr2.2.2.2.1; have hy₂v := htr2.2.2.2.2.1
      have hx₂v := htr2.2.2.2.2.2.1; have hx₂u := htr2.2.2.2.2.2.2.1
      rcases hdis with h | h | h | h
      · exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (Or.inl (by omega))
      · exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (Or.inr (by omega))
      · exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inl (by omega))
      · exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inr (by omega))
  | seg2Self k₂ h2 =>
      rw [h2.1, h2.2]
      by_cases hport : (d₁, k₁) = (true, k₂)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hport
        have hhi : yHi₁ ≠ (edgeY k₁.val : Int) - 1 := fun h => hv (by
          rw [h2.2]; exact (hvs1.2.2.2.2.2.2.2.2.1 yHi₁ rfl).1.mp h)
        have := hvs1.2.2.1
        have hyu : (slotPos A cs false (.seg k₁ 2)).y = edgeY k₁.val := rfl
        have hyv : (slotPos A cs true (.seg k₁ 2)).y = (edgeY k₁.val : Int) - 1 := rfl
        exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (Or.inl (by rw [hyu, hyv]; omega))
      · exact disjoint_of_portX_ne A hport hx1u hx1v
          (slotPos_seg_px_box A cs false k₂ 2) (slotPos_seg_px_box A cs true k₂ 2)

private theorem disjoint_hex_horiz {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)}
    {e₁ e₂ : RawBipEdge F n A.V A.edges.length cs.length}
    (c₁ : Fin cs.length) (a₁ b₁ : Fin 3) (h1 : e₁.u = .hex c₁ a₁ ∧ e₁.v = .hex c₁ b₁)
    (k₂ : Fin A.edges.length) (xLo₂ xHi₂ : Int) (htr2 : HorizTrackInfo A cs e₂ k₂ xLo₂ xHi₂)
    (hu : e₁.u ≠ e₂.u) (hv : e₁.v ≠ e₂.v) :
    disjointSegsIntersect (slotPos A cs false e₁.u) (slotPos A cs true e₁.v)
      (slotPos A cs false e₂.u) (slotPos A cs true e₂.v) = false := by
  have hyu := htr2.2.2.2.1; have hyv := htr2.2.2.2.2.1
  by_cases hi : cs[c₁.val].i = k₂
  · have hxlt := htr2.2.1
    have hxu := htr2.2.2.2.2.2.2.1; have hxv := htr2.2.2.2.2.2.1
    rcases htr2.2.2.2.2.2.2.2.1 c₁ hi with hlo | hhi
    · have hx_a := hex_x_le_add2_false A cs c₁ a₁
      have hlt_b : (slotPos A cs true (.hex c₁ b₁)).x < xLo₂ := by
        rcases hex_x_le_add2_true A cs c₁ b₁ with h | hb0
        · omega
        · have hbe : b₁ = 0 := Fin.ext hb0; subst hbe
          by_cases heq : xLo₂ = (crossX A cs[c₁.val] : Int) + 3
          · have heq_slot := htr2.2.2.2.2.2.2.2.2.1.2 c₁ hi heq
            exact False.elim (hv (by rw [h1.2, heq_slot]))
          · have := slotPos_hex0_x A cs true c₁; simp at this; omega
      rw [h1.1, h1.2]
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inl (by omega))
    · have hx_b := hex_x_ge_sub2_true A cs c₁ b₁
      have hgt_a : xHi₂ < (slotPos A cs false (.hex c₁ a₁)).x := by
        rcases hex_x_ge_sub2_false A cs c₁ a₁ with h | ha0
        · omega
        · have hae : a₁ = 0 := Fin.ext ha0; subst hae
          by_cases heq : xHi₂ = (crossX A cs[c₁.val] : Int) - 3
          · have heq_slot := htr2.2.2.2.2.2.2.2.2.2.1.2 c₁ hi heq
            exact False.elim (hu (by rw [h1.1, heq_slot]))
          · have := slotPos_hex0_x A cs false c₁; simp at this; omega
      rw [h1.1, h1.2]
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inr (by omega))
  · rw [h1.1, h1.2]
    exact disjoint_of_edgeY_ne hi
      (slotPos_hex_ey_box A cs false c₁ a₁) (slotPos_hex_ey_box A cs true c₁ b₁)
      (box_of_eq hyu) (box_of_eq hyv)

private theorem disjoint_b4_b4 {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)} (hcs : cs = normCrossings A)
    {e₁ e₂ : RawBipEdge F n A.V A.edges.length cs.length}
    (he1 : e₁ ∈ abpRawEdges A cs) (he2 : e₂ ∈ abpRawEdges A cs)
    (b1 : Band4 A cs e₁) (b2 : Band4 A cs e₂) (hu : e₁.u ≠ e₂.u) (hv : e₁.v ≠ e₂.v) :
    disjointSegsIntersect (slotPos A cs false e₁.u) (slotPos A cs true e₁.v)
      (slotPos A cs false e₂.u) (slotPos A cs true e₂.v) = false := by
  have hex_vs_seg12 : ∀ {ea eb : RawBipEdge F n A.V A.edges.length cs.length}
      (c₁ : Fin cs.length) (a₁ b₁ : Fin 3) (_ : ea.u = .hex c₁ a₁ ∧ ea.v = .hex c₁ b₁)
      (s₂ : Fin 4) (_ : s₂.val = 1 ∨ s₂.val = 2)
      (k₂ : Fin A.edges.length) (_ : eb.u = .seg k₂ s₂ ∧ eb.v = .seg k₂ s₂),
      disjointSegsIntersect (slotPos A cs false ea.u) (slotPos A cs true ea.v)
        (slotPos A cs false eb.u) (slotPos A cs true eb.v) = false := by
    intro ea eb c₁ a₁ b₁ h1 s₂ hs₂ k₂ h2
    rw [h1.1, h1.2, h2.1, h2.2]
    by_cases hi : cs[c₁.val].i = k₂
    · have hport : (cs[c₁.val].isDrop, cs[c₁.val].k) ≠ (decide (s₂.val ≥ 2), k₂) := by
        intro h; have := cs[c₁.val].hik; have hk := (Prod.mk.inj h).2; omega
      exact disjoint_of_portX_ne A hport
        (slotPos_hex_px_box A cs false c₁ a₁) (slotPos_hex_px_box A cs true c₁ b₁)
        (slotPos_seg_px_box A cs false k₂ s₂) (slotPos_seg_px_box A cs true k₂ s₂)
    · exact disjoint_of_edgeY_ne hi
        (slotPos_hex_ey_box A cs false c₁ a₁) (slotPos_hex_ey_box A cs true c₁ b₁)
        (slotPos_seg12_ey_box A cs false k₂ s₂ hs₂)
        (slotPos_seg12_ey_box A cs true k₂ s₂ hs₂)
  have seg1_vs_horiz : ∀ {ea eb : RawBipEdge F n A.V A.edges.length cs.length}
      (k₁ : Fin A.edges.length) (_ : ea.u = .seg k₁ 1 ∧ ea.v = .seg k₁ 1)
      (k₂ : Fin A.edges.length) (xLo₂ xHi₂ : Int) (_ : HorizTrackInfo A cs eb k₂ xLo₂ xHi₂)
      (_ : ea.v ≠ eb.v),
      disjointSegsIntersect (slotPos A cs false ea.u) (slotPos A cs true ea.v)
        (slotPos A cs false eb.u) (slotPos A cs true eb.v) = false := by
    intro ea eb k₁ h1 k₂ xLo₂ xHi₂ htr2 hv'
    have hyu := htr2.2.2.2.1; have hyv := htr2.2.2.2.2.1
    by_cases hk : k₁ = k₂
    · subst hk
      have hlo : xLo₂ ≠ (edgeXp A k₁ : Int) + 2 := fun h => hv' (by
        rw [h1.2]; exact (htr2.2.2.2.2.2.2.2.2.1.1.mp h).symm)
      have := htr2.1; have := htr2.2.1
      have hxv := htr2.2.2.2.2.2.1; have hxu := htr2.2.2.2.2.2.2.1
      have hxu1 : (slotPos A cs false (.seg k₁ 1)).x = edgeXp A k₁ := rfl
      have hxv1 : (slotPos A cs true (.seg k₁ 1)).x = (edgeXp A k₁ : Int) + 2 := rfl
      rw [h1.1, h1.2]
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inl (by rw [hxu1, hxv1]; omega))
    · rw [h1.1, h1.2]
      exact disjoint_of_edgeY_ne hk
        (slotPos_seg12_ey_box A cs false k₁ 1 (Or.inl rfl))
        (slotPos_seg12_ey_box A cs true k₁ 1 (Or.inl rfl))
        (box_of_eq hyu) (box_of_eq hyv)
  have seg1_vs_seg2 : ∀ {ea eb : RawBipEdge F n A.V A.edges.length cs.length}
      (k₁ : Fin A.edges.length) (_ : ea.u = .seg k₁ 1 ∧ ea.v = .seg k₁ 1)
      (k₂ : Fin A.edges.length) (_ : eb.u = .seg k₂ 2 ∧ eb.v = .seg k₂ 2),
      disjointSegsIntersect (slotPos A cs false ea.u) (slotPos A cs true ea.v)
        (slotPos A cs false eb.u) (slotPos A cs true eb.v) = false := by
    intro ea eb k₁ h1 k₂ h2
    rw [h1.1, h1.2, h2.1, h2.2]
    exact disjoint_of_portX_ne A (fun h => by cases (Prod.mk.inj h).1)
      (slotPos_seg_px_box A cs false k₁ 1) (slotPos_seg_px_box A cs true k₁ 1)
      (slotPos_seg_px_box A cs false k₂ 2) (slotPos_seg_px_box A cs true k₂ 2)
  have horiz_vs_seg2 : ∀ {ea eb : RawBipEdge F n A.V A.edges.length cs.length}
      (k₁ : Fin A.edges.length) (xLo₁ xHi₁ : Int) (_ : HorizTrackInfo A cs ea k₁ xLo₁ xHi₁)
      (k₂ : Fin A.edges.length) (_ : eb.u = .seg k₂ 2 ∧ eb.v = .seg k₂ 2)
      (_ : ea.u ≠ eb.u),
      disjointSegsIntersect (slotPos A cs false ea.u) (slotPos A cs true ea.v)
        (slotPos A cs false eb.u) (slotPos A cs true eb.v) = false := by
    intro ea eb k₁ xLo₁ xHi₁ htr1 k₂ h2 hu'
    have hyu := htr1.2.2.2.1; have hyv := htr1.2.2.2.2.1
    by_cases hk : k₁ = k₂
    · subst hk
      have hhi : xHi₁ ≠ (edgeXq A k₁ : Int) - 2 := fun h => hu' (by
        rw [h2.1]; exact htr1.2.2.2.2.2.2.2.2.2.1.1.mp h)
      have := htr1.2.1; have := htr1.2.2.1
      have hxv := htr1.2.2.2.2.2.1; have hxu := htr1.2.2.2.2.2.2.1
      have hxu2 : (slotPos A cs false (.seg k₁ 2)).x = (edgeXq A k₁ : Int) - 2 := rfl
      have hxv2 : (slotPos A cs true (.seg k₁ 2)).x = edgeXq A k₁ := rfl
      rw [h2.1, h2.2]
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inl (by rw [hxu2, hxv2]; omega))
    · rw [h2.1, h2.2]
      exact disjoint_of_edgeY_ne hk
        (box_of_eq hyu) (box_of_eq hyv)
        (slotPos_seg12_ey_box A cs false k₂ 2 (Or.inr rfl))
        (slotPos_seg12_ey_box A cs true k₂ 2 (Or.inr rfl))
  cases b1 with
  | hex c₁ a₁ b₁ hadj1 h1 =>
      cases b2 with
      | hex c₂ a₂ b₂ hadj2 h2 =>
          by_cases hc : c₁ = c₂
          · subst hc; rw [h1.1, h1.2, h2.1, h2.2]
            exact hexGadget_disjoint_internal A cs c₁ a₁ b₁ a₂ b₂
              (fun h => hu (by rw [h1.1, h2.1, h])) (fun h => hv (by rw [h1.2, h2.2, h])) hadj1 hadj2
          · rw [h1.1, h1.2, h2.1, h2.2]
            by_cases hi : cs[c₁.val].i = cs[c₂.val].i
            · have hport : (cs[c₁.val].isDrop, cs[c₁.val].k) ≠ (cs[c₂.val].isDrop, cs[c₂.val].k) := by
                intro heq; apply hc
                exact crossDesc_inj_of_k_drop_i (hcs ▸ normCrossings_nodup A) hi
                  (congrArg Prod.snd heq) (congrArg Prod.fst heq)
              exact disjoint_of_portX_ne A hport
                (slotPos_hex_px_box A cs false c₁ a₁) (slotPos_hex_px_box A cs true c₁ b₁)
                (slotPos_hex_px_box A cs false c₂ a₂) (slotPos_hex_px_box A cs true c₂ b₂)
            · exact disjoint_of_edgeY_ne hi
                (slotPos_hex_ey_box A cs false c₁ a₁) (slotPos_hex_ey_box A cs true c₁ b₁)
                (slotPos_hex_ey_box A cs false c₂ a₂) (slotPos_hex_ey_box A cs true c₂ b₂)
      | seg1Self k₂ h2 => exact hex_vs_seg12 c₁ a₁ b₁ h1 1 (Or.inl rfl) k₂ h2
      | horizTrack k₂ xLo₂ xHi₂ htr2 => exact disjoint_hex_horiz A c₁ a₁ b₁ h1 k₂ xLo₂ xHi₂ htr2 hu hv
      | seg2Self k₂ h2 => exact hex_vs_seg12 c₁ a₁ b₁ h1 2 (Or.inr rfl) k₂ h2
  | seg1Self k₁ h1 =>
      cases b2 with
      | hex c₂ a₂ b₂ _ h2 =>
          rw [disjointSegsIntersect_symm]; exact hex_vs_seg12 c₂ a₂ b₂ h2 1 (Or.inl rfl) k₁ h1
      | seg1Self k₂ h2 =>
          have hne : k₁ ≠ k₂ := fun h => hu (by rw [h1.1, h2.1, h])
          rw [h1.1, h1.2, h2.1, h2.2]
          exact disjoint_of_portX_ne A (fun hp => hne (Prod.mk.inj hp).2)
            (slotPos_seg_px_box A cs false k₁ 1) (slotPos_seg_px_box A cs true k₁ 1)
            (slotPos_seg_px_box A cs false k₂ 1) (slotPos_seg_px_box A cs true k₂ 1)
      | horizTrack k₂ xLo₂ xHi₂ htr2 => exact seg1_vs_horiz k₁ h1 k₂ xLo₂ xHi₂ htr2 hv
      | seg2Self k₂ h2 => exact seg1_vs_seg2 k₁ h1 k₂ h2
  | horizTrack k₁ xLo₁ xHi₁ htr1 =>
      cases b2 with
      | hex c₂ a₂ b₂ _ h2 =>
          rw [disjointSegsIntersect_symm]
          exact disjoint_hex_horiz A c₂ a₂ b₂ h2 k₁ xLo₁ xHi₁ htr1 hu.symm hv.symm
      | seg1Self k₂ h2 =>
          rw [disjointSegsIntersect_symm]
          exact seg1_vs_horiz k₂ h2 k₁ xLo₁ xHi₁ htr1 hv.symm
      | horizTrack k₂ xLo₂ xHi₂ htr2 =>
          by_cases hk : k₁ = k₂
          · subst hk
            have hne_uv : (e₁.u, e₁.v) ≠ (e₂.u, e₂.v) := fun h => hu (Prod.mk.inj h).1
            have hdis := horizTrack_disjoint_of_ne A cs k₁ he1 he2 hne_uv htr1 htr2
            have hx₁lt := htr1.2.1; have hx₂lt := htr2.2.1
            have hx₁u := htr1.2.2.2.2.2.2.1; have hx₁v := htr1.2.2.2.2.2.1
            have hx₂u := htr2.2.2.2.2.2.2.1; have hx₂v := htr2.2.2.2.2.2.1
            exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (by
              rcases hdis with h | h <;> [left; right] <;> omega)
          · have hy₁u := htr1.2.2.2.1; have hy₁v := htr1.2.2.2.2.1
            have hy₂u := htr2.2.2.2.1; have hy₂v := htr2.2.2.2.2.1
            exact disjoint_of_edgeY_ne hk
              (box_of_eq hy₁u) (box_of_eq hy₁v) (box_of_eq hy₂u) (box_of_eq hy₂v)
      | seg2Self k₂ h2 => exact horiz_vs_seg2 k₁ xLo₁ xHi₁ htr1 k₂ h2 hu
  | seg2Self k₁ h1 =>
      cases b2 with
      | hex c₂ a₂ b₂ _ h2 =>
          rw [disjointSegsIntersect_symm]; exact hex_vs_seg12 c₂ a₂ b₂ h2 2 (Or.inr rfl) k₁ h1
      | seg1Self k₂ h2 => rw [disjointSegsIntersect_symm]; exact seg1_vs_seg2 k₂ h2 k₁ h1
      | horizTrack k₂ xLo₂ xHi₂ htr2 =>
          rw [disjointSegsIntersect_symm]
          exact horiz_vs_seg2 k₂ xLo₂ xHi₂ htr2 k₁ h1 hu.symm
      | seg2Self k₂ h2 =>
          have hne : k₁ ≠ k₂ := fun h => hu (by rw [h1.1, h2.1, h])
          rw [h1.1, h1.2, h2.1, h2.2]
          exact disjoint_of_portX_ne A (fun hp => hne (Prod.mk.inj hp).2)
            (slotPos_seg_px_box A cs false k₁ 2) (slotPos_seg_px_box A cs true k₁ 2)
            (slotPos_seg_px_box A cs false k₂ 2) (slotPos_seg_px_box A cs true k₂ 2)

/-- Any two disjoint-endpoint edges of `abpRawEdges A (normCrossings A)` do not intersect. -/
theorem abpRaw_disjoint_no_intersect {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)} (hcs : cs = normCrossings A)
    {e₁ e₂ : RawBipEdge F n A.V A.edges.length cs.length}
    (he1 : e₁ ∈ abpRawEdges A cs) (he2 : e₂ ∈ abpRawEdges A cs)
    (hu : e₁.u ≠ e₂.u) (hv : e₁.v ≠ e₂.v) :
    disjointSegsIntersect (slotPos A cs false e₁.u) (slotPos A cs true e₁.v)
      (slotPos A cs false e₂.u) (slotPos A cs true e₂.v) = false := by
  have g1 := rawEdgeGeom_of_mem A hcs he1
  have g2 := rawEdgeGeom_of_mem A hcs he2
  rcases rawEdgeGeom_bands g1 with b1 | b1 | b1 | ⟨d₁, k₁, yLo₁, yHi₁, hvs1⟩ | b1 <;>
  rcases rawEdgeGeom_bands g2 with b2 | b2 | b2 | ⟨d₂, k₂, yLo₂, yHi₂, hvs2⟩ | b2
  · exact disjoint_b0_b0 A b1 b2 hu hv
  · exact disjoint_b0_b1 A b1 b2 hu hv
  · exact disjointSegsIntersect_of_y_disjoint _ _ _ _
      (Or.inl (by have := band0_y_le b1; have := band2_y_bounds b2; omega))
  · exact disjointSegsIntersect_of_y_disjoint _ _ _ _
      (Or.inl (by have := band0_y_le b1; have := band3_y_ge hvs2; omega))
  · exact disjointSegsIntersect_of_y_disjoint _ _ _ _
      (Or.inl (by have := band0_y_le b1; have := band4_y_ge b2; omega))
  · rw [disjointSegsIntersect_symm]; exact disjoint_b0_b1 A b2 b1 hu.symm hv.symm
  · exact disjoint_b1_b1 A b1 b2 hu hv
  · exact disjoint_b1_b2 A b1 b2 hu hv
  · exact disjointSegsIntersect_of_y_disjoint _ _ _ _
      (Or.inl (by have := band1_y_bounds b1; have := band3_y_ge hvs2; omega))
  · exact disjointSegsIntersect_of_y_disjoint _ _ _ _
      (Or.inl (by have := band1_y_bounds b1; have := band4_y_ge b2; omega))
  · exact disjointSegsIntersect_of_y_disjoint _ _ _ _
      (Or.inr (by have := band2_y_bounds b1; have := band0_y_le b2; omega))
  · rw [disjointSegsIntersect_symm]; exact disjoint_b1_b2 A b2 b1 hu.symm hv.symm
  · exact disjoint_b2_b2 A b1 b2 hu
  · exact disjoint_b2_b3 A b1 hvs2 hu hv
  · exact disjointSegsIntersect_of_y_disjoint _ _ _ _
      (Or.inl (by have := band2_y_bounds b1; have := band4_y_ge b2; omega))
  · exact disjointSegsIntersect_of_y_disjoint _ _ _ _
      (Or.inr (by have := band3_y_ge hvs1; have := band0_y_le b2; omega))
  · exact disjointSegsIntersect_of_y_disjoint _ _ _ _
      (Or.inr (by have := band3_y_ge hvs1; have := band1_y_bounds b2; omega))
  · rw [disjointSegsIntersect_symm]; exact disjoint_b2_b3 A b2 hvs1 hu.symm hv.symm
  · exact disjoint_b3_b3 A he1 he2 hvs1 hvs2 hu
  · exact disjoint_b3_b4 A hcs hvs1 b2 hu hv
  · exact disjointSegsIntersect_of_y_disjoint _ _ _ _
      (Or.inr (by have := band4_y_ge b1; have := band0_y_le b2; omega))
  · exact disjointSegsIntersect_of_y_disjoint _ _ _ _
      (Or.inr (by have := band4_y_ge b1; have := band1_y_bounds b2; omega))
  · exact disjointSegsIntersect_of_y_disjoint _ _ _ _
      (Or.inr (by have := band4_y_ge b1; have := band2_y_bounds b2; omega))
  · rw [disjointSegsIntersect_symm]; exact disjoint_b3_b4 A hcs hvs2 b1 hu.symm hv.symm
  · exact disjoint_b4_b4 A hcs he1 he2 b1 b2 hu hv
private theorem mem_allUnorderedPairs {α : Type} :
    ∀ {l : List α} {p₁ p₂ : α}, l.Nodup → (p₁, p₂) ∈ allUnorderedPairs l →
      p₁ ∈ l ∧ p₂ ∈ l ∧ p₁ ≠ p₂
  | [], _, _, _, h => by simp [allUnorderedPairs] at h
  | a :: as, p₁, p₂, hnd, h => by
      obtain ⟨ha, has⟩ := List.nodup_cons.mp hnd
      dsimp only [allUnorderedPairs] at h
      rcases List.mem_append.mp h with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨y, hy, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hy, fun h' => ha (h' ▸ hy)⟩
      · obtain ⟨hm1, hm2, hne⟩ := mem_allUnorderedPairs has h2
        exact ⟨List.mem_cons_of_mem _ hm1, List.mem_cons_of_mem _ hm2, hne⟩

/-- Zero-crossing straight-line planar embedding theorem for `abpBipEdges A (normCrossings A)`:
certifies both `ValidDrawing` and `crossingCount = 0` over `[CommRing F]`. -/
theorem abpBipEdges_planar {F : Type} [CommRing F] {n : Nat} (A : NormABP F n) :
    let cs := normCrossings A
    ValidDrawing (bipSimpleGraph (abpBipEdges A cs)) (abpPos A cs) ∧
    crossingCount (bipSimpleGraph (abpBipEdges A cs)) (abpPos A cs) = 0 := by
  let cs := normCrossings A
  have hnd := normCrossings_nodup A
  have hcs : cs = normCrossings A := rfl
  refine ⟨⟨fun u v huv heq => huv (abpPos_inj A cs hnd heq), fun p hp w hw1 hw2 => ?_⟩, ?_⟩
  · obtain ⟨e, he, hp1, hp2⟩ := mem_orderedEdges_bipSimpleGraph A cs hp
    let m := sideCard A.V A.edges.length cs.length
    have he1 : p.1 = ⟨(sideToFin e.u).val, by rw [← hp1]; exact p.1.isLt⟩ := Fin.ext hp1
    have he2 : p.2 = ⟨m + (sideToFin e.v).val, by rw [← hp2]; exact p.2.isLt⟩ :=
      Fin.ext hp2
    rw [he1, he2, abpPos_left A cs e.u, abpPos_right A cs e.v]
    dsimp only [abpPos]
    have hm : w.val < 2 * m := by dsimp [m]; exact w.isLt
    by_cases hw : w.val < m
    · rw [dite_eq_left hw]
      refine abpRaw_no_vertex_on_edge A hcs e he false (finToSide ⟨w.val, hw⟩) ?_
        (fun h => Bool.false_ne_true h.1)
      rintro ⟨_, hwe⟩
      apply hw1
      rw [he1]
      have hst := congrArg sideToFin hwe
      have hr := (sideEquiv A.V A.edges.length cs.length).right_inv ⟨w.val, hw⟩
      change sideToFin (finToSide ⟨w.val, hw⟩) = ⟨w.val, hw⟩ at hr
      rw [hr] at hst
      have hval := congrArg Fin.val hst
      dsimp only at hval
      exact Fin.ext hval
    · rw [dite_eq_right hw]
      refine abpRaw_no_vertex_on_edge A hcs e he true (finToSide ⟨w.val - m, by omega⟩)
        (fun h => Bool.false_ne_true h.1.symm) ?_
      rintro ⟨_, hwe⟩
      apply hw2
      rw [he2]
      have hst := congrArg sideToFin hwe
      have hr := (sideEquiv A.V A.edges.length cs.length).right_inv ⟨w.val - m, by omega⟩
      change sideToFin (finToSide ⟨w.val - m, by omega⟩) = ⟨w.val - m, by omega⟩ at hr
      rw [hr] at hst
      have hval := congrArg Fin.val hst
      dsimp only at hval
      exact Fin.ext (by omega)
  · dsimp only [crossingCount]
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    rintro ⟨p₁, p₂⟩ hpair
    obtain ⟨hp1, hp2, hne_p⟩ :=
      mem_allUnorderedPairs (PNP.GraphKColoringCNFCore.nodup_orderedEdges _) hpair
    obtain ⟨e₁, he1, h11, h12⟩ := mem_orderedEdges_bipSimpleGraph A cs hp1
    obtain ⟨e₂, he2, h21, h22⟩ := mem_orderedEdges_bipSimpleGraph A cs hp2
    let m := sideCard A.V A.edges.length cs.length
    have h1a : p₁.1 = ⟨(sideToFin e₁.u).val, by rw [← h11]; exact p₁.1.isLt⟩ :=
      Fin.ext h11
    have h1b : p₁.2 = ⟨m + (sideToFin e₁.v).val, by rw [← h12]; exact p₁.2.isLt⟩ :=
      Fin.ext h12
    have h2a : p₂.1 = ⟨(sideToFin e₂.u).val, by rw [← h21]; exact p₂.1.isLt⟩ :=
      Fin.ext h21
    have h2b : p₂.2 = ⟨m + (sideToFin e₂.v).val, by rw [← h22]; exact p₂.2.isLt⟩ :=
      Fin.ext h22
    have hne_uv : (e₁.u, e₁.v) ≠ (e₂.u, e₂.v) := fun heq => by
      apply hne_p
      obtain ⟨hu_eq, hv_eq⟩ := Prod.mk.inj heq
      ext <;> [exact h11.trans (by rw [hu_eq, h21]); exact h12.trans (by rw [hv_eq, h22])]
    have hne12 : p₁.1 ≠ p₂.2 := fun heq => by
      have hv := congrArg Fin.val heq
      have hlt := (sideToFin e₁.u).isLt
      omega
    have hne21 : p₁.2 ≠ p₂.1 := fun heq => by
      have hv := congrArg Fin.val heq
      have hlt := (sideToFin e₂.u).isLt
      omega
    dsimp only [edgesIntersect]
    rw [beq_false_of_ne hne12, beq_false_of_ne hne21]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [h1a, h1b, h2a, h2b, abpPos_left A cs e₁.u, abpPos_right A cs e₁.v,
      abpPos_left A cs e₂.u, abpPos_right A cs e₂.v]
    by_cases hu_eq : e₁.u = e₂.u
    · have hp11 : p₁.1 = p₂.1 := Fin.ext (h11.trans (by rw [hu_eq, h21]))
      rw [h1a, h2a] at hp11
      simp only [beq_iff_eq.mpr hp11, ↓reduceIte]
      rw [abpRaw_shared_u_no_overlap A hcs he1 he2 hu_eq fun hv_eq =>
        hne_uv (Prod.ext hu_eq hv_eq)]
      decide
    · have hp11 : p₁.1 ≠ p₂.1 := fun heq => hu_eq
        ((sideEquiv A.V A.edges.length cs.length).injective
          (Fin.ext (h11.symm.trans ((congrArg Fin.val heq).trans h21))))
      rw [h1a, h2a] at hp11
      simp only [beq_false_of_ne hp11, Bool.false_eq_true, ↓reduceIte]
      by_cases hv_eq : e₁.v = e₂.v
      · have hp22 : p₁.2 = p₂.2 := Fin.ext (h12.trans (by rw [hv_eq, h22]))
        rw [h1b, h2b] at hp22
        simp only [beq_iff_eq.mpr hp22, ↓reduceIte]
        rw [abpRaw_shared_v_no_overlap A hcs he1 he2 hv_eq hu_eq]
        decide
      · have hp22 : p₁.2 ≠ p₂.2 := fun heq => hv_eq
          ((sideEquiv A.V A.edges.length cs.length).injective
            (Fin.ext (by
              have hval := congrArg Fin.val heq
              rw [h12, h22] at hval
              change (sideToFin e₁.v).val = (sideToFin e₂.v).val
              omega)))
        rw [h1b, h2b] at hp22
        simp only [beq_false_of_ne hp22, Bool.false_eq_true, ↓reduceIte]
        rw [abpRaw_disjoint_no_intersect A hcs he1 he2 hu_eq hv_eq]
        decide

end PNP.HexPlanarGeometryCore
