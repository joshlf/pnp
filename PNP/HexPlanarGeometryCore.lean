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

private theorem segsOverlapAtShared_symm (s a b : GridPoint) :
    segsOverlapAtShared s a b = segsOverlapAtShared s b a := by
  dsimp only [segsOverlapAtShared]
  rw [decide_eq_decide]
  have hor : orient2 s a b = - orient2 s b a := by dsimp only [orient2]; ring
  constructor <;> rintro ⟨ho, hd⟩ <;> refine ⟨?_, ?_⟩ <;> linarith

private theorem disjointSegsIntersect_symm (p₁ q₁ p₂ q₂ : GridPoint) :
    disjointSegsIntersect p₁ q₁ p₂ q₂ = disjointSegsIntersect p₂ q₂ p₁ q₁ := by
  dsimp only [disjointSegsIntersect]
  have hbox : decide (min p₁.x q₁.x ≤ max p₂.x q₂.x ∧ min p₂.x q₂.x ≤ max p₁.x q₁.x ∧
      min p₁.y q₁.y ≤ max p₂.y q₂.y ∧ min p₂.y q₂.y ≤ max p₁.y q₁.y) =
      decide (min p₂.x q₂.x ≤ max p₁.x q₁.x ∧ min p₁.x q₁.x ≤ max p₂.x q₂.x ∧
      min p₂.y q₂.y ≤ max p₁.y q₁.y ∧ min p₁.y q₁.y ≤ max p₂.y q₂.y) := by
    rw [decide_eq_decide]; tauto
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
      rw [decide_eq_decide]; tauto
    rw [hprop]
    simp only [Bool.or_left_comm, Bool.or_comm]

/-! ## Section 2: Vertex-on-Edge Non-Collinearity (`abpRaw_no_vertex_on_edge`) -/

/-- No vertex of `abpBipEdges A cs` lies on the closed straight segment of a non-incident edge. -/
theorem abpRaw_no_vertex_on_edge {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)} (hcs : cs = normCrossings A)
    (e : RawBipEdge F n A.V A.edges.length cs.length) (he : e ∈ abpRawEdges A cs)
    (isW : Bool) (sw : SideSlot A.V A.edges.length cs.length)
    (hneU : ¬ (isW = false ∧ sw = e.u)) (hneV : ¬ (isW = true ∧ sw = e.v)) :
    onClosedSeg (slotPos A cs false e.u) (slotPos A cs true e.v) (slotPos A cs isW sw) = false := by
  have hS : 60 ≤ vertStride A.edges.length := by dsimp only [vertStride]; omega
  have hV := A.hV
  rcases rawEdgeGeom_of_mem A hcs he with
    ⟨v, hv1, hv2, hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ |
    ⟨c, a, b, hhex, hu, hv⟩ | ⟨k, u, hk, hu, hv⟩ | ⟨k, hu, hv⟩ |
    ⟨d, k, yLo, yHi, hvs⟩ | ⟨k, hu, hv⟩ | ⟨k, xLo, xHi, htr⟩ |
    ⟨k, hu, hv⟩ | ⟨k, hu, hv⟩ | ⟨k, v, hk, hu, hv⟩
  · rw [hu, hv]
    have hy0 : (slotPos A cs false (.v v)).y = 0 := rfl
    have hy1 : (slotPos A cs true (.v v)).y = 0 := rfl
    have hx0 : (slotPos A cs false (.v v)).x = (v.val : Int) * vertStride A.edges.length := by
      dsimp only [slotPos]; simp
    have hx1 : (slotPos A cs true (.v v)).x =
        (v.val : Int) * vertStride A.edges.length + 10 := by
      dsimp only [slotPos]; simp
    rcases slotPos_y_trichotomy A cs isW sw with
      ⟨_, hby⟩ | ⟨v', rfl, hvy⟩ | ⟨_, _, _, _, hsy | hsy⟩ | ⟨h37, _⟩
    · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by omega))
    · by_cases hv_eq : v' = v
      · subst hv_eq; cases isW
        · exact absurd ⟨rfl, hu.symm⟩ hneU
        · exact absurd ⟨rfl, hv.symm⟩ hneV
      · have hxv' := (vloop_y A cs isW v').2
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hv_eq) with hlt | hgt
        · have hm := nat_mul_sep (S := vertStride A.edges.length) hlt
          rw [Nat.add_mul, Nat.one_mul] at hm
          exact onClosedSeg_of_x_out _ _ _ (Or.inl (by
            rw [hx0, hx1]; cases isW <;> simp at hxv' <;> rw [hxv'] <;> omega))
        · have hm := nat_mul_sep (S := vertStride A.edges.length) hgt
          rw [Nat.add_mul, Nat.one_mul] at hm
          exact onClosedSeg_of_x_out _ _ _ (Or.inr (by
            rw [hx0, hx1]; cases isW <;> simp at hxv' <;> rw [hxv'] <;> omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by omega))
  · rw [hu, hv]
    have hy0 : (slotPos A cs false .back).y = -20 := rfl
    have hy1 : (slotPos A cs true (.v ⟨A.V - 1, by omega⟩)).y = 0 := rfl
    have hx0 : (slotPos A cs false .back).x =
        ((A.V - 1 : Nat) : Int) * vertStride A.edges.length + 10 := rfl
    have hx1 : (slotPos A cs true (.v ⟨A.V - 1, by omega⟩)).x =
        ((A.V - 1 : Nat) : Int) * vertStride A.edges.length + 10 := by
      dsimp only [slotPos]; simp
    rcases slotPos_y_trichotomy A cs isW sw with
      ⟨rfl, _⟩ | ⟨v', rfl, _⟩ | ⟨_, _, _, _, hsy | hsy⟩ | ⟨h37, _⟩
    · cases isW
      · exact absurd ⟨rfl, hu.symm⟩ hneU
      · refine onClosedSeg_of_x_out _ _ _ (Or.inl ?_)
        have hbx : (slotPos A cs true .back).x = 0 := rfl
        have hV1 : (1 : Int) ≤ ((A.V - 1 : Nat) : Int) * vertStride A.edges.length := by
          have : 1 ≤ A.V - 1 := by omega
          nlinarith
        omega
    · by_cases hv_top : v'.val = A.V - 1 ∧ isW = true
      · rcases hv_top with ⟨hvt, rfl⟩
        exact absurd ⟨rfl, by rw [hv]; congr 1; exact Fin.ext hvt⟩ hneV
      · have hxv' := (vloop_y A cs isW v').2
        by_cases hlt : v'.val < A.V - 1
        · have hm := nat_mul_sep (S := vertStride A.edges.length) hlt
          rw [Nat.add_mul, Nat.one_mul] at hm
          exact onClosedSeg_of_x_out _ _ _ (Or.inl (by
            rw [hx0, hx1]; cases isW <;> simp at hxv' <;> rw [hxv'] <;> omega))
        · have hveq : v'.val = A.V - 1 := by omega
          have hwf : isW = false := by cases isW <;> simp_all
          subst hwf; simp at hxv'
          exact onClosedSeg_of_x_out _ _ _ (Or.inl (by rw [hx0, hx1, hxv', hveq]; omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by omega))
  · rw [hu, hv]
    have hy0 : (slotPos A cs false .back).y = -20 := rfl
    have hy1 : (slotPos A cs true .back).y = -20 := rfl
    rcases slotPos_y_trichotomy A cs isW sw with
      ⟨rfl, _⟩ | ⟨_, _, hvy⟩ | ⟨_, _, _, _, hsy | hsy⟩ | ⟨h37, _⟩
    · cases isW <;> [exact absurd ⟨rfl, hu.symm⟩ hneU; exact absurd ⟨rfl, hv.symm⟩ hneV]
    · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by omega))
  · rw [hu, hv]
    have hy0 : (slotPos A cs false (.v ⟨0, by omega⟩)).y = 0 := rfl
    have hy1 : (slotPos A cs true .back).y = -20 := rfl
    have hx0 : (slotPos A cs false (.v ⟨0, by omega⟩)).x = 0 := by dsimp only [slotPos]; simp
    have hx1 : (slotPos A cs true .back).x = 0 := rfl
    rcases slotPos_y_trichotomy A cs isW sw with
      ⟨rfl, _⟩ | ⟨v', rfl, _⟩ | ⟨_, _, _, _, hsy | hsy⟩ | ⟨h37, _⟩
    · cases isW
      · refine onClosedSeg_of_x_out _ _ _ (Or.inr ?_)
        have hbx : (slotPos A cs false .back).x =
            ((A.V - 1 : Nat) : Int) * vertStride A.edges.length + 10 := rfl
        have hV1 : (1 : Int) ≤ ((A.V - 1 : Nat) : Int) * vertStride A.edges.length := by
          have : 1 ≤ A.V - 1 := by omega
          nlinarith
        omega
      · exact absurd ⟨rfl, hv.symm⟩ hneV
    · by_cases hv0 : v'.val = 0 ∧ isW = false
      · rcases hv0 with ⟨hvz, rfl⟩
        exact absurd ⟨rfl, by rw [hu]; congr 1; exact Fin.ext hvz⟩ hneU
      · have hxv' := (vloop_y A cs isW v').2
        by_cases hz : v'.val = 0
        · have hwt : isW = true := by cases isW <;> simp_all
          subst hwt; simp at hxv'
          exact onClosedSeg_of_x_out _ _ _ (Or.inr (by rw [hz] at hxv'; omega))
        · have hm : vertStride A.edges.length ≤ v'.val * vertStride A.edges.length := by
            simpa [Nat.one_mul] using Nat.mul_le_mul_right (vertStride A.edges.length) (by omega : 1 ≤ v'.val)
          exact onClosedSeg_of_x_out _ _ _ (Or.inr (by cases isW <;> simp at hxv' <;> omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by omega))
  · rw [hu, hv]
    have hb1 := slotPos_hex_box A cs false c a
    have hb2 := slotPos_hex_box A cs true c b
    dsimp only at hb1 hb2
    by_cases hbox : (crossX A cs[c.val] : Int) - 3 ≤ (slotPos A cs isW sw).x ∧
        (slotPos A cs isW sw).x ≤ (crossX A cs[c.val] : Int) + 3 ∧
        (crossY A cs[c.val] : Int) - 3 ≤ (slotPos A cs isW sw).y ∧
        (slotPos A cs isW sw).y ≤ (crossY A cs[c.val] : Int) + 3
    · obtain ⟨p, rfl⟩ := slotPos_hex_of_box A hcs c isW sw hbox.1 hbox.2.1 hbox.2.2.1 hbox.2.2.2
      let wIdx : Fin 6 := if isW then ⟨3 + p.val, by omega⟩ else ⟨p.val, by omega⟩
      have hne_a : wIdx ≠ ⟨a.val, by omega⟩ := fun h => by
        cases isW
        · simp [wIdx, Fin.ext_iff] at h
          exact hneU ⟨rfl, by rw [hu]; congr 1; exact Fin.ext h⟩
        · simp [wIdx, Fin.ext_iff] at h; omega
      have hne_b : wIdx ≠ ⟨3 + b.val, by omega⟩ := fun h => by
        cases isW
        · simp [wIdx, Fin.ext_iff] at h; omega
        · simp [wIdx, Fin.ext_iff] at h
          exact hneV ⟨rfl, by rw [hv]; congr 1; exact Fin.ext (by omega)⟩
      have hsh : onClosedSeg (slotPos A cs false (.hex c a)) (slotPos A cs true (.hex c b))
          (slotPos A cs isW (.hex c p)) =
          onClosedSeg (hexGadgetPos cs[c.val].isDrop ⟨a.val, by omega⟩)
            (hexGadgetPos cs[c.val].isDrop ⟨3 + b.val, by omega⟩)
            (hexGadgetPos cs[c.val].isDrop wIdx) := by
        rw [← onClosedSeg_shift (-(crossX A cs[c.val] : Int)) (-(crossY A cs[c.val] : Int))]
        congr 1 <;>
        · rw [slotPos_hex_eq_add]
          cases isW <;>
            simp [shiftPt, hexGadgetPos, wIdx, show ¬ (3 + b.val < 3) by omega,
              show ¬ (3 + p.val < 3) by omega]
      rw [hsh]
      have ha_lt := a.isLt; have hb_lt := b.isLt
      exact (hexGadget_internal_no_hit cs[c.val].isDrop).2 ⟨a.val, by omega⟩ ⟨3 + b.val, by omega⟩
        wIdx hhex (Fin.lt_def.mpr (by dsimp; omega)) hne_a hne_b
    · by_cases hx1 : (slotPos A cs isW sw).x < (crossX A cs[c.val] : Int) - 3 ∨
          (crossX A cs[c.val] : Int) + 3 < (slotPos A cs isW sw).x
      · exact onClosedSeg_of_x_out _ _ _ (by rcases hx1 with h | h <;> [left; right] <;> omega)
      · exact onClosedSeg_of_y_out _ _ _ (by
          have hy1 : (slotPos A cs isW sw).y < (crossY A cs[c.val] : Int) - 3 ∨
              (crossY A cs[c.val] : Int) + 3 < (slotPos A cs isW sw).y := by omega
          rcases hy1 with h | h <;> [left; right] <;> omega)
  · rw [hu, hv]
    have hfb := fanOut_x_bounds A k
    have hux : (u.val : Int) * vertStride A.edges.length + 10 < edgeXp A k := by
      rw [hk]; exact Int.ofNat_lt.mpr hfb.2.2.2
    have hax : (slotPos A cs false (.seg k 0)).x = edgeXp A k := rfl
    have hay : (slotPos A cs false (.seg k 0)).y = 10 := rfl
    have hbx : (slotPos A cs true (.v u)).x =
        (u.val : Int) * vertStride A.edges.length + 10 := by dsimp only [slotPos]; simp
    have hby : (slotPos A cs true (.v u)).y = 0 := rfl
    rcases slotPos_y_trichotomy A cs isW sw with
      ⟨_, hwy⟩ | ⟨v', rfl, hvy⟩ | ⟨k', s', rfl, hs03, hsy | hsy⟩ | ⟨h37, _⟩
    · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by omega))
    · have hxv' := (vloop_y A cs isW v').2
      by_cases hx : (slotPos A cs isW (.v v')).x = (u.val : Int) * vertStride A.edges.length + 10
      · have hv_eq : v' = u := by
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h1 <;>
            (have hm := nat_mul_sep (S := vertStride A.edges.length) h1
             rw [Nat.add_mul, Nat.one_mul] at hm
             cases isW <;> simp at hxv' <;> omega)
        subst hv_eq; cases isW
        · simp at hxv'; omega
        · exact absurd ⟨rfl, hv.symm⟩ hneV
      · refine onClosedSeg_of_orient_ne _ _ _ ?_
        dsimp only [orient2]; rw [hax, hay, hbx, hby, hvy]; omega
    · by_cases hx : (slotPos A cs isW (.seg k' s')).x = edgeXp A k
      · have hport : (decide (s'.val ≥ 2), k') = (false, k) := by
          by_contra hne
          have hsep := portX_sep A _ _ _ _ hne
          have hb := slotPos_seg_box A cs isW k' s'
          simp only [portX, Bool.false_eq_true, ↓reduceIte] at hsep hb ⊢; omega
        obtain ⟨_, hk_eq⟩ := Prod.mk.inj hport; subst hk_eq
        rcases hs03 with hs0 | hs3
        · have hs'0 : s' = 0 := Fin.ext hs0; subst hs'0
          cases isW
          · exact absurd ⟨rfl, hu.symm⟩ hneU
          · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by
              have : (slotPos A cs true (.seg k' 0)).y = 12 := rfl; omega))
        · exfalso; have hs2 : decide (s'.val ≥ 2) = true := decide_eq_true (by omega)
          rw [hs2] at hport; cases hport
      · rcases hs03 with hs0 | hs3 <;> cases isW
        · refine onClosedSeg_of_orient_ne _ _ _ ?_
          have hsy0 : (slotPos A cs false (.seg k' s')).y = 10 := by
            have hs'0 : s' = 0 := Fin.ext hs0; subst hs'0; rfl
          dsimp only [orient2]; rw [hax, hay, hbx, hby, hsy0]; omega
        · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by
            have : (slotPos A cs true (.seg k' s')).y = 12 := by
              have hs'0 : s' = 0 := Fin.ext hs0; subst hs'0; rfl
            omega))
        · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by
            have : (slotPos A cs false (.seg k' s')).y = 12 := by
              have hs'3 : s' = 3 := Fin.ext hs3; subst hs'3; rfl
            omega))
        · refine onClosedSeg_of_orient_ne _ _ _ ?_
          have hsy3 : (slotPos A cs true (.seg k' s')).y = 10 := by
            have hs'3 : s' = 3 := Fin.ext hs3; subst hs'3; rfl
          dsimp only [orient2]; rw [hax, hay, hbx, hby, hsy3]; omega
    · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by omega))
  · rw [hu, hv]
    have hx0 : (slotPos A cs false (.seg k 0)).x = edgeXp A k := rfl
    have hy0 : (slotPos A cs false (.seg k 0)).y = 10 := rfl
    have hx1 : (slotPos A cs true (.seg k 0)).x = edgeXp A k := rfl
    have hy1 : (slotPos A cs true (.seg k 0)).y = 12 := rfl
    rcases slotPos_y_trichotomy A cs isW sw with
      ⟨_, hby⟩ | ⟨_, _, hvy⟩ | ⟨k', s', rfl, hs03, hsy | hsy⟩ | ⟨h37, _⟩
    · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by omega))
    · have hb := slotPos_seg_box A cs isW k' s'; dsimp only at hb
      by_cases hport : (decide (s'.val ≥ 2), k') = (false, k)
      · obtain ⟨_, hk_eq⟩ := Prod.mk.inj hport; subst hk_eq
        have hs0 : s' = 0 := Fin.ext (by
          rcases hs03 with h | h; exact h
          exfalso; have : decide (s'.val ≥ 2) = true := decide_eq_true (by omega)
          rw [this] at hport; cases hport)
        subst hs0
        cases isW <;> [exact absurd ⟨rfl, hu.symm⟩ hneU; exact absurd ⟨rfl, hv.symm⟩ hneV]
      · have hsep := portX_sep A _ _ _ _ hport
        simp only [portX] at hsep hb
        exact onClosedSeg_of_x_out _ _ _ (by
          rw [hx0, hx1]; simp only [lt_min_iff, max_lt_iff]
          rcases hsep with h | h <;> [left; right] <;> (split_ifs at * <;> omega))
    · have hb := slotPos_seg_box A cs isW k' s'; dsimp only at hb
      by_cases hport : (decide (s'.val ≥ 2), k') = (false, k)
      · obtain ⟨_, hk_eq⟩ := Prod.mk.inj hport; subst hk_eq
        have hs0 : s' = 0 := Fin.ext (by
          rcases hs03 with h | h; exact h
          exfalso; have : decide (s'.val ≥ 2) = true := decide_eq_true (by omega)
          rw [this] at hport; cases hport)
        subst hs0
        cases isW <;> [exact absurd ⟨rfl, hu.symm⟩ hneU; exact absurd ⟨rfl, hv.symm⟩ hneV]
      · have hsep := portX_sep A _ _ _ _ hport
        simp only [portX] at hsep hb
        exact onClosedSeg_of_x_out _ _ _ (by
          rw [hx0, hx1]; simp only [lt_min_iff, max_lt_iff]
          rcases hsep with h | h <;> [left; right] <;> (split_ifs at * <;> omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by omega))
  · obtain ⟨hyLo, hy4, hyHi, hxu, hxv, hyuv, hskip, hLo, hHi, _⟩ := hvs
    rcases slotPos_y_trichotomy A cs isW sw with
      ⟨_, hby⟩ | ⟨_, _, hvy⟩ | ⟨k', s', rfl, hs03, hsy⟩ |
      ⟨h37, ⟨k', s', rfl, hs12, hsy⟩ | ⟨c, p, rfl⟩⟩
    · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by
        cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at hyuv <;> omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by
        cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at hyuv <;> omega))
    · by_cases hx : (slotPos A cs isW (.seg k' s')).x = portX A d k
      · have hport : (decide (s'.val ≥ 2), k') = (d, k) := by
          by_contra hne; have hsep := portX_sep A _ _ _ _ hne
          have hb := slotPos_seg_box A cs isW k' s'
          dsimp only [portX] at hx hsep hb; split_ifs at hx hsep hb <;> omega
        obtain ⟨hd_eq, hk_eq⟩ := Prod.mk.inj hport; subst hk_eq
        rcases hsy with h10 | h12
        · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by
            cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at hyuv <;> omega))
        · by_cases hy_eq : yLo = 12
          · rcases d with _ | _
            · have hs0 : s' = 0 := Fin.ext (by rcases hs03 with h | h; exact h; simp [h] at hd_eq)
              subst hs0
              have hw : isW = true := by cases isW <;> [simp [slotPos] at h12; rfl]
              subst hw
              exact absurd ⟨rfl, ((hLo yLo rfl).1.mp hy_eq).symm⟩ hneV
            · have hs3 : s' = 3 := Fin.ext (by rcases hs03 with h | h; simp [h] at hd_eq; exact h)
              subst hs3
              have hf : isW = false := by cases isW <;> [rfl; simp [slotPos] at h12]
              subst hf
              exact absurd ⟨rfl, ((hLo yLo rfl).1.mp hy_eq).symm⟩ hneU
          · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by
              cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at hyuv <;> omega))
      · exact onClosedSeg_of_x_out _ _ _ (by rcases lt_or_gt_of_ne hx with h | h <;> [left; right] <;> omega)
    · by_cases hx : (slotPos A cs isW (.seg k' s')).x = portX A d k
      · have hport : (decide (s'.val ≥ 2), k') = (d, k) := by
          by_contra hne; have hsep := portX_sep A _ _ _ _ hne
          have hb := slotPos_seg_box A cs isW k' s'
          dsimp only [portX] at hx hsep hb; split_ifs at hx hsep hb <;> omega
        obtain ⟨hd_eq, hk_eq⟩ := Prod.mk.inj hport; subst hk_eq
        by_cases hy_eq : (slotPos A cs isW (.seg k' s')).y = yHi
        · have hyHi_e : yHi = (edgeY k'.val : Int) - 1 := by omega
          have hsy_e : (slotPos A cs isW (.seg k' s')).y = (edgeY k'.val : Int) - 1 := by omega
          rcases d with _ | _
          · have hs1 : s' = 1 := Fin.ext (by rcases hs12 with h | h; exact h; simp [h] at hd_eq)
            subst hs1
            have hf : isW = false := by cases isW <;> [rfl; (simp [slotPos] at hsy_e; omega)]
            subst hf
            exact absurd ⟨rfl, ((hHi yHi rfl).1.mp hyHi_e).symm⟩ hneU
          · have hs2 : s' = 2 := Fin.ext (by rcases hs12 with h | h; simp [h] at hd_eq; exact h)
            subst hs2
            have ht : isW = true := by cases isW <;> [(simp [slotPos] at hsy_e; omega); rfl]
            subst ht
            exact absurd ⟨rfl, ((hHi yHi rfl).1.mp hyHi_e).symm⟩ hneV
        · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by
            cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at hyuv <;> omega))
      · exact onClosedSeg_of_x_out _ _ _ (by rcases lt_or_gt_of_ne hx with h | h <;> [left; right] <;> omega)
    · by_cases hx : (slotPos A cs isW (.hex c p)).x = portX A d k
      · obtain ⟨hp1, hck, hcd⟩ := hex_x_zero_of_eq_portX A cs c p isW d k hx
        have hp_eq : p = 1 := Fin.ext hp1; subst hp_eq
        have hypos : (slotPos A cs isW (.hex c 1)).y = (crossY A cs[c.val] : Int) + 3 ∨
            (slotPos A cs isW (.hex c 1)).y = (crossY A cs[c.val] : Int) - 3 := by
          rw [slotPos_hex_eq_add]; cases isW <;> cases hd' : cs[c.val].isDrop <;>
            simp [hexLocalPt, crossY] <;> omega
        rcases hskip c hck hcd with hlo | hhi
        · by_cases hy_e : (slotPos A cs isW (.hex c 1)).y = yLo
          · have hyloc : yLo = (crossY A cs[c.val] : Int) + 3 := by omega
            have hyeq3 : (slotPos A cs isW (.hex c 1)).y = (crossY A cs[c.val] : Int) + 3 := by omega
            have he_end := (hLo yLo rfl).2 c hck hcd hyloc
            rw [slotPos_hex_eq_add] at hyeq3
            rcases d with _ | _
            · have ht : isW = true := by
                cases isW <;> [ (simp [hexLocalPt, crossY, hcd] at hyeq3; try omega); rfl ]
              subst ht; exact absurd ⟨rfl, he_end.symm⟩ hneV
            · have hf : isW = false := by
                cases isW <;> [ rfl; (simp [hexLocalPt, crossY, hcd] at hyeq3; try omega) ]
              subst hf; exact absurd ⟨rfl, he_end.symm⟩ hneU
          · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by
              cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at hyuv <;>
                rcases hypos with h | h <;> omega))
        · by_cases hy_e : (slotPos A cs isW (.hex c 1)).y = yHi
          · have yhiloc : yHi = (crossY A cs[c.val] : Int) - 3 := by omega
            have hyeq3 : (slotPos A cs isW (.hex c 1)).y = (crossY A cs[c.val] : Int) - 3 := by omega
            have he_end := (hHi yHi rfl).2 c hck hcd yhiloc
            rw [slotPos_hex_eq_add] at hyeq3
            rcases d with _ | _
            · have hf : isW = false := by cases isW <;> [ rfl; (simp [hexLocalPt, crossY, hcd] at hyeq3; omega) ]
              subst hf; exact absurd ⟨rfl, he_end.symm⟩ hneU
            · have ht : isW = true := by cases isW <;> [ (simp [hexLocalPt, crossY, hcd] at hyeq3; omega); rfl ]
              subst ht; exact absurd ⟨rfl, he_end.symm⟩ hneV
          · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by
              cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at hyuv <;>
                rcases hypos with h | h <;> omega))
      · exact onClosedSeg_of_x_out _ _ _ (by rcases lt_or_gt_of_ne hx with h | h <;> [left; right] <;> omega)
  · rw [hu, hv]
    have hyk : 40 ≤ (edgeY k.val : Int) := by dsimp only [edgeY]; omega
    have hx0 : (slotPos A cs false (.seg k 1)).x = edgeXp A k := rfl
    have hx1 : (slotPos A cs true (.seg k 1)).x = (edgeXp A k : Int) + 2 := rfl
    have hy0 : (slotPos A cs false (.seg k 1)).y = (edgeY k.val : Int) - 1 := rfl
    have hy1 : (slotPos A cs true (.seg k 1)).y = edgeY k.val := rfl
    rcases slotPos_y_trichotomy A cs isW sw with
      ⟨_, hby⟩ | ⟨_, _, hvy⟩ | ⟨_, _, _, _, hsy | hsy⟩ |
      ⟨h37, ⟨k', s', rfl, hs12, hsy⟩ | ⟨c, p, rfl⟩⟩
    · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by omega))
    · by_cases hk_eq : k' = k
      · subst hk_eq
        rcases hs12 with hs1 | hs2
        · have hse : s' = 1 := Fin.ext hs1; subst hse
          cases isW <;> [exact absurd ⟨rfl, hu.symm⟩ hneU; exact absurd ⟨rfl, hv.symm⟩ hneV]
        · have hse : s' = 2 := Fin.ext hs2; subst hse
          have hb := portX_sep A false true k' k' (fun h => by cases (Prod.mk.inj h).1)
          have hbx := slotPos_seg_box A cs isW k' 2
          have := edgeXp_lt_edgeXq A k'
          simp only [portX, Bool.false_eq_true, ↓reduceIte] at hb hbx
          have hcond : decide ((2 : Fin 4).val ≥ 2) = true := rfl
          rw [hcond] at hbx; simp only [↓reduceIte] at hbx
          exact onClosedSeg_of_x_out _ _ _ (Or.inr (by
            rw [hx0, hx1]; simp only [max_lt_iff]; omega))
      · have hdy : (edgeY k'.val : Int) + 20 ≤ edgeY k.val ∨
            (edgeY k.val : Int) + 20 ≤ edgeY k'.val := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk_eq) with h | h <;>
            [left; right] <;> exact edgeY_lt_add_20 _ _ h
        exact onClosedSeg_of_y_out _ _ _ (by rcases hdy with h | h <;> [left; right] <;> omega)
    · have hbx := slotPos_hex_box A cs isW c p; dsimp only at hbx
      by_cases hport : (cs[c.val].isDrop, cs[c.val].k) = (false, k)
      · have hdy := edgeY_lt_add_20 _ _ ((Prod.mk.inj hport).2 ▸ cs[c.val].hik)
        dsimp only [crossY] at hbx
        exact onClosedSeg_of_y_out _ _ _ (Or.inl (by omega))
      · have hsep := portX_sep A _ _ _ _ hport
        rw [crossX_eq_portX] at hbx
        simp only [portX] at hsep hbx
        exact onClosedSeg_of_x_out _ _ _ (by
          rw [hx0, hx1]; simp only [lt_min_iff, max_lt_iff]
          rcases hsep with h | h <;> [left; right] <;> (split_ifs at * <;> omega))
  · obtain ⟨hxLo, hx4, hxHi, hyu, hyv, hxv, hxu, hskip, hLo, hHi, _⟩ := htr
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
          have hw : isW = true := by
            cases isW <;> [exfalso; rfl]
            simp [slotPos] at hy_eq; try omega
          subst hw
          by_cases hx_e : (slotPos A cs true (.seg k' 1)).x = xLo
          · have hxLo_e : xLo = (edgeXp A k' : Int) + 2 := hx_e.symm
            exact absurd ⟨rfl, (hLo.1.mp hxLo_e).symm⟩ hneV
          · exact onClosedSeg_of_x_out _ _ _ (Or.inl (by
              have hx1 : (slotPos A cs true (.seg k' 1)).x = (edgeXp A k' : Int) + 2 := rfl
              omega))
        · have hse : s' = 2 := Fin.ext hs2; subst hse
          have hf : isW = false := by
            cases isW <;> [rfl; exfalso]
            simp [slotPos] at hy_eq; try omega
          subst hf
          by_cases hx_e : (slotPos A cs false (.seg k' 2)).x = xHi
          · have hxHi_e : xHi = (edgeXq A k' : Int) - 2 := hx_e.symm
            exact absurd ⟨rfl, (hHi.1.mp hxHi_e).symm⟩ hneU
          · exact onClosedSeg_of_x_out _ _ _ (Or.inr (by
              have hx2 : (slotPos A cs false (.seg k' 2)).x = (edgeXq A k' : Int) - 2 := rfl
              omega))
      · obtain ⟨hp0, hci⟩ := hex_y_zero_of_eq_edgeY A cs c p isW k hy_eq
        have hp_eq : p = 0 := Fin.ext hp0; subst hp_eq
        have hxpos : (slotPos A cs isW (.hex c 0)).x = (crossX A cs[c.val] : Int) + 3 ∨
            (slotPos A cs isW (.hex c 0)).x = (crossX A cs[c.val] : Int) - 3 := by
          rw [slotPos_hex_eq_add]; cases isW <;> [right; left] <;> (simp [hexLocalPt]; try omega)
        rcases hskip c hci with hlo | hhi
        · by_cases hx_e : (slotPos A cs isW (.hex c 0)).x = xLo
          · have hxloc : xLo = (crossX A cs[c.val] : Int) + 3 := by omega
            have hxeq3 : (slotPos A cs isW (.hex c 0)).x = (crossX A cs[c.val] : Int) + 3 := by omega
            have he_end := hLo.2 c hci hxloc
            rw [slotPos_hex_eq_add] at hxeq3
            have hw : isW = true := by
              cases isW <;> [exfalso; rfl]
              simp [hexLocalPt] at hxeq3; try omega
            subst hw; exact absurd ⟨rfl, he_end.symm⟩ hneV
          · exact onClosedSeg_of_x_out _ _ _ (Or.inl (by rcases hxpos with h | h <;> omega))
        · by_cases hx_e : (slotPos A cs isW (.hex c 0)).x = xHi
          · have xhiloc : xHi = (crossX A cs[c.val] : Int) - 3 := by omega
            have hxeq3 : (slotPos A cs isW (.hex c 0)).x = (crossX A cs[c.val] : Int) - 3 := by omega
            have he_end := hHi.2 c hci xhiloc
            rw [slotPos_hex_eq_add] at hxeq3
            have hf : isW = false := by
              cases isW <;> [rfl; exfalso]
              simp [hexLocalPt] at hxeq3; try omega
            subst hf; exact absurd ⟨rfl, he_end.symm⟩ hneU
          · exact onClosedSeg_of_x_out _ _ _ (Or.inr (by rcases hxpos with h | h <;> omega))
    · exact onClosedSeg_of_y_out _ _ _ (by rcases lt_or_gt_of_ne hy_eq with h | h <;> [left; right] <;> omega)
  · rw [hu, hv]
    have hyk : 40 ≤ (edgeY k.val : Int) := by dsimp only [edgeY]; omega
    have hx0 : (slotPos A cs false (.seg k 2)).x = (edgeXq A k : Int) - 2 := rfl
    have hx1 : (slotPos A cs true (.seg k 2)).x = edgeXq A k := rfl
    have hy0 : (slotPos A cs false (.seg k 2)).y = edgeY k.val := rfl
    have hy1 : (slotPos A cs true (.seg k 2)).y = (edgeY k.val : Int) - 1 := rfl
    rcases slotPos_y_trichotomy A cs isW sw with
      ⟨_, hby⟩ | ⟨_, _, hvy⟩ | ⟨_, _, _, _, hsy | hsy⟩ |
      ⟨h37, ⟨k', s', rfl, hs12, hsy⟩ | ⟨c, p, rfl⟩⟩
    · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by omega))
    · by_cases hk_eq : k' = k
      · subst hk_eq
        rcases hs12 with hs1 | hs2
        · have hse : s' = 1 := Fin.ext hs1; subst hse
          have hb := portX_sep A false true k' k' (fun h => by cases (Prod.mk.inj h).1)
          have hbx := slotPos_seg_box A cs isW k' 1
          have := edgeXp_lt_edgeXq A k'
          simp only [portX, Bool.false_eq_true, ↓reduceIte] at hb hbx
          have hcond : decide ((1 : Fin 4).val ≥ 2) = false := rfl
          rw [hcond] at hbx; simp only [Bool.false_eq_true, ↓reduceIte] at hbx
          exact onClosedSeg_of_x_out _ _ _ (Or.inl (by
            rw [hx0, hx1]; simp only [lt_min_iff]; omega))
        · have hse : s' = 2 := Fin.ext hs2; subst hse
          cases isW <;> [exact absurd ⟨rfl, hu.symm⟩ hneU; exact absurd ⟨rfl, hv.symm⟩ hneV]
      · have hdy : (edgeY k'.val : Int) + 20 ≤ edgeY k.val ∨
            (edgeY k.val : Int) + 20 ≤ edgeY k'.val := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk_eq) with h | h <;>
            [left; right] <;> exact edgeY_lt_add_20 _ _ h
        exact onClosedSeg_of_y_out _ _ _ (by rcases hdy with h | h <;> [left; right] <;> omega)
    · have hbx := slotPos_hex_box A cs isW c p; dsimp only at hbx
      by_cases hport : (cs[c.val].isDrop, cs[c.val].k) = (true, k)
      · have hdy := edgeY_lt_add_20 _ _ ((Prod.mk.inj hport).2 ▸ cs[c.val].hik)
        dsimp only [crossY] at hbx
        exact onClosedSeg_of_y_out _ _ _ (Or.inl (by omega))
      · have hsep := portX_sep A _ _ _ _ hport
        rw [crossX_eq_portX] at hbx
        simp only [portX] at hsep hbx
        exact onClosedSeg_of_x_out _ _ _ (by
          rw [hx0, hx1]; simp only [lt_min_iff, max_lt_iff]
          rcases hsep with h | h <;> [left; right] <;> (split_ifs at * <;> omega))
  · rw [hu, hv]
    have hx0 : (slotPos A cs false (.seg k 3)).x = edgeXq A k := rfl
    have hy0 : (slotPos A cs false (.seg k 3)).y = 12 := rfl
    have hx1 : (slotPos A cs true (.seg k 3)).x = edgeXq A k := rfl
    have hy1 : (slotPos A cs true (.seg k 3)).y = 10 := rfl
    rcases slotPos_y_trichotomy A cs isW sw with
      ⟨_, hby⟩ | ⟨_, _, hvy⟩ | ⟨k', s', rfl, hs03, hsy | hsy⟩ | ⟨h37, _⟩
    · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by omega))
    · have hb := slotPos_seg_box A cs isW k' s'; dsimp only at hb
      by_cases hport : (decide (s'.val ≥ 2), k') = (true, k)
      · obtain ⟨_, hk_eq⟩ := Prod.mk.inj hport; subst hk_eq
        have hs3 : s' = 3 := Fin.ext (by rcases hs03 with h | h; simp [h] at hport; exact h)
        subst hs3
        cases isW <;> [exact absurd ⟨rfl, hu.symm⟩ hneU; exact absurd ⟨rfl, hv.symm⟩ hneV]
      · have hsep := portX_sep A _ _ _ _ hport
        simp only [portX] at hsep hb
        exact onClosedSeg_of_x_out _ _ _ (by
          rw [hx0, hx1]; simp only [lt_min_iff, max_lt_iff]
          rcases hsep with h | h <;> [left; right] <;> (split_ifs at * <;> omega))
    · have hb := slotPos_seg_box A cs isW k' s'; dsimp only at hb
      by_cases hport : (decide (s'.val ≥ 2), k') = (true, k)
      · obtain ⟨_, hk_eq⟩ := Prod.mk.inj hport; subst hk_eq
        have hs3 : s' = 3 := Fin.ext (by rcases hs03 with h | h; simp [h] at hport; exact h)
        subst hs3
        cases isW <;> [exact absurd ⟨rfl, hu.symm⟩ hneU; exact absurd ⟨rfl, hv.symm⟩ hneV]
      · have hsep := portX_sep A _ _ _ _ hport
        simp only [portX] at hsep hb
        exact onClosedSeg_of_x_out _ _ _ (by
          rw [hx0, hx1]; simp only [lt_min_iff, max_lt_iff]
          rcases hsep with h | h <;> [left; right] <;> (split_ifs at * <;> omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by omega))
  · rw [hu, hv]
    have hfb := fanIn_x_bounds A k
    have hvx : edgeXq A k + 10 ≤ v.val * vertStride A.edges.length := by
      rw [hk]; exact hfb.2.2.2.2
    have hax : (slotPos A cs false (.v v)).x = (v.val : Int) * vertStride A.edges.length := by
      dsimp only [slotPos]; simp
    have hay : (slotPos A cs false (.v v)).y = 0 := rfl
    have hbx : (slotPos A cs true (.seg k 3)).x = edgeXq A k := rfl
    have hby : (slotPos A cs true (.seg k 3)).y = 10 := rfl
    rcases slotPos_y_trichotomy A cs isW sw with
      ⟨_, hwy⟩ | ⟨v', rfl, hvy⟩ | ⟨k', s', rfl, hs03, hsy | hsy⟩ | ⟨h37, _⟩
    · exact onClosedSeg_of_y_out _ _ _ (Or.inl (by omega))
    · have hxv' := (vloop_y A cs isW v').2
      by_cases hx : (slotPos A cs isW (.v v')).x = (v.val : Int) * vertStride A.edges.length
      · have hv_eq : v' = v := by
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h1 <;>
            (have hm := nat_mul_sep (S := vertStride A.edges.length) h1
             rw [Nat.add_mul, Nat.one_mul] at hm
             cases isW <;> simp at hxv' <;> omega)
        subst hv_eq; cases isW
        · exact absurd ⟨rfl, hu.symm⟩ hneU
        · simp at hxv'; omega
      · refine onClosedSeg_of_orient_ne _ _ _ ?_
        dsimp only [orient2]; rw [hax, hay, hbx, hby, hvy]; omega
    · by_cases hx : (slotPos A cs isW (.seg k' s')).x = edgeXq A k
      · have hport : (decide (s'.val ≥ 2), k') = (true, k) := by
          by_contra hne; have hsep := portX_sep A _ _ _ _ hne
          have hb := slotPos_seg_box A cs isW k' s'
          simp only [portX, ↓reduceIte] at hsep hb ⊢; omega
        obtain ⟨_, hk_eq⟩ := Prod.mk.inj hport; subst hk_eq
        rcases hs03 with hs0 | hs3
        · exfalso; have hs2 : decide (s'.val ≥ 2) = false := decide_eq_false (by omega)
          rw [hs2] at hport; cases hport
        · have hs'3 : s' = 3 := Fin.ext hs3; subst hs'3
          cases isW
          · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by
              have : (slotPos A cs false (.seg k' 3)).y = 12 := rfl; omega))
          · exact absurd ⟨rfl, hv.symm⟩ hneV
      · rcases hs03 with hs0 | hs3 <;> cases isW
        · refine onClosedSeg_of_orient_ne _ _ _ ?_
          have hsy0 : (slotPos A cs false (.seg k' s')).y = 10 := by
            have hs'0 : s' = 0 := Fin.ext hs0; subst hs'0; rfl
          dsimp only [orient2]; rw [hax, hay, hbx, hby, hsy0]; omega
        · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by
            have : (slotPos A cs true (.seg k' s')).y = 12 := by
              have hs'0 : s' = 0 := Fin.ext hs0; subst hs'0; rfl
            omega))
        · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by
            have : (slotPos A cs false (.seg k' s')).y = 12 := by
              have hs'3 : s' = 3 := Fin.ext hs3; subst hs'3; rfl
            omega))
        · refine onClosedSeg_of_orient_ne _ _ _ ?_
          have hsy3 : (slotPos A cs true (.seg k' s')).y = 10 := by
            have hs'3 : s' = 3 := Fin.ext hs3; subst hs'3; rfl
          dsimp only [orient2]; rw [hax, hay, hbx, hby, hsy3]; omega
    · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by omega))
    · exact onClosedSeg_of_y_out _ _ _ (Or.inr (by omega))

/-! ## Section 3: Shared-Endpoint Ray Separation (`segsOverlapAtShared = false`) -/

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
      have hv_ray : ∀ e : RawBipEdge F n A.V A.edges.length cs.length,
          RawEdgeGeom A cs e → e.u = .v u₀ →
          (e.v = .v u₀ ∧ (slotPos A cs true e.v).x = (slotPos A cs false (.v u₀)).x + 10 ∧
            (slotPos A cs true e.v).y = 0) ∨
          (e.v = .back ∧ (slotPos A cs true e.v).x = 0 ∧ (slotPos A cs false (.v u₀)).x = 0 ∧
            (slotPos A cs true e.v).y = -20) ∨
          (∃ k, e.v = .seg k 3 ∧ (slotPos A cs true e.v).x = edgeXq A k ∧
            (slotPos A cs true e.v).y = 10) := by
        intro e hg heu
        rcases hg with
          ⟨v, _, _, hue, hve⟩ | ⟨hue, _⟩ | ⟨hue, _⟩ | ⟨hue, hve⟩ |
          ⟨_, _, _, _, hue, _⟩ | ⟨_, _, _, hue, _⟩ | ⟨_, hue, _⟩ |
          ⟨_, _, _, _, hvs⟩ | ⟨_, hue, _⟩ | ⟨k', _, _, htr⟩ |
          ⟨_, hue, _⟩ | ⟨_, hue, _⟩ | ⟨k, v, _, hue, hve⟩
        · rw [heu] at hue; left; refine ⟨by rw [← hue] at hve; exact hve, ?_, by rw [hve]; rfl⟩
          rw [hve, ← SideSlot.v.inj hue]; dsimp only [slotPos]; simp
        · rw [heu] at hue; cases hue
        · rw [heu] at hue; cases hue
        · rw [heu] at hue; right; left
          have hu0_eq : u₀.val = 0 := congrArg Fin.val (SideSlot.v.inj hue)
          exact ⟨hve, by rw [hve]; rfl, by simp [slotPos, hu0_eq], by rw [hve]; rfl⟩
        · rw [heu] at hue; cases hue
        · rw [heu] at hue; cases hue
        · rw [heu] at hue; cases hue
        · exfalso; obtain ⟨h1, _, _, _, _, hy, _⟩ := hvs; rw [heu] at hy
          split_ifs at hy <;> simp [slotPos] at hy <;> omega
        · rw [heu] at hue; cases hue
        · exfalso; obtain ⟨_, _, _, hyu, _, _⟩ := htr; rw [heu] at hyu
          have : 40 ≤ (edgeY k'.val : Int) := by dsimp only [edgeY]; omega
          simp [slotPos] at hyu; try omega
        · rw [heu] at hue; cases hue
        · rw [heu] at hue; cases hue
        · rw [heu] at hue; right; right
          exact ⟨k, hve, by rw [hve]; rfl, by rw [hve]; rfl⟩
      have hy0 : (slotPos A cs false (.v u₀)).y = 0 := rfl
      have hx0 : (slotPos A cs false (.v u₀)).x =
          (u₀.val : Int) * vertStride A.edges.length := by
        dsimp only [slotPos]; simp
      rcases hv_ray e₁ hg1 hu0 with ⟨hv1, hx1, hy1⟩ | ⟨hv1, hx1, hx0b, hy1⟩ | ⟨k1, hv1, hx1, hy1⟩ <;>
      rcases hv_ray e₂ hg2 hu2 with ⟨hv2, hx2, hy2⟩ | ⟨hv2, hx2, hx0b', hy2⟩ | ⟨k2, hv2, hx2, hy2⟩
      · exact absurd (hv1.trans hv2.symm) hv
      · exact segsOverlapAtShared_horiz_vs _ _ _ (by rw [hy1, hy0]) (by rw [hx1, hx0]; omega)
          (Or.inl (by rw [hy2, hy0]; decide))
      · exact segsOverlapAtShared_horiz_vs _ _ _ (by rw [hy1, hy0]) (by rw [hx1, hx0]; omega)
          (Or.inl (by rw [hy2, hy0]; decide))
      · rw [segsOverlapAtShared_symm]
        exact segsOverlapAtShared_horiz_vs _ _ _ (by rw [hy2, hy0]) (by rw [hx2, hx0]; omega)
          (Or.inl (by rw [hy1, hy0]; decide))
      · exact absurd (hv1.trans hv2.symm) hv
      · exact segsOverlapAtShared_vert_vs _ _ _ (by rw [hx1, hx0b]) (by rw [hy1, hy0]; decide)
          (Or.inr (by rw [hy1, hy2, hy0]; decide))
      · rw [segsOverlapAtShared_symm]
        exact segsOverlapAtShared_horiz_vs _ _ _ (by rw [hy2, hy0]) (by rw [hx2, hx0]; omega)
          (Or.inl (by rw [hy1, hy0]; decide))
      · rw [segsOverlapAtShared_symm]
        exact segsOverlapAtShared_vert_vs _ _ _ (by rw [hx2, hx0b']) (by rw [hy2, hy0]; decide)
          (Or.inr (by rw [hy1, hy2, hy0]; decide))
      · have hne_k : k1 ≠ k2 := fun h => hv (by rw [hv1, hv2, h])
        have hsep := portX_sep A true true k1 k2 (fun hp => hne_k (Prod.mk.inj hp).2)
        simp only [portX, ↓reduceIte] at hsep
        refine segsOverlapAtShared_of_orient_ne _ _ _ (fun h => by
          dsimp only [orient2] at h; rw [hy1, hy2, hx1, hx2, hy0, hx0] at h
          have h_eq : (edgeXq A k1 : Int) = edgeXq A k2 := by linarith
          omega)
  | back =>
      have hu2 : e₂.u = .back := hu.symm.trans hu0
      have hback : ∀ e : RawBipEdge F n A.V A.edges.length cs.length,
          RawEdgeGeom A cs e → e.u = .back →
          (e.v = .v ⟨A.V - 1, by omega⟩) ∨ (e.v = .back) := by
        intro e hg heu
        rcases hg with
          ⟨_, _, _, hue, _⟩ | ⟨_, hve⟩ | ⟨_, hve⟩ | ⟨hue, _⟩ |
          ⟨_, _, _, _, hue, _⟩ | ⟨_, _, _, hue, _⟩ | ⟨_, hue, _⟩ |
          ⟨_, _, _, _, hvs⟩ | ⟨_, hue, _⟩ | ⟨k', _, _, htr⟩ |
          ⟨_, hue, _⟩ | ⟨_, hue, _⟩ | ⟨_, _, _, hue, _⟩
        · rw [heu] at hue; cases hue
        · left; exact hve
        · right; exact hve
        · rw [heu] at hue; cases hue
        · rw [heu] at hue; cases hue
        · rw [heu] at hue; cases hue
        · rw [heu] at hue; cases hue
        · exfalso; obtain ⟨h1, _, _, _, _, hy, _⟩ := hvs; rw [heu] at hy
          split_ifs at hy <;> simp [slotPos] at hy <;> omega
        · rw [heu] at hue; cases hue
        · exfalso; obtain ⟨_, _, _, hyu, _, _⟩ := htr; rw [heu] at hyu
          have : 40 ≤ (edgeY k'.val : Int) := by dsimp only [edgeY]; omega
          simp [slotPos] at hyu; try omega
        · rw [heu] at hue; cases hue
        · rw [heu] at hue; cases hue
        · rw [heu] at hue; cases hue
      have hV1 : (1 : Int) ≤ ((A.V - 1 : Nat) : Int) * vertStride A.edges.length := by
        have : 1 ≤ A.V - 1 := by omega
        nlinarith
      rcases hback e₁ hg1 hu0 with hv1 | hv1 <;> rcases hback e₂ hg2 hu2 with hv2 | hv2
      · exact absurd (hv1.trans hv2.symm) hv
      · rw [hv1, hv2]; refine segsOverlapAtShared_vert_vs _ _ _
          (by dsimp only [slotPos]; simp) (by dsimp only [slotPos]; simp)
          (Or.inl (by dsimp only [slotPos]; simp; omega))
      · rw [hv1, hv2]; refine segsOverlapAtShared_horiz_vs _ _ _
          (by dsimp only [slotPos]; simp) (by dsimp only [slotPos]; simp; omega)
          (Or.inl (by dsimp only [slotPos]; simp))
      · exact absurd (hv1.trans hv2.symm) hv
  | seg k s =>
      have hu2 : e₂.u = .seg k s := hu.symm.trans hu0
      have hseg_ray : ∀ e : RawBipEdge F n A.V A.edges.length cs.length,
          RawEdgeGeom A cs e → e.u = .seg k s →
          (s.val = 0 ∧
            ((e.v = .v ⟨A.edges[k.val].u, by
                have hw := A.wf _ (List.getElem_mem k.isLt); omega⟩ ∧
              (slotPos A cs true e.v).y = 0) ∨
             (e.v = .seg k 0 ∧ (slotPos A cs true e.v).x = edgeXp A k ∧
              (slotPos A cs true e.v).y = 12))) ∨
          (s.val = 1 ∧
            ((VertSegInfo A cs e false k (slotPos A cs true e.v).y ((edgeY k.val : Int) - 1)) ∨
             (e.v = .seg k 1 ∧ (slotPos A cs true e.v).x = (edgeXp A k : Int) + 2 ∧
              (slotPos A cs true e.v).y = edgeY k.val))) ∨
          (s.val = 2 ∧
            ((HorizTrackInfo A cs e k (slotPos A cs true e.v).x ((edgeXq A k : Int) - 2)) ∨
             (e.v = .seg k 2 ∧ (slotPos A cs true e.v).x = edgeXq A k ∧
              (slotPos A cs true e.v).y = (edgeY k.val : Int) - 1))) ∨
          (s.val = 3 ∧
            ((VertSegInfo A cs e true k 12 (slotPos A cs true e.v).y) ∨
             (e.v = .seg k 3 ∧ (slotPos A cs true e.v).x = edgeXq A k ∧
              (slotPos A cs true e.v).y = 10))) := by
        intro e hg heu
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
          left; refine ⟨congrArg Fin.val hs0, Or.inl ⟨by rw [hve]; congr 1; exact Fin.ext hku',
            by rw [hve]; rfl⟩⟩
        · rw [heu] at hue; obtain ⟨rfl, hs0⟩ := SideSlot.seg.inj hue
          left; refine ⟨congrArg Fin.val hs0, Or.inr ⟨hve, by rw [hve]; rfl, by rw [hve]; rfl⟩⟩
        · obtain ⟨h1, h4, h3', hxu', hxv', hy', hsk', hLo', hHi', hC'⟩ := hvs
          have hx_eq : (slotPos A cs false (.seg k s)).x = portX A d' k' := by
            rw [← heu]; exact hxu'
          have hb := slotPos_seg_box A cs false k s; dsimp only at hb
          have hport : (decide (s.val ≥ 2), k) = (d', k') := by
            by_contra hne; have hsep := portX_sep A _ _ _ _ hne
            dsimp only [portX] at hx_eq hsep hb; split_ifs at hx_eq hsep hb <;> omega
          obtain ⟨hd', hk'⟩ := Prod.mk.inj hport; subst hk'
          rcases d' with _ | _
          · simp only [Bool.false_eq_true, ↓reduceIte] at hy' hLo' hHi' hsk' hC'
            have hhi : yHi' = (edgeY k.val : Int) - 1 := by
              have h5 := hy'.2; rw [heu] at h5
              rcases s with ⟨sv, hs⟩
              rcases (show sv = 0 ∨ sv = 1 ∨ sv = 2 ∨ sv = 3 by omega) with
                rfl | rfl | rfl | rfl <;>
                [ (simp [slotPos] at h5; omega);
                  (simp [slotPos] at h5; exact h5.symm);
                  (simp at hd'); (simp at hd') ]
            have he_seg : s = 1 := by
              have he1 := (hHi' yHi' rfl).1.mp hhi
              exact (SideSlot.seg.inj (heu.symm.trans he1)).2
            have hlo : (slotPos A cs true e.v).y = yLo' := hy'.1
            right; left; refine ⟨congrArg Fin.val he_seg, Or.inl ?_⟩
            have hvs' : VertSegInfo A cs e false k yLo' yHi' :=
              ⟨h1, h4, h3', hxu', hxv', hy', hsk', hLo', hHi', hC'⟩
            rwa [← hlo, hhi] at hvs'
          · simp only [↓reduceIte] at hy' hLo' hHi' hsk' hC'
            have hlo : yLo' = 12 := by
              have h5 := hy'.1; rw [heu] at h5
              rcases s with ⟨sv, hs⟩
              rcases (show sv = 0 ∨ sv = 1 ∨ sv = 2 ∨ sv = 3 by omega) with
                rfl | rfl | rfl | rfl <;>
                [ simp at hd'; simp at hd';
                  (simp only [slotPos] at h5; omega);
                  (simp only [slotPos] at h5; exact h5.symm) ]
            have he_seg : s = 3 := by
              have he3 := (hLo' yLo' rfl).1.mp hlo
              exact (SideSlot.seg.inj (heu.symm.trans he3)).2
            have hhi : (slotPos A cs true e.v).y = yHi' := hy'.2
            right; right; right; refine ⟨congrArg Fin.val he_seg, Or.inl ?_⟩
            have hvs' : VertSegInfo A cs e true k yLo' yHi' :=
              ⟨h1, h4, h3', hxu', hxv', hy', hsk', hLo', hHi', hC'⟩
            rwa [hlo, ← hhi] at hvs'
        · rw [heu] at hue; obtain ⟨rfl, hs1⟩ := SideSlot.seg.inj hue
          right; left; refine ⟨congrArg Fin.val hs1, Or.inr ⟨hve, by rw [hve]; rfl, by rw [hve]; rfl⟩⟩
        · obtain ⟨hx1, hx2, hx3, hyu', hyv', hxv', hxu', hsk', hLo', hHi', hC'⟩ := htr
          have hy_eq : (slotPos A cs false (.seg k s)).y = edgeY k'.val := by
            rw [← heu]; exact hyu'
          have hkx : k' = k := by
            rcases slotPos_y_trichotomy A cs false (.seg k s) with
              ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _, h10 | h12⟩ |
              ⟨_, ⟨k₁, s₁, h1, _, hsy⟩ | ⟨_, _, h⟩⟩ <;> try cases h
            · rw [h10] at hy_eq; dsimp only [edgeY] at hy_eq; omega
            · rw [h12] at hy_eq; dsimp only [edgeY] at hy_eq; omega
            · obtain ⟨rfl, _⟩ := SideSlot.seg.inj h1
              dsimp only [edgeY] at hy_eq hsy; exact Fin.ext (by omega)
          subst hkx
          have hxhi : xHi' = (edgeXq A k' : Int) - 2 := by
            have hx5 := hxu'; rw [heu] at hx5
            rcases s with ⟨sv, hs⟩
            rcases (show sv = 0 ∨ sv = 1 ∨ sv = 2 ∨ sv = 3 by omega) with
              rfl | rfl | rfl | rfl <;>
              [ (simp [slotPos] at hy_eq; omega);
                (simp only [slotPos] at hy_eq; omega);
                (simp only [slotPos] at hx5; exact hx5.symm);
                (simp [slotPos] at hy_eq; omega) ]
          have he_seg : s = 2 := by
            have he2 := hHi'.1.mp hxhi
            exact (SideSlot.seg.inj (heu.symm.trans he2)).2
          have hxlo : (slotPos A cs true e.v).x = xLo' := hxv'
          right; right; left; refine ⟨congrArg Fin.val he_seg, Or.inl ?_⟩
          have htr' : HorizTrackInfo A cs e k' xLo' xHi' :=
            ⟨hx1, hx2, hx3, hyu', hyv', hxv', hxu', hsk', hLo', hHi', hC'⟩
          rwa [← hxlo, hxhi] at htr'
        · rw [heu] at hue; obtain ⟨rfl, hs2⟩ := SideSlot.seg.inj hue
          right; right; left; refine ⟨congrArg Fin.val hs2, Or.inr ⟨hve,
            by rw [hve]; rfl, by rw [hve]; rfl⟩⟩
        · rw [heu] at hue; obtain ⟨rfl, hs3⟩ := SideSlot.seg.inj hue
          right; right; right; refine ⟨congrArg Fin.val hs3, Or.inr ⟨hve,
            by rw [hve]; rfl, by rw [hve]; rfl⟩⟩
        · rw [heu] at hue; cases hue
      rcases hseg_ray e₁ hg1 hu0 with ⟨hs0, h1⟩ | ⟨hs1, h1⟩ | ⟨hs2, h1⟩ | ⟨hs3, h1⟩ <;>
      rcases hseg_ray e₂ hg2 hu2 with ⟨hs0', h2⟩ | ⟨hs1', h2⟩ | ⟨hs2', h2⟩ | ⟨hs3', h2⟩ <;>
      try omega
      · have hs_eq : s = 0 := Fin.ext hs0; subst hs_eq
        have hax : (slotPos A cs false (.seg k 0)).x = edgeXp A k := rfl
        have hfb := fanOut_x_bounds A k
        rcases h1 with ⟨hv1, hy1⟩ | ⟨hv1, hx1, hy1⟩ <;> rcases h2 with ⟨hv2, hy2⟩ | ⟨hv2, hx2, hy2⟩
        · exact absurd (hv1.trans hv2.symm) hv
        · rw [segsOverlapAtShared_symm]
          exact segsOverlapAtShared_vert_vs _ _ _ (by rw [hx2]; rfl) (by rw [hy2]; simp [slotPos])
            (Or.inl (by
              have : (slotPos A cs true e₁.v).x =
                  (A.edges[k.val].u : Int) * vertStride A.edges.length + 10 := by
                rw [hv1]; dsimp only [slotPos]; simp
              rw [this, hax]; omega))
        · exact segsOverlapAtShared_vert_vs _ _ _ (by rw [hx1]; rfl) (by rw [hy1]; simp [slotPos])
            (Or.inl (by
              have : (slotPos A cs true e₂.v).x =
                  (A.edges[k.val].u : Int) * vertStride A.edges.length + 10 := by
                rw [hv2]; dsimp only [slotPos]; simp
              rw [this, hax]; omega))
        · exact absurd (hv1.trans hv2.symm) hv
      · have hs_eq : s = 1 := Fin.ext hs1; subst hs_eq
        rcases h1 with hv1 | ⟨hv1, hx1, hy1⟩ <;> rcases h2 with hv2 | ⟨hv2, hx2, hy2⟩
        · have hne_uv : (e₁.u, e₁.v) ≠ (e₂.u, e₂.v) := fun h => hv (Prod.mk.inj h).2
          rcases vertSeg_disjoint_of_ne A cs false k he1 he2 hne_uv hv1 hv2 with h | h <;>
            (have := hv1.1; have := hv1.2.1; have := hv2.1; have := hv2.2.1; omega)
        · obtain ⟨h1', h4', _, _, hxv', hy', _⟩ := hv1
          exact segsOverlapAtShared_vert_vs _ _ _ (by rw [hxv']; rfl)
            (by have h_a : (slotPos A cs false (.seg k 1)).y = (edgeY k.val : Int) - 1 := rfl; omega)
            (Or.inl (by rw [hx2]; simp [slotPos]))
        · rw [segsOverlapAtShared_symm]
          obtain ⟨h1', h4', _, _, hxv', hy', _⟩ := hv2
          exact segsOverlapAtShared_vert_vs _ _ _ (by rw [hxv']; rfl)
            (by have h_a : (slotPos A cs false (.seg k 1)).y = (edgeY k.val : Int) - 1 := rfl; omega)
            (Or.inl (by rw [hx1]; simp [slotPos]))
        · exact absurd (hv1.trans hv2.symm) hv
      · have hs_eq : s = 2 := Fin.ext hs2; subst hs_eq
        rcases h1 with ht1 | ⟨hv1, hx1, hy1⟩ <;> rcases h2 with ht2 | ⟨hv2, hx2, hy2⟩
        · have hne_uv : (e₁.u, e₁.v) ≠ (e₂.u, e₂.v) := fun h => hv (Prod.mk.inj h).2
          rcases horizTrack_disjoint_of_ne A cs k he1 he2 hne_uv ht1 ht2 with h | h <;>
            (have := ht1.1; have := ht1.2.1; have := ht2.1; have := ht2.2.1; omega)
        · obtain ⟨h1', h4', _, _, hyv', hxv', hxu', _⟩ := ht1
          exact segsOverlapAtShared_horiz_vs _ _ _ (by rw [hyv']; rfl)
            (by rw [hu0] at hxu'; rw [hxu']; omega)
            (Or.inl (by rw [hy2]; simp [slotPos]))
        · rw [segsOverlapAtShared_symm]
          obtain ⟨h1', h4', _, _, hyv', hxv', hxu', _⟩ := ht2
          exact segsOverlapAtShared_horiz_vs _ _ _ (by rw [hyv']; rfl)
            (by rw [hu2] at hxu'; rw [hxu']; omega)
            (Or.inl (by rw [hy1]; simp [slotPos]))
        · exact absurd (hv1.trans hv2.symm) hv
      · have hs_eq : s = 3 := Fin.ext hs3; subst hs_eq
        rcases h1 with hv1 | ⟨hv1, hx1, hy1⟩ <;> rcases h2 with hv2 | ⟨hv2, hx2, hy2⟩
        · have hne_uv : (e₁.u, e₁.v) ≠ (e₂.u, e₂.v) := fun h => hv (Prod.mk.inj h).2
          rcases vertSeg_disjoint_of_ne A cs true k he1 he2 hne_uv hv1 hv2 with h | h <;>
            (have := hv1.1; have := hv1.2.1; have := hv2.1; have := hv2.2.1; omega)
        · obtain ⟨h1', h4', _, _, hxv', hy', _⟩ := hv1
          exact segsOverlapAtShared_vert_vs _ _ _ (by rw [hxv']; rfl)
            (by have h_a : (slotPos A cs false (.seg k 3)).y = 12 := rfl; omega)
            (Or.inr (by
              have h_a : (slotPos A cs false (.seg k 3)).y = 12 := rfl
              rw [h_a, hy2]; nlinarith))
        · rw [segsOverlapAtShared_symm]
          obtain ⟨h1', h4', _, _, hxv', hy', _⟩ := hv2
          exact segsOverlapAtShared_vert_vs _ _ _ (by rw [hxv']; rfl)
            (by have h_a : (slotPos A cs false (.seg k 3)).y = 12 := rfl; omega)
            (Or.inr (by
              have h_a : (slotPos A cs false (.seg k 3)).y = 12 := rfl
              rw [h_a, hy1]; nlinarith))
        · exact absurd (hv1.trans hv2.symm) hv
  | hex c p =>
      have hu2 : e₂.u = .hex c p := hu.symm.trans hu0
      have hhex_ray : ∀ e : RawBipEdge F n A.V A.edges.length cs.length,
          RawEdgeGeom A cs e → e.u = .hex c p →
          (∃ b : Fin 3, e.v = .hex c b ∧
            hexGadgetGraph.adj ⟨p.val, by omega⟩ ⟨3 + b.val, by omega⟩ = true) ∨
          (p.val = 1 ∧ (∃ d yLo yHi, VertSegInfo A cs e d cs[c.val].k yLo yHi ∧
            (slotPos A cs true e.v).x = crossX A cs[c.val] ∧
            (slotPos A cs true e.v).y ≠ (slotPos A cs false (.hex c 1)).y)) ∨
          (p.val = 0 ∧ (∃ xLo xHi, HorizTrackInfo A cs e cs[c.val].i xLo xHi ∧
            (slotPos A cs true e.v).y = crossY A cs[c.val] ∧
            (slotPos A cs true e.v).x ≠ (slotPos A cs false (.hex c 0)).x)) := by
        intro e hg heu
        rcases hg with
          ⟨_, _, _, hue, _⟩ | ⟨hue, _⟩ | ⟨hue, _⟩ | ⟨hue, _⟩ |
          ⟨c', a', b', hadj, hue, hve⟩ | ⟨_, _, _, hue, _⟩ | ⟨_, hue, _⟩ |
          ⟨d', k', yLo', yHi', hvs⟩ | ⟨_, hue, _⟩ | ⟨k', xLo', xHi', htr⟩ |
          ⟨_, hue, _⟩ | ⟨_, hue, _⟩ | ⟨_, _, _, hue, _⟩
        · rw [heu] at hue; cases hue
        · rw [heu] at hue; cases hue
        · rw [heu] at hue; cases hue
        · rw [heu] at hue; cases hue
        · rw [heu] at hue; obtain ⟨rfl, rfl⟩ := SideSlot.hex.inj hue
          left; exact ⟨b', hve, hadj⟩
        · rw [heu] at hue; cases hue
        · rw [heu] at hue; cases hue
        · have hx_eq := hvs.2.2.2.1; rw [heu] at hx_eq
          obtain ⟨hp1, hck, hcd⟩ := hex_x_zero_of_eq_portX A cs c p false d' k' hx_eq
          rw [← hck, ← hcd] at hvs
          have h4' := hvs.2.1
          have hy' := hvs.2.2.2.2.2.1; rw [heu] at hy'
          have hp_eq : p = 1 := Fin.ext hp1; subst hp_eq
          right; left; refine ⟨hp1, _, _, _, hvs, ?_, ?_⟩
          · rw [hvs.2.2.2.2.1]; rfl
          · split_ifs at hy' <;> omega
        · rw [heu] at hue; cases hue
        · have hy_eq := htr.2.2.2.1; rw [heu] at hy_eq
          obtain ⟨hp0, hci⟩ := hex_y_zero_of_eq_edgeY A cs c p false k' hy_eq
          rw [← hci] at htr
          have h2' := htr.2.1
          have hxv' := htr.2.2.2.2.2.1
          have hxu' := htr.2.2.2.2.2.2.1; rw [heu] at hxu'
          have hp_eq : p = 0 := Fin.ext hp0; subst hp_eq
          right; right; refine ⟨hp0, _, _, htr, ?_, ?_⟩
          · rw [htr.2.2.2.2.1]; rfl
          · omega
        · rw [heu] at hue; cases hue
        · rw [heu] at hue; cases hue
        · rw [heu] at hue; cases hue
      rcases hhex_ray e₁ hg1 hu0 with ⟨b1, hv1, ha1⟩ | ⟨hp1, d1, _, _, hv1, hx1, hy1⟩ |
          ⟨hp0, _, _, ht1, hy1, hx1⟩ <;>
      rcases hhex_ray e₂ hg2 hu2 with ⟨b2, hv2, ha2⟩ | ⟨hp1', d2, _, _, hv2, hx2, hy2⟩ |
          ⟨hp0', _, _, ht2, hy2, hx2⟩ <;>
      try omega
      · have hne_b : b1 ≠ b2 := fun h => hv (by rw [hv1, hv2, h])
        have hsh : segsOverlapAtShared (slotPos A cs false (.hex c p))
            (slotPos A cs true (.hex c b1)) (slotPos A cs true (.hex c b2)) =
            segsOverlapAtShared (hexGadgetPos cs[c.val].isDrop ⟨p.val, by omega⟩)
              (hexGadgetPos cs[c.val].isDrop ⟨3 + b1.val, by omega⟩)
              (hexGadgetPos cs[c.val].isDrop ⟨3 + b2.val, by omega⟩) := by
          rw [← segsOverlapAtShared_shift (-(crossX A cs[c.val] : Int)) (-(crossY A cs[c.val] : Int))]
          congr 1 <;>
          · rw [slotPos_hex_eq_add]
            simp [shiftPt, hexGadgetPos, show ¬ (3 + b1.val < 3) by omega,
              show ¬ (3 + b2.val < 3) by omega]
        rw [hv1, hv2, hsh]
        have hp_lt := p.isLt; have hb1_lt := b1.isLt; have hb2_lt := b2.isLt
        have hnd := (hexGadget_internal_no_hit cs[c.val].isDrop).1 ⟨p.val, by omega⟩
          ⟨3 + b1.val, by omega⟩ ⟨p.val, by omega⟩ ⟨3 + b2.val, by omega⟩
          ha1 ha2 (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
          (fun heq => hne_b (Fin.ext (by
            have := congrArg Fin.val (Prod.mk.inj heq).2; dsimp at this; omega)))
        simpa [edgesIntersect, beq_iff_eq, Fin.ext_iff] using hnd
      · have hp_eq : p = 1 := Fin.ext hp1'; subst hp_eq
        have hbx : (slotPos A cs true (.hex c b1)).x ≠ crossX A cs[c.val] := by
          have hf := (hex_port_local_facts 1 b1 ha1).2.2.1 rfl
          rw [slotPos_hex_eq_add]; rcases hf with hb | hb <;> simp [hexLocalPt, hb]
        have hsx : (slotPos A cs false (.hex c 1)).x = crossX A cs[c.val] := by
          rw [slotPos_hex_eq_add]; simp [hexLocalPt]
        rw [segsOverlapAtShared_symm]
        exact segsOverlapAtShared_vert_vs _ _ _ (by rw [hx2, hsx]) hy2
          (by rw [hv1]; exact Or.inl hbx)
      · have hp_eq : p = 0 := Fin.ext hp0'; subst hp_eq
        have hby : (slotPos A cs true (.hex c b1)).y ≠ crossY A cs[c.val] := by
          have hf := (hex_port_local_facts 0 b1 ha1).2.2.2.1 rfl
          rw [slotPos_hex_eq_add]; rcases hf with hb | hb <;>
            cases hd' : cs[c.val].isDrop <;> simp [hexLocalPt, hb]
        have hsy : (slotPos A cs false (.hex c 0)).y = crossY A cs[c.val] := by
          rw [slotPos_hex_eq_add]; simp [hexLocalPt]
        rw [segsOverlapAtShared_symm]
        exact segsOverlapAtShared_horiz_vs _ _ _ (by rw [hy2, hsy]) hx2
          (by rw [hv1]; exact Or.inl hby)
      · have hp_eq : p = 1 := Fin.ext hp1; subst hp_eq
        have hbx : (slotPos A cs true (.hex c b2)).x ≠ crossX A cs[c.val] := by
          have hf := (hex_port_local_facts 1 b2 ha2).2.2.1 rfl
          rw [slotPos_hex_eq_add]; rcases hf with hb | hb <;> simp [hexLocalPt, hb]
        have hsx : (slotPos A cs false (.hex c 1)).x = crossX A cs[c.val] := by
          rw [slotPos_hex_eq_add]; simp [hexLocalPt]
        exact segsOverlapAtShared_vert_vs _ _ _ (by rw [hx1, hsx]) hy1
          (by rw [hv2]; exact Or.inl hbx)
      · exfalso
        have hp_eq : p = 1 := Fin.ext hp1; subst hp_eq
        have hcd1 : d1 = cs[c.val].isDrop := by
          obtain ⟨_, _, h⟩ := hex_x_zero_of_eq_portX A cs c 1 false d1 cs[c.val].k
            (hu0 ▸ hv1.2.2.2.1)
          exact h.symm
        have hcd2 : d2 = cs[c.val].isDrop := by
          obtain ⟨_, _, h⟩ := hex_x_zero_of_eq_portX A cs c 1 false d2 cs[c.val].k
            (hu2 ▸ hv2.2.2.2.1)
          exact h.symm
        subst hcd1; subst hcd2
        have hne_uv : (e₁.u, e₁.v) ≠ (e₂.u, e₂.v) := fun h => hv (Prod.mk.inj h).2
        have hdis := vertSeg_disjoint_of_ne A cs cs[c.val].isDrop cs[c.val].k he1 he2 hne_uv hv1 hv2
        have hy₁ := hv1.2.2.2.2.2.1; have hy₂ := hv2.2.2.2.2.2.1
        have := hv1.1; have := hv1.2.1; have := hv2.1; have := hv2.2.1
        rw [hu0] at hy₁; rw [hu2] at hy₂
        split_ifs at hy₁ hy₂ <;> rcases hdis with h | h <;> omega
      · have hp_eq : p = 0 := Fin.ext hp0; subst hp_eq
        have hby : (slotPos A cs true (.hex c b2)).y ≠ crossY A cs[c.val] := by
          have hf := (hex_port_local_facts 0 b2 ha2).2.2.2.1 rfl
          rw [slotPos_hex_eq_add]; rcases hf with hb | hb <;>
            cases hd' : cs[c.val].isDrop <;> simp [hexLocalPt, hb]
        have hsy : (slotPos A cs false (.hex c 0)).y = crossY A cs[c.val] := by
          rw [slotPos_hex_eq_add]; simp [hexLocalPt]
        exact segsOverlapAtShared_horiz_vs _ _ _ (by rw [hy1, hsy]) hx1
          (by rw [hv2]; exact Or.inl hby)
      · exfalso
        have hp_eq : p = 0 := Fin.ext hp0; subst hp_eq
        have hne_uv : (e₁.u, e₁.v) ≠ (e₂.u, e₂.v) := fun h => hv (Prod.mk.inj h).2
        have hdis := horizTrack_disjoint_of_ne A cs cs[c.val].i he1 he2 hne_uv ht1 ht2
        have hx₁ := ht1.2.2.2.2.2.2.1; have hx₂ := ht2.2.2.2.2.2.2.1
        rw [hu0] at hx₁; rw [hu2] at hx₂
        have := ht1.1; have := ht1.2.1; have := ht2.1; have := ht2.2.1
        rcases hdis with h | h <;> omega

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
      have hu_ray : ∀ e : RawBipEdge F n A.V A.edges.length cs.length,
          RawEdgeGeom A cs e → e.v = .v v₀ →
          (e.u = .v v₀ ∧ (slotPos A cs false e.u).x + 10 = (slotPos A cs true (.v v₀)).x ∧
            (slotPos A cs false e.u).y = 0) ∨
          (e.u = .back ∧ (slotPos A cs false e.u).x = (slotPos A cs true (.v v₀)).x ∧
            (slotPos A cs false e.u).y = -20) ∨
          (∃ k, e.u = .seg k 0 ∧ (slotPos A cs false e.u).x = edgeXp A k ∧
            (slotPos A cs false e.u).y = 10) := by
        intro e hg hev
        rcases hg with
          ⟨v, _, _, hue, hve⟩ | ⟨hue, hve⟩ | ⟨_, hve⟩ | ⟨_, hve⟩ |
          ⟨_, _, _, _, _, hve⟩ | ⟨k, u, _, hue, hve⟩ | ⟨_, _, hve⟩ |
          ⟨_, _, _, _, hvs⟩ | ⟨_, _, hve⟩ | ⟨k', _, _, htr⟩ |
          ⟨_, _, hve⟩ | ⟨_, _, hve⟩ | ⟨_, _, _, _, hve⟩
        · rw [hev] at hve; left; refine ⟨by rw [← hve] at hue; exact hue, ?_, by rw [hue]; rfl⟩
          rw [hue, ← SideSlot.v.inj hve]; dsimp only [slotPos]; simp
        · rw [hev] at hve; right; left
          have hv0_eq : v₀.val = A.V - 1 := congrArg Fin.val (SideSlot.v.inj hve)
          exact ⟨hue, by rw [hue]; simp [slotPos, hv0_eq], by rw [hue]; rfl⟩
        · rw [hev] at hve; cases hve
        · rw [hev] at hve; cases hve
        · rw [hev] at hve; cases hve
        · rw [hev] at hve; right; right; exact ⟨k, hue, by rw [hue]; rfl, by rw [hue]; rfl⟩
        · rw [hev] at hve; cases hve
        · exfalso; obtain ⟨_, _, _, _, _, hy, _⟩ := hvs; rw [hev] at hy
          split_ifs at hy <;> simp [slotPos] at hy <;> omega
        · rw [hev] at hve; cases hve
        · exfalso; obtain ⟨_, _, _, _, hyv, _⟩ := htr; rw [hev] at hyv
          have : 40 ≤ (edgeY k'.val : Int) := by dsimp only [edgeY]; omega
          simp [slotPos] at hyv; try omega
        · rw [hev] at hve; cases hve
        · rw [hev] at hve; cases hve
        · rw [hev] at hve; cases hve
      have hy0 : (slotPos A cs true (.v v₀)).y = 0 := rfl
      have hx0 : (slotPos A cs true (.v v₀)).x =
          (v₀.val : Int) * vertStride A.edges.length + 10 := by
        dsimp only [slotPos]; simp
      rcases hu_ray e₁ hg1 hv0 with ⟨hu1, hx1, hy1⟩ | ⟨hu1, hx1, hy1⟩ | ⟨k1, hu1, hx1, hy1⟩ <;>
      rcases hu_ray e₂ hg2 hv2 with ⟨hu2, hx2, hy2⟩ | ⟨hu2, hx2, hy2⟩ | ⟨k2, hu2, hx2, hy2⟩
      · exact absurd (hu1.trans hu2.symm) hu
      · exact segsOverlapAtShared_horiz_vs _ _ _ (by rw [hy1, hy0]) (by omega)
          (Or.inl (by rw [hy2, hy0]; decide))
      · exact segsOverlapAtShared_horiz_vs _ _ _ (by rw [hy1, hy0]) (by omega)
          (Or.inl (by rw [hy2, hy0]; decide))
      · rw [segsOverlapAtShared_symm]
        exact segsOverlapAtShared_horiz_vs _ _ _ (by rw [hy2, hy0]) (by omega)
          (Or.inl (by rw [hy1, hy0]; decide))
      · exact absurd (hu1.trans hu2.symm) hu
      · exact segsOverlapAtShared_vert_vs _ _ _ (by rw [hx1]) (by rw [hy1, hy0]; decide)
          (Or.inr (by rw [hy1, hy2, hy0]; decide))
      · rw [segsOverlapAtShared_symm]
        exact segsOverlapAtShared_horiz_vs _ _ _ (by rw [hy2, hy0]) (by omega)
          (Or.inl (by rw [hy1, hy0]; decide))
      · rw [segsOverlapAtShared_symm]
        exact segsOverlapAtShared_vert_vs _ _ _ (by rw [hx2]) (by rw [hy2, hy0]; decide)
          (Or.inr (by rw [hy1, hy2, hy0]; decide))
      · have hne_k : k1 ≠ k2 := fun h => hu (by rw [hu1, hu2, h])
        have hsep := portX_sep A false false k1 k2 (fun hp => hne_k (Prod.mk.inj hp).2)
        simp only [portX, Bool.false_eq_true, ↓reduceIte] at hsep
        refine segsOverlapAtShared_of_orient_ne _ _ _ (fun h => by
          dsimp only [orient2] at h; rw [hy1, hy2, hx1, hx2, hy0, hx0] at h
          have h_eq : (edgeXp A k1 : Int) = edgeXp A k2 := by linarith
          omega)
  | back =>
      have hv2 : e₂.v = .back := hv.symm.trans hv0
      have hback : ∀ e : RawBipEdge F n A.V A.edges.length cs.length,
          RawEdgeGeom A cs e → e.v = .back →
          (e.u = .back) ∨ (e.u = .v ⟨0, by omega⟩) := by
        intro e hg hev
        rcases hg with
          ⟨_, _, _, _, hve⟩ | ⟨_, hve⟩ | ⟨hue, _⟩ | ⟨hue, _⟩ |
          ⟨_, _, _, _, _, hve⟩ | ⟨_, _, _, _, hve⟩ | ⟨_, _, hve⟩ |
          ⟨_, _, _, _, hvs⟩ | ⟨_, _, hve⟩ | ⟨k', _, _, htr⟩ |
          ⟨_, _, hve⟩ | ⟨_, _, hve⟩ | ⟨_, _, _, _, hve⟩
        · rw [hev] at hve; cases hve
        · rw [hev] at hve; cases hve
        · left; exact hue
        · right; exact hue
        · rw [hev] at hve; cases hve
        · rw [hev] at hve; cases hve
        · rw [hev] at hve; cases hve
        · exfalso; obtain ⟨_, _, _, _, _, hy, _⟩ := hvs; rw [hev] at hy
          split_ifs at hy <;> simp [slotPos] at hy <;> omega
        · rw [hev] at hve; cases hve
        · exfalso; obtain ⟨_, _, _, _, hyv, _⟩ := htr; rw [hev] at hyv
          have : 40 ≤ (edgeY k'.val : Int) := by dsimp only [edgeY]; omega
          simp [slotPos] at hyv; try omega
        · rw [hev] at hve; cases hve
        · rw [hev] at hve; cases hve
        · rw [hev] at hve; cases hve
      have hV1 : (1 : Int) ≤ ((A.V - 1 : Nat) : Int) * vertStride A.edges.length := by
        have : 1 ≤ A.V - 1 := by omega
        nlinarith
      rcases hback e₁ hg1 hv0 with hu1 | hu1 <;> rcases hback e₂ hg2 hv2 with hu2 | hu2
      · exact absurd (hu1.trans hu2.symm) hu
      · rw [hu1, hu2]; refine segsOverlapAtShared_horiz_vs _ _ _
          (by dsimp only [slotPos]; simp) (by dsimp only [slotPos]; simp; omega)
          (Or.inl (by dsimp only [slotPos]; simp))
      · rw [hu1, hu2]; refine segsOverlapAtShared_vert_vs _ _ _
          (by dsimp only [slotPos]; simp) (by dsimp only [slotPos]; simp)
          (Or.inl (by dsimp only [slotPos]; simp; omega))
      · exact absurd (hu1.trans hu2.symm) hu
  | seg k s =>
      have hv2 : e₂.v = .seg k s := hv.symm.trans hv0
      have hseg_ray : ∀ e : RawBipEdge F n A.V A.edges.length cs.length,
          RawEdgeGeom A cs e → e.v = .seg k s →
          (s.val = 0 ∧
            ((VertSegInfo A cs e false k 12 (slotPos A cs false e.u).y) ∨
             (e.u = .seg k 0 ∧ (slotPos A cs false e.u).x = edgeXp A k ∧
              (slotPos A cs false e.u).y = 10))) ∨
          (s.val = 1 ∧
            ((HorizTrackInfo A cs e k ((edgeXp A k : Int) + 2) (slotPos A cs false e.u).x) ∨
             (e.u = .seg k 1 ∧ (slotPos A cs false e.u).x = edgeXp A k ∧
              (slotPos A cs false e.u).y = (edgeY k.val : Int) - 1))) ∨
          (s.val = 2 ∧
            ((VertSegInfo A cs e true k (slotPos A cs false e.u).y ((edgeY k.val : Int) - 1)) ∨
             (e.u = .seg k 2 ∧ (slotPos A cs false e.u).x = (edgeXq A k : Int) - 2 ∧
              (slotPos A cs false e.u).y = edgeY k.val))) ∨
          (s.val = 3 ∧
            ((e.u = .v ⟨A.edges[k.val].v, (A.wf _ (List.getElem_mem k.isLt)).2⟩ ∧
              (slotPos A cs false e.u).y = 0) ∨
             (e.u = .seg k 3 ∧ (slotPos A cs false e.u).x = edgeXq A k ∧
              (slotPos A cs false e.u).y = 12))) := by
        intro e hg hev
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
          left; refine ⟨congrArg Fin.val hs0, Or.inr ⟨hue, by rw [hue]; rfl, by rw [hue]; rfl⟩⟩
        · obtain ⟨h1, h4, h3', hxu', hxv', hy', hsk', hLo', hHi', hC'⟩ := hvs
          have hx_eq : (slotPos A cs true (.seg k s)).x = portX A d' k' := by
            rw [← hev]; exact hxv'
          have hb := slotPos_seg_box A cs true k s; dsimp only at hb
          have hport : (decide (s.val ≥ 2), k) = (d', k') := by
            by_contra hne; have hsep := portX_sep A _ _ _ _ hne
            dsimp only [portX] at hx_eq hsep hb; split_ifs at hx_eq hsep hb <;> omega
          obtain ⟨hd', hk'⟩ := Prod.mk.inj hport; subst hk'
          rcases d' with _ | _
          · simp only [Bool.false_eq_true, ↓reduceIte] at hy' hLo' hHi' hsk' hC'
            have hlo : yLo' = 12 := by
              have h5 := hy'.1; rw [hev] at h5
              rcases s with ⟨sv, hs⟩
              rcases (show sv = 0 ∨ sv = 1 ∨ sv = 2 ∨ sv = 3 by omega) with
                rfl | rfl | rfl | rfl <;>
                [ (simp only [slotPos] at h5; exact h5.symm);
                  (simp only [slotPos] at h5; omega);
                  simp at hd'; simp at hd' ]
            have he_seg : s = 0 := by
              have he0 := (hLo' yLo' rfl).1.mp hlo
              exact (SideSlot.seg.inj (hev.symm.trans he0)).2
            have hhi : (slotPos A cs false e.u).y = yHi' := hy'.2
            left; refine ⟨congrArg Fin.val he_seg, Or.inl ?_⟩
            have hvs' : VertSegInfo A cs e false k yLo' yHi' :=
              ⟨h1, h4, h3', hxu', hxv', hy', hsk', hLo', hHi', hC'⟩
            rwa [hlo, ← hhi] at hvs'
          · simp only [↓reduceIte] at hy' hLo' hHi' hsk' hC'
            have hhi : yHi' = (edgeY k.val : Int) - 1 := by
              have h5 := hy'.2; rw [hev] at h5
              rcases s with ⟨sv, hs⟩
              rcases (show sv = 0 ∨ sv = 1 ∨ sv = 2 ∨ sv = 3 by omega) with
                rfl | rfl | rfl | rfl <;>
                [ simp at hd'; simp at hd';
                  (simp only [slotPos] at h5; exact h5.symm);
                  (simp [slotPos] at h5; omega) ]
            have he_seg : s = 2 := by
              have he2 := (hHi' yHi' rfl).1.mp hhi
              exact (SideSlot.seg.inj (hev.symm.trans he2)).2
            have hlo : (slotPos A cs false e.u).y = yLo' := hy'.1
            right; right; left; refine ⟨congrArg Fin.val he_seg, Or.inl ?_⟩
            have hvs' : VertSegInfo A cs e true k yLo' yHi' :=
              ⟨h1, h4, h3', hxu', hxv', hy', hsk', hLo', hHi', hC'⟩
            rwa [← hlo, hhi] at hvs'
        · rw [hev] at hve; obtain ⟨rfl, hs1⟩ := SideSlot.seg.inj hve
          right; left; refine ⟨congrArg Fin.val hs1, Or.inr ⟨hue,
            by rw [hue]; rfl, by rw [hue]; rfl⟩⟩
        · obtain ⟨hx1, hx2, hx3, hyu', hyv', hxv', hxu', hsk', hLo', hHi', hC'⟩ := htr
          have hy_eq : (slotPos A cs true (.seg k s)).y = edgeY k'.val := by
            rw [← hev]; exact hyv'
          have hkx : k' = k := by
            rcases slotPos_y_trichotomy A cs true (.seg k s) with
              ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _, h10 | h12⟩ |
              ⟨_, ⟨k₁, s₁, h1, _, hsy⟩ | ⟨_, _, h⟩⟩ <;> try cases h
            · rw [h10] at hy_eq; dsimp only [edgeY] at hy_eq; omega
            · rw [h12] at hy_eq; dsimp only [edgeY] at hy_eq; omega
            · obtain ⟨rfl, _⟩ := SideSlot.seg.inj h1
              dsimp only [edgeY] at hy_eq hsy; exact Fin.ext (by omega)
          subst hkx
          have hxlo : xLo' = (edgeXp A k' : Int) + 2 := by
            have hx5 := hxv'; rw [hev] at hx5
            rcases s with ⟨sv, hs⟩
            rcases (show sv = 0 ∨ sv = 1 ∨ sv = 2 ∨ sv = 3 by omega) with
              rfl | rfl | rfl | rfl <;>
              [ (simp [slotPos] at hy_eq; omega);
                (simp only [slotPos] at hx5; exact hx5.symm);
                (simp only [slotPos] at hy_eq; omega);
                (simp [slotPos] at hy_eq; omega) ]
          have he_seg : s = 1 := by
            have he1 := hLo'.1.mp hxlo
            exact (SideSlot.seg.inj (hev.symm.trans he1)).2
          have hxhi : (slotPos A cs false e.u).x = xHi' := hxu'
          right; left; refine ⟨congrArg Fin.val he_seg, Or.inl ?_⟩
          have htr' : HorizTrackInfo A cs e k' xLo' xHi' :=
            ⟨hx1, hx2, hx3, hyu', hyv', hxv', hxu', hsk', hLo', hHi', hC'⟩
          rwa [hxlo, ← hxhi] at htr'
        · rw [hev] at hve; obtain ⟨rfl, hs2⟩ := SideSlot.seg.inj hve
          right; right; left; refine ⟨congrArg Fin.val hs2, Or.inr ⟨hue,
            by rw [hue]; rfl, by rw [hue]; rfl⟩⟩
        · rw [hev] at hve; obtain ⟨rfl, hs3⟩ := SideSlot.seg.inj hve
          right; right; right; refine ⟨congrArg Fin.val hs3, Or.inr ⟨hue,
            by rw [hue]; rfl, by rw [hue]; rfl⟩⟩
        · rw [hev] at hve; obtain ⟨rfl, hs3⟩ := SideSlot.seg.inj hve
          right; right; right; refine ⟨congrArg Fin.val hs3, Or.inl ⟨by
            rw [hue]; congr 1; exact Fin.ext hkv', by rw [hue]; rfl⟩⟩
      rcases hseg_ray e₁ hg1 hv0 with ⟨hs0, h1⟩ | ⟨hs1, h1⟩ | ⟨hs2, h1⟩ | ⟨hs3, h1⟩ <;>
      rcases hseg_ray e₂ hg2 hv2 with ⟨hs0', h2⟩ | ⟨hs1', h2⟩ | ⟨hs2', h2⟩ | ⟨hs3', h2⟩ <;>
      try omega
      · have hs_eq : s = 0 := Fin.ext hs0; subst hs_eq
        rcases h1 with hv1 | ⟨hu1, hx1, hy1⟩ <;> rcases h2 with hv2 | ⟨hu2, hx2, hy2⟩
        · have hne_uv : (e₁.u, e₁.v) ≠ (e₂.u, e₂.v) := fun h => hu (Prod.mk.inj h).1
          rcases vertSeg_disjoint_of_ne A cs false k he1 he2 hne_uv hv1 hv2 with h | h <;>
            (have := hv1.1; have := hv1.2.1; have := hv2.1; have := hv2.2.1; omega)
        · obtain ⟨h1', h4', _, hxu', _, hy', _⟩ := hv1
          exact segsOverlapAtShared_vert_vs _ _ _ (by rw [hxu']; rfl)
            (by have h_a : (slotPos A cs true (.seg k 0)).y = 12 := rfl; omega)
            (Or.inr (by
              have h_a : (slotPos A cs true (.seg k 0)).y = 12 := rfl
              rw [h_a, hy2]; nlinarith))
        · rw [segsOverlapAtShared_symm]
          obtain ⟨h1', h4', _, hxu', _, hy', _⟩ := hv2
          exact segsOverlapAtShared_vert_vs _ _ _ (by rw [hxu']; rfl)
            (by have h_a : (slotPos A cs true (.seg k 0)).y = 12 := rfl; omega)
            (Or.inr (by
              have h_a : (slotPos A cs true (.seg k 0)).y = 12 := rfl
              rw [h_a, hy1]; nlinarith))
        · exact absurd (hu1.trans hu2.symm) hu
      · have hs_eq : s = 1 := Fin.ext hs1; subst hs_eq
        rcases h1 with ht1 | ⟨hu1, hx1, hy1⟩ <;> rcases h2 with ht2 | ⟨hu2, hx2, hy2⟩
        · have hne_uv : (e₁.u, e₁.v) ≠ (e₂.u, e₂.v) := fun h => hu (Prod.mk.inj h).1
          rcases horizTrack_disjoint_of_ne A cs k he1 he2 hne_uv ht1 ht2 with h | h <;>
            (have := ht1.1; have := ht1.2.1; have := ht2.1; have := ht2.2.1; omega)
        · obtain ⟨h1', h4', _, hyu', _, hxv', hxu', _⟩ := ht1
          exact segsOverlapAtShared_horiz_vs _ _ _ (by rw [hyu']; rfl)
            (by have h_a : (slotPos A cs true (.seg k 1)).x = (edgeXp A k : Int) + 2 := rfl; omega)
            (Or.inl (by rw [hy2]; simp [slotPos]))
        · rw [segsOverlapAtShared_symm]
          obtain ⟨h1', h4', _, hyu', _, hxv', hxu', _⟩ := ht2
          exact segsOverlapAtShared_horiz_vs _ _ _ (by rw [hyu']; rfl)
            (by have h_a : (slotPos A cs true (.seg k 1)).x = (edgeXp A k : Int) + 2 := rfl; omega)
            (Or.inl (by rw [hy1]; simp [slotPos]))
        · exact absurd (hu1.trans hu2.symm) hu
      · have hs_eq : s = 2 := Fin.ext hs2; subst hs_eq
        rcases h1 with hv1 | ⟨hu1, hx1, hy1⟩ <;> rcases h2 with hv2 | ⟨hu2, hx2, hy2⟩
        · have hne_uv : (e₁.u, e₁.v) ≠ (e₂.u, e₂.v) := fun h => hu (Prod.mk.inj h).1
          rcases vertSeg_disjoint_of_ne A cs true k he1 he2 hne_uv hv1 hv2 with h | h <;>
            (have := hv1.1; have := hv1.2.1; have := hv2.1; have := hv2.2.1; omega)
        · obtain ⟨h1', h4', _, hxu', _, hy', _⟩ := hv1
          exact segsOverlapAtShared_vert_vs _ _ _ (by rw [hxu']; rfl)
            (by have h_a : (slotPos A cs true (.seg k 2)).y = (edgeY k.val : Int) - 1 := rfl; omega)
            (Or.inl (by rw [hx2]; simp [slotPos]))
        · rw [segsOverlapAtShared_symm]
          obtain ⟨h1', h4', _, hxu', _, hy', _⟩ := hv2
          exact segsOverlapAtShared_vert_vs _ _ _ (by rw [hxu']; rfl)
            (by have h_a : (slotPos A cs true (.seg k 2)).y = (edgeY k.val : Int) - 1 := rfl; omega)
            (Or.inl (by rw [hx1]; simp [slotPos]))
        · exact absurd (hu1.trans hu2.symm) hu
      · have hs_eq : s = 3 := Fin.ext hs3; subst hs_eq
        have hfb := fanIn_x_bounds A k
        have hax : (slotPos A cs true (.seg k 3)).x = edgeXq A k := rfl
        rcases h1 with ⟨hu1, hy1⟩ | ⟨hu1, hx1, hy1⟩ <;> rcases h2 with ⟨hu2, hy2⟩ | ⟨hu2, hx2, hy2⟩
        · exact absurd (hu1.trans hu2.symm) hu
        · rw [segsOverlapAtShared_symm]
          exact segsOverlapAtShared_vert_vs _ _ _ (by rw [hx2]; rfl) (by rw [hy2]; simp [slotPos])
            (Or.inl (by
              have : (slotPos A cs false e₁.u).x =
                  (A.edges[k.val].v : Int) * vertStride A.edges.length := by
                rw [hu1]; dsimp only [slotPos]; simp
              rw [this, hax]; omega))
        · exact segsOverlapAtShared_vert_vs _ _ _ (by rw [hx1]; rfl) (by rw [hy1]; simp [slotPos])
            (Or.inl (by
              have : (slotPos A cs false e₂.u).x =
                  (A.edges[k.val].v : Int) * vertStride A.edges.length := by
                rw [hu2]; dsimp only [slotPos]; simp
              rw [this, hax]; omega))
        · exact absurd (hu1.trans hu2.symm) hu
  | hex c p =>
      have hv2 : e₂.v = .hex c p := hv.symm.trans hv0
      have hhex_ray : ∀ e : RawBipEdge F n A.V A.edges.length cs.length,
          RawEdgeGeom A cs e → e.v = .hex c p →
          (∃ a : Fin 3, e.u = .hex c a ∧
            hexGadgetGraph.adj ⟨a.val, by omega⟩ ⟨3 + p.val, by omega⟩ = true) ∨
          (p.val = 1 ∧ (∃ d yLo yHi, VertSegInfo A cs e d cs[c.val].k yLo yHi ∧
            (slotPos A cs false e.u).x = crossX A cs[c.val] ∧
            (slotPos A cs false e.u).y ≠ (slotPos A cs true (.hex c 1)).y)) ∨
          (p.val = 0 ∧ (∃ xLo xHi, HorizTrackInfo A cs e cs[c.val].i xLo xHi ∧
            (slotPos A cs false e.u).y = crossY A cs[c.val] ∧
            (slotPos A cs false e.u).x ≠ (slotPos A cs true (.hex c 0)).x)) := by
        intro e hg hev
        rcases hg with
          ⟨_, _, _, _, hve⟩ | ⟨_, hve⟩ | ⟨_, hve⟩ | ⟨_, hve⟩ |
          ⟨c', a', b', hadj, hue, hve⟩ | ⟨_, _, _, _, hve⟩ | ⟨_, _, hve⟩ |
          ⟨d', k', yLo', yHi', hvs⟩ | ⟨_, _, hve⟩ | ⟨k', xLo', xHi', htr⟩ |
          ⟨_, _, hve⟩ | ⟨_, _, hve⟩ | ⟨_, _, _, _, hve⟩
        · rw [hev] at hve; cases hve
        · rw [hev] at hve; cases hve
        · rw [hev] at hve; cases hve
        · rw [hev] at hve; cases hve
        · rw [hev] at hve; obtain ⟨rfl, rfl⟩ := SideSlot.hex.inj hve
          left; exact ⟨a', hue, hadj⟩
        · rw [hev] at hve; cases hve
        · rw [hev] at hve; cases hve
        · have hx_eq := hvs.2.2.2.2.1; rw [hev] at hx_eq
          obtain ⟨hp1, hck, hcd⟩ := hex_x_zero_of_eq_portX A cs c p true d' k' hx_eq
          rw [← hck, ← hcd] at hvs
          have h4' := hvs.2.1
          have hy' := hvs.2.2.2.2.2.1; rw [hev] at hy'
          have hp_eq : p = 1 := Fin.ext hp1; subst hp_eq
          right; left; refine ⟨hp1, _, _, _, hvs, ?_, ?_⟩
          · rw [hvs.2.2.2.1]; rfl
          · split_ifs at hy' <;> omega
        · rw [hev] at hve; cases hve
        · have hy_eq := htr.2.2.2.2.1; rw [hev] at hy_eq
          obtain ⟨hp0, hci⟩ := hex_y_zero_of_eq_edgeY A cs c p true k' hy_eq
          rw [← hci] at htr
          have h2' := htr.2.1
          have hxu' := htr.2.2.2.2.2.2.1
          have hxv' := htr.2.2.2.2.2.1; rw [hev] at hxv'
          have hp_eq : p = 0 := Fin.ext hp0; subst hp_eq
          right; right; refine ⟨hp0, _, _, htr, ?_, ?_⟩
          · rw [htr.2.2.2.1]; rfl
          · omega
        · rw [hev] at hve; cases hve
        · rw [hev] at hve; cases hve
        · rw [hev] at hve; cases hve
      rcases hhex_ray e₁ hg1 hv0 with ⟨a1, hu1, ha1⟩ | ⟨hp1, d1, _, _, hvi1, hx1, hy1⟩ |
          ⟨hp0, _, _, ht1, hy1, hx1⟩ <;>
      rcases hhex_ray e₂ hg2 hv2 with ⟨a2, hu2, ha2⟩ | ⟨hp1', d2, _, _, hvi2, hx2, hy2⟩ |
          ⟨hp0', _, _, ht2, hy2, hx2⟩ <;>
      try omega
      · have hne_a : a1 ≠ a2 := fun h => hu (by rw [hu1, hu2, h])
        have hsh : segsOverlapAtShared (slotPos A cs true (.hex c p))
            (slotPos A cs false (.hex c a1)) (slotPos A cs false (.hex c a2)) =
            segsOverlapAtShared (hexGadgetPos cs[c.val].isDrop ⟨3 + p.val, by omega⟩)
              (hexGadgetPos cs[c.val].isDrop ⟨a1.val, by omega⟩)
              (hexGadgetPos cs[c.val].isDrop ⟨a2.val, by omega⟩) := by
          rw [← segsOverlapAtShared_shift (-(crossX A cs[c.val] : Int)) (-(crossY A cs[c.val] : Int))]
          congr 1 <;>
          · rw [slotPos_hex_eq_add]
            simp [shiftPt, hexGadgetPos]
        rw [hu1, hu2, hsh]
        have hp_lt := p.isLt; have ha1_lt := a1.isLt; have ha2_lt := a2.isLt
        have hnd := (hexGadget_internal_no_hit cs[c.val].isDrop).1 ⟨a1.val, by omega⟩
          ⟨3 + p.val, by omega⟩ ⟨a2.val, by omega⟩ ⟨3 + p.val, by omega⟩
          ha1 ha2 (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
          (fun heq => hne_a (Fin.ext (by
            have := congrArg Fin.val (Prod.mk.inj heq).1; dsimp at this; omega)))
        have hne12 : (⟨a1.val, by omega⟩ : Fin 6) ≠ ⟨a2.val, by omega⟩ := fun h =>
          hne_a (Fin.ext (by have := congrArg Fin.val h; dsimp at this; exact this))
        have hne14 : (⟨a1.val, by omega⟩ : Fin 6) ≠ ⟨3 + p.val, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        have hne32 : (⟨3 + p.val, by omega⟩ : Fin 6) ≠ ⟨a2.val, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        simpa [edgesIntersect, beq_iff_eq, hne12, hne14, hne32] using hnd
      · have hp_eq : p = 1 := Fin.ext hp1'; subst hp_eq
        have hbx : (slotPos A cs false (.hex c a1)).x ≠ crossX A cs[c.val] := by
          have hf := (hex_port_local_facts a1 1 ha1).2.2.2.2.1 rfl
          rw [slotPos_hex_eq_add]; rcases hf with ha | ha <;> simp [hexLocalPt, ha]
        have hsx : (slotPos A cs true (.hex c 1)).x = crossX A cs[c.val] := by
          rw [slotPos_hex_eq_add]; simp [hexLocalPt]
        rw [segsOverlapAtShared_symm]
        exact segsOverlapAtShared_vert_vs _ _ _ (by rw [hx2, hsx]) hy2
          (by rw [hu1]; exact Or.inl hbx)
      · have hp_eq : p = 0 := Fin.ext hp0'; subst hp_eq
        have hby : (slotPos A cs false (.hex c a1)).y ≠ crossY A cs[c.val] := by
          have hf := (hex_port_local_facts a1 0 ha1).2.2.2.2.2 rfl
          rw [slotPos_hex_eq_add]; rcases hf with ha | ha <;>
            cases hd' : cs[c.val].isDrop <;> simp [hexLocalPt, ha]
        have hsy : (slotPos A cs true (.hex c 0)).y = crossY A cs[c.val] := by
          rw [slotPos_hex_eq_add]; simp [hexLocalPt]
        rw [segsOverlapAtShared_symm]
        exact segsOverlapAtShared_horiz_vs _ _ _ (by rw [hy2, hsy]) hx2
          (by rw [hu1]; exact Or.inl hby)
      · have hp_eq : p = 1 := Fin.ext hp1; subst hp_eq
        have hbx : (slotPos A cs false (.hex c a2)).x ≠ crossX A cs[c.val] := by
          have hf := (hex_port_local_facts a2 1 ha2).2.2.2.2.1 rfl
          rw [slotPos_hex_eq_add]; rcases hf with ha | ha <;> simp [hexLocalPt, ha]
        have hsx : (slotPos A cs true (.hex c 1)).x = crossX A cs[c.val] := by
          rw [slotPos_hex_eq_add]; simp [hexLocalPt]
        exact segsOverlapAtShared_vert_vs _ _ _ (by rw [hx1, hsx]) hy1
          (by rw [hu2]; exact Or.inl hbx)
      · exfalso
        have hp_eq : p = 1 := Fin.ext hp1; subst hp_eq
        have hcd1 : d1 = cs[c.val].isDrop := by
          obtain ⟨_, _, h⟩ := hex_x_zero_of_eq_portX A cs c 1 true d1 cs[c.val].k
            (hv0 ▸ hvi1.2.2.2.2.1)
          exact h.symm
        have hcd2 : d2 = cs[c.val].isDrop := by
          obtain ⟨_, _, h⟩ := hex_x_zero_of_eq_portX A cs c 1 true d2 cs[c.val].k
            (hv2 ▸ hvi2.2.2.2.2.1)
          exact h.symm
        subst hcd1; subst hcd2
        have hne_uv : (e₁.u, e₁.v) ≠ (e₂.u, e₂.v) := fun h => hu (Prod.mk.inj h).1
        have hdis := vertSeg_disjoint_of_ne A cs cs[c.val].isDrop cs[c.val].k he1 he2 hne_uv hvi1 hvi2
        have hy₁ := hvi1.2.2.2.2.2.1; have hy₂ := hvi2.2.2.2.2.2.1
        have := hvi1.1; have := hvi1.2.1; have := hvi2.1; have := hvi2.2.1
        rw [hv0] at hy₁; rw [hv2] at hy₂
        split_ifs at hy₁ hy₂ <;> rcases hdis with h | h <;> omega
      · have hp_eq : p = 0 := Fin.ext hp0; subst hp_eq
        have hby : (slotPos A cs false (.hex c a2)).y ≠ crossY A cs[c.val] := by
          have hf := (hex_port_local_facts a2 0 ha2).2.2.2.2.2 rfl
          rw [slotPos_hex_eq_add]; rcases hf with ha | ha <;>
            cases hd' : cs[c.val].isDrop <;> simp [hexLocalPt, ha]
        have hsy : (slotPos A cs true (.hex c 0)).y = crossY A cs[c.val] := by
          rw [slotPos_hex_eq_add]; simp [hexLocalPt]
        exact segsOverlapAtShared_horiz_vs _ _ _ (by rw [hy1, hsy]) hx1
          (by rw [hu2]; exact Or.inl hby)
      · exfalso
        have hp_eq : p = 0 := Fin.ext hp0; subst hp_eq
        have hne_uv : (e₁.u, e₁.v) ≠ (e₂.u, e₂.v) := fun h => hu (Prod.mk.inj h).1
        have hdis := horizTrack_disjoint_of_ne A cs cs[c.val].i he1 he2 hne_uv ht1 ht2
        have hx₁ := ht1.2.2.2.2.2.1; have hx₂ := ht2.2.2.2.2.2.1
        rw [hv0] at hx₁; rw [hv2] at hx₂
        have := ht1.1; have := ht1.2.1; have := ht2.1; have := ht2.2.1
        rcases hdis with h | h <;> omega

/-! ## Section 4: Disjoint-Endpoint Separation & Planar Drawing Theorem -/

private theorem vertSeg_endpoints_ok {F : Type} [CommRing F] {n : Nat}
    {A : NormABP F n} {cs : List (CrossDesc A.edges.length)}
    {e : RawBipEdge F n A.V A.edges.length cs.length}
    {d : Bool} {k : Fin A.edges.length} {yLo yHi : Int}
    (hvs : VertSegInfo A cs e d k yLo yHi) :
    ((∃ c, e.u = .hex c 1) ∨ (∃ k', e.u = .seg k' 1) ∨ (∃ k', e.u = .seg k' 3)) ∧
    ((∃ c, e.v = .hex c 1) ∨ (∃ k', e.v = .seg k' 0) ∨ (∃ k', e.v = .seg k' 2)) := by
  have h1 := hvs.1; have h4 := hvs.2.1; have h3 := hvs.2.2.1
  have hxu := hvs.2.2.2.1; have hxv := hvs.2.2.2.2.1; have hy := hvs.2.2.2.2.2.1
  have hyk : 40 ≤ (edgeY k.val : Int) := by dsimp only [edgeY]; omega
  constructor
  · rcases slotPos_y_trichotomy A cs false e.u with
      ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨k', s', hu, hs03, h10 | h12⟩ |
      ⟨_, ⟨k', s', hu, hs12, hsy⟩ | ⟨c, p, hu⟩⟩
    · cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy <;> omega
    · cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy <;> omega
    · rcases hs03 with h0 | h3
      · have hs' : s' = 0 := Fin.ext h0; subst hs'
        rw [hu] at hy; cases d <;> simp [slotPos] at hy <;> omega
      · have hs' : s' = 3 := Fin.ext h3; subst hs'; exact Or.inr (Or.inr ⟨k', hu⟩)
    · rcases hs03 with h0 | h3
      · have hs' : s' = 0 := Fin.ext h0; subst hs'
        rw [hu] at hy; cases d <;> simp [slotPos] at hy <;> omega
      · have hs' : s' = 3 := Fin.ext h3; subst hs'; exact Or.inr (Or.inr ⟨k', hu⟩)
    · rcases hs12 with h1' | h2'
      · have hs' : s' = 1 := Fin.ext h1'; subst hs'; exact Or.inr (Or.inl ⟨k', hu⟩)
      · have hs' : s' = 2 := Fin.ext h2'; subst hs'
        exfalso; rw [hu] at hxu hy
        have hx2 : (slotPos A cs false (.seg k' 2)).x = (edgeXq A k' : Int) - 2 := rfl
        have hport : (true, k') = (d, k) := by
          by_contra hne; have hsep := portX_sep A _ _ _ _ hne
          cases d <;> simp only [portX, Bool.false_eq_true, ↓reduceIte] at hxu hsep <;> omega
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hport
        simp [slotPos] at hy; omega
    · rw [hu] at hxu
      obtain ⟨hp1, _, _⟩ := hex_x_zero_of_eq_portX A cs c p false d k hxu
      exact Or.inl ⟨c, hu.trans (congrArg (SideSlot.hex c) (Fin.ext hp1))⟩
  · rcases slotPos_y_trichotomy A cs true e.v with
      ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨k', s', hv, hs03, h10 | h12⟩ |
      ⟨_, ⟨k', s', hv, hs12, hsy⟩ | ⟨c, p, hv⟩⟩
    · cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy <;> omega
    · cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy <;> omega
    · rcases hs03 with h0 | h3
      · have hs' : s' = 0 := Fin.ext h0; subst hs'; exact Or.inr (Or.inl ⟨k', hv⟩)
      · have hs' : s' = 3 := Fin.ext h3; subst hs'
        rw [hv] at hy; cases d <;> simp [slotPos] at hy <;> omega
    · rcases hs03 with h0 | h3
      · have hs' : s' = 0 := Fin.ext h0; subst hs'; exact Or.inr (Or.inl ⟨k', hv⟩)
      · have hs' : s' = 3 := Fin.ext h3; subst hs'
        rw [hv] at hy; cases d <;> simp [slotPos] at hy <;> omega
    · rcases hs12 with h1' | h2'
      · have hs' : s' = 1 := Fin.ext h1'; subst hs'
        exfalso; rw [hv] at hxv hy
        have hx1 : (slotPos A cs true (.seg k' 1)).x = (edgeXp A k' : Int) + 2 := rfl
        have hport : (false, k') = (d, k) := by
          by_contra hne; have hsep := portX_sep A _ _ _ _ hne
          cases d <;> simp only [portX, Bool.false_eq_true, ↓reduceIte] at hxv hsep <;> omega
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hport
        simp [slotPos] at hy; omega
      · have hs' : s' = 2 := Fin.ext h2'; subst hs'; exact Or.inr (Or.inr ⟨k', hv⟩)
    · rw [hv] at hxv
      obtain ⟨hp1, _, _⟩ := hex_x_zero_of_eq_portX A cs c p true d k hxv
      exact Or.inl ⟨c, hv.trans (congrArg (SideSlot.hex c) (Fin.ext hp1))⟩

private theorem horizTrack_endpoints_ok {F : Type} [CommRing F] {n : Nat}
    {A : NormABP F n} {cs : List (CrossDesc A.edges.length)}
    {e : RawBipEdge F n A.V A.edges.length cs.length}
    {k : Fin A.edges.length} {xLo xHi : Int}
    (htr : HorizTrackInfo A cs e k xLo xHi) :
    ((∃ c, e.u = .hex c 0) ∨ (∃ k', e.u = .seg k' 2)) ∧
    ((∃ c, e.v = .hex c 0) ∨ (e.v = .seg k 1)) := by
  have hyu := htr.2.2.2.1
  have hyk : 40 ≤ (edgeY k.val : Int) := by dsimp only [edgeY]; omega
  constructor
  · rcases slotPos_y_trichotomy A cs false e.u with
      ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h10 | h12⟩ |
      ⟨_, ⟨k', s', hu, hs12, _⟩ | ⟨c, p, hu⟩⟩
    · omega
    · omega
    · omega
    · omega
    · rcases hs12 with h1' | h2'
      · have hs' : s' = 1 := Fin.ext h1'; subst hs'
        exfalso; rw [hu] at hyu
        have hy1 : (slotPos A cs false (.seg k' 1)).y = (edgeY k'.val : Int) - 1 := rfl
        rw [hy1] at hyu
        by_cases hk : k' = k
        · subst hk; omega
        · have := lt_or_gt_of_ne (Fin.val_ne_of_ne hk)
          rcases this with hlt | hgt
          · have := edgeY_lt_add_20 k' k hlt; omega
          · have := edgeY_lt_add_20 k k' hgt; omega
      · have hs' : s' = 2 := Fin.ext h2'; subst hs'; exact Or.inr ⟨k', hu⟩
    · rw [hu] at hyu
      obtain ⟨hp0, _⟩ := hex_y_zero_of_eq_edgeY A cs c p false k hyu
      exact Or.inl ⟨c, hu.trans (congrArg (SideSlot.hex c) (Fin.ext hp0))⟩
  · rcases htr.2.2.2.2.2.2.2.2.2.2 with hlo | ⟨c, hci, hlo⟩
    · exact Or.inr (htr.2.2.2.2.2.2.2.2.1.1.mp hlo)
    · exact Or.inl ⟨c, htr.2.2.2.2.2.2.2.2.1.2 c hci hlo⟩

private def slotBand {V E C : Nat} : SideSlot V E C → SideSlot V E C → Nat
  | .v _, .v _ | .back, _ | _, .back => 0
  | .seg _ s, .v _ => if s.val = 0 then 1 else 3
  | .v _, .seg _ s => if s.val = 3 then 1 else 3
  | .seg _ s₁, .seg _ s₂ =>
      match s₁.val, s₂.val with
      | 0, 0 | 3, 3 => 2
      | 1, 1 | 2, 2 | 2, 1 => 4
      | _, _ => 3
  | .seg _ s, .hex _ p => if s.val = 2 ∧ p.val = 0 then 4 else 3
  | .hex _ p, .seg _ s => if p.val = 0 ∧ s.val = 1 then 4 else 3
  | .hex _ p₁, .hex _ p₂ => if p₁.val = 1 ∧ p₂.val = 1 then 3 else 4
  | _, _ => 3

private theorem slotBand_of_geom {F : Type} [CommRing F] {n : Nat}
    {A : NormABP F n} {cs : List (CrossDesc A.edges.length)}
    {e : RawBipEdge F n A.V A.edges.length cs.length} (g : RawEdgeGeom A cs e) :
    (slotBand e.u e.v = 0 ∧ (slotPos A cs false e.u).y ≤ 0 ∧ (slotPos A cs true e.v).y ≤ 0) ∨
    (slotBand e.u e.v = 1 ∧ 0 ≤ (slotPos A cs false e.u).y ∧ (slotPos A cs false e.u).y ≤ 10 ∧
      0 ≤ (slotPos A cs true e.v).y ∧ (slotPos A cs true e.v).y ≤ 10) ∨
    (slotBand e.u e.v = 2 ∧ 10 ≤ (slotPos A cs false e.u).y ∧ (slotPos A cs false e.u).y ≤ 12 ∧
      10 ≤ (slotPos A cs true e.v).y ∧ (slotPos A cs true e.v).y ≤ 12) ∨
    (slotBand e.u e.v = 3 ∧ 12 ≤ (slotPos A cs false e.u).y ∧ 12 ≤ (slotPos A cs true e.v).y) ∨
    (slotBand e.u e.v = 4 ∧ 37 ≤ (slotPos A cs false e.u).y ∧ 37 ≤ (slotPos A cs true e.v).y) := by
  cases g with
  | vloop _ _ _ he => exact Or.inl ⟨by simp [slotBand, he.1, he.2], by simp [he.1, he.2, slotPos]⟩
  | back0 he => exact Or.inl ⟨by simp [slotBand, he.1, he.2], by simp [he.1, he.2, slotPos]⟩
  | back1 he => exact Or.inl ⟨by simp [slotBand, he.1, he.2], by simp [he.1, he.2, slotPos]⟩
  | back2 he => exact Or.inl ⟨by simp [slotBand, he.1, he.2], by simp [he.1, he.2, slotPos]⟩
  | hex c a b hadj he =>
      have ha := (slotPos_hex_box A cs false c a).2.2.2.2
      have hb := (slotPos_hex_box A cs true c b).2.2.2.2
      have hf := (hex_port_local_facts a b hadj).1
      right; right; right; right
      rw [he.1, he.2]
      refine ⟨?_, ha, hb⟩
      simp [slotBand, hf]
  | fanOut k _ _ he =>
      right; left; exact ⟨by simp [slotBand, he.1, he.2], by simp [he.1, he.2, slotPos]⟩
  | seg0Self k he =>
      right; right; left; exact ⟨by simp [slotBand, he.1, he.2], by simp [he.1, he.2, slotPos]⟩
  | vertSeg d k yLo yHi hvs =>
      have h1 := hvs.1; have h4 := hvs.2.1; have hy := hvs.2.2.2.2.2.1
      obtain ⟨hu_ok, hv_ok⟩ := vertSeg_endpoints_ok hvs
      have hb3 : slotBand e.u e.v = 3 := by
        rcases hu_ok with ⟨cu, hu⟩ | ⟨ku, hu⟩ | ⟨ku, hu⟩ <;>
        rcases hv_ok with ⟨cv, hv⟩ | ⟨kv, hv⟩ | ⟨kv, hv⟩ <;>
        (rw [hu, hv]; simp [slotBand])
      right; right; right; left
      refine ⟨hb3, ?_, ?_⟩ <;> cases d <;> simp at hy <;> omega
  | seg1Self k he =>
      have hyk : 40 ≤ (edgeY k.val : Int) := by dsimp only [edgeY]; omega
      right; right; right; right; exact ⟨by simp [slotBand, he.1, he.2], by simp [he.1, he.2, slotPos]; omega⟩
  | horizTrack k xLo xHi htr =>
      have hyk : 40 ≤ (edgeY k.val : Int) := by dsimp only [edgeY]; omega
      obtain ⟨hu_ok, hv_ok⟩ := horizTrack_endpoints_ok htr
      have hb4 : slotBand e.u e.v = 4 := by
        rcases hu_ok with ⟨cu, hu⟩ | ⟨ku, hu⟩ <;>
        rcases hv_ok with ⟨cv, hv⟩ | hv <;>
        (rw [hu, hv]; simp [slotBand])
      right; right; right; right; exact ⟨hb4, by simp [htr.2.2.2.1, htr.2.2.2.2.1]; omega⟩
  | seg2Self k he =>
      have hyk : 40 ≤ (edgeY k.val : Int) := by dsimp only [edgeY]; omega
      right; right; right; right; exact ⟨by simp [slotBand, he.1, he.2], by simp [he.1, he.2, slotPos]; omega⟩
  | seg3Self k he =>
      right; right; left; exact ⟨by simp [slotBand, he.1, he.2], by simp [he.1, he.2, slotPos]⟩
  | fanIn k _ _ he =>
      right; left; exact ⟨by simp [slotBand, he.1, he.2], by simp [he.1, he.2, slotPos]⟩

private theorem sb_vloop {F : Type} {n V E C : Nat} {e : RawBipEdge F n V E C} {v : Fin V}
    (h : e.u = .v v ∧ e.v = .v v) : slotBand e.u e.v = 0 := by
  simp [slotBand, h.1, h.2]

private theorem sb_back0 {F : Type} {n V E C : Nat} {e : RawBipEdge F n V E C} {v : Fin V}
    (h : e.u = .back ∧ e.v = .v v) : slotBand e.u e.v = 0 := by
  simp [slotBand, h.1, h.2]

private theorem sb_back1 {F : Type} {n V E C : Nat} {e : RawBipEdge F n V E C}
    (h : e.u = .back ∧ e.v = .back) : slotBand e.u e.v = 0 := by
  simp [slotBand, h.1, h.2]

private theorem sb_back2 {F : Type} {n V E C : Nat} {e : RawBipEdge F n V E C} {v : Fin V}
    (h : e.u = .v v ∧ e.v = .back) : slotBand e.u e.v = 0 := by
  simp [slotBand, h.1, h.2]

private theorem sb_fanOut {F : Type} {n V E C : Nat} {e : RawBipEdge F n V E C} {k : Fin E} {u : Fin V}
    (h : e.u = .seg k 0 ∧ e.v = .v u) : slotBand e.u e.v = 1 := by
  simp [slotBand, h.1, h.2]

private theorem sb_fanIn {F : Type} {n V E C : Nat} {e : RawBipEdge F n V E C} {k : Fin E} {v : Fin V}
    (h : e.u = .v v ∧ e.v = .seg k 3) : slotBand e.u e.v = 1 := by
  simp [slotBand, h.1, h.2]

private theorem sb_seg0 {F : Type} {n V E C : Nat} {e : RawBipEdge F n V E C} {k : Fin E}
    (h : e.u = .seg k 0 ∧ e.v = .seg k 0) : slotBand e.u e.v = 2 := by
  simp [slotBand, h.1, h.2]

private theorem sb_seg3 {F : Type} {n V E C : Nat} {e : RawBipEdge F n V E C} {k : Fin E}
    (h : e.u = .seg k 3 ∧ e.v = .seg k 3) : slotBand e.u e.v = 2 := by
  simp [slotBand, h.1, h.2]

private theorem sb_vert {F : Type} [CommRing F] {n : Nat}
    {A : NormABP F n} {cs : List (CrossDesc A.edges.length)}
    {e : RawBipEdge F n A.V A.edges.length cs.length}
    {d : Bool} {k : Fin A.edges.length} {yLo yHi : Int}
    (hvs : VertSegInfo A cs e d k yLo yHi) : slotBand e.u e.v = 3 := by
  obtain ⟨hu_ok, hv_ok⟩ := vertSeg_endpoints_ok hvs
  rcases hu_ok with ⟨cu, hu⟩ | ⟨ku, hu⟩ | ⟨ku, hu⟩ <;>
  rcases hv_ok with ⟨cv, hv⟩ | ⟨kv, hv⟩ | ⟨kv, hv⟩ <;>
  (rw [hu, hv]; simp [slotBand])

private theorem sb_seg1 {F : Type} {n V E C : Nat} {e : RawBipEdge F n V E C} {k : Fin E}
    (h : e.u = .seg k 1 ∧ e.v = .seg k 1) : slotBand e.u e.v = 4 := by
  simp [slotBand, h.1, h.2]

private theorem sb_seg2 {F : Type} {n V E C : Nat} {e : RawBipEdge F n V E C} {k : Fin E}
    (h : e.u = .seg k 2 ∧ e.v = .seg k 2) : slotBand e.u e.v = 4 := by
  simp [slotBand, h.1, h.2]

private theorem sb_horiz {F : Type} [CommRing F] {n : Nat}
    {A : NormABP F n} {cs : List (CrossDesc A.edges.length)}
    {e : RawBipEdge F n A.V A.edges.length cs.length}
    {k : Fin A.edges.length} {xLo xHi : Int}
    (htr : HorizTrackInfo A cs e k xLo xHi) : slotBand e.u e.v = 4 := by
  obtain ⟨hu_ok, hv_ok⟩ := horizTrack_endpoints_ok htr
  rcases hu_ok with ⟨cu, hu⟩ | ⟨ku, hu⟩ <;>
  rcases hv_ok with ⟨cv, hv⟩ | hv <;>
  (rw [hu, hv]; simp [slotBand])

private theorem sb_hex {F : Type} {n V E C : Nat} {e : RawBipEdge F n V E C}
    {c : Fin C} {a b : Fin 3} {ha : a.val < 6} {hb : 3 + b.val < 6}
    (h : e.u = .hex c a ∧ e.v = .hex c b)
    (hadj : hexGadgetGraph.adj ⟨a.val, ha⟩ ⟨3 + b.val, hb⟩ = true) :
    slotBand e.u e.v = 4 := by
  have hf := (hex_port_local_facts a b hadj).1
  rw [h.1, h.2]
  simp [slotBand, hf]

private def band4IsHexOrSeg1 {V E C : Nat} (u v : SideSlot V E C) : Bool :=
  match u, v with
  | .seg _ s, _ => decide (s.val = 1)
  | .hex _ a, .hex _ b => decide ¬(a.val = 0 ∧ b.val = 0)
  | _, _ => false

private theorem slotPos_vt {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length)) (v : Fin A.V) :
    (slotPos A cs true (.v v)).x = (v.val : Int) * vertStride A.edges.length + 10 :=
  rfl

private theorem slotPos_vf {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) (cs : List (CrossDesc A.edges.length)) (v : Fin A.V) :
    (slotPos A cs false (.v v)).x = (v.val : Int) * vertStride A.edges.length := by
  dsimp only [slotPos]; simp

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

private theorem abpRaw_disjoint_b0 {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)}
    {e₁ e₂ : RawBipEdge F n A.V A.edges.length cs.length}
    (g1 : RawEdgeGeom A cs e₁) (g2 : RawEdgeGeom A cs e₂)
    (hb1 : slotBand e₁.u e₁.v = 0)
    (hgap : ¬ (slotBand e₁.u e₁.v + 2 ≤ slotBand e₂.u e₂.v))
    (hu : e₁.u ≠ e₂.u) (hv : e₁.v ≠ e₂.v) :
    disjointSegsIntersect (slotPos A cs false e₁.u) (slotPos A cs true e₁.v)
      (slotPos A cs false e₂.u) (slotPos A cs true e₂.v) = false := by
  have hS : 60 ≤ vertStride A.edges.length := by dsimp only [vertStride]; omega
  have hV := A.hV
  cases g1 <;>
    (first
      | rw [sb_vloop (e := e₁) (by assumption)] at hb1 hgap
      | rw [sb_back0 (e := e₁) (by assumption)] at hb1 hgap
      | rw [sb_back1 (e := e₁) (by assumption)] at hb1 hgap
      | rw [sb_back2 (e := e₁) (by assumption)] at hb1 hgap
      | rw [sb_fanOut (e := e₁) (by assumption)] at hb1 hgap
      | rw [sb_fanIn (e := e₁) (by assumption)] at hb1 hgap
      | rw [sb_seg0 (e := e₁) (by assumption)] at hb1 hgap
      | rw [sb_seg3 (e := e₁) (by assumption)] at hb1 hgap
      | rw [sb_vert (e := e₁) (by assumption)] at hb1 hgap
      | rw [sb_seg1 (e := e₁) (by assumption)] at hb1 hgap
      | rw [sb_seg2 (e := e₁) (by assumption)] at hb1 hgap
      | rw [sb_horiz (e := e₁) (by assumption)] at hb1 hgap
      | rw [sb_hex (e := e₁) (by assumption) (by assumption)] at hb1 hgap) <;>
    try omega
  all_goals (
    cases g2 <;>
    (first
      | rw [sb_vloop (e := e₂) (by assumption)] at hgap
      | rw [sb_back0 (e := e₂) (by assumption)] at hgap
      | rw [sb_back1 (e := e₂) (by assumption)] at hgap
      | rw [sb_back2 (e := e₂) (by assumption)] at hgap
      | rw [sb_fanOut (e := e₂) (by assumption)] at hgap
      | rw [sb_fanIn (e := e₂) (by assumption)] at hgap
      | rw [sb_seg0 (e := e₂) (by assumption)] at hgap
      | rw [sb_seg3 (e := e₂) (by assumption)] at hgap
      | rw [sb_vert (e := e₂) (by assumption)] at hgap
      | rw [sb_seg1 (e := e₂) (by assumption)] at hgap
      | rw [sb_seg2 (e := e₂) (by assumption)] at hgap
      | rw [sb_horiz (e := e₂) (by assumption)] at hgap
      | rw [sb_hex (e := e₂) (by assumption) (by assumption)] at hgap) <;>
    try omega)
  · -- vloop vs vloop
    rename_i v₁ _ _ h1 v₂ _ _ h2
    have hne : v₁ ≠ v₂ := fun h => hu (by rw [h1.1, h2.1, h])
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hm := nat_mul_sep (S := vertStride A.edges.length) hlt
      rw [Nat.add_mul, Nat.one_mul] at hm
      rw [h1.1, h1.2, h2.1, h2.2]
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (by
        simp only [slotPos, Bool.false_eq_true, ↓reduceIte, lt_min_iff, max_lt_iff]; omega)
    · have hm := nat_mul_sep (S := vertStride A.edges.length) hgt
      rw [Nat.add_mul, Nat.one_mul] at hm
      rw [h1.1, h1.2, h2.1, h2.2]
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (by
        simp only [slotPos, Bool.false_eq_true, ↓reduceIte, lt_min_iff, max_lt_iff]; omega)
  · -- vloop vs back0
    rename_i v₁ hv11 hv12 h1 h2
    have hm := nat_mul_sep (S := vertStride A.edges.length) (show v₁.val < A.V - 1 by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    rw [h1.1, h1.2, h2.1, h2.2]
    exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inl (by
      simp only [slotPos, Bool.false_eq_true, ↓reduceIte]; omega))
  · -- vloop vs back1
    rename_i v₁ _ _ h1 h2
    rw [h1.1, h1.2, h2.1, h2.2]
    exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (Or.inr (by simp [slotPos]))
  · -- vloop vs back2
    rename_i v₁ hv11 _ h1 h2
    have hm : vertStride A.edges.length ≤ v₁.val * vertStride A.edges.length := by
      simpa [Nat.one_mul] using Nat.mul_le_mul_right _ hv11
    rw [h1.1, h1.2, h2.1, h2.2]
    exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inr (by
      simp only [slotPos, Bool.false_eq_true, ↓reduceIte]; omega))
  · -- vloop vs fanOut
    rename_i v₁ _ _ h1 k₂ u₂ hk2 h2
    have hne : v₁ ≠ u₂ := fun h => hv (by rw [h1.2, h2.2, h])
    have hfb := fanOut_x_bounds A k₂
    rw [← hk2] at hfb
    rw [h1.1, h1.2, h2.1, h2.2]
    have hx20 : (slotPos A cs false (.seg k₂ 0)).x = edgeXp A k₂ := rfl
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hm := nat_mul_sep (S := vertStride A.edges.length) hlt
      rw [Nat.add_mul, Nat.one_mul] at hm
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inl (by
        rw [hx20]; simp only [slotPos, Bool.false_eq_true, ↓reduceIte]; omega))
    · have hm := vert_lt_v_mul_sep A u₂.val v₁.val hgt
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inr (by
        rw [hx20]; simp only [slotPos, Bool.false_eq_true, ↓reduceIte]; omega))
  · -- vloop vs fanIn
    rename_i v₁ _ _ h1 k₂ v₂ hk2 h2
    have hne : v₁ ≠ v₂ := fun h => hu (by rw [h1.1, h2.1, h])
    have hfb := fanIn_x_bounds A k₂
    rw [← hk2] at hfb
    rw [h1.1, h1.2, h2.1, h2.2]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hmul : v₁.val * vertStride A.edges.length ≤ (v₂.val - 1) * vertStride A.edges.length :=
        Nat.mul_le_mul_right _ (by omega)
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inl (by
        simp only [slotPos, Bool.false_eq_true, ↓reduceIte]; omega))
    · have hm := nat_mul_sep (S := vertStride A.edges.length) hgt
      rw [Nat.add_mul, Nat.one_mul] at hm
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inr (by
        simp only [slotPos, Bool.false_eq_true, ↓reduceIte]; omega))
  · -- back0 vs vloop
    rename_i h1 v₂ hv21 hv22 h2
    have hm := nat_mul_sep (S := vertStride A.edges.length) (show v₂.val < A.V - 1 by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    rw [h1.1, h1.2, h2.1, h2.2]
    exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inr (by
      simp only [slotPos, Bool.false_eq_true, ↓reduceIte]; omega))
  · -- back0 vs back0
    rename_i h1 h2; exact absurd (h1.1.trans h2.1.symm) hu
  · -- back0 vs back1
    rename_i h1 h2; exact absurd (h1.1.trans h2.1.symm) hu
  · -- back0 vs back2
    rename_i h1 h2
    have hV1 : (1 : Int) ≤ ((A.V - 1 : Nat) : Int) * vertStride A.edges.length := by
      have : 1 ≤ A.V - 1 := by omega
      nlinarith
    rw [h1.1, h1.2, h2.1, h2.2]
    exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inr (by
      simp only [slotPos, Bool.false_eq_true, ↓reduceIte]; omega))
  · -- back0 vs fanOut
    rename_i h1 k₂ u₂ hk2 h2
    have hfb := fanOut_x_bounds A k₂
    rw [← hk2] at hfb
    have hm := vert_lt_v_mul_sep A u₂.val (A.V - 1) (by omega)
    rw [h1.1, h1.2, h2.1, h2.2]
    have hx20 : (slotPos A cs false (.seg k₂ 0)).x = edgeXp A k₂ := rfl
    exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inr (by
      rw [hx20]; simp only [slotPos, Bool.false_eq_true, ↓reduceIte]; omega))
  · -- back0 vs fanIn
    rename_i h1 k₂ v₂ hk2 h2
    have hfb := fanIn_x_bounds A k₂
    rw [← hk2] at hfb
    have hm : v₂.val * vertStride A.edges.length ≤ (A.V - 1) * vertStride A.edges.length :=
      Nat.mul_le_mul_right _ (by omega)
    rw [h1.1, h1.2, h2.1, h2.2]
    exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inr (by
      simp only [slotPos, Bool.false_eq_true, ↓reduceIte]; omega))
  · -- back1 vs vloop
    rename_i h1 v₂ _ _ h2
    rw [h1.1, h1.2, h2.1, h2.2]
    exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (Or.inl (by simp [slotPos]))
  · -- back1 vs back0
    rename_i h1 h2; exact absurd (h1.1.trans h2.1.symm) hu
  · -- back1 vs back1
    rename_i h1 h2; exact absurd (h1.1.trans h2.1.symm) hu
  · -- back1 vs back2
    rename_i h1 h2; exact absurd (h1.2.trans h2.2.symm) hv
  · -- back1 vs fanOut
    rename_i h1 k₂ u₂ _ h2
    rw [h1.1, h1.2, h2.1, h2.2]
    exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (Or.inl (by simp [slotPos]))
  · -- back1 vs fanIn
    rename_i h1 k₂ v₂ _ h2
    rw [h1.1, h1.2, h2.1, h2.2]
    exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (Or.inl (by simp [slotPos]))
  · -- back2 vs vloop
    rename_i h1 v₂ hv21 _ h2
    have hm : vertStride A.edges.length ≤ v₂.val * vertStride A.edges.length := by
      simpa [Nat.one_mul] using Nat.mul_le_mul_right _ hv21
    rw [h1.1, h1.2, h2.1, h2.2]
    exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inl (by
      simp only [slotPos, Bool.false_eq_true, ↓reduceIte]; omega))
  · -- back2 vs back0
    rename_i h1 h2
    have hV1 : (1 : Int) ≤ ((A.V - 1 : Nat) : Int) * vertStride A.edges.length := by
      have : 1 ≤ A.V - 1 := by omega
      nlinarith
    rw [h1.1, h1.2, h2.1, h2.2]
    exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inl (by
      simp only [slotPos, Bool.false_eq_true, ↓reduceIte]; omega))
  · -- back2 vs back1
    rename_i h1 h2; exact absurd (h1.2.trans h2.2.symm) hv
  · -- back2 vs back2
    rename_i h1 h2; exact absurd (h1.1.trans h2.1.symm) hu
  · -- back2 vs fanOut
    rename_i h1 k₂ u₂ hk2 h2
    have hfb := fanOut_x_bounds A k₂
    rw [← hk2] at hfb
    rw [h1.1, h1.2, h2.1, h2.2]
    have hx20 : (slotPos A cs false (.seg k₂ 0)).x = edgeXp A k₂ := rfl
    exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inl (by
      rw [hx20]; simp only [slotPos, Bool.false_eq_true, ↓reduceIte]; omega))
  · -- back2 vs fanIn
    rename_i h1 k₂ v₂ hk2 h2
    have hfb := fanIn_x_bounds A k₂
    rw [← hk2] at hfb
    rw [h1.1, h1.2, h2.1, h2.2]
    exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inl (by
      simp only [slotPos, Bool.false_eq_true, ↓reduceIte]; omega))

private theorem abpRaw_disjoint_b1 {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)}
    {e₁ e₂ : RawBipEdge F n A.V A.edges.length cs.length}
    (g1 : RawEdgeGeom A cs e₁) (g2 : RawEdgeGeom A cs e₂)
    (hb1 : slotBand e₁.u e₁.v = 1)
    (hle : slotBand e₁.u e₁.v ≤ slotBand e₂.u e₂.v)
    (hgap : ¬ (slotBand e₁.u e₁.v + 2 ≤ slotBand e₂.u e₂.v))
    (hu : e₁.u ≠ e₂.u) (hv : e₁.v ≠ e₂.v) :
    disjointSegsIntersect (slotPos A cs false e₁.u) (slotPos A cs true e₁.v)
      (slotPos A cs false e₂.u) (slotPos A cs true e₂.v) = false := by
  have hS : 60 ≤ vertStride A.edges.length := by dsimp only [vertStride]; omega
  have hV := A.hV
  cases g1 <;>
    (first
      | rw [sb_vloop (e := e₁) (by assumption)] at hb1 hle hgap
      | rw [sb_back0 (e := e₁) (by assumption)] at hb1 hle hgap
      | rw [sb_back1 (e := e₁) (by assumption)] at hb1 hle hgap
      | rw [sb_back2 (e := e₁) (by assumption)] at hb1 hle hgap
      | rw [sb_fanOut (e := e₁) (by assumption)] at hb1 hle hgap
      | rw [sb_fanIn (e := e₁) (by assumption)] at hb1 hle hgap
      | rw [sb_seg0 (e := e₁) (by assumption)] at hb1 hle hgap
      | rw [sb_seg3 (e := e₁) (by assumption)] at hb1 hle hgap
      | rw [sb_vert (e := e₁) (by assumption)] at hb1 hle hgap
      | rw [sb_seg1 (e := e₁) (by assumption)] at hb1 hle hgap
      | rw [sb_seg2 (e := e₁) (by assumption)] at hb1 hle hgap
      | rw [sb_horiz (e := e₁) (by assumption)] at hb1 hle hgap
      | rw [sb_hex (e := e₁) (by assumption) (by assumption)] at hb1 hle hgap) <;>
    try omega
  all_goals (
    cases g2 <;>
    (first
      | rw [sb_vloop (e := e₂) (by assumption)] at hle hgap
      | rw [sb_back0 (e := e₂) (by assumption)] at hle hgap
      | rw [sb_back1 (e := e₂) (by assumption)] at hle hgap
      | rw [sb_back2 (e := e₂) (by assumption)] at hle hgap
      | rw [sb_fanOut (e := e₂) (by assumption)] at hle hgap
      | rw [sb_fanIn (e := e₂) (by assumption)] at hle hgap
      | rw [sb_seg0 (e := e₂) (by assumption)] at hle hgap
      | rw [sb_seg3 (e := e₂) (by assumption)] at hle hgap
      | rw [sb_vert (e := e₂) (by assumption)] at hle hgap
      | rw [sb_seg1 (e := e₂) (by assumption)] at hle hgap
      | rw [sb_seg2 (e := e₂) (by assumption)] at hle hgap
      | rw [sb_horiz (e := e₂) (by assumption)] at hle hgap
      | rw [sb_hex (e := e₂) (by assumption) (by assumption)] at hle hgap) <;>
    try omega)
  · -- fanOut vs fanOut
    rename_i k₁ u₁ hk1 h1 k₂ u₂ hk2 h2
    have hne : u₁ ≠ u₂ := fun h => hv (by rw [h1.2, h2.2, h])
    have hb1 := fanOut_x_bounds A k₁; have hb2 := fanOut_x_bounds A k₂
    rw [← hk1] at hb1; rw [← hk2] at hb2
    rw [h1.1, h1.2, h2.1, h2.2]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hm := vert_lt_v_mul_sep A u₁.val u₂.val hlt
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inl (by
        simp only [slotPos_seg0_x, slotPos_vt]; omega))
    · have hm := vert_lt_v_mul_sep A u₂.val u₁.val hgt
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inr (by
        simp only [slotPos_seg0_x, slotPos_vt]; omega))
  · -- fanOut vs seg0Self
    rename_i k₁ u₁ hk1 h1 k₂ h2
    have hne : k₁ ≠ k₂ := fun h => hu (by rw [h1.1, h2.1, h])
    have hsep := portX_sep A false false k₁ k₂ (fun hp => hne (Prod.mk.inj hp).2)
    have hb1 := fanOut_x_bounds A k₁
    rw [← hk1] at hb1
    rw [h1.1, h1.2, h2.1, h2.2]; dsimp only [slotPos, portX] at hsep ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hsep
    exact fanOut_seg0Self_no_hit ((u₁.val : Int) * vertStride A.edges.length + 10)
      (edgeXp A k₁) (edgeXp A k₂) (by omega) (by omega)
  · -- fanOut vs seg3Self
    rename_i k₁ u₁ hk1 h1 k₂ h2
    have hsep := portX_sep A false true k₁ k₂ (fun h => by cases (Prod.mk.inj h).1)
    have hb1 := fanOut_x_bounds A k₁; have hb2 := fanIn_x_bounds A k₂
    rw [← hk1] at hb1
    rw [h1.1, h1.2, h2.1, h2.2]
    by_cases hlt : u₁.val ≤ A.edges[k₂.val].v - 1
    · have hm := Nat.mul_le_mul_right (vertStride A.edges.length) hlt
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inl (by
        simp only [slotPos_seg0_x, slotPos_seg3_x, slotPos_vt]
        omega))
    · have hmul : A.edges[k₂.val].v * vertStride A.edges.length ≤
          u₁.val * vertStride A.edges.length :=
        Nat.mul_le_mul_right _ (by omega)
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inr (by
        simp only [slotPos_seg0_x, slotPos_seg3_x, slotPos_vt]
        omega))
  · -- fanOut vs fanIn
    rename_i k₁ u₁ hk1 h1 k₂ v₂ hk2 h2
    have hb1 := fanOut_x_bounds A k₁; have hb2 := fanIn_x_bounds A k₂
    rw [← hk1] at hb1; rw [← hk2] at hb2
    rw [h1.1, h1.2, h2.1, h2.2]
    by_cases hlt : u₁.val ≤ v₂.val - 1
    · have hm := Nat.mul_le_mul_right (vertStride A.edges.length) hlt
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inl (by
        simp only [slotPos_seg0_x, slotPos_seg3_x, slotPos_vt, slotPos_vf]
        omega))
    · have hgt : v₂.val ≤ u₁.val := by omega
      have hm := Nat.mul_le_mul_right (vertStride A.edges.length) hgt
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inr (by
        simp only [slotPos_seg0_x, slotPos_seg3_x, slotPos_vt, slotPos_vf]
        omega))
  · -- fanIn vs fanOut
    rename_i k₁ v₁ hk1 h1 k₂ u₂ hk2 h2
    have hb1 := fanIn_x_bounds A k₁; have hb2 := fanOut_x_bounds A k₂
    rw [← hk1] at hb1; rw [← hk2] at hb2
    rw [h1.1, h1.2, h2.1, h2.2]
    by_cases hlt : u₂.val ≤ v₁.val - 1
    · have hm := Nat.mul_le_mul_right (vertStride A.edges.length) hlt
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inr (by
        simp only [slotPos_seg0_x, slotPos_seg3_x, slotPos_vt, slotPos_vf]
        omega))
    · have hgt : v₁.val ≤ u₂.val := by omega
      have hm := Nat.mul_le_mul_right (vertStride A.edges.length) hgt
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inl (by
        simp only [slotPos_seg0_x, slotPos_seg3_x, slotPos_vt, slotPos_vf]
        omega))
  · -- fanIn vs seg0Self
    rename_i k₁ v₁ hk1 h1 k₂ h2
    have hb1 := fanIn_x_bounds A k₁; have hb2 := fanOut_x_bounds A k₂
    rw [← hk1] at hb1
    rw [h1.1, h1.2, h2.1, h2.2]
    by_cases hlt : A.edges[k₂.val].u ≤ v₁.val - 1
    · have hm := Nat.mul_le_mul_right (vertStride A.edges.length) hlt
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inr (by
        simp only [slotPos_seg0_x, slotPos_seg3_x, slotPos_vf]
        omega))
    · have hmul : v₁.val * vertStride A.edges.length ≤
          A.edges[k₂.val].u * vertStride A.edges.length :=
        Nat.mul_le_mul_right _ (by omega)
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inl (by
        simp only [slotPos_seg0_x, slotPos_seg3_x, slotPos_vf]
        omega))
  · -- fanIn vs seg3Self
    rename_i k₁ v₁ hk1 h1 k₂ h2
    have hne : k₁ ≠ k₂ := fun h => hv (by rw [h1.2, h2.2, h])
    have hsep := portX_sep A true true k₁ k₂ (fun hp => hne (Prod.mk.inj hp).2)
    have hb1 := fanIn_x_bounds A k₁
    rw [← hk1] at hb1
    rw [h1.1, h1.2, h2.1, h2.2]; dsimp only [slotPos, portX] at hsep ⊢
    simp only [↓reduceIte] at hsep
    exact fanIn_seg3Self_no_hit ((v₁.val : Int) * vertStride A.edges.length)
      (edgeXq A k₁) (edgeXq A k₂) (by omega) (by omega)
  · -- fanIn vs fanIn
    rename_i k₁ v₁ hk1 h1 k₂ v₂ hk2 h2
    have hne : v₁ ≠ v₂ := fun h => hu (by rw [h1.1, h2.1, h])
    have hb1 := fanIn_x_bounds A k₁; have hb2 := fanIn_x_bounds A k₂
    rw [← hk1] at hb1; rw [← hk2] at hb2
    rw [h1.1, h1.2, h2.1, h2.2]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hm := Nat.mul_le_mul_right (vertStride A.edges.length) (show v₁.val ≤ v₂.val - 1 by omega)
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inl (by
        simp only [slotPos_seg3_x, slotPos_vf]; omega))
    · have hm := Nat.mul_le_mul_right (vertStride A.edges.length) (show v₂.val ≤ v₁.val - 1 by omega)
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inr (by
        simp only [slotPos_seg3_x, slotPos_vf]; omega))

private theorem abpRaw_disjoint_b2 {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)}
    {e₁ e₂ : RawBipEdge F n A.V A.edges.length cs.length}
    (g1 : RawEdgeGeom A cs e₁) (g2 : RawEdgeGeom A cs e₂)
    (hb1 : slotBand e₁.u e₁.v = 2)
    (hle : slotBand e₁.u e₁.v ≤ slotBand e₂.u e₂.v)
    (hgap : ¬ (slotBand e₁.u e₁.v + 2 ≤ slotBand e₂.u e₂.v))
    (hu : e₁.u ≠ e₂.u) (hv : e₁.v ≠ e₂.v) :
    disjointSegsIntersect (slotPos A cs false e₁.u) (slotPos A cs true e₁.v)
      (slotPos A cs false e₂.u) (slotPos A cs true e₂.v) = false := by
  have hS : 60 ≤ vertStride A.edges.length := by dsimp only [vertStride]; omega
  have hV := A.hV
  cases g1 <;>
    (first
      | rw [sb_vloop (e := e₁) (by assumption)] at hb1 hle hgap
      | rw [sb_back0 (e := e₁) (by assumption)] at hb1 hle hgap
      | rw [sb_back1 (e := e₁) (by assumption)] at hb1 hle hgap
      | rw [sb_back2 (e := e₁) (by assumption)] at hb1 hle hgap
      | rw [sb_fanOut (e := e₁) (by assumption)] at hb1 hle hgap
      | rw [sb_fanIn (e := e₁) (by assumption)] at hb1 hle hgap
      | rw [sb_seg0 (e := e₁) (by assumption)] at hb1 hle hgap
      | rw [sb_seg3 (e := e₁) (by assumption)] at hb1 hle hgap
      | rw [sb_vert (e := e₁) (by assumption)] at hb1 hle hgap
      | rw [sb_seg1 (e := e₁) (by assumption)] at hb1 hle hgap
      | rw [sb_seg2 (e := e₁) (by assumption)] at hb1 hle hgap
      | rw [sb_horiz (e := e₁) (by assumption)] at hb1 hle hgap
      | rw [sb_hex (e := e₁) (by assumption) (by assumption)] at hb1 hle hgap) <;>
    try omega
  all_goals (
    cases g2 <;>
    (first
      | rw [sb_vloop (e := e₂) (by assumption)] at hle hgap
      | rw [sb_back0 (e := e₂) (by assumption)] at hle hgap
      | rw [sb_back1 (e := e₂) (by assumption)] at hle hgap
      | rw [sb_back2 (e := e₂) (by assumption)] at hle hgap
      | rw [sb_fanOut (e := e₂) (by assumption)] at hle hgap
      | rw [sb_fanIn (e := e₂) (by assumption)] at hle hgap
      | rw [sb_seg0 (e := e₂) (by assumption)] at hle hgap
      | rw [sb_seg3 (e := e₂) (by assumption)] at hle hgap
      | rw [sb_vert (e := e₂) (by assumption)] at hle hgap
      | rw [sb_seg1 (e := e₂) (by assumption)] at hle hgap
      | rw [sb_seg2 (e := e₂) (by assumption)] at hle hgap
      | rw [sb_horiz (e := e₂) (by assumption)] at hle hgap
      | rw [sb_hex (e := e₂) (by assumption) (by assumption)] at hle hgap) <;>
    try omega)
  · -- seg0Self vs seg0Self
    rename_i k₁ h1 k₂ h2
    have hne : k₁ ≠ k₂ := fun h => hu (by rw [h1.1, h2.1, h])
    have hsep := portX_sep A false false k₁ k₂ (fun hp => hne (Prod.mk.inj hp).2)
    rw [h1.1, h1.2, h2.1, h2.2]
    exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (by
      simp only [slotPos_seg0_x, portX, Bool.false_eq_true, ↓reduceIte] at hsep ⊢; omega)
  · -- seg0Self vs vertSeg
    rename_i k₁ h1 d₂ k₂ yLo₂ yHi₂ hvs
    by_cases hport : (false, k₁) = (d₂, k₂)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hport
      have hy := hvs.2.2.2.2.2.1; simp only [Bool.false_eq_true, ↓reduceIte] at hy
      have h12 : yLo₂ ≠ 12 := fun h => hv (by
        rw [h1.2]; exact ((hvs.2.2.2.2.2.2.2.1 yLo₂ rfl).1.mp h).symm)
      have := hvs.1; have := hvs.2.1
      rw [h1.1, h1.2]
      have ha1 : (slotPos A cs false (.seg k₁ 0)).y = 10 := rfl
      have ha2 : (slotPos A cs true (.seg k₁ 0)).y = 12 := rfl
      exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (Or.inl (by rw [ha1, ha2]; omega))
    · have hsep := portX_sep A false d₂ k₁ k₂ hport
      rw [h1.1, h1.2]
      have ha1 : (slotPos A cs false (.seg k₁ 0)).x = edgeXp A k₁ := rfl
      have ha2 : (slotPos A cs true (.seg k₁ 0)).x = edgeXp A k₁ := rfl
      have hx1 := hvs.2.2.2.1; have hx2 := hvs.2.2.2.2.1
      simp only [portX, Bool.false_eq_true, ↓reduceIte] at hsep hx1 hx2
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (by
        rw [ha1, ha2]; split_ifs at hsep hx1 hx2 <;> omega)
  · -- seg0Self vs seg3Self
    rename_i k₁ h1 k₂ h2
    have hsep := portX_sep A false true k₁ k₂ (fun h => by cases (Prod.mk.inj h).1)
    rw [h1.1, h1.2, h2.1, h2.2]
    exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (by
      simp only [slotPos_seg0_x, slotPos_seg3_x, portX, Bool.false_eq_true, ↓reduceIte] at hsep ⊢
      omega)
  · -- seg3Self vs seg0Self
    rename_i k₁ h1 k₂ h2
    have hsep := portX_sep A true false k₁ k₂ (fun h => by cases (Prod.mk.inj h).1)
    rw [h1.1, h1.2, h2.1, h2.2]
    exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (by
      simp only [slotPos_seg0_x, slotPos_seg3_x, portX, Bool.false_eq_true, ↓reduceIte] at hsep ⊢
      omega)
  · -- seg3Self vs vertSeg
    rename_i k₁ h1 d₂ k₂ yLo₂ yHi₂ hvs
    by_cases hport : (true, k₁) = (d₂, k₂)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hport
      have hy := hvs.2.2.2.2.2.1; simp only [↓reduceIte] at hy
      have h12 : yLo₂ ≠ 12 := fun h => hu (by
        rw [h1.1]; exact ((hvs.2.2.2.2.2.2.2.1 yLo₂ rfl).1.mp h).symm)
      have := hvs.1; have := hvs.2.1
      rw [h1.1, h1.2]
      have ha1 : (slotPos A cs false (.seg k₁ 3)).y = 12 := rfl
      have ha2 : (slotPos A cs true (.seg k₁ 3)).y = 10 := rfl
      exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (Or.inl (by rw [ha1, ha2]; omega))
    · have hsep := portX_sep A true d₂ k₁ k₂ hport
      rw [h1.1, h1.2]
      have ha1 : (slotPos A cs false (.seg k₁ 3)).x = edgeXq A k₁ := rfl
      have ha2 : (slotPos A cs true (.seg k₁ 3)).x = edgeXq A k₁ := rfl
      have hx1 := hvs.2.2.2.1; have hx2 := hvs.2.2.2.2.1
      simp only [portX, ↓reduceIte] at hsep hx1 hx2
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (by
        rw [ha1, ha2]; split_ifs at hsep hx1 hx2 <;> omega)
  · -- seg3Self vs seg3Self
    rename_i k₁ h1 k₂ h2
    have hne : k₁ ≠ k₂ := fun h => hu (by rw [h1.1, h2.1, h])
    have hsep := portX_sep A true true k₁ k₂ (fun hp => hne (Prod.mk.inj hp).2)
    rw [h1.1, h1.2, h2.1, h2.2]
    exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (by
      simp only [slotPos_seg3_x, portX, ↓reduceIte] at hsep ⊢; omega)

private theorem abpRaw_disjoint_b3 {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)} (hcs : cs = normCrossings A)
    {e₁ e₂ : RawBipEdge F n A.V A.edges.length cs.length}
    (he1 : e₁ ∈ abpRawEdges A cs) (he2 : e₂ ∈ abpRawEdges A cs)
    (g1 : RawEdgeGeom A cs e₁) (g2 : RawEdgeGeom A cs e₂)
    (hb1 : slotBand e₁.u e₁.v = 3)
    (hle : slotBand e₁.u e₁.v ≤ slotBand e₂.u e₂.v)
    (hu : e₁.u ≠ e₂.u) (hv : e₁.v ≠ e₂.v) :
    disjointSegsIntersect (slotPos A cs false e₁.u) (slotPos A cs true e₁.v)
      (slotPos A cs false e₂.u) (slotPos A cs true e₂.v) = false := by
  have hS : 60 ≤ vertStride A.edges.length := by dsimp only [vertStride]; omega
  have hV := A.hV
  cases g1 <;>
    (first
      | rw [sb_vloop (e := e₁) (by assumption)] at hb1 hle
      | rw [sb_back0 (e := e₁) (by assumption)] at hb1 hle
      | rw [sb_back1 (e := e₁) (by assumption)] at hb1 hle
      | rw [sb_back2 (e := e₁) (by assumption)] at hb1 hle
      | rw [sb_fanOut (e := e₁) (by assumption)] at hb1 hle
      | rw [sb_fanIn (e := e₁) (by assumption)] at hb1 hle
      | rw [sb_seg0 (e := e₁) (by assumption)] at hb1 hle
      | rw [sb_seg3 (e := e₁) (by assumption)] at hb1 hle
      | rw [sb_vert (e := e₁) (by assumption)] at hb1 hle
      | rw [sb_seg1 (e := e₁) (by assumption)] at hb1 hle
      | rw [sb_seg2 (e := e₁) (by assumption)] at hb1 hle
      | rw [sb_horiz (e := e₁) (by assumption)] at hb1 hle
      | rw [sb_hex (e := e₁) (by assumption) (by assumption)] at hb1 hle) <;>
    try omega
  all_goals (
    cases g2 <;>
    (first
      | rw [sb_vloop (e := e₂) (by assumption)] at hle
      | rw [sb_back0 (e := e₂) (by assumption)] at hle
      | rw [sb_back1 (e := e₂) (by assumption)] at hle
      | rw [sb_back2 (e := e₂) (by assumption)] at hle
      | rw [sb_fanOut (e := e₂) (by assumption)] at hle
      | rw [sb_fanIn (e := e₂) (by assumption)] at hle
      | rw [sb_seg0 (e := e₂) (by assumption)] at hle
      | rw [sb_seg3 (e := e₂) (by assumption)] at hle
      | rw [sb_vert (e := e₂) (by assumption)] at hle
      | rw [sb_seg1 (e := e₂) (by assumption)] at hle
      | rw [sb_seg2 (e := e₂) (by assumption)] at hle
      | rw [sb_horiz (e := e₂) (by assumption)] at hle
      | rw [sb_hex (e := e₂) (by assumption) (by assumption)] at hle) <;>
    try omega)
  · -- vertSeg vs hex
    rename_i d₁ k₁ yLo₁ yHi₁ hvs1 c₂ a₂ b₂ _ h2
    have hb1 := slotPos_hex_box A cs false c₂ a₂; have hb2 := slotPos_hex_box A cs true c₂ b₂
    dsimp only at hb1 hb2
    have hylt := hvs1.2.1
    by_cases hport : (cs[c₂.val].isDrop, cs[c₂.val].k) = (d₁, k₁)
    · obtain ⟨hd, hk⟩ := Prod.mk.inj hport
      rcases hvs1.2.2.2.2.2.2.1 c₂ hk hd with hlo | hhi
      · have hy₁ := hvs1.2.2.2.2.2.1
        have hy_a : (slotPos A cs false (.hex c₂ a₂)).y ≤ (crossY A cs[c₂.val] : Int) + 2 ∨
            (d₁ = true ∧ a₂.val = 1) := by
          rw [slotPos_hex_eq_add]; rcases a₂ with ⟨av, ha⟩
          rcases (show av = 0 ∨ av = 1 ∨ av = 2 by omega) with rfl | rfl | rfl
          · left; simp [hexLocalPt]
          · cases hd' : cs[c₂.val].isDrop
            · left; simp [hexLocalPt]
            · right; exact ⟨hd.symm.trans hd', rfl⟩
          · left; cases hd' : cs[c₂.val].isDrop <;> simp [hexLocalPt]
        have hy_b : (slotPos A cs true (.hex c₂ b₂)).y ≤ (crossY A cs[c₂.val] : Int) + 2 ∨
            (d₁ = false ∧ b₂.val = 1) := by
          rw [slotPos_hex_eq_add]; rcases b₂ with ⟨bv, hb⟩
          rcases (show bv = 0 ∨ bv = 1 ∨ bv = 2 by omega) with rfl | rfl | rfl
          · left; simp [hexLocalPt]
          · cases hd' : cs[c₂.val].isDrop
            · right; exact ⟨by rw [← hd, hd'], rfl⟩
            · left; simp [hexLocalPt]
          · left; cases hd' : cs[c₂.val].isDrop <;> simp [hexLocalPt]
        have hlt_a : (slotPos A cs false (.hex c₂ a₂)).y < yLo₁ := by
          rcases hy_a with h | ⟨rfl, ha1⟩
          · omega
          · have ha_eq : a₂ = 1 := Fin.ext ha1; subst ha_eq
            by_cases heq : yLo₁ = (crossY A cs[c₂.val] : Int) + 3
            · have he_eq := (hvs1.2.2.2.2.2.2.2.1 yLo₁ rfl).2 c₂ hk hd heq
              exact False.elim (hu (by rw [h2.1]; simpa using he_eq))
            · omega
        have hlt_b : (slotPos A cs true (.hex c₂ b₂)).y < yLo₁ := by
          rcases hy_b with h | ⟨rfl, hb1⟩
          · omega
          · have hb_eq : b₂ = 1 := Fin.ext hb1; subst hb_eq
            by_cases heq : yLo₁ = (crossY A cs[c₂.val] : Int) + 3
            · have he_eq := (hvs1.2.2.2.2.2.2.2.1 yLo₁ rfl).2 c₂ hk hd heq
              exact False.elim (hv (by rw [h2.2]; simpa using he_eq))
            · omega
        rw [h2.1, h2.2]
        exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (Or.inr (by
          cases d₁ <;> simp at hy₁ <;> omega))
      · have hy₁ := hvs1.2.2.2.2.2.1
        have hy_a : (crossY A cs[c₂.val] : Int) - 2 ≤ (slotPos A cs false (.hex c₂ a₂)).y ∨
            (d₁ = false ∧ a₂.val = 1) := by
          rw [slotPos_hex_eq_add]; rcases a₂ with ⟨av, ha⟩
          rcases (show av = 0 ∨ av = 1 ∨ av = 2 by omega) with rfl | rfl | rfl
          · left; simp [hexLocalPt]
          · cases hd' : cs[c₂.val].isDrop
            · right; exact ⟨by rw [← hd, hd'], rfl⟩
            · left; simp [hexLocalPt]; omega
          · left; cases hd' : cs[c₂.val].isDrop <;> (simp [hexLocalPt] <;> omega)
        have hy_b : (crossY A cs[c₂.val] : Int) - 2 ≤ (slotPos A cs true (.hex c₂ b₂)).y ∨
            (d₁ = true ∧ b₂.val = 1) := by
          rw [slotPos_hex_eq_add]; rcases b₂ with ⟨bv, hb⟩
          rcases (show bv = 0 ∨ bv = 1 ∨ bv = 2 by omega) with rfl | rfl | rfl
          · left; simp [hexLocalPt]
          · cases hd' : cs[c₂.val].isDrop
            · left; simp [hexLocalPt]; omega
            · right; exact ⟨by rw [← hd, hd'], rfl⟩
          · left; cases hd' : cs[c₂.val].isDrop <;> (simp [hexLocalPt] <;> omega)
        have hgt_a : yHi₁ < (slotPos A cs false (.hex c₂ a₂)).y := by
          rcases hy_a with h | ⟨rfl, ha1⟩
          · omega
          · have ha_eq : a₂ = 1 := Fin.ext ha1; subst ha_eq
            by_cases heq : yHi₁ = (crossY A cs[c₂.val] : Int) - 3
            · have he_eq := (hvs1.2.2.2.2.2.2.2.2.1 yHi₁ rfl).2 c₂ hk hd heq
              exact False.elim (hu (by rw [h2.1]; simpa using he_eq))
            · omega
        have hgt_b : yHi₁ < (slotPos A cs true (.hex c₂ b₂)).y := by
          rcases hy_b with h | ⟨rfl, hb1⟩
          · omega
          · have hb_eq : b₂ = 1 := Fin.ext hb1; subst hb_eq
            by_cases heq : yHi₁ = (crossY A cs[c₂.val] : Int) - 3
            · have he_eq := (hvs1.2.2.2.2.2.2.2.2.1 yHi₁ rfl).2 c₂ hk hd heq
              exact False.elim (hv (by rw [h2.2]; simpa using he_eq))
            · omega
        rw [h2.1, h2.2]
        exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (Or.inl (by
          cases d₁ <;> simp at hy₁ <;> omega))
    · have hsep := portX_sep A _ _ _ _ hport
      rw [crossX_eq_portX] at hb1 hb2
      rw [h2.1, h2.2]
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (by
        have hx1 := hvs1.2.2.2.1; have hx2 := hvs1.2.2.2.2.1
        simp only [portX] at hsep hx1 hx2 hb1 hb2
        rcases hsep with h | h <;> [right; left] <;> (split_ifs at * <;> omega))
  · -- vertSeg vs vertSeg
    rename_i d₁ k₁ yLo₁ yHi₁ hvs1 d₂ k₂ yLo₂ yHi₂ hvs2
    by_cases hport : (d₁, k₁) = (d₂, k₂)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hport
      have hne_uv : (e₁.u, e₁.v) ≠ (e₂.u, e₂.v) := fun h => hu (Prod.mk.inj h).1
      have hdis := vertSeg_disjoint_of_ne A cs d₁ k₁ he1 he2 hne_uv hvs1 hvs2
      have hy₁lt := hvs1.2.1; have hy₂lt := hvs2.2.1
      have h1 := hvs1.2.2.2.2.2.1; have h2 := hvs2.2.2.2.2.2.1
      exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (by
        cases d₁ <;> simp at h1 h2 <;> rcases hdis with h | h <;>
          [left; right; left; right] <;> omega)
    · have hsep := portX_sep A d₁ d₂ k₁ k₂ hport
      have hx1u := hvs1.2.2.2.1; have hx1v := hvs1.2.2.2.2.1
      have hx2u := hvs2.2.2.2.1; have hx2v := hvs2.2.2.2.2.1
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (by omega)
  · -- vertSeg vs seg1Self
    rename_i d₁ k₁ yLo₁ yHi₁ hvs1 k₂ h2
    rw [h2.1, h2.2]
    have ha1 : (slotPos A cs false (.seg k₂ 1)).y = (edgeY k₂.val : Int) - 1 := rfl
    have ha2 : (slotPos A cs true (.seg k₂ 1)).y = edgeY k₂.val := rfl
    have hb1 : (slotPos A cs false (.seg k₂ 1)).x = edgeXp A k₂ := rfl
    have hb2 : (slotPos A cs true (.seg k₂ 1)).x = (edgeXp A k₂ : Int) + 2 := rfl
    by_cases hport : (d₁, k₁) = (false, k₂)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hport
      have hy := hvs1.2.2.2.2.2.1; simp only [Bool.false_eq_true, ↓reduceIte] at hy
      have hhi : yHi₁ ≠ (edgeY k₁.val : Int) - 1 := fun h => hu (by
        rw [h2.1]; exact (hvs1.2.2.2.2.2.2.2.2.1 yHi₁ rfl).1.mp h)
      have := hvs1.2.1; have := hvs1.2.2.1
      exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (Or.inl (by rw [ha1, ha2]; omega))
    · have hsep := portX_sep A d₁ false k₁ k₂ hport
      have hx1 := hvs1.2.2.2.1; have hx2 := hvs1.2.2.2.2.1
      simp only [portX, Bool.false_eq_true, ↓reduceIte] at hsep hx1 hx2
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (by
        rw [hb1, hb2]; split_ifs at hsep hx1 hx2 <;> omega)
  · -- vertSeg vs horizTrack
    rename_i d₁ k₁ yLo₁ yHi₁ hvs1 k₂ xLo₂ xHi₂ htr2
    have hdis := vertSeg_horizTrack_disjoint A hcs d₁ k₁ k₂ hvs1 htr2
    have hy₁lt := hvs1.2.1; have hx₂lt := htr2.2.1
    have hy₁ := hvs1.2.2.2.2.2.1; have hx₁u := hvs1.2.2.2.1; have hx₁v := hvs1.2.2.2.2.1
    have hy₂u := htr2.2.2.2.1; have hy₂v := htr2.2.2.2.2.1
    have hx₂v := htr2.2.2.2.2.2.1; have hx₂u := htr2.2.2.2.2.2.2.1
    rcases hdis with h | h | h | h
    · exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (Or.inl (by cases d₁ <;> simp at hy₁ <;> omega))
    · exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (Or.inr (by cases d₁ <;> simp at hy₁ <;> omega))
    · exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inl (by omega))
    · exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inr (by omega))
  · -- vertSeg vs seg2Self
    rename_i d₁ k₁ yLo₁ yHi₁ hvs1 k₂ h2
    rw [h2.1, h2.2]
    have ha1 : (slotPos A cs false (.seg k₂ 2)).y = edgeY k₂.val := rfl
    have ha2 : (slotPos A cs true (.seg k₂ 2)).y = (edgeY k₂.val : Int) - 1 := rfl
    have hb1 : (slotPos A cs false (.seg k₂ 2)).x = (edgeXq A k₂ : Int) - 2 := rfl
    have hb2 : (slotPos A cs true (.seg k₂ 2)).x = edgeXq A k₂ := rfl
    by_cases hport : (d₁, k₁) = (true, k₂)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hport
      have hy := hvs1.2.2.2.2.2.1; simp only [↓reduceIte] at hy
      have hhi : yHi₁ ≠ (edgeY k₁.val : Int) - 1 := fun h => hv (by
        rw [h2.2]; exact (hvs1.2.2.2.2.2.2.2.2.1 yHi₁ rfl).1.mp h)
      have := hvs1.2.1; have := hvs1.2.2.1
      exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (Or.inl (by rw [ha1, ha2]; omega))
    · have hsep := portX_sep A d₁ true k₁ k₂ hport
      have hx1 := hvs1.2.2.2.1; have hx2 := hvs1.2.2.2.2.1
      simp only [portX, ↓reduceIte] at hsep hx1 hx2
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (by
        rw [hb1, hb2]; split_ifs at hsep hx1 hx2 <;> omega)

private theorem abpRaw_disjoint_b4a {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)} (hcs : cs = normCrossings A)
    {e₁ e₂ : RawBipEdge F n A.V A.edges.length cs.length}
    (g1 : RawEdgeGeom A cs e₁) (g2 : RawEdgeGeom A cs e₂)
    (hb1 : slotBand e₁.u e₁.v = 4)
    (htag : band4IsHexOrSeg1 e₁.u e₁.v = true)
    (hle : slotBand e₁.u e₁.v ≤ slotBand e₂.u e₂.v)
    (hu : e₁.u ≠ e₂.u) (hv : e₁.v ≠ e₂.v) :
    disjointSegsIntersect (slotPos A cs false e₁.u) (slotPos A cs true e₁.v)
      (slotPos A cs false e₂.u) (slotPos A cs true e₂.v) = false := by
  have hS : 60 ≤ vertStride A.edges.length := by dsimp only [vertStride]; omega
  have hV := A.hV
  cases g1 <;>
    (first
      | rw [sb_vloop (e := e₁) (by assumption)] at hb1 hle
      | rw [sb_back0 (e := e₁) (by assumption)] at hb1 hle
      | rw [sb_back1 (e := e₁) (by assumption)] at hb1 hle
      | rw [sb_back2 (e := e₁) (by assumption)] at hb1 hle
      | rw [sb_fanOut (e := e₁) (by assumption)] at hb1 hle
      | rw [sb_fanIn (e := e₁) (by assumption)] at hb1 hle
      | rw [sb_seg0 (e := e₁) (by assumption)] at hb1 hle
      | rw [sb_seg3 (e := e₁) (by assumption)] at hb1 hle
      | rw [sb_vert (e := e₁) (by assumption)] at hb1 hle
      | rw [sb_seg1 (e := e₁) (by assumption)] at hb1 hle
      | rw [sb_seg2 (e := e₁) (by assumption)] at hb1 hle
      | rw [sb_horiz (e := e₁) (by assumption)] at hb1 hle
      | rw [sb_hex (e := e₁) (by assumption) (by assumption)] at hb1 hle) <;>
    try omega
  all_goals (first
    | (exfalso; rename_i _ h; simp [band4IsHexOrSeg1, h.1] at htag; done)
    | (exfalso; rename_i _ _ _ htr
       obtain ⟨hu_ok, hv_ok⟩ := horizTrack_endpoints_ok htr
       rcases hu_ok with ⟨_, hhu⟩ | ⟨_, hhu⟩ <;> rcases hv_ok with ⟨_, hhv⟩ | hhv <;>
         simp [band4IsHexOrSeg1, hhu, hhv] at htag; done)
    | skip)
  all_goals (
    cases g2 <;>
    (first
      | rw [sb_vloop (e := e₂) (by assumption)] at hle
      | rw [sb_back0 (e := e₂) (by assumption)] at hle
      | rw [sb_back1 (e := e₂) (by assumption)] at hle
      | rw [sb_back2 (e := e₂) (by assumption)] at hle
      | rw [sb_fanOut (e := e₂) (by assumption)] at hle
      | rw [sb_fanIn (e := e₂) (by assumption)] at hle
      | rw [sb_seg0 (e := e₂) (by assumption)] at hle
      | rw [sb_seg3 (e := e₂) (by assumption)] at hle
      | rw [sb_vert (e := e₂) (by assumption)] at hle
      | rw [sb_seg1 (e := e₂) (by assumption)] at hle
      | rw [sb_seg2 (e := e₂) (by assumption)] at hle
      | rw [sb_horiz (e := e₂) (by assumption)] at hle
      | rw [sb_hex (e := e₂) (by assumption) (by assumption)] at hle) <;>
    try omega)
  · -- hex vs hex
    rename_i c₁ a₁ b₁ hadj1 h1 c₂ a₂ b₂ hadj2 h2
    by_cases hc : c₁ = c₂
    · subst hc
      have hsh : disjointSegsIntersect (slotPos A cs false (.hex c₁ a₁))
          (slotPos A cs true (.hex c₁ b₁)) (slotPos A cs false (.hex c₁ a₂))
          (slotPos A cs true (.hex c₁ b₂)) =
          disjointSegsIntersect (hexGadgetPos cs[c₁.val].isDrop ⟨a₁.val, by omega⟩)
            (hexGadgetPos cs[c₁.val].isDrop ⟨3 + b₁.val, by omega⟩)
            (hexGadgetPos cs[c₁.val].isDrop ⟨a₂.val, by omega⟩)
            (hexGadgetPos cs[c₁.val].isDrop ⟨3 + b₂.val, by omega⟩) := by
        rw [← disjointSegsIntersect_shift
          (-(crossX A cs[c₁.val] : Int)) (-(crossY A cs[c₁.val] : Int))]
        congr 1 <;>
        · rw [slotPos_hex_eq_add]
          simp [shiftPt, hexGadgetPos]
      rw [h1.1, h1.2, h2.1, h2.2, hsh]
      have hnd := (hexGadget_internal_no_hit cs[c₁.val].isDrop).1
        ⟨a₁.val, by omega⟩ ⟨3 + b₁.val, by omega⟩ ⟨a₂.val, by omega⟩ ⟨3 + b₂.val, by omega⟩
        hadj1 hadj2 (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
        (fun heq => hu (by
          rw [h1.1, h2.1]; congr 1; exact Fin.ext (by
            have := congrArg Fin.val (Prod.mk.inj heq).1; dsimp at this; omega)))
      dsimp only [edgesIntersect] at hnd
      have h1' : (⟨a₁.val, by omega⟩ : Fin 6) ≠ ⟨a₂.val, by omega⟩ := fun h =>
        hu (by rw [h1.1, h2.1]; congr 1; exact Fin.ext (by
          have := congrArg Fin.val h; dsimp at this; omega))
      have h2' : (⟨a₁.val, by omega⟩ : Fin 6) ≠ ⟨3 + b₂.val, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have h3' : (⟨3 + b₁.val, by omega⟩ : Fin 6) ≠ ⟨a₂.val, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have h4' : (⟨3 + b₁.val, by omega⟩ : Fin 6) ≠ ⟨3 + b₂.val, by omega⟩ := fun h =>
        hv (by rw [h1.2, h2.2]; congr 1; exact Fin.ext (by
          have := congrArg Fin.val h; dsimp at this; omega))
      simpa [beq_iff_eq, h1', h2', h3', h4'] using hnd
    · have h1b := slotPos_hex_box A cs false c₁ a₁; have h2b := slotPos_hex_box A cs true c₁ b₁
      have h3b := slotPos_hex_box A cs false c₂ a₂; have h4b := slotPos_hex_box A cs true c₂ b₂
      dsimp only at h1b h2b h3b h4b
      rw [h1.1, h1.2, h2.1, h2.2]
      by_cases hi : cs[c₁.val].i = cs[c₂.val].i
      · have hport : (cs[c₁.val].isDrop, cs[c₁.val].k) ≠ (cs[c₂.val].isDrop, cs[c₂.val].k) := by
          intro heq; apply hc
          exact crossDesc_inj_of_k_drop_i (hcs ▸ normCrossings_nodup A) hi
            (congrArg Prod.snd heq) (congrArg Prod.fst heq)
        have hsep := portX_sep A _ _ _ _ hport
        rw [crossX_eq_portX] at h1b h2b h3b h4b
        simp only [portX] at hsep h1b h2b h3b h4b
        exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (by
          rcases hsep with h | h <;> [left; right] <;> (split_ifs at * <;> omega))
      · have hdy : (edgeY cs[c₁.val].i.val : Int) + 20 ≤ edgeY cs[c₂.val].i.val ∨
            (edgeY cs[c₂.val].i.val : Int) + 20 ≤ edgeY cs[c₁.val].i.val := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with h | h <;>
            [left; right] <;> exact edgeY_lt_add_20 _ _ h
        dsimp only [crossY] at h1b h2b h3b h4b
        exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (by
          rcases hdy with h | h <;> [left; right] <;> omega)
  · -- hex vs seg1Self
    rename_i c₁ a₁ b₁ _ h1 k₂ h2
    have hb1 := slotPos_hex_box A cs false c₁ a₁; have hb2 := slotPos_hex_box A cs true c₁ b₁
    dsimp only at hb1 hb2; rw [h1.1, h1.2, h2.1, h2.2]
    have hx_s1 : (slotPos A cs false (.seg k₂ 1)).x = edgeXp A k₂ := rfl
    have hx_s2 : (slotPos A cs true (.seg k₂ 1)).x = (edgeXp A k₂ : Int) + 2 := rfl
    have hy_s1 : (slotPos A cs false (.seg k₂ 1)).y = (edgeY k₂.val : Int) - 1 := rfl
    have hy_s2 : (slotPos A cs true (.seg k₂ 1)).y = edgeY k₂.val := rfl
    by_cases hi : cs[c₁.val].i = k₂
    · have hport : (cs[c₁.val].isDrop, cs[c₁.val].k) ≠ (false, k₂) := by
        intro h; have := cs[c₁.val].hik; have hk := (Prod.mk.inj h).2; omega
      have hsep := portX_sep A _ _ _ _ hport; rw [crossX_eq_portX] at hb1 hb2
      simp only [portX, Bool.false_eq_true, ↓reduceIte] at hsep hb1 hb2
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (by
        rw [hx_s1, hx_s2]; rcases hsep with h | h <;> [left; right] <;> (split_ifs at * <;> omega))
    · have hdy : (edgeY cs[c₁.val].i.val : Int) + 20 ≤ edgeY k₂.val ∨
          (edgeY k₂.val : Int) + 20 ≤ edgeY cs[c₁.val].i.val := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with h | h <;>
          [left; right] <;> exact edgeY_lt_add_20 _ _ h
      dsimp only [crossY] at hb1 hb2
      exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (by
        rw [hy_s1, hy_s2]; rcases hdy with h | h <;> [left; right] <;> omega)
  · -- hex vs horizTrack
    rename_i c₁ a₁ b₁ _ h1 k₂ xLo₂ xHi₂ htr2
    have hb1 := slotPos_hex_box A cs false c₁ a₁; have hb2 := slotPos_hex_box A cs true c₁ b₁
    dsimp only at hb1 hb2
    by_cases hi : cs[c₁.val].i = k₂
    · have hxlt := htr2.2.1
      have hyu := htr2.2.2.2.1; have hyv := htr2.2.2.2.2.1
      have hxu := htr2.2.2.2.2.2.2.1; have hxv := htr2.2.2.2.2.2.1
      rcases htr2.2.2.2.2.2.2.2.1 c₁ hi with hlo | hhi
      · have hx_a : (slotPos A cs false (.hex c₁ a₁)).x ≤ (crossX A cs[c₁.val] : Int) + 2 := by
          rw [slotPos_hex_eq_add]; rcases a₁ with ⟨av, ha⟩
          rcases (show av = 0 ∨ av = 1 ∨ av = 2 by omega) with rfl | rfl | rfl <;>
            simp [hexLocalPt]
        have hlt_b : (slotPos A cs true (.hex c₁ b₁)).x < xLo₂ := by
          rw [slotPos_hex_eq_add]; rcases b₁ with ⟨bv, hb⟩
          rcases (show bv = 0 ∨ bv = 1 ∨ bv = 2 by omega) with rfl | rfl | rfl
          · by_cases heq : xLo₂ = (crossX A cs[c₁.val] : Int) + 3
            · have heq_slot : e₂.v = .hex c₁ 0 := htr2.2.2.2.2.2.2.2.2.1.2 c₁ hi heq
              exact False.elim (hv (by
                rw [h1.2, heq_slot]; exact congrArg (SideSlot.hex c₁) (Fin.ext rfl)))
            · simp [hexLocalPt]; omega
          · simp [hexLocalPt]; omega
          · simp [hexLocalPt]; omega
        rw [h1.1, h1.2]
        exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inl (by omega))
      · have hx_b : (crossX A cs[c₁.val] : Int) - 2 ≤ (slotPos A cs true (.hex c₁ b₁)).x := by
          rw [slotPos_hex_eq_add]; rcases b₁ with ⟨bv, hb⟩
          rcases (show bv = 0 ∨ bv = 1 ∨ bv = 2 by omega) with rfl | rfl | rfl <;>
            (simp [hexLocalPt] <;> omega)
        have hgt_a : xHi₂ < (slotPos A cs false (.hex c₁ a₁)).x := by
          rw [slotPos_hex_eq_add]; rcases a₁ with ⟨av, ha⟩
          rcases (show av = 0 ∨ av = 1 ∨ av = 2 by omega) with rfl | rfl | rfl
          · by_cases heq : xHi₂ = (crossX A cs[c₁.val] : Int) - 3
            · have heq_slot : e₂.u = .hex c₁ 0 := htr2.2.2.2.2.2.2.2.2.2.1.2 c₁ hi heq
              exact False.elim (hu (by
                rw [h1.1, heq_slot]; exact congrArg (SideSlot.hex c₁) (Fin.ext rfl)))
            · simp [hexLocalPt]; omega
          · simp [hexLocalPt]; omega
          · simp [hexLocalPt]; omega
        rw [h1.1, h1.2]
        exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inr (by omega))
    · have hdy : (edgeY cs[c₁.val].i.val : Int) + 20 ≤ edgeY k₂.val ∨
          (edgeY k₂.val : Int) + 20 ≤ edgeY cs[c₁.val].i.val := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with h | h <;>
          [left; right] <;> exact edgeY_lt_add_20 _ _ h
      have hyu := htr2.2.2.2.1; have hyv := htr2.2.2.2.2.1
      dsimp only [crossY] at hb1 hb2; rw [h1.1, h1.2]
      exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (by
        rcases hdy with h | h <;> [left; right] <;> omega)
  · -- hex vs seg2Self
    rename_i c₁ a₁ b₁ _ h1 k₂ h2
    have hb1 := slotPos_hex_box A cs false c₁ a₁; have hb2 := slotPos_hex_box A cs true c₁ b₁
    dsimp only at hb1 hb2; rw [h1.1, h1.2, h2.1, h2.2]
    have hx_s1 : (slotPos A cs false (.seg k₂ 2)).x = (edgeXq A k₂ : Int) - 2 := rfl
    have hx_s2 : (slotPos A cs true (.seg k₂ 2)).x = edgeXq A k₂ := rfl
    have hy_s1 : (slotPos A cs false (.seg k₂ 2)).y = edgeY k₂.val := rfl
    have hy_s2 : (slotPos A cs true (.seg k₂ 2)).y = (edgeY k₂.val : Int) - 1 := rfl
    by_cases hi : cs[c₁.val].i = k₂
    · have hport : (cs[c₁.val].isDrop, cs[c₁.val].k) ≠ (true, k₂) := by
        intro h; have := cs[c₁.val].hik; have hk := (Prod.mk.inj h).2; omega
      have hsep := portX_sep A _ _ _ _ hport; rw [crossX_eq_portX] at hb1 hb2
      simp only [portX, ↓reduceIte] at hsep hb1 hb2
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (by
        rw [hx_s1, hx_s2]; rcases hsep with h | h <;> [left; right] <;> (split_ifs at * <;> omega))
    · have hdy : (edgeY cs[c₁.val].i.val : Int) + 20 ≤ edgeY k₂.val ∨
          (edgeY k₂.val : Int) + 20 ≤ edgeY cs[c₁.val].i.val := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with h | h <;>
          [left; right] <;> exact edgeY_lt_add_20 _ _ h
      dsimp only [crossY] at hb1 hb2
      exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (by
        rw [hy_s1, hy_s2]; rcases hdy with h | h <;> [left; right] <;> omega)
  · -- seg1Self vs hex
    rename_i k₁ h1 c₂ a₂ b₂ _ h2
    have hb1 := slotPos_hex_box A cs false c₂ a₂; have hb2 := slotPos_hex_box A cs true c₂ b₂
    dsimp only at hb1 hb2; rw [h1.1, h1.2, h2.1, h2.2]
    have hx_s1 : (slotPos A cs false (.seg k₁ 1)).x = edgeXp A k₁ := rfl
    have hx_s2 : (slotPos A cs true (.seg k₁ 1)).x = (edgeXp A k₁ : Int) + 2 := rfl
    have hy_s1 : (slotPos A cs false (.seg k₁ 1)).y = (edgeY k₁.val : Int) - 1 := rfl
    have hy_s2 : (slotPos A cs true (.seg k₁ 1)).y = edgeY k₁.val := rfl
    by_cases hi : cs[c₂.val].i = k₁
    · have hport : (cs[c₂.val].isDrop, cs[c₂.val].k) ≠ (false, k₁) := by
        intro h; have := cs[c₂.val].hik; have hk := (Prod.mk.inj h).2; omega
      have hsep := portX_sep A _ _ _ _ hport; rw [crossX_eq_portX] at hb1 hb2
      simp only [portX, Bool.false_eq_true, ↓reduceIte] at hsep hb1 hb2
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (by
        rw [hx_s1, hx_s2]; rcases hsep with h | h <;> [right; left] <;> (split_ifs at * <;> omega))
    · have hdy : (edgeY cs[c₂.val].i.val : Int) + 20 ≤ edgeY k₁.val ∨
          (edgeY k₁.val : Int) + 20 ≤ edgeY cs[c₂.val].i.val := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with h | h <;>
          [left; right] <;> exact edgeY_lt_add_20 _ _ h
      dsimp only [crossY] at hb1 hb2
      exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (by
        rw [hy_s1, hy_s2]; rcases hdy with h | h <;> [right; left] <;> omega)
  · -- seg1Self vs seg1Self
    rename_i k₁ h1 k₂ h2
    have hne : k₁ ≠ k₂ := fun h => hu (by rw [h1.1, h2.1, h])
    have hsep := portX_sep A false false k₁ k₂ (fun hp => hne (Prod.mk.inj hp).2)
    have hxu1 : (slotPos A cs false (.seg k₁ 1)).x = edgeXp A k₁ := rfl
    have hxv1 : (slotPos A cs true (.seg k₁ 1)).x = (edgeXp A k₁ : Int) + 2 := rfl
    have hxu2 : (slotPos A cs false (.seg k₂ 1)).x = edgeXp A k₂ := rfl
    have hxv2 : (slotPos A cs true (.seg k₂ 1)).x = (edgeXp A k₂ : Int) + 2 := rfl
    rw [h1.1, h1.2, h2.1, h2.2]
    exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (by
      rw [hxu1, hxv1, hxu2, hxv2]
      simp only [portX, Bool.false_eq_true, ↓reduceIte] at hsep
      omega)
  · -- seg1Self vs horizTrack
    rename_i k₁ h1 k₂ xLo₂ xHi₂ htr2
    have hx_s1 : (slotPos A cs false (.seg k₁ 1)).x = edgeXp A k₁ := rfl
    have hx_s2 : (slotPos A cs true (.seg k₁ 1)).x = (edgeXp A k₁ : Int) + 2 := rfl
    have hy_s1 : (slotPos A cs false (.seg k₁ 1)).y = (edgeY k₁.val : Int) - 1 := rfl
    have hy_s2 : (slotPos A cs true (.seg k₁ 1)).y = edgeY k₁.val := rfl
    by_cases hk : k₁ = k₂
    · subst hk
      have hlo : xLo₂ ≠ (edgeXp A k₁ : Int) + 2 := fun h => hv (by
        rw [h1.2]; exact (htr2.2.2.2.2.2.2.2.2.1.1.mp h).symm)
      have := htr2.1; have := htr2.2.1; have hyu := htr2.2.2.2.1; have hyv := htr2.2.2.2.2.1
      have hxv := htr2.2.2.2.2.2.1; have hxu := htr2.2.2.2.2.2.2.1
      rw [h1.1, h1.2]
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inl (by rw [hx_s1, hx_s2]; omega))
    · have hdy : (edgeY k₁.val : Int) + 20 ≤ edgeY k₂.val ∨
          (edgeY k₂.val : Int) + 20 ≤ edgeY k₁.val := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with h | h <;>
          [left; right] <;> exact edgeY_lt_add_20 _ _ h
      have hyu := htr2.2.2.2.1; have hyv := htr2.2.2.2.2.1; rw [h1.1, h1.2]
      exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (by
        rw [hy_s1, hy_s2]; rcases hdy with h | h <;> [left; right] <;> omega)
  · -- seg1Self vs seg2Self
    rename_i k₁ h1 k₂ h2
    have hsep := portX_sep A false true k₁ k₂ (fun h => by cases (Prod.mk.inj h).1)
    have hxu1 : (slotPos A cs false (.seg k₁ 1)).x = edgeXp A k₁ := rfl
    have hxv1 : (slotPos A cs true (.seg k₁ 1)).x = (edgeXp A k₁ : Int) + 2 := rfl
    have hxu2 : (slotPos A cs false (.seg k₂ 2)).x = (edgeXq A k₂ : Int) - 2 := rfl
    have hxv2 : (slotPos A cs true (.seg k₂ 2)).x = edgeXq A k₂ := rfl
    rw [h1.1, h1.2, h2.1, h2.2]
    exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (by
      rw [hxu1, hxv1, hxu2, hxv2]
      simp only [portX, Bool.false_eq_true, ↓reduceIte] at hsep
      omega)

private theorem abpRaw_disjoint_b4b {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)}
    {e₁ e₂ : RawBipEdge F n A.V A.edges.length cs.length}
    (he1 : e₁ ∈ abpRawEdges A cs) (he2 : e₂ ∈ abpRawEdges A cs)
    (g1 : RawEdgeGeom A cs e₁) (g2 : RawEdgeGeom A cs e₂)
    (hb1 : slotBand e₁.u e₁.v = 4)
    (htag : band4IsHexOrSeg1 e₁.u e₁.v = false)
    (hle : slotBand e₁.u e₁.v ≤ slotBand e₂.u e₂.v)
    (hu : e₁.u ≠ e₂.u) (hv : e₁.v ≠ e₂.v) :
    disjointSegsIntersect (slotPos A cs false e₁.u) (slotPos A cs true e₁.v)
      (slotPos A cs false e₂.u) (slotPos A cs true e₂.v) = false := by
  have hS : 60 ≤ vertStride A.edges.length := by dsimp only [vertStride]; omega
  have hV := A.hV
  cases g1 <;>
    (first
      | rw [sb_vloop (e := e₁) (by assumption)] at hb1 hle
      | rw [sb_back0 (e := e₁) (by assumption)] at hb1 hle
      | rw [sb_back1 (e := e₁) (by assumption)] at hb1 hle
      | rw [sb_back2 (e := e₁) (by assumption)] at hb1 hle
      | rw [sb_fanOut (e := e₁) (by assumption)] at hb1 hle
      | rw [sb_fanIn (e := e₁) (by assumption)] at hb1 hle
      | rw [sb_seg0 (e := e₁) (by assumption)] at hb1 hle
      | rw [sb_seg3 (e := e₁) (by assumption)] at hb1 hle
      | rw [sb_vert (e := e₁) (by assumption)] at hb1 hle
      | rw [sb_seg1 (e := e₁) (by assumption)] at hb1 hle
      | rw [sb_seg2 (e := e₁) (by assumption)] at hb1 hle
      | rw [sb_horiz (e := e₁) (by assumption)] at hb1 hle
      | rw [sb_hex (e := e₁) (by assumption) (by assumption)] at hb1 hle) <;>
    try omega
  all_goals (first
    | (exfalso; rename_i _ h; rw [h.1] at htag
       dsimp only [band4IsHexOrSeg1] at htag; cases htag; done)
    | (exfalso; rename_i _ _ _ hadj h
       have hf2 := (hex_port_local_facts _ _ hadj).2.1
       rw [h.1, h.2] at htag
       dsimp only [band4IsHexOrSeg1] at htag
       exact (decide_eq_false_iff_not.mp htag) hf2)
    | skip)
  all_goals (
    cases g2 <;>
    (first
      | rw [sb_vloop (e := e₂) (by assumption)] at hle
      | rw [sb_back0 (e := e₂) (by assumption)] at hle
      | rw [sb_back1 (e := e₂) (by assumption)] at hle
      | rw [sb_back2 (e := e₂) (by assumption)] at hle
      | rw [sb_fanOut (e := e₂) (by assumption)] at hle
      | rw [sb_fanIn (e := e₂) (by assumption)] at hle
      | rw [sb_seg0 (e := e₂) (by assumption)] at hle
      | rw [sb_seg3 (e := e₂) (by assumption)] at hle
      | rw [sb_vert (e := e₂) (by assumption)] at hle
      | rw [sb_seg1 (e := e₂) (by assumption)] at hle
      | rw [sb_seg2 (e := e₂) (by assumption)] at hle
      | rw [sb_horiz (e := e₂) (by assumption)] at hle
      | rw [sb_hex (e := e₂) (by assumption) (by assumption)] at hle) <;>
    try omega)
  · -- horizTrack vs hex
    rename_i k₁ xLo₁ xHi₁ htr1 c₂ a₂ b₂ _ h2
    rw [disjointSegsIntersect_symm]
    have hb1 := slotPos_hex_box A cs false c₂ a₂; have hb2 := slotPos_hex_box A cs true c₂ b₂
    dsimp only at hb1 hb2
    by_cases hi : cs[c₂.val].i = k₁
    · have hxlt := htr1.2.1
      have hyu := htr1.2.2.2.1; have hyv := htr1.2.2.2.2.1
      have hxu := htr1.2.2.2.2.2.2.1; have hxv := htr1.2.2.2.2.2.1
      rcases htr1.2.2.2.2.2.2.2.1 c₂ hi with hlo | hhi
      · have hx_a : (slotPos A cs false (.hex c₂ a₂)).x ≤ (crossX A cs[c₂.val] : Int) + 2 := by
          rw [slotPos_hex_eq_add]; rcases a₂ with ⟨av, ha⟩
          rcases (show av = 0 ∨ av = 1 ∨ av = 2 by omega) with rfl | rfl | rfl <;>
            simp [hexLocalPt]
        have hlt_b : (slotPos A cs true (.hex c₂ b₂)).x < xLo₁ := by
          rw [slotPos_hex_eq_add]; rcases b₂ with ⟨bv, hb⟩
          rcases (show bv = 0 ∨ bv = 1 ∨ bv = 2 by omega) with rfl | rfl | rfl
          · by_cases heq : xLo₁ = (crossX A cs[c₂.val] : Int) + 3
            · have heq_slot : e₁.v = .hex c₂ 0 := htr1.2.2.2.2.2.2.2.2.1.2 c₂ hi heq
              exact False.elim (hv (by
                rw [h2.2, heq_slot]; exact (congrArg (SideSlot.hex c₂) (Fin.ext rfl)).symm))
            · simp [hexLocalPt]; omega
          · simp [hexLocalPt]; omega
          · simp [hexLocalPt]; omega
        rw [h2.1, h2.2]
        exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inl (by omega))
      · have hx_b : (crossX A cs[c₂.val] : Int) - 2 ≤ (slotPos A cs true (.hex c₂ b₂)).x := by
          rw [slotPos_hex_eq_add]; rcases b₂ with ⟨bv, hb⟩
          rcases (show bv = 0 ∨ bv = 1 ∨ bv = 2 by omega) with rfl | rfl | rfl <;>
            (simp [hexLocalPt] <;> omega)
        have hgt_a : xHi₁ < (slotPos A cs false (.hex c₂ a₂)).x := by
          rw [slotPos_hex_eq_add]; rcases a₂ with ⟨av, ha⟩
          rcases (show av = 0 ∨ av = 1 ∨ av = 2 by omega) with rfl | rfl | rfl
          · by_cases heq : xHi₁ = (crossX A cs[c₂.val] : Int) - 3
            · have heq_slot : e₁.u = .hex c₂ 0 := htr1.2.2.2.2.2.2.2.2.2.1.2 c₂ hi heq
              exact False.elim (hu (by
                rw [h2.1, heq_slot]; exact (congrArg (SideSlot.hex c₂) (Fin.ext rfl)).symm))
            · simp [hexLocalPt]; omega
          · simp [hexLocalPt]; omega
          · simp [hexLocalPt]; omega
        rw [h2.1, h2.2]
        exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inr (by omega))
    · have hdy : (edgeY cs[c₂.val].i.val : Int) + 20 ≤ edgeY k₁.val ∨
          (edgeY k₁.val : Int) + 20 ≤ edgeY cs[c₂.val].i.val := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with h | h <;>
          [left; right] <;> exact edgeY_lt_add_20 _ _ h
      have hyu := htr1.2.2.2.1; have hyv := htr1.2.2.2.2.1
      dsimp only [crossY] at hb1 hb2; rw [h2.1, h2.2]
      exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (by
        rcases hdy with h | h <;> [left; right] <;> omega)
  · -- horizTrack vs seg1Self
    rename_i k₁ xLo₁ xHi₁ htr1 k₂ h2
    have hx_s1 : (slotPos A cs false (.seg k₂ 1)).x = edgeXp A k₂ := rfl
    have hx_s2 : (slotPos A cs true (.seg k₂ 1)).x = (edgeXp A k₂ : Int) + 2 := rfl
    have hy_s1 : (slotPos A cs false (.seg k₂ 1)).y = (edgeY k₂.val : Int) - 1 := rfl
    have hy_s2 : (slotPos A cs true (.seg k₂ 1)).y = edgeY k₂.val := rfl
    by_cases hk : k₁ = k₂
    · subst hk
      have hlo : xLo₁ ≠ (edgeXp A k₁ : Int) + 2 := fun h => hv (by
        rw [h2.2]; exact htr1.2.2.2.2.2.2.2.2.1.1.mp h)
      have := htr1.1; have := htr1.2.1; have hyu := htr1.2.2.2.1; have hyv := htr1.2.2.2.2.1
      have hxv := htr1.2.2.2.2.2.1; have hxu := htr1.2.2.2.2.2.2.1
      rw [h2.1, h2.2]
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inr (by rw [hx_s1, hx_s2]; omega))
    · have hdy : (edgeY k₁.val : Int) + 20 ≤ edgeY k₂.val ∨
          (edgeY k₂.val : Int) + 20 ≤ edgeY k₁.val := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with h | h <;>
          [left; right] <;> exact edgeY_lt_add_20 _ _ h
      have hyu := htr1.2.2.2.1; have hyv := htr1.2.2.2.2.1; rw [h2.1, h2.2]
      exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (by
        rw [hy_s1, hy_s2]; rcases hdy with h | h <;> [left; right] <;> omega)
  · -- horizTrack vs horizTrack
    rename_i k₁ xLo₁ xHi₁ htr1 k₂ xLo₂ xHi₂ htr2
    by_cases hk : k₁ = k₂
    · subst hk
      have hne_uv : (e₁.u, e₁.v) ≠ (e₂.u, e₂.v) := fun h => hu (Prod.mk.inj h).1
      have hdis := horizTrack_disjoint_of_ne A cs k₁ he1 he2 hne_uv htr1 htr2
      have hx₁lt := htr1.2.1; have hx₂lt := htr2.2.1
      have hx₁u := htr1.2.2.2.2.2.2.1; have hx₁v := htr1.2.2.2.2.2.1
      have hx₂u := htr2.2.2.2.2.2.2.1; have hx₂v := htr2.2.2.2.2.2.1
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (by
        rcases hdis with h | h <;> [left; right] <;> omega)
    · have hdy : (edgeY k₁.val : Int) + 20 ≤ edgeY k₂.val ∨
          (edgeY k₂.val : Int) + 20 ≤ edgeY k₁.val := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with h | h <;>
          [left; right] <;> exact edgeY_lt_add_20 _ _ h
      have hy₁u := htr1.2.2.2.1; have hy₁v := htr1.2.2.2.2.1
      have hy₂u := htr2.2.2.2.1; have hy₂v := htr2.2.2.2.2.1
      exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (by
        rcases hdy with h | h <;> [left; right] <;> omega)
  · -- horizTrack vs seg2Self
    rename_i k₁ xLo₁ xHi₁ htr1 k₂ h2
    have hx_s1 : (slotPos A cs false (.seg k₂ 2)).x = (edgeXq A k₂ : Int) - 2 := rfl
    have hx_s2 : (slotPos A cs true (.seg k₂ 2)).x = edgeXq A k₂ := rfl
    have hy_s1 : (slotPos A cs false (.seg k₂ 2)).y = edgeY k₂.val := rfl
    have hy_s2 : (slotPos A cs true (.seg k₂ 2)).y = (edgeY k₂.val : Int) - 1 := rfl
    by_cases hk : k₁ = k₂
    · subst hk
      have hhi : xHi₁ ≠ (edgeXq A k₁ : Int) - 2 := fun h => hu (by
        rw [h2.1]; exact htr1.2.2.2.2.2.2.2.2.2.1.1.mp h)
      have := htr1.2.1; have := htr1.2.2.1; have hyu := htr1.2.2.2.1; have hyv := htr1.2.2.2.2.1
      have hxv := htr1.2.2.2.2.2.1; have hxu := htr1.2.2.2.2.2.2.1
      rw [h2.1, h2.2]
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inl (by rw [hx_s1, hx_s2]; omega))
    · have hdy : (edgeY k₁.val : Int) + 20 ≤ edgeY k₂.val ∨
          (edgeY k₂.val : Int) + 20 ≤ edgeY k₁.val := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with h | h <;>
          [left; right] <;> exact edgeY_lt_add_20 _ _ h
      have hyu := htr1.2.2.2.1; have hyv := htr1.2.2.2.2.1; rw [h2.1, h2.2]
      exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (by
        rw [hy_s1, hy_s2]; rcases hdy with h | h <;> [left; right] <;> omega)
  · -- seg2Self vs hex
    rename_i k₁ h1 c₂ a₂ b₂ _ h2
    have hb1 := slotPos_hex_box A cs false c₂ a₂; have hb2 := slotPos_hex_box A cs true c₂ b₂
    dsimp only at hb1 hb2; rw [h1.1, h1.2, h2.1, h2.2]
    have hx_s1 : (slotPos A cs false (.seg k₁ 2)).x = (edgeXq A k₁ : Int) - 2 := rfl
    have hx_s2 : (slotPos A cs true (.seg k₁ 2)).x = edgeXq A k₁ := rfl
    have hy_s1 : (slotPos A cs false (.seg k₁ 2)).y = edgeY k₁.val := rfl
    have hy_s2 : (slotPos A cs true (.seg k₁ 2)).y = (edgeY k₁.val : Int) - 1 := rfl
    by_cases hi : cs[c₂.val].i = k₁
    · have hport : (cs[c₂.val].isDrop, cs[c₂.val].k) ≠ (true, k₁) := by
        intro h; have := cs[c₂.val].hik; have hk := (Prod.mk.inj h).2; omega
      have hsep := portX_sep A _ _ _ _ hport; rw [crossX_eq_portX] at hb1 hb2
      simp only [portX, ↓reduceIte] at hsep hb1 hb2
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (by
        rw [hx_s1, hx_s2]; rcases hsep with h | h <;> [right; left] <;> (split_ifs at * <;> omega))
    · have hdy : (edgeY cs[c₂.val].i.val : Int) + 20 ≤ edgeY k₁.val ∨
          (edgeY k₁.val : Int) + 20 ≤ edgeY cs[c₂.val].i.val := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with h | h <;>
          [left; right] <;> exact edgeY_lt_add_20 _ _ h
      dsimp only [crossY] at hb1 hb2
      exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (by
        rw [hy_s1, hy_s2]; rcases hdy with h | h <;> [right; left] <;> omega)
  · -- seg2Self vs seg1Self
    rename_i k₁ h1 k₂ h2
    have hsep := portX_sep A true false k₁ k₂ (fun h => by cases (Prod.mk.inj h).1)
    have hxu1 : (slotPos A cs false (.seg k₁ 2)).x = (edgeXq A k₁ : Int) - 2 := rfl
    have hxv1 : (slotPos A cs true (.seg k₁ 2)).x = edgeXq A k₁ := rfl
    have hxu2 : (slotPos A cs false (.seg k₂ 1)).x = edgeXp A k₂ := rfl
    have hxv2 : (slotPos A cs true (.seg k₂ 1)).x = (edgeXp A k₂ : Int) + 2 := rfl
    rw [h1.1, h1.2, h2.1, h2.2]
    exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (by
      rw [hxu1, hxv1, hxu2, hxv2]
      simp only [portX, Bool.false_eq_true, ↓reduceIte] at hsep
      omega)
  · -- seg2Self vs horizTrack
    rename_i k₁ h1 k₂ xLo₂ xHi₂ htr2
    have hx_s1 : (slotPos A cs false (.seg k₁ 2)).x = (edgeXq A k₁ : Int) - 2 := rfl
    have hx_s2 : (slotPos A cs true (.seg k₁ 2)).x = edgeXq A k₁ := rfl
    have hy_s1 : (slotPos A cs false (.seg k₁ 2)).y = edgeY k₁.val := rfl
    have hy_s2 : (slotPos A cs true (.seg k₁ 2)).y = (edgeY k₁.val : Int) - 1 := rfl
    by_cases hk : k₁ = k₂
    · subst hk
      have hhi : xHi₂ ≠ (edgeXq A k₁ : Int) - 2 := fun h => hu (by
        rw [h1.1]; exact (htr2.2.2.2.2.2.2.2.2.2.1.1.mp h).symm)
      have := htr2.2.1; have := htr2.2.2.1; have hyu := htr2.2.2.2.1; have hyv := htr2.2.2.2.2.1
      have hxv := htr2.2.2.2.2.2.1; have hxu := htr2.2.2.2.2.2.2.1
      rw [h1.1, h1.2]
      exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (Or.inr (by rw [hx_s1, hx_s2]; omega))
    · have hdy : (edgeY k₁.val : Int) + 20 ≤ edgeY k₂.val ∨
          (edgeY k₂.val : Int) + 20 ≤ edgeY k₁.val := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with h | h <;>
          [left; right] <;> exact edgeY_lt_add_20 _ _ h
      have hyu := htr2.2.2.2.1; have hyv := htr2.2.2.2.2.1; rw [h1.1, h1.2]
      exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (by
        rw [hy_s1, hy_s2]; rcases hdy with h | h <;> [left; right] <;> omega)
  · -- seg2Self vs seg2Self
    rename_i k₁ h1 k₂ h2
    have hne : k₁ ≠ k₂ := fun h => hu (by rw [h1.1, h2.1, h])
    have hsep := portX_sep A true true k₁ k₂ (fun hp => hne (Prod.mk.inj hp).2)
    have hxu1 : (slotPos A cs false (.seg k₁ 2)).x = (edgeXq A k₁ : Int) - 2 := rfl
    have hxv1 : (slotPos A cs true (.seg k₁ 2)).x = edgeXq A k₁ := rfl
    have hxu2 : (slotPos A cs false (.seg k₂ 2)).x = (edgeXq A k₂ : Int) - 2 := rfl
    have hxv2 : (slotPos A cs true (.seg k₂ 2)).x = edgeXq A k₂ := rfl
    rw [h1.1, h1.2, h2.1, h2.2]
    exact disjointSegsIntersect_of_x_disjoint _ _ _ _ (by
      rw [hxu1, hxv1, hxu2, hxv2]
      simp only [portX, ↓reduceIte] at hsep
      omega)

private theorem abpRaw_disjoint_ordered {F : Type} [CommRing F] {n : Nat}
    (A : NormABP F n) {cs : List (CrossDesc A.edges.length)} (hcs : cs = normCrossings A)
    {e₁ e₂ : RawBipEdge F n A.V A.edges.length cs.length}
    (he1 : e₁ ∈ abpRawEdges A cs) (he2 : e₂ ∈ abpRawEdges A cs)
    (g1 : RawEdgeGeom A cs e₁) (g2 : RawEdgeGeom A cs e₂)
    (hle : slotBand e₁.u e₁.v ≤ slotBand e₂.u e₂.v)
    (hu : e₁.u ≠ e₂.u) (hv : e₁.v ≠ e₂.v) :
    disjointSegsIntersect (slotPos A cs false e₁.u) (slotPos A cs true e₁.v)
      (slotPos A cs false e₂.u) (slotPos A cs true e₂.v) = false := by
  have yb1 := slotBand_of_geom g1
  have yb2 := slotBand_of_geom g2
  by_cases hgap : slotBand e₁.u e₁.v + 2 ≤ slotBand e₂.u e₂.v
  · exact disjointSegsIntersect_of_y_disjoint _ _ _ _ (Or.inl (by
      rcases yb1 with ⟨b1, hu1, hv1⟩ | ⟨b1, hu1l, hu1h, hv1l, hv1h⟩ |
        ⟨b1, hu1l, hu1h, hv1l, hv1h⟩ | ⟨b1, hu1, hv1⟩ | ⟨b1, hu1, hv1⟩ <;>
      rcases yb2 with ⟨b2, hu2, hv2⟩ | ⟨b2, hu2l, hu2h, hv2l, hv2h⟩ |
        ⟨b2, hu2l, hu2h, hv2l, hv2h⟩ | ⟨b2, hu2, hv2⟩ | ⟨b2, hu2, hv2⟩ <;>
      omega))
  · rcases yb1 with ⟨hb1, _⟩ | ⟨hb1, _⟩ | ⟨hb1, _⟩ | ⟨hb1, _⟩ | ⟨hb1, _⟩
    · exact abpRaw_disjoint_b0 A g1 g2 hb1 hgap hu hv
    · exact abpRaw_disjoint_b1 A g1 g2 hb1 hle hgap hu hv
    · exact abpRaw_disjoint_b2 A g1 g2 hb1 hle hgap hu hv
    · exact abpRaw_disjoint_b3 A hcs he1 he2 g1 g2 hb1 hle hu hv
    · by_cases htag : band4IsHexOrSeg1 e₁.u e₁.v = true
      · exact abpRaw_disjoint_b4a A hcs g1 g2 hb1 htag hle hu hv
      · have htagf : band4IsHexOrSeg1 e₁.u e₁.v = false := by simp [htag]
        exact abpRaw_disjoint_b4b A he1 he2 g1 g2 hb1 htagf hle hu hv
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
  by_cases hle : slotBand e₁.u e₁.v ≤ slotBand e₂.u e₂.v
  · exact abpRaw_disjoint_ordered A hcs he1 he2 g1 g2 hle hu hv
  · rw [disjointSegsIntersect_symm]
    exact abpRaw_disjoint_ordered A hcs he2 he1 g2 g1 (by omega) hu.symm hv.symm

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
