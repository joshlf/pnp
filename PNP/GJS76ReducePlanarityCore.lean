/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GJS76DegreeReductionCore
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# Geometric Planarity Preservation for GJS (1976) Degree Reduction

Proves straight-line planar embedding preservation (`gjsReduceDegTo4_planar`) for the
Garey–Johnson–Stockmeyer (1976) degree-`4` reduction `gjsReduceDegTo4` (`Δ ≤ 4` from arbitrary
planar graphs):

- `gjsReduceDegTo4_validRatDrawing`: vertex injectivity and non-incident closed-segment separation
  across `H₃` fan chains, original contracted edges, and padding vertices under `reducePosR`.
- `gjsReduceDegTo4_ratCrossingZero`: zero pairwise edge crossings (`ratCrossingCount = 0`)
  via `L₁`-disk disjointness and strict counter-clockwise `wedge_ccw_strict_of_lt` sector
  separation.
- `gjsReduceDegTo4_planar`: lifts rational plane drawing to an integer lattice `PlanarEmbedding`
  via `planarEmbedding_of_ratDrawing`.
-/

set_option autoImplicit false

namespace PNP.GJS76ReducePlanarityCore

open PNP.Fortune79
open PNP.GraphOrderingPrincipleCore
open PNP.GraphKColoringCNFCore
open PNP.IndependentSetAndVertexCoverCNFCore
open PNP.GJS76PlanarAndDegreeGraphCore
open PNP.GJS76CrossoverAndDegreeGadgetCore
open PNP.GJS76DegreeReductionCore

/-! ## Geometric Planar Embedding Preservation (`gjsReduceDegTo4_planar`) -/

private theorem coe_abs_eq_natAbs' (z : Int) : |(z : Rat)| = ((z.natAbs : Nat) : Rat) := by
  set k := z.natAbs
  rcases Int.natAbs_eq z with h | h
  · have hk : z = (k : Int) := h
    have hz : (z : Rat) = (k : Rat) := by rw [hk]; push_cast; rfl
    rw [hz, abs_of_nonneg (Nat.cast_nonneg k)]
  · have hk : z = -(k : Int) := h
    have hz : (z : Rat) = -(k : Rat) := by rw [hk]; push_cast; rfl
    rw [hz, abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]

private theorem ratL1_nonneg' (p : RatPoint) : 0 ≤ ratL1 p :=
  add_nonneg (abs_nonneg p.x) (abs_nonneg p.y)

private theorem ratL1_add_le' (a b : RatPoint) :
    ratL1 ⟨a.x + b.x, a.y + b.y⟩ ≤ ratL1 a + ratL1 b := by
  unfold ratL1; dsimp only; linarith [abs_add_le a.x b.x, abs_add_le a.y b.y]

private theorem ratL1_sub_tri' (O₁ O₂ Q : RatPoint) :
    ratL1 (ratVec O₁ O₂) ≤ ratL1 (ratVec O₁ Q) + ratL1 (ratVec O₂ Q) := by
  unfold ratL1 ratVec; dsimp only
  have hx1 := abs_add_le (Q.x - O₁.x) (O₂.x - Q.x)
  have hy1 := abs_add_le (Q.y - O₁.y) (O₂.y - Q.y)
  rw [show (Q.x - O₁.x) + (O₂.x - Q.x) = O₂.x - O₁.x by ring] at hx1
  rw [show (Q.y - O₁.y) + (O₂.y - Q.y) = O₂.y - O₁.y by ring] at hy1
  rw [abs_sub_comm O₂.x Q.x] at hx1; rw [abs_sub_comm O₂.y Q.y] at hy1
  linarith

private theorem ratL1_convex_lt' (O a b : RatPoint) {s R : Rat}
    (hs0 : 0 ≤ s) (hs1 : s < 1) (ha : ratL1 (ratVec O a) < R) (hb : ratL1 (ratVec O b) ≤ R) :
    ratL1 (ratVec O ⟨(1 - s) * a.x + s * b.x, (1 - s) * a.y + s * b.y⟩) < R := by
  have hx : ((1 - s) * a.x + s * b.x) - O.x = (1 - s) * (a.x - O.x) + s * (b.x - O.x) := by ring
  have hy : ((1 - s) * a.y + s * b.y) - O.y = (1 - s) * (a.y - O.y) + s * (b.y - O.y) := by ring
  unfold ratL1 ratVec at ha hb ⊢; dsimp only at ha hb ⊢; rw [hx, hy]
  have hax := abs_add_le ((1 - s) * (a.x - O.x)) (s * (b.x - O.x))
  have hay := abs_add_le ((1 - s) * (a.y - O.y)) (s * (b.y - O.y))
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs1.le), abs_of_nonneg hs0] at hax hay
  nlinarith

private theorem ratL1_gpVec_eq (a b : GridPoint) :
    ratL1 (ratVec (gpToRat a) (gpToRat b)) = (l1NormGP (vecGP a b) : Rat) := by
  unfold ratL1 ratVec gpToRat l1NormGP vecGP; dsimp only
  have hs1 : (b.x : Rat) - (a.x : Rat) = ((b.x - a.x : Int) : Rat) := by push_cast; rfl
  have hs2 : (b.y : Rat) - (a.y : Rat) = ((b.y - a.y : Int) : Rat) := by push_cast; rfl
  rw [hs1, hs2, coe_abs_eq_natAbs', coe_abs_eq_natAbs']; push_cast; rfl

private theorem maxAbsPos_ge_one {n : Nat} (pos : Fin n → GridPoint) : 1 ≤ maxAbsPos pos := by
  unfold maxAbsPos; omega

private theorem h3CopyTri_dist_bounds' {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (hval : ValidDrawing G pos) (hzero : crossingCount G pos = 0) (v : Fin n)
    (h5 : 5 ≤ deg G v) (t : Nat) (ht : t < (vSlots G pos v).length - 2) :
    let k := (vSlots G pos v).length
    let tri := h3CopyTri G pos v k t
    let O := gpToRat (pos v)
    ratL1 (ratVec O tri.1) ≤ reduceRadR pos ∧
      ratL1 (ratVec O tri.2.1) ≤ reduceRadR pos ∧
      ratL1 (ratVec O tri.2.2) ≤ reduceRadR pos ∧
      (t = 0 → ratL1 (ratVec O tri.2.2) < reduceRadR pos) ∧
      (0 < t → t + 1 < k - 2 →
        ratL1 (ratVec O tri.1) < reduceRadR pos ∧ ratL1 (ratVec O tri.2.2) < reduceRadR pos) ∧
      (0 < t → ¬(t + 1 < k - 2) → ratL1 (ratVec O tri.1) < reduceRadR pos) := by
  intro k tri O
  have hk5 : 5 ≤ (vSlots G pos v).length := vSlots_length_ge_5 G pos v h5
  unfold tri h3CopyTri
  by_cases ht0 : t = 0
  · simp only [ht0, ↓reduceIte]
    have h0 := portPosR_dist G pos hval hzero v 0 (by omega)
    have h1 := portPosR_dist G pos hval hzero v 1 (by omega)
    have h2 := hubPosR_dist_le G pos hval hzero v 0 (by omega)
    exact ⟨le_of_eq h0, le_of_eq h1, h2.2.le, fun _ => h2.2, fun h => by omega, fun h => by omega⟩
  · have h0 := hubPosR_dist_le G pos hval hzero v (t - 1) (by omega)
    by_cases htl : t + 1 < k - 2
    · have htri_eq : (if t = 0 then portPosR G pos v 0 else hubPosR G pos v (t - 1),
          if t = 0 then portPosR G pos v 1
          else if t + 1 < k - 2 then portPosR G pos v (t + 1)
          else portPosR G pos v (k - 2),
          if t = 0 then hubPosR G pos v 0
          else if t + 1 < k - 2 then hubPosR G pos v t
          else portPosR G pos v (k - 1)) =
          (hubPosR G pos v (t - 1), portPosR G pos v (t + 1), hubPosR G pos v t) := by
        simp [ht0, htl]
      rw [htri_eq]
      have h1 := portPosR_dist G pos hval hzero v (t + 1) (by dsimp only [k] at htl; omega)
      have h2 := hubPosR_dist_le G pos hval hzero v t (by dsimp only [k] at htl; omega)
      exact ⟨h0.2.le, le_of_eq h1, h2.2.le, fun h => absurd h ht0, fun _ _ => ⟨h0.2, h2.2⟩,
        fun _ h => absurd htl h⟩
    · have htri_eq : (if t = 0 then portPosR G pos v 0 else hubPosR G pos v (t - 1),
          if t = 0 then portPosR G pos v 1
          else if t + 1 < k - 2 then portPosR G pos v (t + 1)
          else portPosR G pos v (k - 2),
          if t = 0 then hubPosR G pos v 0
          else if t + 1 < k - 2 then hubPosR G pos v t
          else portPosR G pos v (k - 1)) =
          (hubPosR G pos v (t - 1), portPosR G pos v (k - 2), portPosR G pos v (k - 1)) := by
        simp [ht0, htl]
      rw [htri_eq]
      have h1 := portPosR_dist G pos hval hzero v (k - 2) (by dsimp only [k]; omega)
      have h2 := portPosR_dist G pos hval hzero v (k - 1) (by dsimp only [k]; omega)
      exact ⟨h0.2.le, le_of_eq h1, le_of_eq h2, fun h => absurd h ht0, fun _ h => absurd h htl,
        fun _ _ => h0.2⟩

private theorem h3CopyVert_isPort_or_lt {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (hval : ValidDrawing G pos) (hzero : crossingCount G pos = 0) (v : Fin n) (h5 : 5 ≤ deg G v)
    (t : Fin ((vSlots G pos v).length - 2)) (i : Fin 8) :
    let k := (vSlots G pos v).length
    let hk := vSlots_length_le G pos v
    let hk5 := vSlots_length_ge_5 G pos v h5
    let w := h3CopyVert G pos v k hk hk5 t i
    let O := gpToRat (pos v)
    ratL1 (ratVec O (reducePosR G pos w)) ≤ reduceRadR pos ∧
    ((∃ j : Nat, j < k ∧ w.val = reduceSlotBase G v + j ∧
        reducePosR G pos w = portPosR G pos v j ∧
        ratL1 (ratVec O (reducePosR G pos w)) = reduceRadR pos) ∨
      ratL1 (ratVec O (reducePosR G pos w)) < reduceRadR pos) := by
  intro k hk hk5 w O
  rw [show reducePosR G pos w =
    h3AffinePos (h3CopyTri G pos v k t.val).1 (h3CopyTri G pos v k t.val).2.1
      (h3CopyTri G pos v k t.val).2.2 i from reducePosR_h3CopyVert G pos v h5 t i]
  obtain ⟨hd0, hd1, hd2, hd_t0, hd_mid, hd_last⟩ :=
    h3CopyTri_dist_bounds' G pos hval hzero v h5 t.val t.isLt
  have hports := h3AffinePos_ports (h3CopyTri G pos v k t.val).1
    (h3CopyTri G pos v k t.val).2.1 (h3CopyTri G pos v k t.val).2.2
  have ht_lt := t.isLt
  by_cases hi3 : 3 ≤ i.val
  · have hlt := h3AffinePos_dist_lt G pos hval hzero v h5 t i hi3
    exact ⟨hlt.le, Or.inr hlt⟩
  · rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · rw [hports.1]
      by_cases ht0 : t.val = 0
      · have hwv : w.val = reduceSlotBase G v + 0 := by unfold w h3CopyVert; simp [ht0]
        have hp : (h3CopyTri G pos v k t.val).1 = portPosR G pos v 0 := by
          unfold h3CopyTri; simp [ht0]
        rw [hp]
        have hdp := portPosR_dist G pos hval hzero v 0 (by omega)
        exact ⟨hdp.le, Or.inl ⟨0, by omega, hwv, rfl, hdp⟩⟩
      · have hlt := (if htl : t.val + 1 < k - 2 then (hd_mid (by omega) htl).1 else hd_last (by omega) htl)
        exact ⟨hlt.le, Or.inr hlt⟩
    · rw [hports.2.1]
      by_cases ht0 : t.val = 0
      · have hwv : w.val = reduceSlotBase G v + 1 := by unfold w h3CopyVert; simp [ht0]
        have hp : (h3CopyTri G pos v k t.val).2.1 = portPosR G pos v 1 := by
          unfold h3CopyTri; simp [ht0]
        rw [hp]
        have hdp := portPosR_dist G pos hval hzero v 1 (by omega)
        exact ⟨hdp.le, Or.inl ⟨1, by omega, hwv, rfl, hdp⟩⟩
      · by_cases htl : t.val + 1 < k - 2
        · have hwv : w.val = reduceSlotBase G v + (t.val + 1) := by
            unfold w h3CopyVert; simp [ht0, htl]
          have hp : (h3CopyTri G pos v k t.val).2.1 = portPosR G pos v (t.val + 1) := by
            unfold h3CopyTri; simp [ht0, htl]
          rw [hp]
          have hdp := portPosR_dist G pos hval hzero v (t.val + 1) (by dsimp only [k] at htl ⊢; omega)
          exact ⟨hdp.le, Or.inl ⟨t.val + 1, by dsimp only [k] at htl ⊢; omega, hwv, rfl, hdp⟩⟩
        · have hwv : w.val = reduceSlotBase G v + (k - 2) := by
            unfold w h3CopyVert; simp [ht0, htl]
          have hp : (h3CopyTri G pos v k t.val).2.1 = portPosR G pos v (k - 2) := by
            unfold h3CopyTri; simp [ht0, htl]
          rw [hp]
          have hdp := portPosR_dist G pos hval hzero v (k - 2) (by dsimp only [k]; omega)
          exact ⟨hdp.le, Or.inl ⟨k - 2, by dsimp only [k]; omega, hwv, rfl, hdp⟩⟩
    · rw [hports.2.2]
      by_cases ht0 : t.val = 0
      · have hlt := hd_t0 ht0
        exact ⟨hlt.le, Or.inr hlt⟩
      · by_cases htl : t.val + 1 < k - 2
        · have hlt := (hd_mid (by omega) htl).2
          exact ⟨hlt.le, Or.inr hlt⟩
        · have hwv : w.val = reduceSlotBase G v + (k - 1) := by
            unfold w h3CopyVert; simp [ht0, htl]
          have hp : (h3CopyTri G pos v k t.val).2.2 = portPosR G pos v (k - 1) := by
            unfold h3CopyTri; simp [ht0, htl]
          rw [hp]
          have hdp := portPosR_dist G pos hval hzero v (k - 1) (by dsimp only [k]; omega)
          exact ⟨hdp.le, Or.inl ⟨k - 1, by dsimp only [k]; omega, hwv, rfl, hdp⟩⟩

/-- Active ownership record for a non-padding vertex `w` in `gjsReduceDegTo4 G pos`. -/
private def OwnsRedVert {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (w : Fin (gjsReduceDegVerts G pos)) (v : Fin n) : Prop :=
  (¬(5 ≤ deg G v) ∧ w.val = v.val ∧ reducePosR G pos w = gpToRat (pos v)) ∨
  (∃ (h5 : 5 ≤ deg G v) (t : Fin ((vSlots G pos v).length - 2)) (i : Fin 8),
    w = h3CopyVert G pos v _ (vSlots_length_le G pos v) (vSlots_length_ge_5 G pos v h5) t i)

private theorem ownsRedVert_inj {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    {w : Fin (gjsReduceDegVerts G pos)} {v₁ v₂ : Fin n}
    (h1 : OwnsRedVert G pos w v₁) (h2 : OwnsRedVert G pos w v₂) : v₁ = v₂ := by
  have hslot_lt : ∀ (v : Fin n) (h5 : 5 ≤ deg G v) (t : Fin ((vSlots G pos v).length - 2)) (i : Fin 8),
      reduceSlotBase G v ≤ (h3CopyVert G pos v _ (vSlots_length_le G pos v) (vSlots_length_ge_5 G pos v h5) t i).val ∧
      (h3CopyVert G pos v _ (vSlots_length_le G pos v) (vSlots_length_ge_5 G pos v h5) t i).val <
        reduceSlotBase G v + 7 * reduceDegBlock G := fun v h5 t i => by
    unfold h3CopyVert reduceDegBlock; dsimp only; have ht := t.isLt; have hi := i.isLt
    have hk := vSlots_length_le G pos v
    have hk5 := vSlots_length_ge_5 G pos v h5
    split_ifs <;> omega
  rcases h1 with ⟨_, hw1, _⟩ | ⟨h5_1, t1, i1, hw1⟩ <;>
    rcases h2 with ⟨_, hw2, _⟩ | ⟨h5_2, t2, i2, hw2⟩
  · exact Fin.ext (hw1.symm.trans hw2)
  · have hs := (hslot_lt v₂ h5_2 t2 i2).1; rw [← hw2] at hs
    unfold reduceSlotBase at hs; have := v₁.isLt; omega
  · have hs := (hslot_lt v₁ h5_1 t1 i1).1; rw [← hw1] at hs
    unfold reduceSlotBase at hs; have := v₂.isLt; omega
  · have hs1 := hslot_lt v₁ h5_1 t1 i1; have hs2 := hslot_lt v₂ h5_2 t2 i2
    rw [← hw1] at hs1; rw [← hw2] at hs2
    unfold reduceSlotBase at hs1 hs2
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · have hm : (v₁.val + 1) * (7 * reduceDegBlock G) ≤ v₂.val * (7 * reduceDegBlock G) :=
        Nat.mul_le_mul_right _ h
      rw [Nat.add_mul, Nat.one_mul] at hm; omega
    · have hm : (v₂.val + 1) * (7 * reduceDegBlock G) ≤ v₁.val * (7 * reduceDegBlock G) :=
        Nat.mul_le_mul_right _ h
      rw [Nat.add_mul, Nat.one_mul] at hm; omega

private theorem ownsRedVert_dist_le {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (hval : ValidDrawing G pos) (hzero : crossingCount G pos = 0)
    {w : Fin (gjsReduceDegVerts G pos)} {v : Fin n} (h : OwnsRedVert G pos w v) :
    ratL1 (ratVec (gpToRat (pos v)) (reducePosR G pos w)) ≤ reduceRadR pos := by
  rcases h with ⟨_, _, heq⟩ | ⟨h5, t, i, rfl⟩
  · rw [heq]; unfold ratL1 ratVec; simp only [sub_self, abs_zero, add_zero]
    exact (reduceRadR_bounds pos).2.1.le
  · exact (h3CopyVert_isPort_or_lt G pos hval hzero v h5 t i).1

private theorem ownsRedVert_abs_lt {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (hval : ValidDrawing G pos) (hzero : crossingCount G pos = 0)
    {w : Fin (gjsReduceDegVerts G pos)} {v : Fin n} (h : OwnsRedVert G pos w v) :
    |(reducePosR G pos w).x| < (maxAbsPos pos : Rat) + 1 ∧
      |(reducePosR G pos w).y| < (maxAbsPos pos : Rat) + 1 := by
  have hd := ownsRedVert_dist_le G pos hval hzero h
  have hR := (reduceRadR_bounds pos).2.2.2.1
  have hc := rat_coord_lt_maxAbsPos pos v
  unfold ratL1 ratVec gpToRat at hd; dsimp only at hd
  have hx0 : 0 ≤ |(reducePosR G pos w).x - ((pos v).x : Rat)| := abs_nonneg _
  have hy0 : 0 ≤ |(reducePosR G pos w).y - ((pos v).y : Rat)| := abs_nonneg _
  have hx1 : |(reducePosR G pos w).x| ≤
      |(reducePosR G pos w).x - ((pos v).x : Rat)| + |((pos v).x : Rat)| := by
    have := abs_add_le ((reducePosR G pos w).x - ((pos v).x : Rat)) ((pos v).x : Rat)
    simpa [sub_add_cancel] using this
  have hy1 : |(reducePosR G pos w).y| ≤
      |(reducePosR G pos w).y - ((pos v).y : Rat)| + |((pos v).y : Rat)| := by
    have := abs_add_le ((reducePosR G pos w).y - ((pos v).y : Rat)) ((pos v).y : Rat)
    simpa [sub_add_cancel] using this
  exact ⟨by linarith, by linarith⟩

private theorem reduce_vert_classify {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (w : Fin (gjsReduceDegVerts G pos)) :
    (∃ (u : Fin n) (_h5 : ¬(5 ≤ deg G u)), w.val = u.val ∧ reducePosR G pos w = gpToRat (pos u)) ∨
    (∃ (v : Fin n) (h5 : 5 ≤ deg G v) (t : Fin ((vSlots G pos v).length - 2)) (i : Fin 8),
      w = h3CopyVert G pos v _ (vSlots_length_le G pos v) (vSlots_length_ge_5 G pos v h5) t i) ∨
    reducePosR G pos w = ⟨(maxAbsPos pos + 10 + w.val : Rat), 0⟩ := by
  unfold reducePosR
  dsimp only
  by_cases hw : w.val < n
  · simp only [hw, ↓reduceDIte]
    by_cases h5 : 5 ≤ deg G ⟨w.val, hw⟩
    · right; right; simp [h5]
    · left; exact ⟨⟨w.val, hw⟩, h5, rfl, by simp [h5]⟩
  · simp only [hw, ↓reduceDIte]
    let B := reduceDegBlock G
    let off := w.val - n
    let vIdx := off / (7 * B)
    let loc := off % (7 * B)
    by_cases hv : vIdx < n
    · dsimp only [vIdx, off, B] at hv ⊢
      simp only [hv, ↓reduceDIte]
      let v : Fin n := ⟨vIdx, hv⟩
      let k := (vSlots G pos v).length
      by_cases h5 : 5 ≤ deg G v
      · have hk := vSlots_length_le G pos v
        have hk5 := vSlots_length_ge_5 G pos v h5
        have hkB : k ≤ B := hk
        have hdm := Nat.div_add_mod off (7 * B)
        have hdm' : vIdx * (7 * B) + loc = off := by rw [Nat.mul_comm]; exact hdm
        have hw_eq : w.val = reduceSlotBase G v + loc := by
          unfold reduceSlotBase
          have hwge : n ≤ w.val := Nat.le_of_not_lt hw
          change w.val = n + vIdx * (7 * B) + loc
          omega
        by_cases hloc : loc < k
        · right; left; refine ⟨v, h5, ?_⟩
          by_cases h0 : loc = 0
          · refine ⟨⟨0, by omega⟩, 0, Fin.ext ?_⟩
            rw [hw_eq, h0]; simp [h3CopyVert]
          · by_cases hl1 : loc = k - 1
            · refine ⟨⟨k - 3, by omega⟩, 2, Fin.ext ?_⟩
              rw [hw_eq, hl1]; unfold h3CopyVert; dsimp only; split_ifs <;> omega
            · by_cases hl2 : loc = k - 2
              · refine ⟨⟨k - 3, by omega⟩, 1, Fin.ext ?_⟩
                rw [hw_eq, hl2]; unfold h3CopyVert; dsimp only; split_ifs <;> omega
              · refine ⟨⟨loc - 1, by omega⟩, 1, Fin.ext ?_⟩
                rw [hw_eq]; unfold h3CopyVert; dsimp only; split_ifs <;> omega
        · by_cases hhub : B ≤ loc ∧ loc < B + (k - 3)
          · right; left; refine ⟨v, h5, ⟨loc - B, by omega⟩, 2, Fin.ext ?_⟩
            rw [hw_eq]; unfold h3CopyVert; dsimp only; split_ifs <;> omega
          · by_cases hint : 2 * B ≤ loc ∧ loc < 2 * B + 5 * (k - 2)
            · right; left
              have hlt_t : (loc - 2 * B) / 5 < k - 2 :=
                Nat.div_lt_of_lt_mul (show loc - 2 * B < 5 * (k - 2) by omega)
              have hlt_i : (loc - 2 * B) % 5 + 3 < 8 := by
                have := Nat.mod_lt (loc - 2 * B) (by omega : 0 < 5); omega
              refine ⟨v, h5, ⟨(loc - 2 * B) / 5, hlt_t⟩, ⟨(loc - 2 * B) % 5 + 3, hlt_i⟩, Fin.ext ?_⟩
              have hmod5 := Nat.div_add_mod (loc - 2 * B) 5
              have hne0 : ¬((loc - 2 * B) % 5 + 3 = 0) := by omega
              have hne1 : ¬((loc - 2 * B) % 5 + 3 = 1) := by omega
              have hne2 : ¬((loc - 2 * B) % 5 + 3 = 2) := by omega
              rw [hw_eq]; unfold h3CopyVert; dsimp only
              simp only [hne0, hne1, hne2, ↓reduceIte]
              dsimp only [B, k] at *; omega
            · right; right
              have h5' : 5 ≤ deg G ⟨(w.val - n) / (7 * reduceDegBlock G), hv⟩ := h5
              have hloc' : ¬((w.val - n) % (7 * reduceDegBlock G) <
                  (vSlots G pos ⟨(w.val - n) / (7 * reduceDegBlock G), hv⟩).length) := hloc
              have hhub' : ¬(reduceDegBlock G ≤ (w.val - n) % (7 * reduceDegBlock G) ∧
                  (w.val - n) % (7 * reduceDegBlock G) <
                    reduceDegBlock G + ((vSlots G pos ⟨(w.val - n) / (7 * reduceDegBlock G), hv⟩).length - 3)) := hhub
              have hint' : ¬(2 * reduceDegBlock G ≤ (w.val - n) % (7 * reduceDegBlock G) ∧
                  (w.val - n) % (7 * reduceDegBlock G) <
                    2 * reduceDegBlock G +
                      5 * ((vSlots G pos ⟨(w.val - n) / (7 * reduceDegBlock G), hv⟩).length - 2)) := hint
              simp only [h5', hloc', hhub', hint', ↓reduceIte]
      · right; right
        have h5' : ¬(5 ≤ deg G ⟨(w.val - n) / (7 * reduceDegBlock G), hv⟩) := h5
        simp only [h5', ↓reduceIte]
    · right; right; dsimp only [vIdx, off, B] at hv ⊢
      simp only [hv, ↓reduceDIte]

private theorem mem_orderedEdges_reduce_isRed {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    {e : Fin (gjsReduceDegVerts G pos) × Fin (gjsReduceDegVerts G pos)}
    (he : e ∈ orderedEdges (gjsReduceDegTo4 G pos)) :
    (∃ (v : Fin n) (h5 : 5 ≤ deg G v) (t : Fin ((vSlots G pos v).length - 2)) (a b : Fin 8),
      gjsDegSplitter3.adj a b = true ∧ a.val < b.val ∧
      ((e.1 = h3CopyVert G pos v _ (vSlots_length_le G pos v) (vSlots_length_ge_5 G pos v h5) t a ∧
        e.2 = h3CopyVert G pos v _ (vSlots_length_le G pos v) (vSlots_length_ge_5 G pos v h5) t b) ∨
       (e.1 = h3CopyVert G pos v _ (vSlots_length_le G pos v) (vSlots_length_ge_5 G pos v h5) t b ∧
        e.2 = h3CopyVert G pos v _ (vSlots_length_le G pos v) (vSlots_length_ge_5 G pos v h5) t a))) ∨
    (∃ (u w : Fin n), G.adj u w = true ∧
      ((e.1 = reduceDegEndPt G pos u w ∧ e.2 = reduceDegEndPt G pos w u) ∨
       (e.1 = reduceDegEndPt G pos w u ∧ e.2 = reduceDegEndPt G pos u w))) := by
  obtain ⟨_, p, hp, hdir⟩ := (graphFromEdges_adj_true _ e.1 e.2).mp ((mem_orderedEdges_iff _ e.1 e.2).mp he).2
  rcases List.mem_map.mp hp with ⟨r, hr, hpr⟩
  rw [← hpr] at hdir
  have hr_eq : (e.1 = r.1 ∧ e.2 = r.2) ∨ (e.1 = r.2 ∧ e.2 = r.1) :=
    hdir.elim (fun h => Or.inl ⟨Fin.ext h.1.symm, Fin.ext h.2.symm⟩)
      (fun h => Or.inr ⟨Fin.ext h.2.symm, Fin.ext h.1.symm⟩)
  unfold reduceDegEdges at hr; rw [List.mem_append] at hr
  rcases hr with hh3 | horig
  · simp only [List.mem_flatMap, List.mem_finRange, true_and] at hh3
    rcases hh3 with ⟨v, hv⟩
    by_cases h5 : 5 ≤ deg G v
    · simp only [h5, ↓reduceDIte, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hv
      rcases hv with ⟨t, q, hq, rfl⟩
      have hadj_all : gjsDegSplitter3Edges.all (fun x => gjsDegSplitter3.adj x.1 x.2) = true := by decide
      have hlt_all : gjsDegSplitter3Edges.all (fun x => decide (x.1.val < x.2.val)) = true := by decide
      have hq_adj : gjsDegSplitter3.adj q.1 q.2 = true := List.all_eq_true.mp hadj_all q hq
      have hq_lt : q.1.val < q.2.val := of_decide_eq_true (List.all_eq_true.mp hlt_all q hq)
      left; exact ⟨v, h5, t, q.1, q.2, hq_adj, hq_lt, hr_eq⟩
    · simp [h5] at hv
  · rcases List.mem_map.mp horig with ⟨g, hg, rfl⟩
    have hgw := ((mem_orderedEdges_iff G g.1 g.2).mp hg).2
    right; exact ⟨g.1, g.2, hgw, hr_eq⟩

private theorem reduce_vert_owns_or_pad {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (w : Fin (gjsReduceDegVerts G pos)) :
    (∃ v : Fin n, OwnsRedVert G pos w v) ∨
      reducePosR G pos w = ⟨(maxAbsPos pos + 10 + w.val : Rat), 0⟩ := by
  rcases reduce_vert_classify G pos w with ⟨u, h5, hw, heq⟩ | ⟨v, h5, t, i, rfl⟩ | hpad
  · left; exact ⟨u, Or.inl ⟨h5, hw, heq⟩⟩
  · left; exact ⟨v, Or.inr ⟨h5, t, i, rfl⟩⟩
  · right; exact hpad

private theorem endPt_owns {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    {u w : Fin n} (hadj : G.adj u w = true) :
    OwnsRedVert G pos (reduceDegEndPt G pos u w) u := by
  have hloc := reduceDegEndPt_loc G pos hadj
  by_cases h5 : 5 ≤ deg G u
  · obtain ⟨hw_eq, hj⟩ := hloc.1 h5
    let k := (vSlots G pos u).length
    have hk := vSlots_length_le G pos u; have hk5 := vSlots_length_ge_5 G pos u h5
    have hj_lt : portIdxInSlots G pos u w < k := hj
    right; refine ⟨h5, ?_⟩
    by_cases h0 : portIdxInSlots G pos u w = 0
    · refine ⟨⟨0, by omega⟩, 0, Fin.ext ?_⟩; rw [hw_eq, h0]; simp [h3CopyVert]
    · by_cases hl1 : portIdxInSlots G pos u w = k - 1
      · refine ⟨⟨k - 3, by omega⟩, 2, Fin.ext ?_⟩
        rw [hw_eq, hl1]; unfold h3CopyVert; dsimp only; split_ifs <;> omega
      · by_cases hl2 : portIdxInSlots G pos u w = k - 2
        · refine ⟨⟨k - 3, by omega⟩, 1, Fin.ext ?_⟩
          rw [hw_eq, hl2]; unfold h3CopyVert; dsimp only; split_ifs <;> omega
        · refine ⟨⟨portIdxInSlots G pos u w - 1, by omega⟩, 1, Fin.ext ?_⟩
          rw [hw_eq]; unfold h3CopyVert; dsimp only; split_ifs <;> omega
  · left; refine ⟨h5, hloc.2 h5, ?_⟩
    rw [show reduceDegEndPt G pos u w = ⟨u.val, by unfold gjsReduceDegVerts; omega⟩ from
      Fin.ext (hloc.2 h5)]
    unfold reducePosR; simp only [u.isLt, ↓reduceDIte, h5, ↓reduceIte]

private theorem redEdge_endpoints_owned {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    {e : Fin (gjsReduceDegVerts G pos) × Fin (gjsReduceDegVerts G pos)}
    (he : e ∈ orderedEdges (gjsReduceDegTo4 G pos)) :
    (∃ v₁ : Fin n, OwnsRedVert G pos e.1 v₁) ∧ (∃ v₂ : Fin n, OwnsRedVert G pos e.2 v₂) := by
  rcases mem_orderedEdges_reduce_isRed G pos he with
    ⟨v, h5, t, a, b, _, _, hdir⟩ | ⟨u, w, hadj, hdir⟩
  · rcases hdir with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact ⟨⟨v, Or.inr ⟨h5, t, a, ha⟩⟩, ⟨v, Or.inr ⟨h5, t, b, hb⟩⟩⟩
    · exact ⟨⟨v, Or.inr ⟨h5, t, b, hb⟩⟩, ⟨v, Or.inr ⟨h5, t, a, ha⟩⟩⟩
  · rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1 ▸ ⟨u, endPt_owns G pos hadj⟩, h2 ▸ ⟨w, endPt_owns G pos (G.symm u w ▸ hadj)⟩⟩
    · exact ⟨h1 ▸ ⟨w, endPt_owns G pos (G.symm u w ▸ hadj)⟩, h2 ▸ ⟨u, endPt_owns G pos hadj⟩⟩

private theorem outside_box_l1_ge_one (ux uy wx wy vx vy : Int) (qx qy : Rat)
    (hfail : ¬(min ux wx ≤ vx ∧ vx ≤ max ux wx ∧ min uy wy ≤ vy ∧ vy ≤ max uy wy))
    (hq1 : ((min ux wx : Int) : Rat) ≤ qx) (hq2 : qx ≤ ((max ux wx : Int) : Rat))
    (hq3 : ((min uy wy : Int) : Rat) ≤ qy) (hq4 : qy ≤ ((max uy wy : Int) : Rat)) :
    (1 : Rat) ≤ |qx - (vx : Rat)| + |qy - (vy : Rat)| := by
  by_cases hx1 : min ux wx ≤ vx
  · by_cases hx2 : vx ≤ max ux wx
    · by_cases hy1 : min uy wy ≤ vy
      · have hy2 : ¬(vy ≤ max uy wy) := fun h => hfail ⟨hx1, hx2, hy1, h⟩
        have hgap : ((max uy wy : Int) : Rat) + 1 ≤ (vy : Rat) := by
          exact_mod_cast (show max uy wy + 1 ≤ vy by omega)
        have hle : qy - (vy : Rat) ≤ -1 := by linarith
        have habs : (1 : Rat) ≤ |qy - (vy : Rat)| := by
          rw [abs_of_nonpos (by linarith)]; linarith
        linarith [abs_nonneg (qx - (vx : Rat))]
      · have hgap : (vy : Rat) + 1 ≤ ((min uy wy : Int) : Rat) := by
          exact_mod_cast (show vy + 1 ≤ min uy wy by omega)
        have hge : (1 : Rat) ≤ qy - (vy : Rat) := by linarith
        have habs : (1 : Rat) ≤ |qy - (vy : Rat)| := by
          rw [abs_of_nonneg (by linarith)]; exact hge
        linarith [abs_nonneg (qx - (vx : Rat))]
    · have hgap : ((max ux wx : Int) : Rat) + 1 ≤ (vx : Rat) := by
        exact_mod_cast (show max ux wx + 1 ≤ vx by omega)
      have hle : qx - (vx : Rat) ≤ -1 := by linarith
      have habs : (1 : Rat) ≤ |qx - (vx : Rat)| := by
        rw [abs_of_nonpos (by linarith)]; linarith
      linarith [abs_nonneg (qy - (vy : Rat))]
  · have hgap : (vx : Rat) + 1 ≤ ((min ux wx : Int) : Rat) := by
      exact_mod_cast (show vx + 1 ≤ min ux wx by omega)
    have hge : (1 : Rat) ≤ qx - (vx : Rat) := by linarith
    have habs : (1 : Rat) ≤ |qx - (vx : Rat)| := by
      rw [abs_of_nonneg (by linarith)]; exact hge
    linarith [abs_nonneg (qy - (vy : Rat))]

private theorem ratSeg_pt_outside_disk_of_not_onClosedSeg {n : Nat} (G : GJSGraph n)
    (pos : Fin n → GridPoint) (hval : ValidDrawing G pos)
    {u w v : Fin n} (hadj : G.adj u w = true) (hvu : v ≠ u) (hvw : v ≠ w)
    {s : Rat} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let O_u := gpToRat (pos u); let O_w := gpToRat (pos w); let O_v := gpToRat (pos v)
    let Q : RatPoint := ⟨(1 - s) * O_u.x + s * O_w.x, (1 - s) * O_u.y + s * O_w.y⟩
    reduceRadR pos < ratL1 (ratVec O_v Q) := by
  intro O_u O_w O_v Q
  by_contra hle; push Not at hle
  have hM := maxAbsPos_ge_one (pos := pos)
  have huw : u ≠ w := fun h => by subst h; simp [G.irrefl] at hadj
  have hcu := rat_coord_lt_maxAbsPos pos u
  have hcw := rat_coord_lt_maxAbsPos pos w
  have hdx : |(pos w).x - (pos u).x| < 2 * (maxAbsPos pos : Int) := by
    have h1 := (abs_lt.mp hcu.1); have h2 := (abs_lt.mp hcw.1)
    have hlt : |(((pos w).x - (pos u).x : Int) : Rat)| < ((2 * (maxAbsPos pos : Int) : Int) : Rat) := by
      push_cast; rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    exact_mod_cast hlt
  have hdy : |(pos w).y - (pos u).y| < 2 * (maxAbsPos pos : Int) := by
    have h1 := (abs_lt.mp hcu.2); have h2 := (abs_lt.mp hcw.2)
    have hlt : |(((pos w).y - (pos u).y : Int) : Rat)| < ((2 * (maxAbsPos pos : Int) : Int) : Rat) := by
      push_cast; rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    exact_mod_cast hlt
  have hdxR : |O_w.x - O_u.x| ≤ 2 * (maxAbsPos pos : Rat) := by
    unfold O_u O_w gpToRat; dsimp only
    have he : ((pos w).x : Rat) - ((pos u).x : Rat) = (((pos w).x - (pos u).x : Int) : Rat) := by
      push_cast; rfl
    rw [he]; exact_mod_cast le_of_lt hdx
  have hdyR : |O_w.y - O_u.y| ≤ 2 * (maxAbsPos pos : Rat) := by
    unfold O_u O_w gpToRat; dsimp only
    have he : ((pos w).y : Rat) - ((pos u).y : Rat) = (((pos w).y - (pos u).y : Int) : Rat) := by
      push_cast; rfl
    rw [he]; exact_mod_cast le_of_lt hdy
  have hor_q : ratOrient2 O_u O_w O_v =
      (O_w.x - O_u.x) * (O_v.y - Q.y) - (O_w.y - O_u.y) * (O_v.x - Q.x) := by
    unfold ratOrient2 Q; ring
  have hor_abs : |ratOrient2 O_u O_w O_v| ≤ 2 * (maxAbsPos pos : Rat) * ratL1 (ratVec O_v Q) := by
    rw [hor_q]; unfold ratL1 ratVec; dsimp only
    have hid : |O_v.y - Q.y| = |Q.y - O_v.y| := abs_sub_comm _ _
    have hid2 : |O_v.x - Q.x| = |Q.x - O_v.x| := abs_sub_comm _ _
    have htri := abs_sub ((O_w.x - O_u.x) * (O_v.y - Q.y)) ((O_w.y - O_u.y) * (O_v.x - Q.x))
    rw [abs_mul, abs_mul, hid, hid2] at htri
    nlinarith [abs_nonneg (Q.y - O_v.y), abs_nonneg (Q.x - O_v.x)]
  have hR := reduceRadR_bounds pos
  have hm_nn : (0 : Rat) ≤ 2 * (maxAbsPos pos : Rat) := by
    exact_mod_cast (show (0 : Nat) ≤ 2 * maxAbsPos pos by omega)
  have hor_lt1 : |ratOrient2 O_u O_w O_v| < 1 := by
    have h1 : 2 * (maxAbsPos pos : Rat) * ratL1 (ratVec O_v Q) ≤
        2 * (maxAbsPos pos : Rat) * reduceRadR pos := mul_le_mul_of_nonneg_left hle hm_nn
    have h2 : 2 * (maxAbsPos pos : Rat) * reduceRadR pos = 1 / 16 := by
      rw [mul_assoc, hR.2.2.2.2]; norm_num
    linarith
  have hor_coe : ((orient2 (pos u) (pos w) (pos v) : Int) : Rat) = ratOrient2 O_u O_w O_v := by
    unfold orient2 ratOrient2 O_u O_w O_v gpToRat; push_cast; rfl
  have hor_z : orient2 (pos u) (pos w) (pos v) = 0 := by
    rw [← hor_coe] at hor_lt1
    have h1 := abs_lt.mp hor_lt1
    have hlt1 : orient2 (pos u) (pos w) (pos v) < 1 := by exact_mod_cast h1.2
    have hgt1 : -1 < orient2 (pos u) (pos w) (pos v) := by exact_mod_cast h1.1
    omega
  let e : Fin n × Fin n := if u.val < w.val then (u, w) else (w, u)
  have he_mem : e ∈ orderedEdges G := by
    dsimp only [e]; split_ifs with hlt
    · exact (mem_orderedEdges_iff G u w).mpr ⟨hlt, hadj⟩
    · exact (mem_orderedEdges_iff G w u).mpr
        ⟨by have := Fin.val_ne_of_ne huw; omega, G.symm u w ▸ hadj⟩
  have hne1 : v ≠ e.1 := by dsimp only [e]; split_ifs <;> assumption
  have hne2 : v ≠ e.2 := by dsimp only [e]; split_ifs <;> assumption
  have hon_false := hval.2 e he_mem v hne1 hne2
  have hon_uw : onClosedSeg (pos u) (pos w) (pos v) = false := by
    dsimp only [e] at hon_false; split_ifs at hon_false
    · exact hon_false
    · unfold onClosedSeg at hon_false ⊢
      rw [decide_eq_false_iff_not] at hon_false ⊢
      intro ⟨ho, hx1, hx2, hy1, hy2⟩
      apply hon_false
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · change orient2 (pos w) (pos u) (pos v) = 0
        rw [show orient2 (pos w) (pos u) (pos v) = -orient2 (pos u) (pos w) (pos v) from by
          unfold orient2; ring, ho]; ring
      · simpa [min_comm] using hx1
      · simpa [max_comm] using hx2
      · simpa [min_comm] using hy1
      · simpa [max_comm] using hy2
  unfold onClosedSeg at hon_uw
  rw [decide_eq_false_iff_not] at hon_uw
  have hbox_fail : ¬(min (pos u).x (pos w).x ≤ (pos v).x ∧
      (pos v).x ≤ max (pos u).x (pos w).x ∧
      min (pos u).y (pos w).y ≤ (pos v).y ∧
      (pos v).y ≤ max (pos u).y (pos w).y) := fun h => hon_uw ⟨hor_z, h⟩
  have hQ_box : ((min (pos u).x (pos w).x : Int) : Rat) ≤ Q.x ∧
      Q.x ≤ ((max (pos u).x (pos w).x : Int) : Rat) ∧
      ((min (pos u).y (pos w).y : Int) : Rat) ≤ Q.y ∧
      Q.y ≤ ((max (pos u).y (pos w).y : Int) : Rat) := by
    have hx_min : min O_u.x O_w.x ≤ Q.x := by
      rcases min_cases O_u.x O_w.x with ⟨hm, hle'⟩ | ⟨hm, hgt'⟩
      · rw [hm]; unfold Q; nlinarith [hle']
      · rw [hm]; unfold Q; nlinarith [hgt']
    have hx_max : Q.x ≤ max O_u.x O_w.x := by
      rcases max_cases O_u.x O_w.x with ⟨hm, hge'⟩ | ⟨hm, hlt'⟩
      · rw [hm]; unfold Q; nlinarith [hge']
      · rw [hm]; unfold Q; nlinarith [hlt']
    have hy_min : min O_u.y O_w.y ≤ Q.y := by
      rcases min_cases O_u.y O_w.y with ⟨hm, hle'⟩ | ⟨hm, hgt'⟩
      · rw [hm]; unfold Q; nlinarith [hle']
      · rw [hm]; unfold Q; nlinarith [hgt']
    have hy_max : Q.y ≤ max O_u.y O_w.y := by
      rcases max_cases O_u.y O_w.y with ⟨hm, hge'⟩ | ⟨hm, hlt'⟩
      · rw [hm]; unfold Q; nlinarith [hge']
      · rw [hm]; unfold Q; nlinarith [hlt']
    unfold O_u O_w gpToRat at hx_min hx_max hy_min hy_max
    dsimp only at hx_min hx_max hy_min hy_max
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases le_total (pos u).x (pos w).x with h | h
      · rw [min_eq_left h]; rw [min_eq_left (by exact_mod_cast h : ((pos u).x : Rat) ≤ (pos w).x)] at hx_min
        exact hx_min
      · rw [min_eq_right h]; rw [min_eq_right (by exact_mod_cast h : ((pos w).x : Rat) ≤ (pos u).x)] at hx_min
        exact hx_min
    · rcases le_total (pos u).x (pos w).x with h | h
      · rw [max_eq_right h]; rw [max_eq_right (by exact_mod_cast h : ((pos u).x : Rat) ≤ (pos w).x)] at hx_max
        exact hx_max
      · rw [max_eq_left h]; rw [max_eq_left (by exact_mod_cast h : ((pos w).x : Rat) ≤ (pos u).x)] at hx_max
        exact hx_max
    · rcases le_total (pos u).y (pos w).y with h | h
      · rw [min_eq_left h]; rw [min_eq_left (by exact_mod_cast h : ((pos u).y : Rat) ≤ (pos w).y)] at hy_min
        exact hy_min
      · rw [min_eq_right h]; rw [min_eq_right (by exact_mod_cast h : ((pos w).y : Rat) ≤ (pos u).y)] at hy_min
        exact hy_min
    · rcases le_total (pos u).y (pos w).y with h | h
      · rw [max_eq_right h]; rw [max_eq_right (by exact_mod_cast h : ((pos u).y : Rat) ≤ (pos w).y)] at hy_max
        exact hy_max
      · rw [max_eq_left h]; rw [max_eq_left (by exact_mod_cast h : ((pos w).y : Rat) ≤ (pos u).y)] at hy_max
        exact hy_max
  have h1_le : (1 : Rat) ≤ ratL1 (ratVec O_v Q) := by
    unfold ratL1 ratVec O_v gpToRat; dsimp only
    exact outside_box_l1_ge_one (pos u).x (pos u).y (pos w).x (pos w).y (pos v).x (pos v).y
      Q.x Q.y hbox_fail hQ_box.1 hQ_box.2.1 hQ_box.2.2.1 hQ_box.2.2.2
  linarith [hR.2.2.2.1]

private theorem ccwLtRat_self_false (z : RatPoint) : ccwLtRat z z = false := by
  unfold ccwLtRat
  rw [show ratDet z z = 0 from by unfold ratDet; ring]
  simp only [lt_self_iff_false, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_false]

private theorem ccwLtRat_imp_ccwLeRat' {a b : RatPoint} (h : ccwLtRat a b = true) :
    ccwLeRat a b = true := by
  unfold ccwLtRat at h; unfold ccwLeRat; split_ifs at h ⊢ <;> simp_all [le_of_lt]

private theorem ccwLtRat_asym' {a b : RatPoint}
    (ha0 : a ≠ ⟨0, 0⟩) (hb0 : b ≠ ⟨0, 0⟩) (h : ccwLtRat a b = true) :
    ccwLtRat b a = false := by
  by_contra hba
  have h1 := Bool.eq_true_of_not_eq_false hba
  have hself := ccwLtRat_trans ha0 hb0 ha0 h h1
  rw [ccwLtRat_self_false] at hself; cases hself

private theorem h3CopyVert_consec_shared {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (v : Fin n) (h5 : 5 ≤ deg G v) (t : Nat) (ht : t + 1 < (vSlots G pos v).length - 2) :
    let k := (vSlots G pos v).length
    let hk := vSlots_length_le G pos v
    let hk5 := vSlots_length_ge_5 G pos v h5
    h3CopyVert G pos v k hk hk5 ⟨t, by omega⟩ 2 =
      h3CopyVert G pos v k hk hk5 ⟨t + 1, ht⟩ 0 := by
  apply Fin.ext; unfold h3CopyVert; dsimp only; by_cases ht0 : t = 0 <;> simp [ht0, ht]

private theorem wedge_ccw_strict_of_lt {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (hval : ValidDrawing G pos) (hzero : crossingCount G pos = 0) (v : Fin n) (h5 : 5 ≤ deg G v)
    (t₁ t₂ : Fin ((vSlots G pos v).length - 2)) (hlt : t₁.val < t₂.val)
    {z₁ z₂ : RatPoint}
    (hz1 : 0 ≤ ratDet (wedgeL G pos v t₁.val) z₁ ∧
      0 ≤ ratDet z₁ (wedgeR G pos v (vSlots G pos v).length t₁.val) ∧
      0 < ratDet (wedgeL G pos v t₁.val) z₁ +
        ratDet z₁ (wedgeR G pos v (vSlots G pos v).length t₁.val))
    (hz2 : 0 ≤ ratDet (wedgeL G pos v t₂.val) z₂ ∧
      0 ≤ ratDet z₂ (wedgeR G pos v (vSlots G pos v).length t₂.val) ∧
      0 < ratDet (wedgeL G pos v t₂.val) z₂ +
        ratDet z₂ (wedgeR G pos v (vSlots G pos v).length t₂.val))
    (hstrict : t₁.val + 1 < t₂.val ∨
      0 < ratDet z₁ (wedgeR G pos v (vSlots G pos v).length t₁.val) ∨
      0 < ratDet (wedgeL G pos v t₂.val) z₂) :
    z₁ ≠ ⟨0, 0⟩ ∧ z₂ ≠ ⟨0, 0⟩ ∧ ccwLtRat z₁ z₂ = true := by
  have hw := wedge_order_props G pos hval hzero v h5
  have h1 := hw.1 t₁.val t₁.isLt
  have h2 := hw.1 t₂.val t₂.isLt
  have h12 := hw.2 t₁.val t₂.val hlt t₂.isLt
  have hw1 := in_wedge_of_det _ _ z₁ h1.2.2.2.1 hz1.1 hz1.2.1 hz1.2.2 h1.2.2.2.2 h1.1 h1.2.1 h1.2.2.1
  have hw2 := in_wedge_of_det _ _ z₂ h2.2.2.2.1 hz2.1 hz2.2.1 hz2.2.2 h2.2.2.2.2 h2.1 h2.2.1 h2.2.2.1
  refine ⟨hw1.1, hw2.1, ?_⟩
  rcases hstrict with hgap | hs1 | hs2
  · have hccw := h12.2 hgap
    exact ccwLeRat_lt_trans hw1.1 h1.2.1 hw2.1 hw1.2.2.1
      (ccwLtRat_le_trans h1.2.1 h2.1 hw2.1 hccw hw2.2.1)
  · have hlt1 : ccwLtRat z₁ (wedgeR G pos v (vSlots G pos v).length t₁.val) = true := hw1.2.2.2.2 hs1
    exact ccwLtRat_le_trans hw1.1 h1.2.1 hw2.1 hlt1
      (ccwLeRat_trans h1.2.1 h2.1 hw2.1 h12.1 hw2.2.1)
  · have hlt2 : ccwLtRat (wedgeL G pos v t₂.val) z₂ = true := hw2.2.2.2.1 hs2
    exact ccwLeRat_lt_trans hw1.1 h2.1 hw2.1
      (ccwLeRat_trans hw1.1 h1.2.1 h2.1 hw1.2.2.1 h12.1) hlt2

private theorem h3_distinct_of_diff_vert {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (hval : ValidDrawing G pos) (hzero : crossingCount G pos = 0) (v : Fin n) (h5 : 5 ≤ deg G v)
    {t₁ t₂ : Fin ((vSlots G pos v).length - 2)} {i₁ i₂ : Fin 8}
    (hne : h3CopyVert G pos v _ (vSlots_length_le G pos v) (vSlots_length_ge_5 G pos v h5) t₁ i₁ ≠
      h3CopyVert G pos v _ (vSlots_length_le G pos v) (vSlots_length_ge_5 G pos v h5) t₂ i₂) :
    reducePosR G pos
        (h3CopyVert G pos v _ (vSlots_length_le G pos v) (vSlots_length_ge_5 G pos v h5) t₁ i₁) ≠
      reducePosR G pos
        (h3CopyVert G pos v _ (vSlots_length_le G pos v) (vSlots_length_ge_5 G pos v h5) t₂ i₂) := by
  let k := (vSlots G pos v).length
  let hk := vSlots_length_le G pos v; let hk5 := vSlots_length_ge_5 G pos v h5
  rw [reducePosR_h3CopyVert G pos v h5 t₁ i₁, reducePosR_h3CopyVert G pos v h5 t₂ i₂]
  have h_lt_case : ∀ (a b : Fin (k - 2)) (ia ib : Fin 8), a.val < b.val →
      h3CopyVert G pos v k hk hk5 a ia ≠ h3CopyVert G pos v k hk hk5 b ib →
      h3AffinePos (h3CopyTri G pos v k a.val).1 (h3CopyTri G pos v k a.val).2.1
          (h3CopyTri G pos v k a.val).2.2 ia ≠
        h3AffinePos (h3CopyTri G pos v k b.val).1 (h3CopyTri G pos v k b.val).2.1
          (h3CopyTri G pos v k b.val).2.2 ib := by
    intro a b ia ib hab hne_ab heq
    have hd1 := h3Vert_wedge_dets G pos hval hzero v h5 a ia
    have hd2 := h3Vert_wedge_dets G pos hval hzero v h5 b ib
    have hstrict : a.val + 1 < b.val ∨
        0 < ratDet (ratVec (gpToRat (pos v)) (h3AffinePos (h3CopyTri G pos v k a.val).1
            (h3CopyTri G pos v k a.val).2.1 (h3CopyTri G pos v k a.val).2.2 ia))
          (wedgeR G pos v k a.val) ∨
        0 < ratDet (wedgeL G pos v b.val) (ratVec (gpToRat (pos v))
            (h3AffinePos (h3CopyTri G pos v k b.val).1
              (h3CopyTri G pos v k b.val).2.1 (h3CopyTri G pos v k b.val).2.2 ib)) := by
      by_cases hgap : a.val + 1 < b.val
      · exact Or.inl hgap
      · by_cases hia2 : ia ≠ 2
        · exact Or.inr (Or.inl (hd1.2.2.2.2 hia2))
        · by_cases hib0 : ib ≠ 0
          · exact Or.inr (Or.inr (hd2.2.2.2.1 hib0))
          · exfalso; have hia_eq : ia = 2 := by by_contra h; exact hia2 h
            have hib_eq : ib = 0 := by by_contra h; exact hib0 h
            subst hia_eq hib_eq
            have hlt1 : a.val + 1 < (vSlots G pos v).length - 2 := by
              have := b.isLt; dsimp only [k] at this; omega
            have hb_eq : b = ⟨a.val + 1, hlt1⟩ := Fin.ext (by dsimp only; omega)
            rw [hb_eq] at hne_ab
            exact hne_ab (h3CopyVert_consec_shared G pos v h5 a.val hlt1)
    obtain ⟨_, _, hccw⟩ := wedge_ccw_strict_of_lt G pos hval hzero v h5 a b hab
      ⟨hd1.1, hd1.2.1, hd1.2.2.1⟩ ⟨hd2.1, hd2.2.1, hd2.2.2.1⟩ hstrict
    rw [heq, ccwLtRat_self_false] at hccw; cases hccw
  rcases Nat.lt_trichotomy t₁.val t₂.val with hlt | heq_t | hgt
  · exact h_lt_case t₁ t₂ i₁ i₂ hlt hne
  · have hteq : t₁ = t₂ := Fin.ext heq_t; subst hteq
    have hi_ne : i₁ ≠ i₂ := fun hi => hne (by rw [hi])
    have hdet := h3CopyTri_orient_pos G pos hval hzero v h5 t₁.val t₁.isLt
    exact (h3AffinePos_valid_and_noCross _ _ _ (ne_of_gt hdet)).1.1 i₁ i₂ hi_ne
  · exact fun heq => h_lt_case t₂ t₁ i₂ i₁ hgt hne.symm heq.symm

/-- `reducePosR G pos` satisfies `ValidRatDrawing (gjsReduceDegTo4 G pos) (reducePosR G pos)`
for every valid crossing-free integer drawing `(G, pos)`. -/
theorem gjsReduceDegTo4_validRatDrawing {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (hval : ValidDrawing G pos) (hzero : crossingCount G pos = 0) :
    ValidRatDrawing (gjsReduceDegTo4 G pos) (reducePosR G pos) := by
  have hR := reduceRadR_bounds pos
  have hinj : ∀ u v : Fin (gjsReduceDegVerts G pos), u ≠ v →
      reducePosR G pos u ≠ reducePosR G pos v := by
    intro u v huv heq
    rcases reduce_vert_owns_or_pad G pos u with ⟨vu, hou⟩ | hpu <;>
      rcases reduce_vert_owns_or_pad G pos v with ⟨vv, hov⟩ | hpv
    · by_cases hveq : vu = vv
      · subst hveq
        rcases hou with ⟨hno, hu_eq, hpu_eq⟩ | ⟨h5, tu, iu, rfl⟩
        · rcases hov with ⟨_, hv_eq, hpv_eq⟩ | ⟨h5', _, _, _⟩
          · exact huv (Fin.ext (hu_eq.trans hv_eq.symm))
          · exact hno h5'
        · rcases hov with ⟨hno, _, _⟩ | ⟨h5', tv, iv, rfl⟩
          · exact hno h5
          · exact h3_distinct_of_diff_vert G pos hval hzero vu h5 huv heq
      · have h1 := ratL1_distinct_vertices pos hval.1 hveq
        have htri := ratL1_sub_tri' (gpToRat (pos vu)) (gpToRat (pos vv)) (reducePosR G pos u)
        have hdu := ownsRedVert_dist_le G pos hval hzero hou
        have hdv := ownsRedVert_dist_le G pos hval hzero hov
        rw [← heq] at hdv; linarith [hR.2.2.2.1]
    · have hbu := (ownsRedVert_abs_lt G pos hval hzero hou).1
      rw [heq, hpv] at hbu; dsimp only at hbu
      have hle : (maxAbsPos pos : Rat) + 10 ≤ (maxAbsPos pos + 10 + v.val : Rat) := by
        exact_mod_cast (show maxAbsPos pos + 10 ≤ maxAbsPos pos + 10 + v.val by omega)
      rw [abs_of_nonneg (by have := maxAbsPos_ge_one (pos := pos); linarith)] at hbu; linarith
    · have hbv := (ownsRedVert_abs_lt G pos hval hzero hov).1
      rw [← heq, hpu] at hbv; dsimp only at hbv
      have hle : (maxAbsPos pos : Rat) + 10 ≤ (maxAbsPos pos + 10 + u.val : Rat) := by
        exact_mod_cast (show maxAbsPos pos + 10 ≤ maxAbsPos pos + 10 + u.val by omega)
      rw [abs_of_nonneg (by have := maxAbsPos_ge_one (pos := pos); linarith)] at hbv; linarith
    · rw [hpu, hpv] at heq
      have hx : ((maxAbsPos pos + 10 + u.val : Nat) : Rat) =
          ((maxAbsPos pos + 10 + v.val : Nat) : Rat) := by
        have := congrArg RatPoint.x heq; push_cast at this ⊢; exact this
      have hxN : maxAbsPos pos + 10 + u.val = maxAbsPos pos + 10 + v.val := by exact_mod_cast hx
      exact huv (Fin.ext (by omega))
  refine ⟨hinj, fun e he w hw1 hw2 => ?_⟩
  by_contra hon
  have hont : ratOnClosedSeg (reducePosR G pos e.1) (reducePosR G pos e.2) (reducePosR G pos w) = true :=
    Bool.eq_true_of_not_eq_false hon
  obtain ⟨s, hs0, hs1, hsx, hsy⟩ := ratOnClosedSeg_exists_param _ _ _ hont
  have hw_pt : reducePosR G pos w =
      ⟨(1 - s) * (reducePosR G pos e.1).x + s * (reducePosR G pos e.2).x,
       (1 - s) * (reducePosR G pos e.1).y + s * (reducePosR G pos e.2).y⟩ := by
    cases hpw : reducePosR G pos w; simp_all
  rcases reduce_vert_owns_or_pad G pos w with ⟨vw, how⟩ | hpw_pad
  · have hdw := ownsRedVert_dist_le G pos hval hzero how
    rcases mem_orderedEdges_reduce_isRed G pos he with
      ⟨v, h5, t, a, b, hadj_ab, _, hdir⟩ | ⟨u₁, u₂, hadj, hdir_o⟩
    · let k := (vSlots G pos v).length
      have hk := vSlots_length_le G pos v; have hk5 := vSlots_length_ge_5 G pos v h5
      have ha_own : OwnsRedVert G pos (h3CopyVert G pos v k hk hk5 t a) v := Or.inr ⟨h5, t, a, rfl⟩
      have hb_own : OwnsRedVert G pos (h3CopyVert G pos v k hk hk5 t b) v := Or.inr ⟨h5, t, b, rfl⟩
      have he12_d : ratL1 (ratVec (gpToRat (pos v)) (reducePosR G pos e.1)) ≤ reduceRadR pos ∧
          ratL1 (ratVec (gpToRat (pos v)) (reducePosR G pos e.2)) ≤ reduceRadR pos := by
        rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact ⟨ownsRedVert_dist_le G pos hval hzero ha_own, ownsRedVert_dist_le G pos hval hzero hb_own⟩
        · rw [h1, h2]; exact ⟨ownsRedVert_dist_le G pos hval hzero hb_own, ownsRedVert_dist_le G pos hval hzero ha_own⟩
      have hdq : ratL1 (ratVec (gpToRat (pos v)) (reducePosR G pos w)) ≤ reduceRadR pos := by
        rw [hw_pt]; exact ratL1_convex_le _ _ _ hs0 hs1 he12_d.1 he12_d.2
      by_cases hveq : vw = v
      · subst hveq
        rcases how with ⟨hno, _, _⟩ | ⟨h5', tw, iw, rfl⟩
        · exact hno h5
        · by_cases htw : tw = t
          · subst tw
            have hdet := h3CopyTri_orient_pos G pos hval hzero vw h5 t.val t.isLt
            have hvnc := h3AffinePos_valid_and_noCross _ _ _ (ne_of_gt hdet)
            have h_in : ∀ (x y : Fin 8), gjsDegSplitter3.adj x y = true →
                iw ≠ x → iw ≠ y →
                ratOnClosedSeg (h3AffinePos (h3CopyTri G pos vw k t.val).1 (h3CopyTri G pos vw k t.val).2.1
                    (h3CopyTri G pos vw k t.val).2.2 x)
                  (h3AffinePos (h3CopyTri G pos vw k t.val).1 (h3CopyTri G pos vw k t.val).2.1
                    (h3CopyTri G pos vw k t.val).2.2 y)
                  (h3AffinePos (h3CopyTri G pos vw k t.val).1 (h3CopyTri G pos vw k t.val).2.1
                    (h3CopyTri G pos vw k t.val).2.2 iw) = false := by
              intro x y hxy hix hiy
              let tri := h3CopyTri G pos vw k t.val
              rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne (fun h : x = y => by
                subst h; simp [gjsDegSplitter3.irrefl] at hxy)) with hlt | hgt
              · exact hvnc.1.2 (x, y) ((mem_orderedEdges_iff _ x y).mpr ⟨hlt, hxy⟩) iw hix hiy
              · have hs := hvnc.1.2 (y, x)
                    ((mem_orderedEdges_iff _ y x).mpr ⟨hgt, gjsDegSplitter3.symm x y ▸ hxy⟩) iw hiy hix
                unfold ratOnClosedSeg at hs ⊢
                have ho : ratOrient2 (h3AffinePos tri.1 tri.2.1 tri.2.2 x)
                    (h3AffinePos tri.1 tri.2.1 tri.2.2 y)
                    (h3AffinePos tri.1 tri.2.1 tri.2.2 iw) = 0 ↔
                    ratOrient2 (h3AffinePos tri.1 tri.2.1 tri.2.2 y)
                    (h3AffinePos tri.1 tri.2.1 tri.2.2 x)
                    (h3AffinePos tri.1 tri.2.1 tri.2.2 iw) = 0 := by
                  unfold ratOrient2; constructor <;> intro h <;> linarith
                simp only [decide_eq_false_iff_not, min_comm, max_comm] at hs ⊢; rwa [ho]
            rcases hdir with ⟨he1_eq, he2_eq⟩ | ⟨he1_eq, he2_eq⟩
            · have hiw_a : iw ≠ a := fun h => hw1 (by rw [he1_eq, h])
              have hiw_b : iw ≠ b := fun h => hw2 (by rw [he2_eq, h])
              have honf := h_in a b hadj_ab hiw_a hiw_b
              rw [he1_eq, he2_eq, reducePosR_h3CopyVert G pos vw h5 t a,
                reducePosR_h3CopyVert G pos vw h5 t b, reducePosR_h3CopyVert G pos vw h5 t iw] at hont
              rw [honf] at hont; cases hont
            · have hiw_b : iw ≠ b := fun h => hw1 (by rw [he1_eq, h])
              have hiw_a : iw ≠ a := fun h => hw2 (by rw [he2_eq, h])
              have honf := h_in b a (gjsDegSplitter3.symm a b ▸ hadj_ab) hiw_b hiw_a
              rw [he1_eq, he2_eq, reducePosR_h3CopyVert G pos vw h5 t b,
                reducePosR_h3CopyVert G pos vw h5 t a, reducePosR_h3CopyVert G pos vw h5 t iw] at hont
              rw [honf] at hont; cases hont
          · have hdw_det := h3Vert_wedge_dets G pos hval hzero vw h5 tw iw
            have hseg_det : ∀ (x y : Fin 8), gjsDegSplitter3.adj x y = true →
                let tri := h3CopyTri G pos vw k t.val
                let A := h3AffinePos tri.1 tri.2.1 tri.2.2 x
                let B := h3AffinePos tri.1 tri.2.1 tri.2.2 y
                let z := ratVec (gpToRat (pos vw)) ⟨(1 - s) * A.x + s * B.x, (1 - s) * A.y + s * B.y⟩
                0 ≤ ratDet (wedgeL G pos vw t.val) z ∧
                  0 ≤ ratDet z (wedgeR G pos vw k t.val) ∧
                  0 < ratDet (wedgeL G pos vw t.val) z + ratDet z (wedgeR G pos vw k t.val) ∧
                  (s < 1 → x ≠ 0 → 0 < ratDet (wedgeL G pos vw t.val) z) ∧
                  (0 < s → y ≠ 0 → 0 < ratDet (wedgeL G pos vw t.val) z) ∧
                  (s < 1 → x ≠ 2 → 0 < ratDet z (wedgeR G pos vw k t.val)) ∧
                  (0 < s → y ≠ 2 → 0 < ratDet z (wedgeR G pos vw k t.val)) := by
              intro x y hxy
              have hs' := h3Seg_wedge_dets G pos hval hzero vw h5 t x y hxy s hs0 hs1
              exact ⟨hs'.1, hs'.2.1, hs'.2.2.1,
                fun h1 h2 => hs'.2.2.2.1 (Or.inr (Or.inr ⟨h1, h2⟩)),
                fun h1 h2 => hs'.2.2.2.1 (Or.inr (Or.inl ⟨h1, h2⟩)),
                fun h1 h2 => hs'.2.2.2.2 (Or.inr (Or.inr ⟨h1, h2⟩)),
                fun h1 h2 => hs'.2.2.2.2 (Or.inr (Or.inl ⟨h1, h2⟩))⟩
            obtain ⟨x, y, hxy, hx_lt_y, hex, hey⟩ : ∃ x y : Fin 8,
                gjsDegSplitter3.adj x y = true ∧ x ≠ y ∧
                e.1 = h3CopyVert G pos vw k hk hk5 t x ∧ e.2 = h3CopyVert G pos vw k hk hk5 t y := by
              rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨a, b, hadj_ab, fun h => by subst h; simp [gjsDegSplitter3.irrefl] at hadj_ab, h1, h2⟩
              · exact ⟨b, a, gjsDegSplitter3.symm a b ▸ hadj_ab,
                  fun h => by subst h; simp [gjsDegSplitter3.irrefl] at hadj_ab, h1, h2⟩
            have hsd := hseg_det x y hxy
            let tri_t := h3CopyTri G pos vw k t.val
            let Zpt : RatPoint := ⟨(1 - s) * (h3AffinePos tri_t.1 tri_t.2.1 tri_t.2.2 x).x +
                s * (h3AffinePos tri_t.1 tri_t.2.1 tri_t.2.2 y).x,
              (1 - s) * (h3AffinePos tri_t.1 tri_t.2.1 tri_t.2.2 x).y +
                s * (h3AffinePos tri_t.1 tri_t.2.1 tri_t.2.2 y).y⟩
            have hzq : ratVec (gpToRat (pos vw)) (h3AffinePos (h3CopyTri G pos vw k tw.val).1
                  (h3CopyTri G pos vw k tw.val).2.1 (h3CopyTri G pos vw k tw.val).2.2 iw) =
                ratVec (gpToRat (pos vw)) Zpt := by
              rw [← reducePosR_h3CopyVert G pos vw h5 tw iw, hw_pt, hex, hey,
                reducePosR_h3CopyVert G pos vw h5 t x, reducePosR_h3CopyVert G pos vw h5 t y]
            rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne htw) with hlt | hgt
            · have hstr : tw.val + 1 < t.val ∨
                  0 < ratDet (ratVec (gpToRat (pos vw)) (h3AffinePos (h3CopyTri G pos vw k tw.val).1
                      (h3CopyTri G pos vw k tw.val).2.1 (h3CopyTri G pos vw k tw.val).2.2 iw))
                    (wedgeR G pos vw k tw.val) ∨
                  0 < ratDet (wedgeL G pos vw t.val) (ratVec (gpToRat (pos vw)) Zpt) := by
                by_cases hgap : tw.val + 1 < t.val
                · exact Or.inl hgap
                · by_cases hiw2 : iw ≠ 2
                  · exact Or.inr (Or.inl (hdw_det.2.2.2.2 hiw2))
                  · have hiw_eq : iw = 2 := by by_contra h; exact hiw2 h
                    subst hiw_eq
                    have ht2_eq_val : t.val = tw.val + 1 := Nat.le_antisymm (Nat.not_lt.mp hgap) hlt
                    have htw1 : tw.val + 1 < (vSlots G pos vw).length - 2 := by rw [← ht2_eq_val]; exact t.isLt
                    have ht_eq : t = ⟨tw.val + 1, htw1⟩ := Fin.ext ht2_eq_val
                    have hw_ex : h3CopyVert G pos vw k hk hk5 tw 2 =
                        h3CopyVert G pos vw k hk hk5 t 0 := by
                      rw [ht_eq]; exact h3CopyVert_consec_shared G pos vw h5 tw.val htw1
                    by_cases hx0 : x = 0
                    · subst hx0
                      by_cases hs0' : s = 0
                      · subst hs0'; exact False.elim (hw1 (by rw [hex, hw_ex]))
                      · exact Or.inr (Or.inr (hsd.2.2.2.2.1 (lt_of_le_of_ne hs0 (Ne.symm hs0')) hx_lt_y.symm))
                    · by_cases hy0 : y = 0
                      · subst hy0
                        by_cases hs1' : s = 1
                        · subst hs1'; exact False.elim (hw2 (by rw [hey, hw_ex]))
                        · exact Or.inr (Or.inr (hsd.2.2.2.1 (lt_of_le_of_ne hs1 hs1') hx0))
                      · exact Or.inr (Or.inr ((h3Seg_wedge_dets G pos hval hzero vw h5 t x y hxy s hs0 hs1).2.2.2.1
                          (Or.inl ⟨hx0, hy0⟩)))
              obtain ⟨_, _, hccw⟩ := wedge_ccw_strict_of_lt G pos hval hzero vw h5 tw t hlt
                ⟨hdw_det.1, hdw_det.2.1, hdw_det.2.2.1⟩ ⟨hsd.1, hsd.2.1, hsd.2.2.1⟩ hstr
              change ccwLtRat (ratVec (gpToRat (pos vw)) _) (ratVec (gpToRat (pos vw)) Zpt) = true at hccw
              rw [hzq, ccwLtRat_self_false] at hccw; cases hccw
            · have hstr : t.val + 1 < tw.val ∨
                  0 < ratDet (ratVec (gpToRat (pos vw)) Zpt) (wedgeR G pos vw k t.val) ∨
                  0 < ratDet (wedgeL G pos vw tw.val)
                    (ratVec (gpToRat (pos vw)) (h3AffinePos (h3CopyTri G pos vw k tw.val).1
                      (h3CopyTri G pos vw k tw.val).2.1 (h3CopyTri G pos vw k tw.val).2.2 iw)) := by
                by_cases hgap : t.val + 1 < tw.val
                · exact Or.inl hgap
                · by_cases hiw0 : iw ≠ 0
                  · exact Or.inr (Or.inr (hdw_det.2.2.2.1 hiw0))
                  · have hiw_eq : iw = 0 := by by_contra h; exact hiw0 h
                    subst hiw_eq
                    have htw_eq_val : tw.val = t.val + 1 := Nat.le_antisymm (Nat.not_lt.mp hgap) hgt
                    have ht1 : t.val + 1 < (vSlots G pos vw).length - 2 := by rw [← htw_eq_val]; exact tw.isLt
                    have htw_eq : tw = ⟨t.val + 1, ht1⟩ := Fin.ext htw_eq_val
                    have hw_ex : h3CopyVert G pos vw k hk hk5 tw 0 =
                        h3CopyVert G pos vw k hk hk5 t 2 := by
                      rw [htw_eq]; exact (h3CopyVert_consec_shared G pos vw h5 t.val ht1).symm
                    by_cases hx2 : x = 2
                    · subst hx2
                      by_cases hs0' : s = 0
                      · subst hs0'; exact False.elim (hw1 (by rw [hex, hw_ex]))
                      · exact Or.inr (Or.inl (hsd.2.2.2.2.2.2 (lt_of_le_of_ne hs0 (Ne.symm hs0')) hx_lt_y.symm))
                    · by_cases hy2 : y = 2
                      · subst hy2
                        by_cases hs1' : s = 1
                        · subst hs1'; exact False.elim (hw2 (by rw [hey, hw_ex]))
                        · exact Or.inr (Or.inl (hsd.2.2.2.2.2.1 (lt_of_le_of_ne hs1 hs1') hx2))
                      · exact Or.inr (Or.inl ((h3Seg_wedge_dets G pos hval hzero vw h5 t x y hxy s hs0 hs1).2.2.2.2
                          (Or.inl ⟨hx2, hy2⟩)))
              obtain ⟨_, _, hccw⟩ := wedge_ccw_strict_of_lt G pos hval hzero vw h5 t tw hgt
                ⟨hsd.1, hsd.2.1, hsd.2.2.1⟩ ⟨hdw_det.1, hdw_det.2.1, hdw_det.2.2.1⟩ hstr
              change ccwLtRat (ratVec (gpToRat (pos vw)) Zpt) (ratVec (gpToRat (pos vw)) _) = true at hccw
              rw [← hzq, ccwLtRat_self_false] at hccw; cases hccw
      · have h1 := ratL1_distinct_vertices pos hval.1 hveq
        have htri := ratL1_sub_tri' (gpToRat (pos vw)) (gpToRat (pos v)) (reducePosR G pos w)
        linarith [hR.2.2.2.1]
    · have check_orig_dir : ∀ (a' b' : Fin n), G.adj a' b' = true →
          e.1 = reduceDegEndPt G pos a' b' → e.2 = reduceDegEndPt G pos b' a' → False := by
        intro u₁ u₂ hadj he1 he2
        have hp1 := reducePosR_endPt_param G pos hval hadj
        have hp2 := reducePosR_endPt_param G pos hval (G.symm u₁ u₂ ▸ hadj)
        obtain ⟨hLpos, _, s₁, hs1b, hs1_5, hs1_no, hp1_eq⟩ := hp1
        obtain ⟨_, _, s₂, hs2b, hs2_5, hs2_no, hp2_eq⟩ := hp2
        set lam : Rat := (1 - s) * s₁ + s * (1 - s₂)
        have hlam_ge : s₁ ≤ lam := by dsimp only [lam]; nlinarith [hs1b.2, hs2b.2]
        have hlam_le : lam ≤ 1 - s₂ := by dsimp only [lam]; nlinarith [hs1b.2, hs2b.2]
        have hlam_0 : 0 ≤ lam := le_trans hs1b.1 hlam_ge
        have hlam_1 : lam ≤ 1 := le_trans hlam_le (by linarith [hs2b.1])
        have hq_lam : reducePosR G pos w =
            ⟨(1 - lam) * (gpToRat (pos u₁)).x + lam * (gpToRat (pos u₂)).x,
             (1 - lam) * (gpToRat (pos u₁)).y + lam * (gpToRat (pos u₂)).y⟩ := by
          rw [hw_pt, he1, he2, hp1_eq, hp2_eq]; congr 1 <;> dsimp only [lam] <;> ring
        by_cases hwu1 : vw = u₁
        · subst hwu1
          have hs1_eq_or : lam = s₁ → s = 0 := fun h => by
            have hgap : 0 < 1 - s₂ - s₁ := by linarith [hs1b.2, hs2b.2]
            have hmul : s * (1 - s₂ - s₁) = 0 := by dsimp only [lam] at h; linarith
            exact (mul_eq_zero.mp hmul).resolve_right (ne_of_gt hgap)
          have hdist_lam : ratL1 (ratVec (gpToRat (pos vw)) (reducePosR G pos w)) =
              lam * (l1NormGP (vecGP (pos vw) (pos u₂)) : Rat) := by
            rw [hq_lam]
            have hv_eq : ratVec (gpToRat (pos vw))
                ⟨(1 - lam) * (gpToRat (pos vw)).x + lam * (gpToRat (pos u₂)).x,
                 (1 - lam) * (gpToRat (pos vw)).y + lam * (gpToRat (pos u₂)).y⟩ =
                ⟨lam * (ratVec (gpToRat (pos vw)) (gpToRat (pos u₂))).x,
                 lam * (ratVec (gpToRat (pos vw)) (gpToRat (pos u₂))).y⟩ := by
              unfold ratVec; congr 1 <;> ring
            rw [hv_eq, ratL1_smul, abs_of_nonneg hlam_0, ratL1_gpVec_eq]
          by_cases h5 : 5 ≤ deg G vw
          · obtain ⟨hs1_val, _⟩ := hs1_5 h5
            have hl1 : lam * (l1NormGP (vecGP (pos vw) (pos u₂)) : Rat) ≤ reduceRadR pos := by
              rw [← hdist_lam]; exact hdw
            have hs1_le : lam ≤ s₁ := by
              rw [hs1_val]; exact (le_div_iff₀ hLpos).mpr hl1
            have hlam_eq : lam = s₁ := le_antisymm hs1_le hlam_ge
            have hs_z : s = 0 := hs1_eq_or hlam_eq
            rw [hs_z] at hw_pt
            have heq_w1 : reducePosR G pos w = reducePosR G pos e.1 := by
              rw [hw_pt]; simp
            exact hw1 (by by_contra hne; exact hinj w e.1 hne heq_w1)
          · rcases how with ⟨_, _, hpw_o⟩ | ⟨h5', _, _, _⟩
            · rw [hpw_o] at hdist_lam
              have hz : ratL1 (ratVec (gpToRat (pos vw)) (gpToRat (pos vw))) = 0 := by
                unfold ratL1 ratVec; simp
              rw [hz] at hdist_lam
              have hlam_z : lam = 0 := (mul_eq_zero.mp hdist_lam.symm).resolve_right (ne_of_gt hLpos)
              have hs_z : s = 0 := hs1_eq_or (hlam_z.trans (hs1_no h5).symm)
              rw [hs_z] at hw_pt
              exact hw1 (by by_contra hne; exact hinj w e.1 hne (by rw [hw_pt]; simp))
            · exact h5 h5'
        · by_cases hwu2 : vw = u₂
          · subst hwu2
            have hs2_eq_or : 1 - lam = s₂ → s = 1 := fun h => by
              have hgap : 0 < 1 - s₂ - s₁ := by linarith [hs1b.2, hs2b.2]
              have hmul : (1 - s) * (1 - s₂ - s₁) = 0 := by dsimp only [lam] at h; linarith
              linarith [(mul_eq_zero.mp hmul).resolve_right (ne_of_gt hgap)]
            have hdist_lam : ratL1 (ratVec (gpToRat (pos vw)) (reducePosR G pos w)) =
                (1 - lam) * (l1NormGP (vecGP (pos u₁) (pos vw)) : Rat) := by
              rw [hq_lam]
              have hv_eq : ratVec (gpToRat (pos vw))
                  ⟨(1 - lam) * (gpToRat (pos u₁)).x + lam * (gpToRat (pos vw)).x,
                   (1 - lam) * (gpToRat (pos u₁)).y + lam * (gpToRat (pos vw)).y⟩ =
                  ⟨(-(1 - lam)) * (ratVec (gpToRat (pos u₁)) (gpToRat (pos vw))).x,
                   (-(1 - lam)) * (ratVec (gpToRat (pos u₁)) (gpToRat (pos vw))).y⟩ := by
                unfold ratVec; congr 1 <;> ring
              rw [hv_eq, ratL1_smul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hlam_1), ratL1_gpVec_eq]
            have hL_sym : (l1NormGP (vecGP (pos u₁) (pos vw)) : Rat) =
                (l1NormGP (vecGP (pos vw) (pos u₁)) : Rat) := by
              rw [← ratL1_gpVec_eq, ← ratL1_gpVec_eq]; unfold ratL1 ratVec
              rw [abs_sub_comm (gpToRat (pos vw)).x _, abs_sub_comm (gpToRat (pos vw)).y _]
            by_cases h5 : 5 ≤ deg G vw
            · obtain ⟨hs2_val, _⟩ := hs2_5 h5
              have hl1 : (1 - lam) * (l1NormGP (vecGP (pos vw) (pos u₁)) : Rat) ≤ reduceRadR pos := by
                rw [← hL_sym, ← hdist_lam]; exact hdw
              have hs2_le : 1 - lam ≤ s₂ := by
                rw [hs2_val]; exact (le_div_iff₀ (by linarith [hL_sym ▸ hLpos])).mpr hl1
              have hlam_eq : 1 - lam = s₂ := le_antisymm hs2_le (by linarith)
              have hs_one : s = 1 := hs2_eq_or hlam_eq
              rw [hs_one] at hw_pt
              exact hw2 (by by_contra hne; exact hinj w e.2 hne (by rw [hw_pt]; simp))
            · rcases how with ⟨_, _, hpw_o⟩ | ⟨h5', _, _, _⟩
              · rw [hpw_o] at hdist_lam
                have hz : ratL1 (ratVec (gpToRat (pos vw)) (gpToRat (pos vw))) = 0 := by
                  unfold ratL1 ratVec; simp
                rw [hz] at hdist_lam
                have hlam_z : 1 - lam = 0 := (mul_eq_zero.mp hdist_lam.symm).resolve_right (ne_of_gt hLpos)
                have hs_one : s = 1 := hs2_eq_or (hlam_z.trans (hs2_no h5).symm)
                rw [hs_one] at hw_pt
                exact hw2 (by by_contra hne; exact hinj w e.2 hne (by rw [hw_pt]; simp))
              · exact h5 h5'
          · have hout := ratSeg_pt_outside_disk_of_not_onClosedSeg G pos hval hadj hwu1 hwu2 hlam_0 hlam_1
            dsimp only at hout; rw [← hq_lam] at hout; linarith
      rcases hdir_o with ⟨he1, he2⟩ | ⟨he1, he2⟩
      · exact check_orig_dir u₁ u₂ hadj he1 he2
      · exact check_orig_dir u₂ u₁ (G.symm u₁ u₂ ▸ hadj) he1 he2
  · obtain ⟨⟨v₁, ho1⟩, ⟨v₂, ho2⟩⟩ := redEdge_endpoints_owned G pos he
    have hb1 := (ownsRedVert_abs_lt G pos hval hzero ho1).1
    have hb2 := (ownsRedVert_abs_lt G pos hval hzero ho2).1
    have hq_abs : |(reducePosR G pos w).x| ≤ (1 - s) * |(reducePosR G pos e.1).x| +
        s * |(reducePosR G pos e.2).x| := by
      rw [hw_pt]; dsimp only
      have h1 := abs_add_le ((1 - s) * (reducePosR G pos e.1).x) (s * (reducePosR G pos e.2).x)
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs1), abs_of_nonneg hs0] at h1
      exact h1
    have hq_le : |(reducePosR G pos w).x| ≤ (maxAbsPos pos : Rat) + 1 := by nlinarith [hb1.le, hb2.le]
    rw [hpw_pad] at hq_le; dsimp only at hq_le
    have hle : (maxAbsPos pos : Rat) + 10 ≤ (maxAbsPos pos + 10 + w.val : Rat) := by
      exact_mod_cast (show maxAbsPos pos + 10 ≤ maxAbsPos pos + 10 + w.val by omega)
    rw [abs_of_nonneg (by have := maxAbsPos_ge_one (pos := pos); linarith)] at hq_le; linarith

private theorem ratEdgesIntersect_symm {n : Nat} (pos : Fin n → RatPoint)
    (e₁ e₂ : Fin n × Fin n) (he1 : e₁.1 ≠ e₁.2) (he2 : e₂.1 ≠ e₂.2) :
    ratEdgesIntersect pos e₁ e₂ = ratEdgesIntersect pos e₂ e₁ := by
  have hov : ∀ s a b : RatPoint, ratSegsOverlapAtShared s a b = ratSegsOverlapAtShared s b a :=
    fun s a b => by
      unfold ratSegsOverlapAtShared; apply Bool.eq_iff_iff.mpr
      have ho : ratOrient2 s a b = 0 ↔ ratOrient2 s b a = 0 := by
        rw [show ratOrient2 s a b = -ratOrient2 s b a from by unfold ratOrient2; ring]
        exact neg_eq_zero
      simp only [decide_eq_true_eq, ho,
        show (a.x - s.x) * (b.x - s.x) + (a.y - s.y) * (b.y - s.y) =
          (b.x - s.x) * (a.x - s.x) + (b.y - s.y) * (a.y - s.y) by ring]
  have hdj : ∀ p₁ q₁ p₂ q₂ : RatPoint,
      ratDisjointSegsIntersect p₁ q₁ p₂ q₂ = ratDisjointSegsIntersect p₂ q₂ p₁ q₁ := by
    intro p₁ q₁ p₂ q₂; unfold ratDisjointSegsIntersect
    have hbox :
        decide (min p₁.x q₁.x ≤ max p₂.x q₂.x ∧ min p₂.x q₂.x ≤ max p₁.x q₁.x ∧
          min p₁.y q₁.y ≤ max p₂.y q₂.y ∧ min p₂.y q₂.y ≤ max p₁.y q₁.y) =
        decide (min p₂.x q₂.x ≤ max p₁.x q₁.x ∧ min p₁.x q₁.x ≤ max p₂.x q₂.x ∧
          min p₂.y q₂.y ≤ max p₁.y q₁.y ∧ min p₁.y q₁.y ≤ max p₂.y q₂.y) := by
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; tauto
    dsimp only; rw [hbox]; split_ifs
    · rfl
    · apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, decide_eq_true_eq]
      constructor <;>
      · rintro ((((⟨h1, h2⟩ | ha) | hb) | hc) | hd)
        · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨h2, h1⟩)))
        · exact Or.inl (Or.inr ha)
        · exact Or.inr hb
        · exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
        · exact Or.inl (Or.inl (Or.inr hd))
  have hov_self : ∀ a b : RatPoint, ratSegsOverlapAtShared a b b = ratSegsOverlapAtShared b a a := fun a b => by
    unfold ratSegsOverlapAtShared ratOrient2; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    constructor <;> rintro ⟨_, h⟩ <;> refine ⟨by ring, by linarith⟩
  rcases e₁ with ⟨u₁, v₁⟩; rcases e₂ with ⟨u₂, v₂⟩
  unfold ratEdgesIntersect; by_cases h11 : u₁ = u₂
  · subst h11; simp [hov]
  · by_cases h12 : u₁ = v₂
    · subst h12
      by_cases h21 : v₁ = u₂
      · subst h21; simp [h11, Ne.symm h11, hov_self]
      · simp [h11, Ne.symm h11, Ne.symm h21, hov]
    · by_cases h21 : v₁ = u₂
      · subst h21; simp [h11, h12, Ne.symm h11, hov]
      · by_cases h22 : v₁ = v₂
        · subst h22; simp [h11, h12, h21, he2, Ne.symm h11, Ne.symm h12, hov]
        · simp [h11, h12, h21, h22, Ne.symm h11, Ne.symm h12, Ne.symm h21, Ne.symm h22, hdj]

private theorem hub_ratDet_overlap_false (O M A B R : RatPoint) (ρ : Rat) (_hρ : 0 < ρ)
    (hM : M = ⟨O.x + ρ * R.x, O.y + ρ * R.y⟩)
    (hA : 0 < ratDet (ratVec O A) R) (hB : 0 < ratDet R (ratVec O B)) :
    ratSegsOverlapAtShared M A B = false := by
  by_contra h
  have ht := Bool.eq_true_of_not_eq_false h
  obtain ⟨lam, hlam, hx, hy⟩ := ratSegsOverlapAtShared_pos_scale M A B ht
  have h1 : A.x - O.x - ρ * R.x = lam * (B.x - O.x - ρ * R.x) := by
    rw [hM] at hx; dsimp only at hx; linarith
  have h2 : A.y - O.y - ρ * R.y = lam * (B.y - O.y - ρ * R.y) := by
    rw [hM] at hy; dsimp only at hy; linarith
  have hdet_eq : ratDet (ratVec O A) R = -lam * ratDet R (ratVec O B) := by
    unfold ratDet ratVec
    calc (A.x - O.x) * R.y - (A.y - O.y) * R.x
        = (A.x - O.x - ρ * R.x) * R.y - (A.y - O.y - ρ * R.y) * R.x := by ring
      _ = lam * ((B.x - O.x - ρ * R.x) * R.y - (B.y - O.y - ρ * R.y) * R.x) := by
          rw [h1, h2]; ring
      _ = -lam * (R.x * (B.y - O.y) - R.y * (B.x - O.x)) := by ring
  nlinarith

private theorem h3Edge_b_ge3 :
    ∀ e ∈ gjsDegSplitter3Edges, 3 ≤ e.2.val := by
  decide

private theorem h3_endpoints_lt_or_port {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (hval : ValidDrawing G pos) (hzero : crossingCount G pos = 0) (v : Fin n) (h5 : 5 ≤ deg G v)
    (t : Fin ((vSlots G pos v).length - 2)) (a b : Fin 8) (hab : gjsDegSplitter3.adj a b = true)
    (hlt : a.val < b.val) :
    let k := (vSlots G pos v).length
    let hk := vSlots_length_le G pos v
    let hk5 := vSlots_length_ge_5 G pos v h5
    let va := h3CopyVert G pos v k hk hk5 t a
    let vb := h3CopyVert G pos v k hk hk5 t b
    ratL1 (ratVec (gpToRat (pos v)) (reducePosR G pos va)) ≤ reduceRadR pos ∧
      ratL1 (ratVec (gpToRat (pos v)) (reducePosR G pos vb)) < reduceRadR pos := by
  intro k hk hk5 va vb
  have ha := (h3CopyVert_isPort_or_lt G pos hval hzero v h5 t a).1
  have hb3 : 3 ≤ b.val := by
    have hmem : (a, b) ∈ gjsDegSplitter3Edges := by
      rcases (graphFromEdges_adj_true _ a b).mp hab with ⟨_, e, he, hdir⟩
      rcases List.mem_map.mp he with ⟨q, hq, rfl⟩
      have hq_lt := of_decide_eq_true (List.all_eq_true.mp (by decide :
        gjsDegSplitter3Edges.all (fun x => decide (x.1.val < x.2.val)) = true) q hq)
      rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases q with ⟨q1, q2⟩; rcases a with ⟨a1, ha1⟩; rcases b with ⟨b1, hb1⟩
        dsimp only at h1 h2; subst h1 h2; exact hq
      · omega
    exact h3Edge_b_ge3 (a, b) hmem
  have hb_lt : ratL1 (ratVec (gpToRat (pos v)) (reducePosR G pos vb)) < reduceRadR pos := by
    dsimp only [vb]; rw [reducePosR_h3CopyVert G pos v h5 t b]
    exact h3AffinePos_dist_lt G pos hval hzero v h5 t b hb3
  exact ⟨ha, hb_lt⟩

private theorem hub_pos_eq_wedgeR {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (v : Fin n) (h5 : 5 ≤ deg G v) (t : Fin ((vSlots G pos v).length - 2))
    (ht : t.val + 1 < (vSlots G pos v).length - 2) :
    let k := (vSlots G pos v).length
    let hk := vSlots_length_le G pos v
    let hk5 := vSlots_length_ge_5 G pos v h5
    reducePosR G pos (h3CopyVert G pos v k hk hk5 t 2) =
      ⟨(gpToRat (pos v)).x + reduceHubR pos * (wedgeR G pos v k t.val).x,
       (gpToRat (pos v)).y + reduceHubR pos * (wedgeR G pos v k t.val).y⟩ := by
  intro k hk hk5
  rw [reducePosR_h3CopyVert G pos v h5 t 2, (h3AffinePos_ports _ _ _).2.2]
  have ht_k : t.val + 1 < k - 2 := ht
  have hc2 : t.val + 2 < (vSlots G pos v).length := by dsimp only [k] at ht_k; omega
  have hc1 : t.val + 1 < (vSlots G pos v).length := by dsimp only [k] at ht_k; omega
  unfold h3CopyTri wedgeR
  by_cases ht0 : t.val = 0
  · have ht0k : 0 + 1 < k - 2 := by rw [← ht0]; exact ht_k
    have hc20 : 0 + 2 < (vSlots G pos v).length := by rw [← ht0]; exact hc2
    have hc10 : 0 + 1 < (vSlots G pos v).length := by rw [← ht0]; exact hc1
    simp only [ht0, ht0k, ↓reduceIte]; unfold hubPosR midSlotVec slotUnitL1
    simp only [hc20, hc10, ↓reduceDIte]
  · dsimp only [k]; simp only [ht0, ht, ↓reduceIte]; unfold hubPosR midSlotVec slotUnitL1
    simp only [hc2, hc1, ↓reduceDIte]

private theorem wedgeL_eq_wedgeR_next {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (v : Fin n) (k : Nat) (t : Nat) (ht : t + 1 < k - 2) :
    wedgeL G pos v (t + 1) = wedgeR G pos v k t := by
  unfold wedgeL wedgeR
  have h1 : t + 1 ≠ 0 := by omega
  simp only [h1, ht, ↓reduceIte, Nat.add_sub_cancel]

private theorem ratEdgesIntersect_cases {N : Nat} (pos : Fin N → RatPoint)
    {e₁ e₂ : Fin N × Fin N} (hi : ratEdgesIntersect pos e₁ e₂ = true) :
    (∃ s o₁ o₂ : Fin N,
      ((e₁ = (s, o₁) ∨ e₁ = (o₁, s)) ∧ (e₂ = (s, o₂) ∨ e₂ = (o₂, s))) ∧
      ratSegsOverlapAtShared (pos s) (pos o₁) (pos o₂) = true) ∨
    (e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 ∧
      ratDisjointSegsIntersect (pos e₁.1) (pos e₁.2) (pos e₂.1) (pos e₂.2) = true) := by
  unfold ratEdgesIntersect at hi
  split_ifs at hi with h11 h12 h21 h22
  · have h11' : e₁.1 = e₂.1 := by simpa using h11
    left; refine ⟨e₁.1, e₁.2, e₂.2, ⟨Or.inl (Prod.ext rfl rfl), Or.inl (Prod.ext h11'.symm rfl)⟩, hi⟩
  · have h12' : e₁.1 = e₂.2 := by simpa using h12
    left; refine ⟨e₁.1, e₁.2, e₂.1, ⟨Or.inl (Prod.ext rfl rfl), Or.inr (Prod.ext rfl h12'.symm)⟩, hi⟩
  · have h21' : e₁.2 = e₂.1 := by simpa using h21
    left; refine ⟨e₁.2, e₁.1, e₂.2, ⟨Or.inr (Prod.ext rfl rfl), Or.inl (Prod.ext h21'.symm rfl)⟩, hi⟩
  · have h22' : e₁.2 = e₂.2 := by simpa using h22
    left; refine ⟨e₁.2, e₁.1, e₂.1, ⟨Or.inr (Prod.ext rfl rfl), Or.inr (Prod.ext rfl h22'.symm)⟩, hi⟩
  · right; refine ⟨by simpa using h11, by simpa using h12, by simpa using h21, by simpa using h22, hi⟩

private theorem ratOnClosedSeg_of_line (a b c : RatPoint) (hab : a ≠ b) (hor : ratOrient2 a b c = 0)
    (hbox : (a.x ≠ b.x ∧ min a.x b.x ≤ c.x ∧ c.x ≤ max a.x b.x) ∨
      (a.x = b.x ∧ min a.y b.y ≤ c.y ∧ c.y ≤ max a.y b.y)) :
    ratOnClosedSeg a b c = true := by
  unfold ratOnClosedSeg; rw [decide_eq_true_eq]
  rcases hbox with ⟨hdx, hx1, hx2⟩ | ⟨hdx, hy1, hy2⟩
  · have hor' : (b.x - a.x) * (c.y - a.y) = (b.y - a.y) * (c.x - a.x) := by
      unfold ratOrient2 at hor; linarith
    have hcy : min a.y b.y ≤ c.y ∧ c.y ≤ max a.y b.y := by
      rcases lt_or_gt_of_ne hdx with hlt | hgt
      · rw [min_eq_left hlt.le] at hx1; rw [max_eq_right hlt.le] at hx2
        have hb_x : 0 < b.x - a.x := by linarith
        rcases le_total a.y b.y with hy | hy
        · rw [min_eq_left hy, max_eq_right hy]; exact ⟨by nlinarith, by nlinarith⟩
        · rw [min_eq_right hy, max_eq_left hy]; exact ⟨by nlinarith, by nlinarith⟩
      · rw [min_eq_right hgt.le] at hx1; rw [max_eq_left hgt.le] at hx2
        have ha_x : 0 < a.x - b.x := by linarith
        rcases le_total a.y b.y with hy | hy
        · rw [min_eq_left hy, max_eq_right hy]; exact ⟨by nlinarith, by nlinarith⟩
        · rw [min_eq_right hy, max_eq_left hy]; exact ⟨by nlinarith, by nlinarith⟩
    exact ⟨hor, hx1, hx2, hcy.1, hcy.2⟩
  · have hdy : a.y ≠ b.y := fun h => hab (by cases a; cases b; simp_all)
    have hcx : c.x = a.x := by
      unfold ratOrient2 at hor; rw [hdx, sub_self, zero_mul, zero_sub] at hor
      have : (b.y - a.y) * (c.x - b.x) = 0 := by linarith
      have hcb : c.x = b.x := by linarith [(mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hdy.symm)]
      exact hcb.trans hdx.symm
    have ha_x : a.x = b.x := hdx
    rw [hcx, ha_x, min_self, max_self]; exact ⟨hor, le_refl _, le_refl _, hy1, hy2⟩

private theorem ratCollinear_segs_overlap (a b c d : RatPoint) (hab : a ≠ b) (hcd : c ≠ d)
    (ho1 : ratOrient2 a b c = 0) (ho2 : ratOrient2 a b d = 0)
    (hx12 : min a.x b.x ≤ max c.x d.x) (hx21 : min c.x d.x ≤ max a.x b.x)
    (hy12 : min a.y b.y ≤ max c.y d.y) (hy21 : min c.y d.y ≤ max a.y b.y) :
    ratOnClosedSeg a b c = true ∨ ratOnClosedSeg a b d = true ∨ ratOnClosedSeg c d a = true := by
  have hcol_cd : ratOrient2 c d a = 0 := by
    have hid1 : (b.x - a.x) * ratOrient2 c d a =
        (a.x - d.x) * ratOrient2 a b c - (a.x - c.x) * ratOrient2 a b d := by
      unfold ratOrient2; ring
    have hid2 : (b.y - a.y) * ratOrient2 c d a =
        (a.y - d.y) * ratOrient2 a b c - (a.y - c.y) * ratOrient2 a b d := by
      unfold ratOrient2; ring
    rw [ho1, ho2, mul_zero, mul_zero, sub_self] at hid1 hid2
    by_cases hdx : b.x - a.x = 0
    · have hdy : b.y - a.y ≠ 0 := fun h => hab (by cases a; cases b; simp_all [sub_eq_zero])
      exact (mul_eq_zero.mp hid2).resolve_left hdy
    · exact (mul_eq_zero.mp hid1).resolve_left hdx
  have hinterval : ∀ u v w z : Rat,
      min u v ≤ max w z → min w z ≤ max u v →
      ¬(min u v ≤ w ∧ w ≤ max u v) → ¬(min u v ≤ z ∧ z ≤ max u v) →
      w ≠ z ∧ min w z ≤ u ∧ u ≤ max w z := by
    intro u v w z h12 h21 hw hz
    have hneq : w ≠ z := fun he => by
      subst he; simp only [min_self, max_self] at h12 h21 hz
      exact hz ⟨h12, h21⟩
    have h1 : w < min u v ∨ max u v < w := by
      by_contra hc; exact hw ⟨by linarith [not_or.mp hc |>.1], by linarith [not_or.mp hc |>.2]⟩
    have h2 : z < min u v ∨ max u v < z := by
      by_contra hc; exact hz ⟨by linarith [not_or.mp hc |>.1], by linarith [not_or.mp hc |>.2]⟩
    rcases h1 with hw_lo | hw_hi <;> rcases h2 with hz_lo | hz_hi
    · exfalso; linarith [max_lt hw_lo hz_lo, min_le_left u v]
    · exact ⟨hneq, le_trans (min_le_left _ _) (le_trans hw_lo.le (min_le_left u v)),
        le_trans (le_max_left u v) (le_trans hz_hi.le (le_max_right _ _))⟩
    · exact ⟨hneq, le_trans (min_le_right _ _) (le_trans hz_lo.le (min_le_left u v)),
        le_trans (le_max_left u v) (le_trans hw_hi.le (le_max_left _ _))⟩
    · exfalso; linarith [lt_min hw_hi hz_hi, le_max_left u v]
  by_cases hdx2 : a.x = b.x
  · by_cases h1 : min a.y b.y ≤ c.y ∧ c.y ≤ max a.y b.y
    · exact Or.inl (ratOnClosedSeg_of_line a b c hab ho1 (Or.inr ⟨hdx2, h1⟩))
    · by_cases h2 : min a.y b.y ≤ d.y ∧ d.y ≤ max a.y b.y
      · exact Or.inr (Or.inl (ratOnClosedSeg_of_line a b d hab ho2 (Or.inr ⟨hdx2, h2⟩)))
      · have hdx1 : c.x = d.x := by
          have hdy2 : b.y - a.y ≠ 0 := fun h => hab (by cases a; cases b; simp_all [sub_eq_zero])
          unfold ratOrient2 at ho1 ho2; rw [hdx2] at ho1 ho2
          have hc' : c.x = b.x := by
            linarith [(mul_eq_zero.mp (by linarith : (b.y - a.y) * (c.x - b.x) = 0)).resolve_left hdy2]
          have hd' : d.x = b.x := by
            linarith [(mul_eq_zero.mp (by linarith : (b.y - a.y) * (d.x - b.x) = 0)).resolve_left hdy2]
          linarith
        exact Or.inr (Or.inr (ratOnClosedSeg_of_line c d a hcd hcol_cd
          (Or.inr ⟨hdx1, (hinterval a.y b.y c.y d.y hy12 hy21 h1 h2).2⟩)))
  · by_cases h1 : min a.x b.x ≤ c.x ∧ c.x ≤ max a.x b.x
    · exact Or.inl (ratOnClosedSeg_of_line a b c hab ho1 (Or.inl ⟨hdx2, h1⟩))
    · by_cases h2 : min a.x b.x ≤ d.x ∧ d.x ≤ max a.x b.x
      · exact Or.inr (Or.inl (ratOnClosedSeg_of_line a b d hab ho2 (Or.inl ⟨hdx2, h2⟩)))
      · exact Or.inr (Or.inr (ratOnClosedSeg_of_line c d a hcd hcol_cd
          (Or.inl (hinterval a.x b.x c.x d.x hx12 hx21 h1 h2))))

private theorem ratDisjointSegsIntersect_of_common (p₁ q₁ p₂ q₂ : RatPoint)
    (hp1q1 : p₁ ≠ q₁) (hp2q2 : p₂ ≠ q₂)
    {s₁ s₂ : Rat} (hs1_0 : 0 ≤ s₁) (hs1_1 : s₁ ≤ 1) (hs2_0 : 0 ≤ s₂) (hs2_1 : s₂ ≤ 1)
    (hx : (1 - s₁) * p₁.x + s₁ * q₁.x = (1 - s₂) * p₂.x + s₂ * q₂.x)
    (hy : (1 - s₁) * p₁.y + s₁ * q₁.y = (1 - s₂) * p₂.y + s₂ * q₂.y) :
    ratDisjointSegsIntersect p₁ q₁ p₂ q₂ = true := by
  have hbox_1 : ∀ (a b c d t u : Rat), 0 ≤ t → t ≤ 1 → 0 ≤ u → u ≤ 1 →
      (1 - t) * a + t * b = (1 - u) * c + u * d → min a b ≤ max c d := by
    intro a b c d t u ht0 ht1 hu0 hu1 heq
    have h1 : min a b ≤ (1 - t) * a + t * b := by
      rcases le_total a b with h | h <;> [rw [min_eq_left h]; rw [min_eq_right h]] <;> nlinarith
    have h2 : (1 - u) * c + u * d ≤ max c d := by
      rcases le_total c d with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;> nlinarith
    exact le_trans h1 (heq ▸ h2)
  have hb1 := hbox_1 _ _ _ _ s₁ s₂ hs1_0 hs1_1 hs2_0 hs2_1 hx
  have hb2 := hbox_1 _ _ _ _ s₂ s₁ hs2_0 hs2_1 hs1_0 hs1_1 hx.symm
  have hb3 := hbox_1 _ _ _ _ s₁ s₂ hs1_0 hs1_1 hs2_0 hs2_1 hy
  have hb4 := hbox_1 _ _ _ _ s₂ s₁ hs2_0 hs2_1 hs1_0 hs1_1 hy.symm
  have hon_param : ∀ (a b c : RatPoint) (u : Rat), a ≠ b → 0 ≤ u → u ≤ 1 →
      c.x = (1 - u) * a.x + u * b.x → c.y = (1 - u) * a.y + u * b.y →
      ratOnClosedSeg a b c = true := by
    intro a b c u hab hu0 hu1 hcx hcy
    have hor : ratOrient2 a b c = 0 := by unfold ratOrient2; rw [hcx, hcy]; ring
    apply ratOnClosedSeg_of_line a b c hab hor
    by_cases hdx : a.x = b.x
    · right; refine ⟨hdx, ?_, ?_⟩
      · rw [hcy]; rcases le_total a.y b.y with h | h <;>
          [rw [min_eq_left h]; rw [min_eq_right h]] <;> nlinarith
      · rw [hcy]; rcases le_total a.y b.y with h | h <;>
          [rw [max_eq_right h]; rw [max_eq_left h]] <;> nlinarith
    · left; refine ⟨hdx, ?_, ?_⟩
      · rw [hcx]; rcases le_total a.x b.x with h | h <;>
          [rw [min_eq_left h]; rw [min_eq_right h]] <;> nlinarith
      · rw [hcx]; rcases le_total a.x b.x with h | h <;>
          [rw [max_eq_right h]; rw [max_eq_left h]] <;> nlinarith
  unfold ratDisjointSegsIntersect; dsimp only
  simp only [hb1, hb2, hb3, hb4, and_self, decide_true, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, Bool.or_eq_true]
  by_cases hs1_z : s₁ = 0
  · subst hs1_z; left; left; left; right
    exact hon_param p₂ q₂ p₁ s₂ hp2q2 hs2_0 hs2_1 (by linarith) (by linarith)
  · by_cases hs1_o : s₁ = 1
    · subst hs1_o; left; left; right
      exact hon_param p₂ q₂ q₁ s₂ hp2q2 hs2_0 hs2_1 (by linarith) (by linarith)
    · by_cases hs2_z : s₂ = 0
      · subst hs2_z; left; right
        exact hon_param p₁ q₁ p₂ s₁ hp1q1 hs1_0 hs1_1 (by linarith) (by linarith)
      · by_cases hs2_o : s₂ = 1
        · subst hs2_o; right
          exact hon_param p₁ q₁ q₂ s₁ hp1q1 hs1_0 hs1_1 (by linarith) (by linarith)
        · have hs1p : 0 < s₁ ∧ s₁ < 1 :=
            ⟨lt_of_le_of_ne hs1_0 (Ne.symm hs1_z), lt_of_le_of_ne hs1_1 hs1_o⟩
          have hs2p : 0 < s₂ ∧ s₂ < 1 :=
            ⟨lt_of_le_of_ne hs2_0 (Ne.symm hs2_z), lt_of_le_of_ne hs2_1 hs2_o⟩
          let d₁ := ratOrient2 p₂ q₂ p₁; let d₂ := ratOrient2 p₂ q₂ q₁
          let d₃ := ratOrient2 p₁ q₁ p₂; let d₄ := ratOrient2 p₁ q₁ q₂
          have hsum12 : (1 - s₁) * d₁ + s₁ * d₂ = 0 := by
            unfold d₁ d₂ ratOrient2
            have h1 : (1 - s₁) * ((q₂.x - p₂.x) * (p₁.y - p₂.y) - (q₂.y - p₂.y) * (p₁.x - p₂.x)) +
                s₁ * ((q₂.x - p₂.x) * (q₁.y - p₂.y) - (q₂.y - p₂.y) * (q₁.x - p₂.x)) =
                (q₂.x - p₂.x) * (((1 - s₁) * p₁.y + s₁ * q₁.y) - p₂.y) -
                (q₂.y - p₂.y) * (((1 - s₁) * p₁.x + s₁ * q₁.x) - p₂.x) := by ring
            rw [h1, hx, hy]; ring
          have hsum34 : (1 - s₂) * d₃ + s₂ * d₄ = 0 := by
            unfold d₃ d₄ ratOrient2
            have h1 : (1 - s₂) * ((q₁.x - p₁.x) * (p₂.y - p₁.y) - (q₁.y - p₁.y) * (p₂.x - p₁.x)) +
                s₂ * ((q₁.x - p₁.x) * (q₂.y - p₁.y) - (q₁.y - p₁.y) * (q₂.x - p₁.x)) =
                (q₁.x - p₁.x) * (((1 - s₂) * p₂.y + s₂ * q₂.y) - p₁.y) -
                (q₁.y - p₁.y) * (((1 - s₂) * p₂.x + s₂ * q₂.x) - p₁.x) := by ring
            rw [h1, ← hx, ← hy]; ring
          by_cases hd10 : d₁ = 0
          · have hd20 : d₂ = 0 := by
              rw [hd10, mul_zero, zero_add] at hsum12
              exact (mul_eq_zero.mp hsum12).resolve_left (ne_of_gt hs1p.1)
            rcases ratCollinear_segs_overlap p₂ q₂ p₁ q₁ hp2q2 hp1q1 hd10 hd20 hb2 hb1 hb4 hb3 with
              h | h | h
            · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
            · exact Or.inl (Or.inl (Or.inr h))
            · exact Or.inl (Or.inr h)
          · by_cases hd30 : d₃ = 0
            · have hd40 : d₄ = 0 := by
                rw [hd30, mul_zero, zero_add] at hsum34
                exact (mul_eq_zero.mp hsum34).resolve_left (ne_of_gt hs2p.1)
              rcases ratCollinear_segs_overlap p₁ q₁ p₂ q₂ hp1q1 hp2q2 hd30 hd40 hb1 hb2 hb3 hb4 with h | h | h
              · exact Or.inl (Or.inr h)
              · exact Or.inr h
              · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
            · left; left; left; left; rw [decide_eq_true_eq]
              have hop12 : (d₁ > 0 ∧ d₂ < 0) ∨ (d₁ < 0 ∧ d₂ > 0) := by
                rcases lt_or_gt_of_ne hd10 with h | h
                · exact Or.inr ⟨h, by nlinarith⟩
                · exact Or.inl ⟨h, by nlinarith⟩
              have hop34 : (d₃ > 0 ∧ d₄ < 0) ∨ (d₃ < 0 ∧ d₄ > 0) := by
                rcases lt_or_gt_of_ne hd30 with h | h
                · exact Or.inr ⟨h, by nlinarith⟩
                · exact Or.inl ⟨h, by nlinarith⟩
              exact ⟨hop12, hop34⟩

private theorem ratDisjointSegsIntersect_gpToRat (p₁ q₁ p₂ q₂ : GridPoint) :
    ratDisjointSegsIntersect (gpToRat p₁) (gpToRat q₁) (gpToRat p₂) (gpToRat q₂) =
      disjointSegsIntersect p₁ q₁ p₂ q₂ := by
  have hgp_min : ∀ a b : Int, min (a : Rat) (b : Rat) = ((min a b : Int) : Rat) := fun a b => by
    rcases le_total a b with h | h
    · rw [min_eq_left h, min_eq_left (by exact_mod_cast h)]
    · rw [min_eq_right h, min_eq_right (by exact_mod_cast h)]
  have hgp_max : ∀ a b : Int, max (a : Rat) (b : Rat) = ((max a b : Int) : Rat) := fun a b => by
    rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right (by exact_mod_cast h)]
    · rw [max_eq_left h, max_eq_left (by exact_mod_cast h)]
  have hor_eq : ∀ a b c : GridPoint,
      ratOrient2 (gpToRat a) (gpToRat b) (gpToRat c) = ((orient2 a b c : Int) : Rat) := fun a b c => by
    unfold ratOrient2 orient2 gpToRat; push_cast; ring
  have hon_eq : ∀ a b c : GridPoint,
      ratOnClosedSeg (gpToRat a) (gpToRat b) (gpToRat c) = onClosedSeg a b c := fun a b c => by
    unfold ratOnClosedSeg onClosedSeg; rw [hor_eq]; apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, gpToRat, hgp_min, hgp_max]
    exact_mod_cast Iff.rfl
  unfold ratDisjointSegsIntersect disjointSegsIntersect
  have hbox_eq :
      decide (min (gpToRat p₁).x (gpToRat q₁).x ≤ max (gpToRat p₂).x (gpToRat q₂).x ∧
        min (gpToRat p₂).x (gpToRat q₂).x ≤ max (gpToRat p₁).x (gpToRat q₁).x ∧
        min (gpToRat p₁).y (gpToRat q₁).y ≤ max (gpToRat p₂).y (gpToRat q₂).y ∧
        min (gpToRat p₂).y (gpToRat q₂).y ≤ max (gpToRat p₁).y (gpToRat q₁).y) =
      decide (min p₁.x q₁.x ≤ max p₂.x q₂.x ∧ min p₂.x q₂.x ≤ max p₁.x q₁.x ∧
        min p₁.y q₁.y ≤ max p₂.y q₂.y ∧ min p₂.y q₂.y ≤ max p₁.y q₁.y) := by
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, gpToRat, hgp_min, hgp_max]
    exact_mod_cast Iff.rfl
  dsimp only; rw [hbox_eq]; split_ifs
  · rfl
  · simp only [hon_eq]; congr 1
    apply Bool.eq_iff_iff.mpr; simp only [hor_eq]
    exact_mod_cast Iff.rfl

private theorem disjointSegsIntersect_of_common_rat (p₁ q₁ p₂ q₂ : GridPoint)
    (hp1q1 : p₁ ≠ q₁) (hp2q2 : p₂ ≠ q₂)
    {s₁ s₂ : Rat} (hs1_0 : 0 ≤ s₁) (hs1_1 : s₁ ≤ 1) (hs2_0 : 0 ≤ s₂) (hs2_1 : s₂ ≤ 1)
    (hx : (1 - s₁) * (p₁.x : Rat) + s₁ * (q₁.x : Rat) = (1 - s₂) * (p₂.x : Rat) + s₂ * (q₂.x : Rat))
    (hy : (1 - s₁) * (p₁.y : Rat) + s₁ * (q₁.y : Rat) = (1 - s₂) * (p₂.y : Rat) + s₂ * (q₂.y : Rat)) :
    disjointSegsIntersect p₁ q₁ p₂ q₂ = true := by
  have hinj : ∀ a b : GridPoint, gpToRat a = gpToRat b → a = b := fun a b h => by
    cases a; cases b
    have hx' : (_ : Int) = _ := Int.cast_injective (congrArg RatPoint.x h)
    have hy' : (_ : Int) = _ := Int.cast_injective (congrArg RatPoint.y h)
    congr 1
  rw [← ratDisjointSegsIntersect_gpToRat]
  exact ratDisjointSegsIntersect_of_common (gpToRat p₁) (gpToRat q₁) (gpToRat p₂) (gpToRat q₂)
    (fun h => hp1q1 (hinj _ _ h)) (fun h => hp2q2 (hinj _ _ h))
    hs1_0 hs1_1 hs2_0 hs2_1 hx hy

private theorem mem_allUnorderedPairs_of_ne_local {α : Type} :
    ∀ (xs : List α) {a b : α}, a ∈ xs → b ∈ xs → a ≠ b →
      (a, b) ∈ allUnorderedPairs xs ∨ (b, a) ∈ allUnorderedPairs xs
  | [], _, _, ha, _, _ => by cases ha
  | x :: xs, a, b, ha, hb, hab => by
      unfold allUnorderedPairs; rw [List.mem_append, List.mem_append]
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · exact False.elim (hab rfl)
      · exact Or.inl (Or.inl (List.mem_map.mpr ⟨b, hb', rfl⟩))
      · exact Or.inr (Or.inl (List.mem_map.mpr ⟨a, ha', rfl⟩))
      · rcases mem_allUnorderedPairs_of_ne_local xs ha' hb' hab with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)

private theorem allUnorderedPairs_mem_ne {α : Type} :
    ∀ {xs : List α} {p : α × α}, xs.Nodup → p ∈ allUnorderedPairs xs →
      p.1 ∈ xs ∧ p.2 ∈ xs ∧ p.1 ≠ p.2
  | [], _, _, h => by cases h
  | x :: xs, p, hnd, h => by
      unfold allUnorderedPairs at h; rw [List.mem_append] at h
      have hnd' := List.nodup_cons.mp hnd
      rcases h with hm | hm
      · rcases List.mem_map.mp hm with ⟨y, hy, rfl⟩
        exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hy, fun heq => hnd'.1 ((show x = y from heq) ▸ hy)⟩
      · rcases allUnorderedPairs_mem_ne hnd'.2 hm with ⟨h1, h2, hne⟩
        exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, hne⟩

private theorem h3_pair_same_vertex_noCross {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (hval : ValidDrawing G pos) (hzero : crossingCount G pos = 0) (v : Fin n) (h5 : 5 ≤ deg G v)
    (t₁ t₂ : Fin ((vSlots G pos v).length - 2)) (a₁ b₁ a₂ b₂ : Fin 8)
    (hab1 : gjsDegSplitter3.adj a₁ b₁ = true) (hab2 : gjsDegSplitter3.adj a₂ b₂ = true)
    (hlt1 : a₁.val < b₁.val) (hlt2 : a₂.val < b₂.val)
    (e₁ e₂ : Fin (gjsReduceDegVerts G pos) × Fin (gjsReduceDegVerts G pos))
    (hne : e₁ ≠ e₂) (he1_lt : e₁.1.val < e₁.2.val) (he2_lt : e₂.1.val < e₂.2.val)
    (h1dir : let k := (vSlots G pos v).length; let hk := vSlots_length_le G pos v
      let hk5 := vSlots_length_ge_5 G pos v h5
      (e₁.1 = h3CopyVert G pos v k hk hk5 t₁ a₁ ∧ e₁.2 = h3CopyVert G pos v k hk hk5 t₁ b₁) ∨
      (e₁.1 = h3CopyVert G pos v k hk hk5 t₁ b₁ ∧ e₁.2 = h3CopyVert G pos v k hk hk5 t₁ a₁))
    (h2dir : let k := (vSlots G pos v).length; let hk := vSlots_length_le G pos v
      let hk5 := vSlots_length_ge_5 G pos v h5
      (e₂.1 = h3CopyVert G pos v k hk hk5 t₂ a₂ ∧ e₂.2 = h3CopyVert G pos v k hk hk5 t₂ b₂) ∨
      (e₂.1 = h3CopyVert G pos v k hk hk5 t₂ b₂ ∧ e₂.2 = h3CopyVert G pos v k hk hk5 t₂ a₂))
    (htle : t₁.val ≤ t₂.val) :
    ratEdgesIntersect (reducePosR G pos) e₁ e₂ = false := by
  let k := (vSlots G pos v).length
  let hk := vSlots_length_le G pos v; let hk5 := vSlots_length_ge_5 G pos v h5
  dsimp only at h1dir h2dir
  by_contra htrue
  have hi := Bool.eq_true_of_not_eq_false htrue
  rcases Nat.eq_or_lt_of_le htle with hteq | htlt
  · have ht_eq : t₁ = t₂ := Fin.ext hteq; subst ht_eq
    have hdet := h3CopyTri_orient_pos G pos hval hzero v h5 t₁.val t₁.isLt
    have hvnc := h3AffinePos_valid_and_noCross _ _ _ (ne_of_gt hdet)
    have h_ab_ne : (a₁, b₁) ≠ (a₂, b₂) := fun heq => by
      have ha : a₁ = a₂ := congrArg Prod.fst heq; have hb : b₁ = b₂ := congrArg Prod.snd heq
      subst ha hb
      rcases h1dir with ⟨h11, h12⟩ | ⟨h11, h12⟩ <;> rcases h2dir with ⟨h21, h22⟩ | ⟨h21, h22⟩
      · exact hne (Prod.ext (h11.trans h21.symm) (h12.trans h22.symm))
      · have := congrArg Fin.val (h11.trans h22.symm); have := congrArg Fin.val (h12.trans h21.symm); omega
      · have := congrArg Fin.val (h11.trans h22.symm); have := congrArg Fin.val (h12.trans h21.symm); omega
      · exact hne (Prod.ext (h11.trans h21.symm) (h12.trans h22.symm))
    have h_inv_h3 : ∀ {x y : Fin 8},
        h3CopyVert G pos v k hk hk5 t₁ x = h3CopyVert G pos v k hk hk5 t₁ y → x = y := by
      intro x y heq
      by_contra hne_xy
      have := hvnc.1.1 x y hne_xy
      have hpos := congrArg (reducePosR G pos) heq
      rw [reducePosR_h3CopyVert G pos v h5 t₁ x, reducePosR_h3CopyVert G pos v h5 t₁ y] at hpos
      exact this hpos
    have hnc := hvnc.2
    unfold ratCrossingCount at hnc; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at hnc
    have ha1_mem : (a₁, b₁) ∈ orderedEdges gjsDegSplitter3 := (mem_orderedEdges_iff _ a₁ b₁).mpr ⟨hlt1, hab1⟩
    have ha2_mem : (a₂, b₂) ∈ orderedEdges gjsDegSplitter3 := (mem_orderedEdges_iff _ a₂ b₂).mpr ⟨hlt2, hab2⟩
    have h0_ab : ratEdgesIntersect (h3AffinePos (h3CopyTri G pos v k t₁.val).1
        (h3CopyTri G pos v k t₁.val).2.1 (h3CopyTri G pos v k t₁.val).2.2) (a₁, b₁) (a₂, b₂) = false := by
      rcases mem_allUnorderedPairs_of_ne_local _ ha1_mem ha2_mem h_ab_ne with hm | hm
      · exact Bool.eq_false_iff.mpr (hnc ((a₁, b₁), (a₂, b₂)) hm)
      · have h1 := Bool.eq_false_iff.mpr (hnc ((a₂, b₂), (a₁, b₁)) hm)
        rwa [ratEdgesIntersect_symm _ (a₁, b₁) (a₂, b₂) (Fin.ne_of_lt hlt1) (Fin.ne_of_lt hlt2)]
    rcases ratEdgesIntersect_cases (reducePosR G pos) hi with ⟨s, o₁, o₂, ⟨hs1, hs2⟩, hov⟩ |
        ⟨h11, h12, h21, h22, hdj⟩
    · obtain ⟨is, io1, io2, his1, his2, hse⟩ : ∃ is io1 io2 : Fin 8,
          ((a₁ = is ∧ b₁ = io1) ∨ (a₁ = io1 ∧ b₁ = is)) ∧
          ((a₂ = is ∧ b₂ = io2) ∨ (a₂ = io2 ∧ b₂ = is)) ∧
          ratSegsOverlapAtShared (h3AffinePos (h3CopyTri G pos v k t₁.val).1
              (h3CopyTri G pos v k t₁.val).2.1 (h3CopyTri G pos v k t₁.val).2.2 is)
            (h3AffinePos (h3CopyTri G pos v k t₁.val).1
              (h3CopyTri G pos v k t₁.val).2.1 (h3CopyTri G pos v k t₁.val).2.2 io1)
            (h3AffinePos (h3CopyTri G pos v k t₁.val).1
              (h3CopyTri G pos v k t₁.val).2.1 (h3CopyTri G pos v k t₁.val).2.2 io2) = true := by
        have hg1 : ∃ x y : Fin 8, (x = a₁ ∧ y = b₁ ∨ x = b₁ ∧ y = a₁) ∧
            s = h3CopyVert G pos v k hk hk5 t₁ x ∧ o₁ = h3CopyVert G pos v k hk hk5 t₁ y := by
          rcases h1dir with ⟨he1a, he1b⟩ | ⟨he1a, he1b⟩ <;> rcases hs1 with hs | hs
          · exact ⟨a₁, b₁, Or.inl ⟨rfl, rfl⟩, (congrArg Prod.fst hs).symm.trans he1a,
              (congrArg Prod.snd hs).symm.trans he1b⟩
          · exact ⟨b₁, a₁, Or.inr ⟨rfl, rfl⟩, (congrArg Prod.snd hs).symm.trans he1b,
              (congrArg Prod.fst hs).symm.trans he1a⟩
          · exact ⟨b₁, a₁, Or.inr ⟨rfl, rfl⟩, (congrArg Prod.fst hs).symm.trans he1a,
              (congrArg Prod.snd hs).symm.trans he1b⟩
          · exact ⟨a₁, b₁, Or.inl ⟨rfl, rfl⟩, (congrArg Prod.snd hs).symm.trans he1b,
              (congrArg Prod.fst hs).symm.trans he1a⟩
        have hg2 : ∃ x y : Fin 8, (x = a₂ ∧ y = b₂ ∨ x = b₂ ∧ y = a₂) ∧
            s = h3CopyVert G pos v k hk hk5 t₁ x ∧ o₂ = h3CopyVert G pos v k hk hk5 t₁ y := by
          rcases h2dir with ⟨he2a, he2b⟩ | ⟨he2a, he2b⟩ <;> rcases hs2 with hs | hs
          · exact ⟨a₂, b₂, Or.inl ⟨rfl, rfl⟩, (congrArg Prod.fst hs).symm.trans he2a,
              (congrArg Prod.snd hs).symm.trans he2b⟩
          · exact ⟨b₂, a₂, Or.inr ⟨rfl, rfl⟩, (congrArg Prod.snd hs).symm.trans he2b,
              (congrArg Prod.fst hs).symm.trans he2a⟩
          · exact ⟨b₂, a₂, Or.inr ⟨rfl, rfl⟩, (congrArg Prod.fst hs).symm.trans he2a,
              (congrArg Prod.snd hs).symm.trans he2b⟩
          · exact ⟨a₂, b₂, Or.inl ⟨rfl, rfl⟩, (congrArg Prod.snd hs).symm.trans he2b,
              (congrArg Prod.fst hs).symm.trans he2a⟩
        rcases hg1 with ⟨x1, y1, hxy1, hsx1, hoy1⟩
        rcases hg2 with ⟨x2, y2, hxy2, hsx2, hoy2⟩
        have hxeq : x1 = x2 := h_inv_h3 (hsx1.symm.trans hsx2)
        subst hxeq
        rw [hsx1, hoy1, hoy2, reducePosR_h3CopyVert G pos v h5 t₁ x1, reducePosR_h3CopyVert G pos v h5 t₁ y1,
          reducePosR_h3CopyVert G pos v h5 t₁ y2] at hov
        exact ⟨x1, y1, y2, hxy1.elim (fun h => Or.inl ⟨h.1.symm, h.2.symm⟩) (fun h => Or.inr ⟨h.2.symm, h.1.symm⟩),
          hxy2.elim (fun h => Or.inl ⟨h.1.symm, h.2.symm⟩) (fun h => Or.inr ⟨h.2.symm, h.1.symm⟩), hov⟩
      unfold ratEdgesIntersect at h0_ab
      rcases his1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases his2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · have his_eq : a₁ = a₂ := h1a.trans h2a.symm
        rw [← h1a, ← h1b, ← h2b, his_eq] at hse
        simp only [beq_iff_eq, his_eq, ↓reduceIte] at h0_ab
        rw [h0_ab] at hse; cases hse
      · have h_ab : a₁ = b₂ := h1a.trans h2b.symm
        have hne_aa : a₁ ≠ a₂ := fun h => by have : a₂.val < b₂.val := hlt2; omega
        rw [← h1a, ← h1b, ← h2a, h_ab] at hse
        simp only [beq_iff_eq, hne_aa, ↓reduceIte] at h0_ab
        simp only [h_ab, ↓reduceIte] at h0_ab
        rw [h0_ab] at hse; cases hse
      · have h_ba : b₁ = a₂ := h1b.trans h2a.symm
        have hne_aa : a₁ ≠ a₂ := Fin.ne_of_lt (by omega)
        have hne_ab : a₁ ≠ b₂ := Fin.ne_of_lt (by omega)
        rw [← h1b, ← h1a, ← h2b, h_ba] at hse
        simp only [beq_iff_eq, hne_aa, hne_ab, ↓reduceIte] at h0_ab
        simp only [h_ba, ↓reduceIte] at h0_ab
        rw [h0_ab] at hse; cases hse
      · have h_bb : b₁ = b₂ := h1b.trans h2b.symm
        have hne_aa : a₁ ≠ a₂ := fun h => h_ab_ne (Prod.ext h h_bb)
        have hne_ab : a₁ ≠ b₂ := Fin.ne_of_lt (by omega)
        have hne_ba : b₁ ≠ a₂ := fun h => by have : a₂.val < b₂.val := hlt2; omega
        rw [← h1b, ← h1a, ← h2a, h_bb] at hse
        simp only [beq_iff_eq, hne_aa, hne_ab, hne_ba, ↓reduceIte] at h0_ab
        simp only [h_bb, ↓reduceIte] at h0_ab
        rw [h0_ab] at hse; cases hse
    · have hd_ab : a₁ ≠ a₂ ∧ a₁ ≠ b₂ ∧ b₁ ≠ a₂ ∧ b₁ ≠ b₂ := by
        rcases h1dir with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h2dir with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;>
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
          first | exact h11 (ha.trans (congrArg _ h |>.trans hc.symm))
                | exact h12 (ha.trans (congrArg _ h |>.trans hd.symm))
                | exact h21 (hb.trans (congrArg _ h |>.trans hc.symm))
                | exact h22 (hb.trans (congrArg _ h |>.trans hd.symm))
      unfold ratEdgesIntersect at h0_ab
      simp only [beq_iff_eq, hd_ab.1, hd_ab.2.1, hd_ab.2.2.1, hd_ab.2.2.2, ↓reduceIte] at h0_ab
      obtain ⟨s₁, s₂, hs1_0, hs1_1, hs2_0, hs2_1, hqx, hqy⟩ := ratDisjointSegsIntersect_exists_common _ _ _ _ hdj
      let tri := h3CopyTri G pos v k t₁.val
      obtain ⟨u1, hu1_0, hu1_1, hx1, hy1⟩ : ∃ u₁, 0 ≤ u₁ ∧ u₁ ≤ 1 ∧
          (1 - u₁) * (h3AffinePos tri.1 tri.2.1 tri.2.2 a₁).x + u₁ * (h3AffinePos tri.1 tri.2.1 tri.2.2 b₁).x =
            (1 - s₁) * (reducePosR G pos e₁.1).x + s₁ * (reducePosR G pos e₁.2).x ∧
          (1 - u₁) * (h3AffinePos tri.1 tri.2.1 tri.2.2 a₁).y + u₁ * (h3AffinePos tri.1 tri.2.1 tri.2.2 b₁).y =
            (1 - s₁) * (reducePosR G pos e₁.1).y + s₁ * (reducePosR G pos e₁.2).y := by
        rcases h1dir with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [ha, hb, reducePosR_h3CopyVert G pos v h5 t₁ a₁, reducePosR_h3CopyVert G pos v h5 t₁ b₁]
          exact ⟨s₁, hs1_0, hs1_1, rfl, rfl⟩
        · rw [ha, hb, reducePosR_h3CopyVert G pos v h5 t₁ b₁, reducePosR_h3CopyVert G pos v h5 t₁ a₁]
          exact ⟨1 - s₁, by linarith, by linarith, by ring, by ring⟩
      obtain ⟨u2, hu2_0, hu2_1, hx2, hy2⟩ : ∃ u₂, 0 ≤ u₂ ∧ u₂ ≤ 1 ∧
          (1 - u₂) * (h3AffinePos tri.1 tri.2.1 tri.2.2 a₂).x + u₂ * (h3AffinePos tri.1 tri.2.1 tri.2.2 b₂).x =
            (1 - s₂) * (reducePosR G pos e₂.1).x + s₂ * (reducePosR G pos e₂.2).x ∧
          (1 - u₂) * (h3AffinePos tri.1 tri.2.1 tri.2.2 a₂).y + u₂ * (h3AffinePos tri.1 tri.2.1 tri.2.2 b₂).y =
            (1 - s₂) * (reducePosR G pos e₂.1).y + s₂ * (reducePosR G pos e₂.2).y := by
        rcases h2dir with ⟨hc, hd⟩ | ⟨hc, hd⟩
        · rw [hc, hd, reducePosR_h3CopyVert G pos v h5 t₁ a₂, reducePosR_h3CopyVert G pos v h5 t₁ b₂]
          exact ⟨s₂, hs2_0, hs2_1, rfl, rfl⟩
        · rw [hc, hd, reducePosR_h3CopyVert G pos v h5 t₁ b₂, reducePosR_h3CopyVert G pos v h5 t₁ a₂]
          exact ⟨1 - s₂, by linarith, by linarith, by ring, by ring⟩
      have hd_tri := ratDisjointSegsIntersect_of_common
        (h3AffinePos tri.1 tri.2.1 tri.2.2 a₁) (h3AffinePos tri.1 tri.2.1 tri.2.2 b₁)
        (h3AffinePos tri.1 tri.2.1 tri.2.2 a₂) (h3AffinePos tri.1 tri.2.1 tri.2.2 b₂)
        (hvnc.1.1 a₁ b₁ (Fin.ne_of_lt hlt1)) (hvnc.1.1 a₂ b₂ (Fin.ne_of_lt hlt2))
        hu1_0 hu1_1 hu2_0 hu2_1 (by linarith) (by linarith)
      rw [hd_tri] at h0_ab; cases h0_ab
  · rcases ratEdgesIntersect_cases (reducePosR G pos) hi with ⟨s, o₁, o₂, ⟨hs1, hs2⟩, hov⟩ |
        ⟨h11, h12, h21, h22, hdj⟩
    · have hg1 : ∃ x_s x_o : Fin 8, x_s ≠ x_o ∧
          s = h3CopyVert G pos v k hk hk5 t₁ x_s ∧ o₁ = h3CopyVert G pos v k hk hk5 t₁ x_o := by
        rcases h1dir with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hs1 with hs | hs
        · exact ⟨a₁, b₁, Fin.ne_of_lt hlt1, (congrArg Prod.fst hs).symm.trans ha,
            (congrArg Prod.snd hs).symm.trans hb⟩
        · exact ⟨b₁, a₁, (Fin.ne_of_lt hlt1).symm, (congrArg Prod.snd hs).symm.trans hb,
            (congrArg Prod.fst hs).symm.trans ha⟩
        · exact ⟨b₁, a₁, (Fin.ne_of_lt hlt1).symm, (congrArg Prod.fst hs).symm.trans ha,
            (congrArg Prod.snd hs).symm.trans hb⟩
        · exact ⟨a₁, b₁, Fin.ne_of_lt hlt1, (congrArg Prod.snd hs).symm.trans hb,
            (congrArg Prod.fst hs).symm.trans ha⟩
      have hg2 : ∃ y_s y_o : Fin 8, y_s ≠ y_o ∧
          s = h3CopyVert G pos v k hk hk5 t₂ y_s ∧ o₂ = h3CopyVert G pos v k hk hk5 t₂ y_o := by
        rcases h2dir with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;> rcases hs2 with hs | hs
        · exact ⟨a₂, b₂, Fin.ne_of_lt hlt2, (congrArg Prod.fst hs).symm.trans hc,
            (congrArg Prod.snd hs).symm.trans hd⟩
        · exact ⟨b₂, a₂, (Fin.ne_of_lt hlt2).symm, (congrArg Prod.snd hs).symm.trans hd,
            (congrArg Prod.fst hs).symm.trans hc⟩
        · exact ⟨b₂, a₂, (Fin.ne_of_lt hlt2).symm, (congrArg Prod.fst hs).symm.trans hc,
            (congrArg Prod.snd hs).symm.trans hd⟩
        · exact ⟨a₂, b₂, Fin.ne_of_lt hlt2, (congrArg Prod.snd hs).symm.trans hd,
            (congrArg Prod.fst hs).symm.trans hc⟩
      rcases hg1 with ⟨xs, xo, hxs_ne, hs_1, ho_1⟩
      rcases hg2 with ⟨ys, yo, hys_ne, hs_2, ho_2⟩
      have hds1 := h3Vert_wedge_dets G pos hval hzero v h5 t₁ xs
      have hds2 := h3Vert_wedge_dets G pos hval hzero v h5 t₂ ys
      have hs_pos_eq : reducePosR G pos (h3CopyVert G pos v k hk hk5 t₁ xs) =
          reducePosR G pos (h3CopyVert G pos v k hk hk5 t₂ ys) := by rw [← hs_1, ← hs_2]
      rw [reducePosR_h3CopyVert G pos v h5 t₁ xs, reducePosR_h3CopyVert G pos v h5 t₂ ys] at hs_pos_eq
      have hstrict_contra : ¬(t₁.val + 1 < t₂.val) ∧ xs = 2 ∧ ys = 0 := by
        have hbad : t₁.val + 1 < t₂.val ∨ xs ≠ 2 ∨ ys ≠ 0 → False := fun hbad => by
          have hst : t₁.val + 1 < t₂.val ∨
              0 < ratDet (ratVec (gpToRat (pos v)) (h3AffinePos (h3CopyTri G pos v k t₁.val).1
                  (h3CopyTri G pos v k t₁.val).2.1 (h3CopyTri G pos v k t₁.val).2.2 xs))
                (wedgeR G pos v k t₁.val) ∨
              0 < ratDet (wedgeL G pos v t₂.val) (ratVec (gpToRat (pos v))
                (h3AffinePos (h3CopyTri G pos v k t₂.val).1
                  (h3CopyTri G pos v k t₂.val).2.1 (h3CopyTri G pos v k t₂.val).2.2 ys)) := by
            rcases hbad with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl (hds1.2.2.2.2 h))
            · exact Or.inr (Or.inr (hds2.2.2.2.1 h))
          obtain ⟨_, _, hccw⟩ := wedge_ccw_strict_of_lt G pos hval hzero v h5 t₁ t₂ htlt
            ⟨hds1.1, hds1.2.1, hds1.2.2.1⟩ ⟨hds2.1, hds2.2.1, hds2.2.2.1⟩ hst
          rw [hs_pos_eq, ccwLtRat_self_false] at hccw; cases hccw
        refine ⟨fun h => hbad (Or.inl h), ?_, ?_⟩
        · by_contra h; exact hbad (Or.inr (Or.inl h))
        · by_contra h; exact hbad (Or.inr (Or.inr h))
      rcases hstrict_contra with ⟨hno_gap, hxs2, hys0⟩
      have hxt : t₁.val + 1 < k - 2 := by have := t₂.isLt; dsimp only [k]; omega
      have hdo1 := h3Vert_wedge_dets G pos hval hzero v h5 t₁ xo
      have hdo2 := h3Vert_wedge_dets G pos hval hzero v h5 t₂ yo
      have hA : 0 < ratDet (ratVec (gpToRat (pos v)) (reducePosR G pos o₁)) (wedgeR G pos v k t₁.val) := by
        rw [ho_1, reducePosR_h3CopyVert G pos v h5 t₁ xo]
        exact hdo1.2.2.2.2 (fun h => hxs_ne (hxs2.trans h.symm))
      have hB : 0 < ratDet (wedgeR G pos v k t₁.val) (ratVec (gpToRat (pos v)) (reducePosR G pos o₂)) := by
        rw [ho_2, reducePosR_h3CopyVert G pos v h5 t₂ yo,
          ← wedgeL_eq_wedgeR_next G pos v k t₁.val hxt, show t₁.val + 1 = t₂.val by omega]
        exact hdo2.2.2.2.1 (fun h => hys_ne (hys0.trans h.symm))
      have hs_eq2 : s = h3CopyVert G pos v k hk hk5 t₁ 2 := by rw [hs_1, hxs2]
      have hf := hub_ratDet_overlap_false (gpToRat (pos v)) (reducePosR G pos s)
        (reducePosR G pos o₁) (reducePosR G pos o₂) (wedgeR G pos v k t₁.val)
        (reduceHubR pos) (reduceRadR_bounds pos).1
        (by rw [hs_eq2]; exact hub_pos_eq_wedgeR G pos v h5 t₁ hxt) hA hB
      rw [hf] at hov; cases hov
    · obtain ⟨s₁, s₂, hs1_0, hs1_1, hs2_0, hs2_1, hqx, hqy⟩ := ratDisjointSegsIntersect_exists_common _ _ _ _ hdj
      let tri1 := h3CopyTri G pos v k t₁.val; let tri2 := h3CopyTri G pos v k t₂.val
      obtain ⟨u1, hu1_0, hu1_1, hx1, hy1⟩ : ∃ u₁, 0 ≤ u₁ ∧ u₁ ≤ 1 ∧
          (1 - u₁) * (h3AffinePos tri1.1 tri1.2.1 tri1.2.2 a₁).x +
            u₁ * (h3AffinePos tri1.1 tri1.2.1 tri1.2.2 b₁).x =
            (1 - s₁) * (reducePosR G pos e₁.1).x + s₁ * (reducePosR G pos e₁.2).x ∧
          (1 - u₁) * (h3AffinePos tri1.1 tri1.2.1 tri1.2.2 a₁).y +
            u₁ * (h3AffinePos tri1.1 tri1.2.1 tri1.2.2 b₁).y =
            (1 - s₁) * (reducePosR G pos e₁.1).y + s₁ * (reducePosR G pos e₁.2).y := by
        rcases h1dir with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [ha, hb, reducePosR_h3CopyVert G pos v h5 t₁ a₁, reducePosR_h3CopyVert G pos v h5 t₁ b₁]
          exact ⟨s₁, hs1_0, hs1_1, rfl, rfl⟩
        · rw [ha, hb, reducePosR_h3CopyVert G pos v h5 t₁ b₁, reducePosR_h3CopyVert G pos v h5 t₁ a₁]
          exact ⟨1 - s₁, by linarith, by linarith, by ring, by ring⟩
      obtain ⟨u2, hu2_0, hu2_1, hx2, hy2⟩ : ∃ u₂, 0 ≤ u₂ ∧ u₂ ≤ 1 ∧
          (1 - u₂) * (h3AffinePos tri2.1 tri2.2.1 tri2.2.2 a₂).x +
            u₂ * (h3AffinePos tri2.1 tri2.2.1 tri2.2.2 b₂).x =
            (1 - s₂) * (reducePosR G pos e₂.1).x + s₂ * (reducePosR G pos e₂.2).x ∧
          (1 - u₂) * (h3AffinePos tri2.1 tri2.2.1 tri2.2.2 a₂).y +
            u₂ * (h3AffinePos tri2.1 tri2.2.1 tri2.2.2 b₂).y =
            (1 - s₂) * (reducePosR G pos e₂.1).y + s₂ * (reducePosR G pos e₂.2).y := by
        rcases h2dir with ⟨hc, hd⟩ | ⟨hc, hd⟩
        · rw [hc, hd, reducePosR_h3CopyVert G pos v h5 t₂ a₂, reducePosR_h3CopyVert G pos v h5 t₂ b₂]
          exact ⟨s₂, hs2_0, hs2_1, rfl, rfl⟩
        · rw [hc, hd, reducePosR_h3CopyVert G pos v h5 t₂ b₂, reducePosR_h3CopyVert G pos v h5 t₂ a₂]
          exact ⟨1 - s₂, by linarith, by linarith, by ring, by ring⟩
      let Q1 : RatPoint := ⟨(1 - u1) * (h3AffinePos tri1.1 tri1.2.1 tri1.2.2 a₁).x +
          u1 * (h3AffinePos tri1.1 tri1.2.1 tri1.2.2 b₁).x,
        (1 - u1) * (h3AffinePos tri1.1 tri1.2.1 tri1.2.2 a₁).y +
          u1 * (h3AffinePos tri1.1 tri1.2.1 tri1.2.2 b₁).y⟩
      let Q2 : RatPoint := ⟨(1 - u2) * (h3AffinePos tri2.1 tri2.2.1 tri2.2.2 a₂).x +
          u2 * (h3AffinePos tri2.1 tri2.2.1 tri2.2.2 b₂).x,
        (1 - u2) * (h3AffinePos tri2.1 tri2.2.1 tri2.2.2 a₂).y +
          u2 * (h3AffinePos tri2.1 tri2.2.1 tri2.2.2 b₂).y⟩
      have hQ12 : Q1 = Q2 := by unfold Q1 Q2; congr 1 <;> linarith
      have hd1 := h3Seg_wedge_dets G pos hval hzero v h5 t₁ a₁ b₁ hab1 u1 hu1_0 hu1_1
      have hd2 := h3Seg_wedge_dets G pos hval hzero v h5 t₂ a₂ b₂ hab2 u2 hu2_0 hu2_1
      have h_no_strict : ¬(t₁.val + 1 < t₂.val) ∧
          ¬((a₁ ≠ 2 ∧ b₁ ≠ 2) ∨ (0 < u1 ∧ b₁ ≠ 2) ∨ (u1 < 1 ∧ a₁ ≠ 2)) ∧
          ¬((a₂ ≠ 0 ∧ b₂ ≠ 0) ∨ (0 < u2 ∧ b₂ ≠ 0) ∨ (u2 < 1 ∧ a₂ ≠ 0)) := by
        have hbad : t₁.val + 1 < t₂.val ∨
            ((a₁ ≠ 2 ∧ b₁ ≠ 2) ∨ (0 < u1 ∧ b₁ ≠ 2) ∨ (u1 < 1 ∧ a₁ ≠ 2)) ∨
            ((a₂ ≠ 0 ∧ b₂ ≠ 0) ∨ (0 < u2 ∧ b₂ ≠ 0) ∨ (u2 < 1 ∧ a₂ ≠ 0)) → False := fun hbad => by
          have hst : t₁.val + 1 < t₂.val ∨
              0 < ratDet (ratVec (gpToRat (pos v)) Q1) (wedgeR G pos v k t₁.val) ∨
              0 < ratDet (wedgeL G pos v t₂.val) (ratVec (gpToRat (pos v)) Q2) := by
            rcases hbad with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl (hd1.2.2.2.2 h))
            · exact Or.inr (Or.inr (hd2.2.2.2.1 h))
          obtain ⟨_, _, hccw⟩ := wedge_ccw_strict_of_lt G pos hval hzero v h5 t₁ t₂ htlt
            ⟨hd1.1, hd1.2.1, hd1.2.2.1⟩ ⟨hd2.1, hd2.2.1, hd2.2.2.1⟩ hst
          change ccwLtRat (ratVec (gpToRat (pos v)) Q1) (ratVec (gpToRat (pos v)) Q2) = true at hccw
          rw [hQ12, ccwLtRat_self_false] at hccw; cases hccw
        exact ⟨fun h => hbad (Or.inl h), fun h => hbad (Or.inr (Or.inl h)),
          fun h => hbad (Or.inr (Or.inr h))⟩
      rcases h_no_strict with ⟨ht_consec, hnot1, hnot2⟩
      have hm1 : h3CopyVert G pos v k hk hk5 t₁ 2 = e₁.1 ∨ h3CopyVert G pos v k hk hk5 t₁ 2 = e₁.2 := by
        by_cases ha2 : a₁ = 2
        · rw [← ha2]; rcases h1dir with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl h1.symm
          · exact Or.inr h2.symm
        · by_cases hb2 : b₁ = 2
          · rw [← hb2]; rcases h1dir with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr h2.symm
            · exact Or.inl h1.symm
          · exact False.elim (hnot1 (Or.inl ⟨ha2, hb2⟩))
      have hm2 : h3CopyVert G pos v k hk hk5 t₂ 0 = e₂.1 ∨ h3CopyVert G pos v k hk hk5 t₂ 0 = e₂.2 := by
        by_cases ha0 : a₂ = 0
        · rw [← ha0]; rcases h2dir with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl h1.symm
          · exact Or.inr h2.symm
        · by_cases hb0 : b₂ = 0
          · rw [← hb0]; rcases h2dir with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr h2.symm
            · exact Or.inl h1.symm
          · exact False.elim (hnot2 (Or.inl ⟨ha0, hb0⟩))
      have hcon : h3CopyVert G pos v k hk hk5 t₁ 2 = h3CopyVert G pos v k hk hk5 t₂ 0 := by
        have ht2_eq_val : t₂.val = t₁.val + 1 :=
          Nat.le_antisymm (Nat.not_lt.mp ht_consec) htlt
        have hlt_k : t₁.val + 1 < (vSlots G pos v).length - 2 := by
          rw [← ht2_eq_val]; exact t₂.isLt
        have ht2_eq : t₂ = ⟨t₁.val + 1, hlt_k⟩ := Fin.ext ht2_eq_val
        rw [ht2_eq]; exact h3CopyVert_consec_shared G pos v h5 t₁.val hlt_k
      rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
      · exact h11 (h1.symm.trans (hcon.trans h2))
      · exact h12 (h1.symm.trans (hcon.trans h2))
      · exact h21 (h1.symm.trans (hcon.trans h2))
      · exact h22 (h1.symm.trans (hcon.trans h2))

private theorem h3_orig_noCross {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (hval : ValidDrawing G pos) (hzero : crossingCount G pos = 0)
    (hinj : ∀ u v : Fin (gjsReduceDegVerts G pos), u ≠ v → reducePosR G pos u ≠ reducePosR G pos v)
    (v : Fin n) (h5 : 5 ≤ deg G v) (t : Fin ((vSlots G pos v).length - 2)) (a b : Fin 8)
    (hab : gjsDegSplitter3.adj a b = true) (hlt : a.val < b.val)
    (u₁ u₂ : Fin n) (hadj : G.adj u₁ u₂ = true)
    (e₁ e₂ : Fin (gjsReduceDegVerts G pos) × Fin (gjsReduceDegVerts G pos))
    (h1dir : let k := (vSlots G pos v).length; let hk := vSlots_length_le G pos v
      let hk5 := vSlots_length_ge_5 G pos v h5
      (e₁.1 = h3CopyVert G pos v k hk hk5 t a ∧ e₁.2 = h3CopyVert G pos v k hk hk5 t b) ∨
      (e₁.1 = h3CopyVert G pos v k hk hk5 t b ∧ e₁.2 = h3CopyVert G pos v k hk hk5 t a))
    (h2dir : (e₂.1 = reduceDegEndPt G pos u₁ u₂ ∧ e₂.2 = reduceDegEndPt G pos u₂ u₁) ∨
      (e₂.1 = reduceDegEndPt G pos u₂ u₁ ∧ e₂.2 = reduceDegEndPt G pos u₁ u₂)) :
    ratEdgesIntersect (reducePosR G pos) e₁ e₂ = false := by
  let k := (vSlots G pos v).length
  let hk := vSlots_length_le G pos v; let hk5 := vSlots_length_ge_5 G pos v h5
  dsimp only at h1dir
  have hd_ab := h3_endpoints_lt_or_port G pos hval hzero v h5 t a b hab hlt
  have ha_dist : ratL1 (ratVec (gpToRat (pos v)) (reducePosR G pos (h3CopyVert G pos v k hk hk5 t a))) ≤
      reduceRadR pos := hd_ab.1
  have hb_dist : ratL1 (ratVec (gpToRat (pos v)) (reducePosR G pos (h3CopyVert G pos v k hk hk5 t b))) <
      reduceRadR pos := hd_ab.2
  have he12_le : ratL1 (ratVec (gpToRat (pos v)) (reducePosR G pos e₁.1)) ≤ reduceRadR pos ∧
      ratL1 (ratVec (gpToRat (pos v)) (reducePosR G pos e₁.2)) ≤ reduceRadR pos := by
    rcases h1dir with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact ⟨ha_dist, hb_dist.le⟩
    · rw [h1, h2]; exact ⟨hb_dist.le, ha_dist⟩
  have hcheck_dir : ∀ (a' b' : Fin n), G.adj a' b' = true →
      (e₂.1 = reduceDegEndPt G pos a' b' ∧ e₂.2 = reduceDegEndPt G pos b' a') →
      ratEdgesIntersect (reducePosR G pos) e₁ e₂ = false := by
    intro a' b' hadj' ⟨he21, he22⟩
    by_contra htrue
    have hi := Bool.eq_true_of_not_eq_false htrue
    obtain ⟨hLpos, _, s₁, hs1b, hs1_5, hs1_no, hp1_eq⟩ := reducePosR_endPt_param G pos hval hadj'
    obtain ⟨_, _, s₂, hs2b, hs2_5, hs2_no, hp2_eq⟩ := reducePosR_endPt_param G pos hval (G.symm a' b' ▸ hadj')
    have hL_eq : (l1NormGP (vecGP (pos b') (pos a')) : Rat) = (l1NormGP (vecGP (pos a') (pos b')) : Rat) := by
      rw [← ratL1_gpVec_eq, ← ratL1_gpVec_eq]; unfold ratL1 ratVec
      rw [abs_sub_comm (gpToRat (pos b')).x _, abs_sub_comm (gpToRat (pos b')).y _]
    rcases ratEdgesIntersect_cases (reducePosR G pos) hi with ⟨s, o₁, o₂, ⟨hs1, hs2⟩, hov⟩ |
        ⟨h11, h12, h21, h22, hdj⟩
    · have hs_v : OwnsRedVert G pos s v := by
        rcases hs1 with hs | hs <;> rcases h1dir with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have : s = h3CopyVert G pos v k hk hk5 t a := by cases hs; exact h1
          exact this ▸ Or.inr ⟨h5, t, a, rfl⟩
        · have : s = h3CopyVert G pos v k hk hk5 t b := by cases hs; exact h1
          exact this ▸ Or.inr ⟨h5, t, b, rfl⟩
        · have : s = h3CopyVert G pos v k hk hk5 t b := by cases hs; exact h2
          exact this ▸ Or.inr ⟨h5, t, b, rfl⟩
        · have : s = h3CopyVert G pos v k hk hk5 t a := by cases hs; exact h2
          exact this ▸ Or.inr ⟨h5, t, a, rfl⟩
      have h_shared_side : ∀ (p q : Fin n) (hpq : G.adj p q = true)
          (hs_pt : s = reduceDegEndPt G pos p q) (ho_pt : o₂ = reduceDegEndPt G pos q p),
          False := by
        intro p q hpq hs_pt ho_pt
        have hs_p : OwnsRedVert G pos s p := hs_pt ▸ endPt_owns G pos hpq
        have hvp : v = p := ownsRedVert_inj G pos hs_v hs_p
        subst hvp
        obtain ⟨hLp, _, sp, hspb, hsp5, _, hpp_eq⟩ := reducePosR_endPt_param G pos hval hpq
        obtain ⟨_, _, sq, hsqb, _, _, hqp_eq⟩ := reducePosR_endPt_param G pos hval (G.symm v q ▸ hpq)
        have hsp_val := (hsp5 h5).1
        have hsp_pos : 0 < sp := by rw [hsp_val]; exact div_pos (reduceRadR_bounds pos).2.1 hLp
        have hs_dist : ratL1 (ratVec (gpToRat (pos v)) (reducePosR G pos s)) = reduceRadR pos := by
          rw [hs_pt, hpp_eq]
          have hv_eq : ratVec (gpToRat (pos v))
              ⟨(1 - sp) * (gpToRat (pos v)).x + sp * (gpToRat (pos q)).x,
               (1 - sp) * (gpToRat (pos v)).y + sp * (gpToRat (pos q)).y⟩ =
              ⟨sp * (ratVec (gpToRat (pos v)) (gpToRat (pos q))).x,
               sp * (ratVec (gpToRat (pos v)) (gpToRat (pos q))).y⟩ := by
            unfold ratVec; congr 1 <;> ring
          rw [hv_eq, ratL1_smul, abs_of_nonneg hspb.1, ratL1_gpVec_eq, hsp_val,
            div_mul_cancel₀ _ (ne_of_gt hLp)]
        have ho1_lt : ratL1 (ratVec (gpToRat (pos v)) (reducePosR G pos o₁)) < reduceRadR pos := by
          have hs_eq : o₁ = h3CopyVert G pos v k hk hk5 t b := by
            rcases h1dir with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hs1 with hs | hs
            · exact (congrArg Prod.snd hs).symm.trans h2
            · have heq : s = h3CopyVert G pos v k hk hk5 t b := by
                cases hs; exact h2
              rw [heq] at hs_dist; linarith [hb_dist]
            · have heq : s = h3CopyVert G pos v k hk hk5 t b := by
                cases hs; exact h1
              rw [heq] at hs_dist; linarith [hb_dist]
            · exact (congrArg Prod.fst hs).symm.trans h1
          rw [hs_eq]; exact hb_dist
        obtain ⟨lam, hlam, hox, hoy⟩ := ratSegsOverlapAtShared_pos_scale
          (reducePosR G pos s) (reducePosR G pos o₁) (reducePosR G pos o₂) hov
        rw [hs_pt, ho_pt, hpp_eq, hqp_eq] at hox hoy
        set c1 : Rat := 1 - sq - sp
        have hc1_pos : 0 < c1 := by dsimp only [c1]; linarith [hspb.2, hsqb.2]
        have hκ_gt : 1 < 1 + lam * c1 / sp := by
          linarith [div_pos (mul_pos hlam hc1_pos) hsp_pos]
        have hx_o1 : (reducePosR G pos o₁).x - (gpToRat (pos v)).x =
            (1 + lam * c1 / sp) * ((1 - sp) * (gpToRat (pos v)).x + sp * (gpToRat (pos q)).x -
              (gpToRat (pos v)).x) := by
          have hsx' : (reducePosR G pos o₁).x - ((1 - sp) * (gpToRat (pos v)).x + sp * (gpToRat (pos q)).x) =
              lam * (c1 * ((gpToRat (pos q)).x - (gpToRat (pos v)).x)) := by
            rw [hox]; dsimp only [c1]; ring
          have hsp_ne : sp ≠ 0 := ne_of_gt hsp_pos
          calc (reducePosR G pos o₁).x - (gpToRat (pos v)).x
              = ((reducePosR G pos o₁).x - ((1 - sp) * (gpToRat (pos v)).x + sp * (gpToRat (pos q)).x)) +
                  sp * ((gpToRat (pos q)).x - (gpToRat (pos v)).x) := by ring
            _ = (sp + lam * c1) * ((gpToRat (pos q)).x - (gpToRat (pos v)).x) := by rw [hsx']; ring
            _ = (1 + lam * c1 / sp) * ((1 - sp) * (gpToRat (pos v)).x + sp * (gpToRat (pos q)).x -
                  (gpToRat (pos v)).x) := by field_simp; ring
        have hy_o1 : (reducePosR G pos o₁).y - (gpToRat (pos v)).y =
            (1 + lam * c1 / sp) * ((1 - sp) * (gpToRat (pos v)).y + sp * (gpToRat (pos q)).y -
              (gpToRat (pos v)).y) := by
          have hsy' : (reducePosR G pos o₁).y - ((1 - sp) * (gpToRat (pos v)).y + sp * (gpToRat (pos q)).y) =
              lam * (c1 * ((gpToRat (pos q)).y - (gpToRat (pos v)).y)) := by
            rw [hoy]; dsimp only [c1]; ring
          have hsp_ne : sp ≠ 0 := ne_of_gt hsp_pos
          calc (reducePosR G pos o₁).y - (gpToRat (pos v)).y
              = ((reducePosR G pos o₁).y - ((1 - sp) * (gpToRat (pos v)).y + sp * (gpToRat (pos q)).y)) +
                  sp * ((gpToRat (pos q)).y - (gpToRat (pos v)).y) := by ring
            _ = (sp + lam * c1) * ((gpToRat (pos q)).y - (gpToRat (pos v)).y) := by rw [hsy']; ring
            _ = (1 + lam * c1 / sp) * ((1 - sp) * (gpToRat (pos v)).y + sp * (gpToRat (pos q)).y -
                  (gpToRat (pos v)).y) := by field_simp; ring
        have hdist_o1 : ratL1 (ratVec (gpToRat (pos v)) (reducePosR G pos o₁)) =
            (1 + lam * c1 / sp) * reduceRadR pos := by
          have hv1 : ratVec (gpToRat (pos v)) (reducePosR G pos o₁) =
              ⟨(1 + lam * c1 / sp) * (ratVec (gpToRat (pos v))
                  ⟨(1 - sp) * (gpToRat (pos v)).x + sp * (gpToRat (pos q)).x,
                   (1 - sp) * (gpToRat (pos v)).y + sp * (gpToRat (pos q)).y⟩).x,
               (1 + lam * c1 / sp) * (ratVec (gpToRat (pos v))
                  ⟨(1 - sp) * (gpToRat (pos v)).x + sp * (gpToRat (pos q)).x,
                   (1 - sp) * (gpToRat (pos v)).y + sp * (gpToRat (pos q)).y⟩).y⟩ := by
            unfold ratVec; rw [hx_o1, hy_o1]
          have hv2 : ratL1 (ratVec (gpToRat (pos v))
              ⟨(1 - sp) * (gpToRat (pos v)).x + sp * (gpToRat (pos q)).x,
               (1 - sp) * (gpToRat (pos v)).y + sp * (gpToRat (pos q)).y⟩) =
              reduceRadR pos := by
            simpa [hs_pt, hpp_eq] using hs_dist
          rw [hv1, ratL1_smul, abs_of_nonneg (by linarith), hv2]
        nlinarith [(reduceRadR_bounds pos).2.1]
      rcases hs2 with hs | hs
      · exact h_shared_side a' b' hadj' ((congrArg Prod.fst hs).symm.trans he21)
          ((congrArg Prod.snd hs).symm.trans he22)
      · exact h_shared_side b' a' (G.symm a' b' ▸ hadj') ((congrArg Prod.snd hs).symm.trans he22)
          ((congrArg Prod.fst hs).symm.trans he21)
    · obtain ⟨se1, se2, hse1_0, hse1_1, hse2_0, hse2_1, hqx, hqy⟩ :=
        ratDisjointSegsIntersect_exists_common _ _ _ _ hdj
      let Q : RatPoint := ⟨(1 - se1) * (reducePosR G pos e₁.1).x + se1 * (reducePosR G pos e₁.2).x,
        (1 - se1) * (reducePosR G pos e₁.1).y + se1 * (reducePosR G pos e₁.2).y⟩
      have hQ_dist : ratL1 (ratVec (gpToRat (pos v)) Q) ≤ reduceRadR pos := by
        unfold Q; exact ratL1_convex_le _ _ _ hse1_0 hse1_1 he12_le.1 he12_le.2
      set lam : Rat := (1 - se2) * s₁ + se2 * (1 - s₂)
      have hlam_ge : s₁ ≤ lam := by dsimp only [lam]; nlinarith [hs1b.2, hs2b.2]
      have hlam_le : lam ≤ 1 - s₂ := by dsimp only [lam]; nlinarith [hs1b.2, hs2b.2]
      have hlam_0 : 0 ≤ lam := le_trans hs1b.1 hlam_ge
      have hlam_1 : lam ≤ 1 := le_trans hlam_le (by linarith [hs2b.1])
      have hQ_eq : Q = ⟨(1 - lam) * (gpToRat (pos a')).x + lam * (gpToRat (pos b')).x,
          (1 - lam) * (gpToRat (pos a')).y + lam * (gpToRat (pos b')).y⟩ := by
        unfold Q; rw [hqx, hqy, he21, he22, hp1_eq, hp2_eq]; congr 1 <;> dsimp only [lam] <;> ring
      by_cases hva : v = a'
      · subst hva
        have hs1_val := (hs1_5 h5).1
        have hdist_lam : ratL1 (ratVec (gpToRat (pos v)) Q) =
            lam * (l1NormGP (vecGP (pos v) (pos b')) : Rat) := by
          rw [hQ_eq]
          have hv : ratVec (gpToRat (pos v))
              ⟨(1 - lam) * (gpToRat (pos v)).x + lam * (gpToRat (pos b')).x,
               (1 - lam) * (gpToRat (pos v)).y + lam * (gpToRat (pos b')).y⟩ =
              ⟨lam * (ratVec (gpToRat (pos v)) (gpToRat (pos b'))).x,
               lam * (ratVec (gpToRat (pos v)) (gpToRat (pos b'))).y⟩ := by
            unfold ratVec; congr 1 <;> ring
          rw [hv, ratL1_smul, abs_of_nonneg hlam_0, ratL1_gpVec_eq]
        have hlam_le_s1 : lam ≤ s₁ := by
          rw [hs1_val]; exact (le_div_iff₀ hLpos).mpr (by rw [← hdist_lam]; exact hQ_dist)
        have hlam_eq : lam = s₁ := le_antisymm hlam_le_s1 hlam_ge
        have hse2_z : se2 = 0 := by
          have hgap : 0 < 1 - s₂ - s₁ := by linarith [hs1b.2, hs2b.2]
          have hm : se2 * (1 - s₂ - s₁) = 0 := by dsimp only [lam] at hlam_eq; linarith
          exact (mul_eq_zero.mp hm).resolve_right (ne_of_gt hgap)
        have hQ_eq_e21 : Q = reducePosR G pos e₂.1 := by
          unfold Q; rw [hqx, hqy, hse2_z]; simp
        have hQ_dist_eq : ratL1 (ratVec (gpToRat (pos v)) Q) = reduceRadR pos := by
          rw [hdist_lam, hlam_eq, hs1_val, div_mul_cancel₀ _ (ne_of_gt hLpos)]
        rcases h1dir with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · by_cases hse1_z : se1 = 0
          · have hQ_eq_e11 : Q = reducePosR G pos e₁.1 := by unfold Q; rw [hse1_z]; simp
            exact hinj e₁.1 e₂.1 h11 (hQ_eq_e11.symm.trans hQ_eq_e21)
          · have : 0 < se1 := lt_of_le_of_ne hse1_0 (Ne.symm hse1_z)
            have hlt_q : ratL1 (ratVec (gpToRat (pos v)) Q) < reduceRadR pos := by
              unfold Q; rw [show (1 - se1) * (reducePosR G pos e₁.1).x + se1 * (reducePosR G pos e₁.2).x =
                (1 - (1 - se1)) * (reducePosR G pos e₁.2).x + (1 - se1) * (reducePosR G pos e₁.1).x by ring,
                show (1 - se1) * (reducePosR G pos e₁.1).y + se1 * (reducePosR G pos e₁.2).y =
                (1 - (1 - se1)) * (reducePosR G pos e₁.2).y + (1 - se1) * (reducePosR G pos e₁.1).y by ring]
              exact ratL1_convex_lt' _ _ _ (sub_nonneg.mpr hse1_1) (by linarith) (h2 ▸ hb_dist) he12_le.1
            linarith
        · by_cases hse1_o : se1 = 1
          · have hQ_eq_e12 : Q = reducePosR G pos e₁.2 := by unfold Q; rw [hse1_o]; simp
            exact hinj e₁.2 e₂.1 h21 (hQ_eq_e12.symm.trans hQ_eq_e21)
          · have : se1 < 1 := lt_of_le_of_ne hse1_1 hse1_o
            have hlt_q : ratL1 (ratVec (gpToRat (pos v)) Q) < reduceRadR pos := by
              unfold Q; exact ratL1_convex_lt' _ _ _ hse1_0 this (h1 ▸ hb_dist) he12_le.2
            linarith
      · by_cases hvb : v = b'
        · subst hvb
          have hs2_val := (hs2_5 h5).1
          have hdist_lam : ratL1 (ratVec (gpToRat (pos v)) Q) =
              (1 - lam) * (l1NormGP (vecGP (pos v) (pos a')) : Rat) := by
            rw [hQ_eq]
            have hv : ratVec (gpToRat (pos v))
                ⟨(1 - lam) * (gpToRat (pos a')).x + lam * (gpToRat (pos v)).x,
                 (1 - lam) * (gpToRat (pos a')).y + lam * (gpToRat (pos v)).y⟩ =
                ⟨(1 - lam) * (ratVec (gpToRat (pos v)) (gpToRat (pos a'))).x,
                 (1 - lam) * (ratVec (gpToRat (pos v)) (gpToRat (pos a'))).y⟩ := by
              unfold ratVec; congr 1 <;> ring
            rw [hv, ratL1_smul, abs_of_nonneg (sub_nonneg.mpr hlam_1), ratL1_gpVec_eq]
          have hL_ba : 0 < (l1NormGP (vecGP (pos v) (pos a')) : Rat) := by linarith [hL_eq, hLpos]
          have h1lam_le_s2 : 1 - lam ≤ s₂ := by
            rw [hs2_val]; exact (le_div_iff₀ hL_ba).mpr (by rw [← hdist_lam]; exact hQ_dist)
          have hlam_eq : 1 - lam = s₂ := le_antisymm h1lam_le_s2 (by linarith)
          have hse2_o : se2 = 1 := by
            have hgap : 0 < 1 - s₂ - s₁ := by linarith [hs1b.2, hs2b.2]
            have hm : (1 - se2) * (1 - s₂ - s₁) = 0 := by dsimp only [lam] at hlam_eq; linarith
            linarith [(mul_eq_zero.mp hm).resolve_right (ne_of_gt hgap)]
          have hQ_eq_e22 : Q = reducePosR G pos e₂.2 := by
            unfold Q; rw [hqx, hqy, hse2_o]; simp
          have hQ_dist_eq : ratL1 (ratVec (gpToRat (pos v)) Q) = reduceRadR pos := by
            rw [hdist_lam, hlam_eq, hs2_val, div_mul_cancel₀ _ (ne_of_gt hL_ba)]
          rcases h1dir with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · by_cases hse1_z : se1 = 0
            · have hQ_eq_e11 : Q = reducePosR G pos e₁.1 := by unfold Q; rw [hse1_z]; simp
              exact hinj e₁.1 e₂.2 h12 (hQ_eq_e11.symm.trans hQ_eq_e22)
            · have : 0 < se1 := lt_of_le_of_ne hse1_0 (Ne.symm hse1_z)
              have hlt_q : ratL1 (ratVec (gpToRat (pos v)) Q) < reduceRadR pos := by
                unfold Q; rw [show (1 - se1) * (reducePosR G pos e₁.1).x + se1 * (reducePosR G pos e₁.2).x =
                  (1 - (1 - se1)) * (reducePosR G pos e₁.2).x + (1 - se1) * (reducePosR G pos e₁.1).x by ring,
                  show (1 - se1) * (reducePosR G pos e₁.1).y + se1 * (reducePosR G pos e₁.2).y =
                  (1 - (1 - se1)) * (reducePosR G pos e₁.2).y + (1 - se1) * (reducePosR G pos e₁.1).y by ring]
                exact ratL1_convex_lt' _ _ _ (sub_nonneg.mpr hse1_1) (by linarith) (h2 ▸ hb_dist) he12_le.1
              linarith
          · by_cases hse1_o : se1 = 1
            · have hQ_eq_e12 : Q = reducePosR G pos e₁.2 := by unfold Q; rw [hse1_o]; simp
              exact hinj e₁.2 e₂.2 h22 (hQ_eq_e12.symm.trans hQ_eq_e22)
            · have : se1 < 1 := lt_of_le_of_ne hse1_1 hse1_o
              have hlt_q : ratL1 (ratVec (gpToRat (pos v)) Q) < reduceRadR pos := by
                unfold Q; exact ratL1_convex_lt' _ _ _ hse1_0 this (h1 ▸ hb_dist) he12_le.2
              linarith
        · have hout := ratSeg_pt_outside_disk_of_not_onClosedSeg G pos hval hadj' hva hvb hlam_0 hlam_1
          dsimp only at hout; rw [← hQ_eq] at hout; linarith
  rcases h2dir with h | h
  · exact hcheck_dir u₁ u₂ hadj h
  · exact hcheck_dir u₂ u₁ (G.symm u₁ u₂ ▸ hadj) h

private theorem segsOverlapAtShared_of_pos_ratScale (s a b : GridPoint) {κ : Rat}
    (hκ : 0 < κ)
    (hx : (a.x : Rat) - (s.x : Rat) = κ * ((b.x : Rat) - (s.x : Rat)))
    (hy : (a.y : Rat) - (s.y : Rat) = κ * ((b.y : Rat) - (s.y : Rat)))
    (hsb : s ≠ b) :
    segsOverlapAtShared s a b = true := by
  unfold segsOverlapAtShared; rw [decide_eq_true_eq]
  have hor_r : ((orient2 s a b : Int) : Rat) = 0 := by
    unfold orient2; push_cast; rw [hx, hy]; ring
  have hdx : b.x - s.x ≠ 0 ∨ b.y - s.y ≠ 0 := by
    by_contra h; push Not at h
    exact hsb (by cases s; cases b; simp_all [sub_eq_zero])
  have hdot_r : (0 : Rat) < ((a.x - s.x) * (b.x - s.x) + (a.y - s.y) * (b.y - s.y) : Int) := by
    push_cast; rw [hx, hy]
    have hsq : 0 < ((b.x : Rat) - s.x) * ((b.x : Rat) - s.x) + ((b.y : Rat) - s.y) * ((b.y : Rat) - s.y) := by
      rcases hdx with h | h
      · have : ((b.x : Rat) - s.x) ≠ 0 := by exact_mod_cast h
        nlinarith [mul_self_pos.mpr this, mul_self_nonneg ((b.y : Rat) - s.y)]
      · have : ((b.y : Rat) - s.y) ≠ 0 := by exact_mod_cast h
        nlinarith [mul_self_pos.mpr this, mul_self_nonneg ((b.x : Rat) - s.x)]
    nlinarith
  exact ⟨by exact_mod_cast hor_r, by exact_mod_cast hdot_r⟩

private theorem edgesIntersect_symm_local {n : Nat} (pos : Fin n → GridPoint)
    (e₁ e₂ : Fin n × Fin n) (he1 : e₁.1 ≠ e₁.2) (he2 : e₂.1 ≠ e₂.2) :
    edgesIntersect pos e₁ e₂ = edgesIntersect pos e₂ e₁ := by
  have hov_s : ∀ s a b : GridPoint, segsOverlapAtShared s a b = segsOverlapAtShared s b a :=
    fun s a b => by
      unfold segsOverlapAtShared; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
      have ho : orient2 s a b = 0 ↔ orient2 s b a = 0 := by
        rw [show orient2 s a b = -orient2 s b a from by unfold orient2; ring]; exact neg_eq_zero
      simp only [ho, show (a.x - s.x) * (b.x - s.x) + (a.y - s.y) * (b.y - s.y) =
        (b.x - s.x) * (a.x - s.x) + (b.y - s.y) * (a.y - s.y) by ring]
  have hov_self_s : ∀ a b : GridPoint, segsOverlapAtShared a b b = segsOverlapAtShared b a a :=
    fun a b => by
      unfold segsOverlapAtShared orient2; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
      constructor <;> rintro ⟨_, h⟩ <;> refine ⟨by ring, by linarith⟩
  have hdj_s : ∀ p₁ q₁ p₂ q₂ : GridPoint,
      disjointSegsIntersect p₁ q₁ p₂ q₂ = disjointSegsIntersect p₂ q₂ p₁ q₁ := fun p₁ q₁ p₂ q₂ => by
    rw [← ratDisjointSegsIntersect_gpToRat, ← ratDisjointSegsIntersect_gpToRat]
    unfold ratDisjointSegsIntersect
    have hbox :
        decide (min (gpToRat p₁).x (gpToRat q₁).x ≤ max (gpToRat p₂).x (gpToRat q₂).x ∧
          min (gpToRat p₂).x (gpToRat q₂).x ≤ max (gpToRat p₁).x (gpToRat q₁).x ∧
          min (gpToRat p₁).y (gpToRat q₁).y ≤ max (gpToRat p₂).y (gpToRat q₂).y ∧
          min (gpToRat p₂).y (gpToRat q₂).y ≤ max (gpToRat p₁).y (gpToRat q₁).y) =
        decide (min (gpToRat p₂).x (gpToRat q₂).x ≤ max (gpToRat p₁).x (gpToRat q₁).x ∧
          min (gpToRat p₁).x (gpToRat q₁).x ≤ max (gpToRat p₂).x (gpToRat q₂).x ∧
          min (gpToRat p₂).y (gpToRat q₂).y ≤ max (gpToRat p₁).y (gpToRat q₁).y ∧
          min (gpToRat p₁).y (gpToRat q₁).y ≤ max (gpToRat p₂).y (gpToRat q₂).y) := by
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; tauto
    dsimp only; rw [hbox]; split_ifs
    · rfl
    · apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, decide_eq_true_eq]
      constructor <;>
      · rintro ((((⟨h1, h2⟩ | ha) | hb) | hc) | hd)
        · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨h2, h1⟩)))
        · exact Or.inl (Or.inr ha)
        · exact Or.inr hb
        · exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
        · exact Or.inl (Or.inl (Or.inr hd))
  rcases e₁ with ⟨u₁, v₁⟩; rcases e₂ with ⟨u₂, v₂⟩
  unfold edgesIntersect; by_cases h11 : u₁ = u₂
  · subst h11; simp [hov_s]
  · by_cases h12 : u₁ = v₂
    · subst h12
      by_cases h21 : v₁ = u₂
      · subst h21; simp [h11, Ne.symm h11, hov_self_s]
      · simp [h11, Ne.symm h11, Ne.symm h21, hov_s]
    · by_cases h21 : v₁ = u₂
      · subst h21; simp [h11, h12, Ne.symm h11, hov_s]
      · by_cases h22 : v₁ = v₂
        · subst h22; simp [h11, h12, h21, he2, Ne.symm h11, Ne.symm h12, hov_s]
        · simp [h11, h12, h21, h22, Ne.symm h11, Ne.symm h12, Ne.symm h21, Ne.symm h22, hdj_s]

private theorem edgesIntersect_shared_false {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (hzero : crossingCount G pos = 0) {v w₁ w₂ : Fin n}
    (hw1 : G.adj v w₁ = true) (hw2 : G.adj v w₂ = true) (hne : w₁ ≠ w₂) :
    segsOverlapAtShared (pos v) (pos w₁) (pos w₂) = false := by
  let g1 : Fin n × Fin n := if v.val < w₁.val then (v, w₁) else (w₁, v)
  let g2 : Fin n × Fin n := if v.val < w₂.val then (v, w₂) else (w₂, v)
  have hg1_mem : g1 ∈ orderedEdges G := by
    dsimp only [g1]; split_ifs with h
    · exact (mem_orderedEdges_iff G v w₁).mpr ⟨h, hw1⟩
    · have := Fin.val_ne_of_ne (fun he : v = w₁ => by rw [he, G.irrefl] at hw1; cases hw1)
      exact (mem_orderedEdges_iff G w₁ v).mpr ⟨by omega, G.symm v w₁ ▸ hw1⟩
  have hg2_mem : g2 ∈ orderedEdges G := by
    dsimp only [g2]; split_ifs with h
    · exact (mem_orderedEdges_iff G v w₂).mpr ⟨h, hw2⟩
    · have := Fin.val_ne_of_ne (fun he : v = w₂ => by rw [he, G.irrefl] at hw2; cases hw2)
      exact (mem_orderedEdges_iff G w₂ v).mpr ⟨by omega, G.symm v w₂ ▸ hw2⟩
  have hg_ne : g1 ≠ g2 := fun heq => by
    dsimp only [g1, g2] at heq; split_ifs at heq with h1 h2
    · exact hne (congrArg Prod.snd heq)
    · have h1v := congrArg (fun p : Fin n × Fin n => p.1.val) heq
      have h2v := congrArg (fun p : Fin n × Fin n => p.2.val) heq
      dsimp only at h1v h2v; omega
    · have h1v := congrArg (fun p : Fin n × Fin n => p.1.val) heq
      have h2v := congrArg (fun p : Fin n × Fin n => p.2.val) heq
      dsimp only at h1v h2v; omega
    · exact hne (congrArg Prod.fst heq)
  unfold crossingCount at hzero; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at hzero
  have hs1 : g1.1 ≠ g1.2 := by
    dsimp only [g1]; split_ifs with h
    · exact Fin.ne_of_lt h
    · intro (he : w₁ = v); rw [he, G.irrefl] at hw1; cases hw1
  have hs2 : g2.1 ≠ g2.2 := by
    dsimp only [g2]; split_ifs with h
    · exact Fin.ne_of_lt h
    · intro (he : w₂ = v); rw [he, G.irrefl] at hw2; cases hw2
  have hint : edgesIntersect pos g1 g2 = false := by
    rcases mem_allUnorderedPairs_of_ne_local _ hg1_mem hg2_mem hg_ne with hm | hm
    · exact Bool.eq_false_iff.mpr (hzero (g1, g2) hm)
    · rw [edgesIntersect_symm_local pos g1 g2 hs1 hs2]
      exact Bool.eq_false_iff.mpr (hzero (g2, g1) hm)
  by_contra hbad
  have hbt := Bool.eq_true_of_not_eq_false hbad
  have hnw1 : v ≠ w₁ := fun h => by subst h; simp [G.irrefl] at hw1
  have hnw2 : v ≠ w₂ := fun h => by subst h; simp [G.irrefl] at hw2
  by_cases hw1_lt : v.val < w₁.val <;> by_cases hw2_lt : v.val < w₂.val
  · simp only [g1, g2, hw1_lt, hw2_lt, ↓reduceIte] at hint
    unfold edgesIntersect at hint; simp [hbt] at hint
  · simp only [g1, g2, hw1_lt, hw2_lt, ↓reduceIte] at hint
    unfold edgesIntersect at hint; simp [hnw2, hbt] at hint
  · simp only [g1, g2, hw1_lt, hw2_lt, ↓reduceIte] at hint
    unfold edgesIntersect at hint; simp [hnw1.symm, hne, hbt] at hint
  · simp only [g1, g2, hw1_lt, hw2_lt, ↓reduceIte] at hint
    unfold edgesIntersect at hint; simp [hnw1.symm, hne, hnw2, hbt] at hint

private theorem orig_orig_noCross {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (hval : ValidDrawing G pos) (hzero : crossingCount G pos = 0)
    (_hinj : ∀ u v : Fin (gjsReduceDegVerts G pos), u ≠ v → reducePosR G pos u ≠ reducePosR G pos v)
    (u₁ w₁ u₂ w₂ : Fin n) (hw1 : G.adj u₁ w₁ = true) (hw2 : G.adj u₂ w₂ = true)
    (e₁ e₂ : Fin (gjsReduceDegVerts G pos) × Fin (gjsReduceDegVerts G pos))
    (hne : e₁ ≠ e₂) (he1_lt : e₁.1.val < e₁.2.val) (he2_lt : e₂.1.val < e₂.2.val)
    (h1dir : (e₁.1 = reduceDegEndPt G pos u₁ w₁ ∧ e₁.2 = reduceDegEndPt G pos w₁ u₁) ∨
      (e₁.1 = reduceDegEndPt G pos w₁ u₁ ∧ e₁.2 = reduceDegEndPt G pos u₁ w₁))
    (h2dir : (e₂.1 = reduceDegEndPt G pos u₂ w₂ ∧ e₂.2 = reduceDegEndPt G pos w₂ u₂) ∨
      (e₂.1 = reduceDegEndPt G pos w₂ u₂ ∧ e₂.2 = reduceDegEndPt G pos u₂ w₂)) :
    ratEdgesIntersect (reducePosR G pos) e₁ e₂ = false := by
  have hue1 : u₁ ≠ w₁ := fun h => by subst h; simp [G.irrefl] at hw1
  have hue2 : u₂ ≠ w₂ := fun h => by subst h; simp [G.irrefl] at hw2
  have hpair_ne : (u₁, w₁) ≠ (u₂, w₂) ∧ (u₁, w₁) ≠ (w₂, u₂) := by
    constructor <;> intro heq
    · have h1u : u₁ = u₂ := congrArg Prod.fst heq
      have h1w : w₁ = w₂ := congrArg Prod.snd heq
      subst h1u h1w
      rcases h1dir with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h2dir with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact hne (Prod.ext (h1.trans h3.symm) (h2.trans h4.symm))
      · have := congrArg Fin.val (h1.trans h4.symm); have := congrArg Fin.val (h2.trans h3.symm); omega
      · have := congrArg Fin.val (h1.trans h4.symm); have := congrArg Fin.val (h2.trans h3.symm); omega
      · exact hne (Prod.ext (h1.trans h3.symm) (h2.trans h4.symm))
    · have h1u : u₁ = w₂ := congrArg Prod.fst heq
      have h1w : w₁ = u₂ := congrArg Prod.snd heq
      subst h1u h1w
      rcases h1dir with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h2dir with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · have := congrArg Fin.val (h1.trans h4.symm); have := congrArg Fin.val (h2.trans h3.symm); omega
      · exact hne (Prod.ext (h1.trans h3.symm) (h2.trans h4.symm))
      · exact hne (Prod.ext (h1.trans h3.symm) (h2.trans h4.symm))
      · have := congrArg Fin.val (h1.trans h4.symm); have := congrArg Fin.val (h2.trans h3.symm); omega
  have hshared_vec_contra : ∀ (v a b : Fin n), G.adj v a = true → G.adj v b = true → a ≠ b →
      ∀ (c₁ c₂ : Rat), 0 < c₁ → 0 < c₂ →
      c₁ * ((gpToRat (pos a)).x - (gpToRat (pos v)).x) =
        c₂ * ((gpToRat (pos b)).x - (gpToRat (pos v)).x) →
      c₁ * ((gpToRat (pos a)).y - (gpToRat (pos v)).y) =
        c₂ * ((gpToRat (pos b)).y - (gpToRat (pos v)).y) →
      False := by
    intro v a b hva hvb hab c1 c2 hc1 hc2 hx hy
    have hvb_ne : pos v ≠ pos b := hval.1 v b (fun h => by subst h; simp [G.irrefl] at hvb)
    have hκ : 0 < c2 / c1 := div_pos hc2 hc1
    have hx' : ((pos a).x : Rat) - ((pos v).x : Rat) = (c2 / c1) * (((pos b).x : Rat) - ((pos v).x : Rat)) := by
      have hc1_ne : c1 ≠ 0 := ne_of_gt hc1
      calc ((pos a).x : Rat) - (pos v).x = (c1 * ((gpToRat (pos a)).x - (gpToRat (pos v)).x)) / c1 := by
            unfold gpToRat; dsimp only; field_simp
        _ = (c2 * ((gpToRat (pos b)).x - (gpToRat (pos v)).x)) / c1 := by rw [hx]
        _ = (c2 / c1) * (((pos b).x : Rat) - ((pos v).x : Rat)) := by unfold gpToRat; dsimp only; ring
    have hy' : ((pos a).y : Rat) - ((pos v).y : Rat) = (c2 / c1) * (((pos b).y : Rat) - ((pos v)).y) := by
      have hc1_ne : c1 ≠ 0 := ne_of_gt hc1
      calc ((pos a).y : Rat) - (pos v).y = (c1 * ((gpToRat (pos a)).y - (gpToRat (pos v)).y)) / c1 := by
            unfold gpToRat; dsimp only; field_simp
        _ = (c2 * ((gpToRat (pos b)).y - (gpToRat (pos v)).y)) / c1 := by rw [hy]
        _ = (c2 / c1) * (((pos b).y : Rat) - ((pos v).y : Rat)) := by unfold gpToRat; dsimp only; ring
    have hf := edgesIntersect_shared_false G pos hzero hva hvb hab
    rw [segsOverlapAtShared_of_pos_ratScale (pos v) (pos a) (pos b) hκ hx' hy' hvb_ne] at hf
    cases hf
  by_contra htrue
  have hi := Bool.eq_true_of_not_eq_false htrue
  rcases ratEdgesIntersect_cases (reducePosR G pos) hi with ⟨s, o₁, o₂, ⟨hs1, hs2⟩, hov⟩ |
      ⟨h11, h12, h21, h22, hdj⟩
  · have hown1 : ∃ v w : Fin n, G.adj v w = true ∧ ((v = u₁ ∧ w = w₁) ∨ (v = w₁ ∧ w = u₁)) ∧
        s = reduceDegEndPt G pos v w ∧ o₁ = reduceDegEndPt G pos w v := by
      rcases h1dir with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hs1 with hs | hs
      · exact ⟨u₁, w₁, hw1, Or.inl ⟨rfl, rfl⟩, (congrArg Prod.fst hs).symm.trans h1,
          (congrArg Prod.snd hs).symm.trans h2⟩
      · exact ⟨w₁, u₁, G.symm u₁ w₁ ▸ hw1, Or.inr ⟨rfl, rfl⟩, (congrArg Prod.snd hs).symm.trans h2,
          (congrArg Prod.fst hs).symm.trans h1⟩
      · exact ⟨w₁, u₁, G.symm u₁ w₁ ▸ hw1, Or.inr ⟨rfl, rfl⟩,
          (congrArg Prod.fst hs).symm.trans h1, (congrArg Prod.snd hs).symm.trans h2⟩
      · exact ⟨u₁, w₁, hw1, Or.inl ⟨rfl, rfl⟩, (congrArg Prod.snd hs).symm.trans h2,
          (congrArg Prod.fst hs).symm.trans h1⟩
    have hown2 : ∃ v' w' : Fin n, G.adj v' w' = true ∧ ((v' = u₂ ∧ w' = w₂) ∨ (v' = w₂ ∧ w' = u₂)) ∧
        s = reduceDegEndPt G pos v' w' ∧ o₂ = reduceDegEndPt G pos w' v' := by
      rcases h2dir with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hs2 with hs | hs
      · exact ⟨u₂, w₂, hw2, Or.inl ⟨rfl, rfl⟩, (congrArg Prod.fst hs).symm.trans h1,
          (congrArg Prod.snd hs).symm.trans h2⟩
      · exact ⟨w₂, u₂, G.symm u₂ w₂ ▸ hw2, Or.inr ⟨rfl, rfl⟩, (congrArg Prod.snd hs).symm.trans h2,
          (congrArg Prod.fst hs).symm.trans h1⟩
      · exact ⟨w₂, u₂, G.symm u₂ w₂ ▸ hw2, Or.inr ⟨rfl, rfl⟩, (congrArg Prod.fst hs).symm.trans h1,
          (congrArg Prod.snd hs).symm.trans h2⟩
      · exact ⟨u₂, w₂, hw2, Or.inl ⟨rfl, rfl⟩, (congrArg Prod.snd hs).symm.trans h2,
          (congrArg Prod.fst hs).symm.trans h1⟩
    rcases hown1 with ⟨v₁, w₁', hv1w, hvw1, hs_v1, ho1_v1⟩
    have ⟨v₂, w₂', hv2w, hvw2, hs_v2, ho2_v2⟩ := hown2
    have hveq : v₁ = v₂ := ownsRedVert_inj G pos (hs_v1 ▸ endPt_owns G pos hv1w) (hs_v2 ▸ endPt_owns G pos hv2w)
    subst hveq
    have hw_ne : w₁' ≠ w₂' := fun heq => by
      subst heq
      rcases hvw1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hvw2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hpair_ne.1 (Prod.ext h1 h2)
      · exact hpair_ne.2 (Prod.ext h1 h2)
      · exact hpair_ne.2 (Prod.ext h2 h1)
      · exact hpair_ne.1 (Prod.ext h2 h1)
    obtain ⟨hL1, _, s1, hs1b, hs1_5, hs1_no, hp1_eq⟩ := reducePosR_endPt_param G pos hval hv1w
    obtain ⟨_, _, s1', hs1'b, _, _, hp1'_eq⟩ := reducePosR_endPt_param G pos hval (G.symm v₁ w₁' ▸ hv1w)
    obtain ⟨hL2, _, s2, hs2b, hs2_5, hs2_no, hp2_eq⟩ := reducePosR_endPt_param G pos hval hv2w
    obtain ⟨_, _, s2', hs2'b, _, _, hp2'_eq⟩ := reducePosR_endPt_param G pos hval (G.symm v₁ w₂' ▸ hv2w)
    by_cases h5 : 5 ≤ deg G v₁
    · have hs1_p : 0 < s1 := by rw [(hs1_5 h5).1]; exact div_pos (reduceRadR_bounds pos).2.1 hL1
      have hs2_p : 0 < s2 := by rw [(hs2_5 h5).1]; exact div_pos (reduceRadR_bounds pos).2.1 hL2
      have hpos_eq : reducePosR G pos (reduceDegEndPt G pos v₁ w₁') =
          reducePosR G pos (reduceDegEndPt G pos v₁ w₂') := by rw [← hs_v1, ← hs_v2]
      rw [hp1_eq, hp2_eq] at hpos_eq
      have hx : s1 * ((gpToRat (pos w₁')).x - (gpToRat (pos v₁)).x) =
          s2 * ((gpToRat (pos w₂')).x - (gpToRat (pos v₁)).x) := by
        have := congrArg RatPoint.x hpos_eq; dsimp only at this; linarith
      have hy : s1 * ((gpToRat (pos w₁')).y - (gpToRat (pos v₁)).y) =
          s2 * ((gpToRat (pos w₂')).y - (gpToRat (pos v₁)).y) := by
        have := congrArg RatPoint.y hpos_eq; dsimp only at this; linarith
      exact hshared_vec_contra v₁ w₁' w₂' hv1w hv2w hw_ne s1 s2 hs1_p hs2_p hx hy
    · have hs1_0 : s1 = 0 := hs1_no h5
      have hs2_0 : s2 = 0 := hs2_no h5
      obtain ⟨lam, hlam, hox, hoy⟩ := ratSegsOverlapAtShared_pos_scale
        (reducePosR G pos s) (reducePosR G pos o₁) (reducePosR G pos o₂) hov
      rw [hs_v1, ho1_v1, ho2_v2, hp1_eq, hp1'_eq, hp2'_eq, hs1_0] at hox hoy
      have hx' : (1 - s1') * ((gpToRat (pos w₁')).x - (gpToRat (pos v₁)).x) =
          (lam * (1 - s2')) * ((gpToRat (pos w₂')).x - (gpToRat (pos v₁)).x) := by linarith
      have hy' : (1 - s1') * ((gpToRat (pos w₁')).y - (gpToRat (pos v₁)).y) =
          (lam * (1 - s2')) * ((gpToRat (pos w₂')).y - (gpToRat (pos v₁)).y) := by linarith
      exact hshared_vec_contra v₁ w₁' w₂' hv1w hv2w hw_ne (1 - s1') (lam * (1 - s2'))
        (by linarith [hs1'b.2]) (mul_pos hlam (by linarith [hs2'b.2])) hx' hy'
  · obtain ⟨se1, se2, hse1_0, hse1_1, hse2_0, hse2_1, hqx, hqy⟩ :=
      ratDisjointSegsIntersect_exists_common _ _ _ _ hdj
    have hnorm : ∀ (a b : Fin n) (hadj : G.adj a b = true)
        (e : Fin (gjsReduceDegVerts G pos) × Fin (gjsReduceDegVerts G pos)) (se : Rat),
        0 ≤ se → se ≤ 1 →
        ((e.1 = reduceDegEndPt G pos a b ∧ e.2 = reduceDegEndPt G pos b a) ∨
         (e.1 = reduceDegEndPt G pos b a ∧ e.2 = reduceDegEndPt G pos a b)) →
        ∃ lam : Rat, 0 ≤ lam ∧ lam ≤ 1 ∧
          (1 - se) * (reducePosR G pos e.1).x + se * (reducePosR G pos e.2).x =
            (1 - lam) * (gpToRat (pos a)).x + lam * (gpToRat (pos b)).x ∧
          (1 - se) * (reducePosR G pos e.1).y + se * (reducePosR G pos e.2).y =
            (1 - lam) * (gpToRat (pos a)).y + lam * (gpToRat (pos b)).y ∧
          (lam = 0 → se = 0 ∧ e.1 = reduceDegEndPt G pos a b ∧ ¬(5 ≤ deg G a) ∨
                     se = 1 ∧ e.2 = reduceDegEndPt G pos a b ∧ ¬(5 ≤ deg G a)) := by
      intro a b hadj e se hse0 hse1 hdir
      obtain ⟨hLa, _, sa, hsab, hsa5, hsan, hpa_eq⟩ := reducePosR_endPt_param G pos hval hadj
      obtain ⟨hLb, _, sb, hsbb, hsb5, hsbn, hpb_eq⟩ := reducePosR_endPt_param G pos hval (G.symm a b ▸ hadj)
      have hn_one_sa : 0 < 1 - sa := by linarith [hsab.2]
      have hn_one_sb : 0 < 1 - sb := by linarith [hsbb.2]
      rcases hdir with ⟨he1, he2⟩ | ⟨he1, he2⟩
      · refine ⟨(1 - se) * sa + se * (1 - sb), ?_, ?_, ?_, ?_, ?_⟩
        · exact add_nonneg (mul_nonneg (by linarith) hsab.1) (mul_nonneg hse0 hn_one_sb.le)
        · nlinarith [hsab.2, hsbb.1]
        · rw [he1, he2, hpa_eq, hpb_eq]; ring
        · rw [he1, he2, hpa_eq, hpb_eq]; ring
        · intro hlam0
          have ha_nn : 0 ≤ (1 - se) * sa := mul_nonneg (sub_nonneg.mpr hse1) hsab.1
          have hb_nn : 0 ≤ se * (1 - sb) := mul_nonneg hse0 hn_one_sb.le
          have h1 : (1 - se) * sa = 0 := by nlinarith
          have h2 : se * (1 - sb) = 0 := by nlinarith
          have hse_z : se = 0 := (mul_eq_zero.mp h2).resolve_right (ne_of_gt hn_one_sb)
          rw [hse_z, sub_zero, one_mul] at h1
          have hno5 : ¬(5 ≤ deg G a) := fun h5 => by
            have := (hsa5 h5).1; rw [h1] at this
            linarith [div_pos (reduceRadR_bounds pos).2.1 hLa]
          exact Or.inl ⟨hse_z, he1, hno5⟩
      · refine ⟨se * sa + (1 - se) * (1 - sb), ?_, ?_, ?_, ?_, ?_⟩
        · exact add_nonneg (mul_nonneg hse0 hsab.1) (mul_nonneg (by linarith) hn_one_sb.le)
        · nlinarith [hsab.2, hsbb.1]
        · rw [he1, he2, hpa_eq, hpb_eq]; ring
        · rw [he1, he2, hpa_eq, hpb_eq]; ring
        · intro hlam0
          have ha_nn : 0 ≤ se * sa := mul_nonneg hse0 hsab.1
          have hb_nn : 0 ≤ (1 - se) * (1 - sb) := mul_nonneg (sub_nonneg.mpr hse1) hn_one_sb.le
          have h1 : se * sa = 0 := by nlinarith
          have h2 : (1 - se) * (1 - sb) = 0 := by nlinarith
          have hse_o : se = 1 := by linarith [(mul_eq_zero.mp h2).resolve_right (ne_of_gt hn_one_sb)]
          rw [hse_o, one_mul] at h1
          have hno5 : ¬(5 ≤ deg G a) := fun h5 => by
            have := (hsa5 h5).1; rw [h1] at this
            linarith [div_pos (reduceRadR_bounds pos).2.1 hLa]
          exact Or.inr ⟨hse_o, he2, hno5⟩
    have hflip : ∀ (a b : Fin n) (hadj : G.adj a b = true)
        (e : Fin (gjsReduceDegVerts G pos) × Fin (gjsReduceDegVerts G pos)) (se : Rat),
        0 ≤ se → se ≤ 1 →
        ((e.1 = reduceDegEndPt G pos a b ∧ e.2 = reduceDegEndPt G pos b a) ∨
         (e.1 = reduceDegEndPt G pos b a ∧ e.2 = reduceDegEndPt G pos a b)) →
        (e.1 = reduceDegEndPt G pos b a ∧ e.2 = reduceDegEndPt G pos a b) ∨
        (e.1 = reduceDegEndPt G pos a b ∧ e.2 = reduceDegEndPt G pos b a) := fun _ _ _ _ _ _ _ h => h.symm
    have hshared_disj_contra : ∀ (v a b : Fin n), G.adj v a = true → G.adj v b = true → a ≠ b →
        ((e₁.1 = reduceDegEndPt G pos v a ∧ e₁.2 = reduceDegEndPt G pos a v) ∨
         (e₁.1 = reduceDegEndPt G pos a v ∧ e₁.2 = reduceDegEndPt G pos v a)) →
        ((e₂.1 = reduceDegEndPt G pos v b ∧ e₂.2 = reduceDegEndPt G pos b v) ∨
         (e₂.1 = reduceDegEndPt G pos b v ∧ e₂.2 = reduceDegEndPt G pos v b)) → False := by
      intro v a b hva hvb hab hd1 hd2
      obtain ⟨l1, hl1_0, hl1_1, hx1, hy1, hl1_z⟩ := hnorm v a hva e₁ se1 hse1_0 hse1_1 hd1
      obtain ⟨l2, hl2_0, hl2_1, hx2, hy2, hl2_z⟩ := hnorm v b hvb e₂ se2 hse2_0 hse2_1 hd2
      have hqx' : l1 * ((gpToRat (pos a)).x - (gpToRat (pos v)).x) =
          l2 * ((gpToRat (pos b)).x - (gpToRat (pos v)).x) := by linarith
      have hqy' : l1 * ((gpToRat (pos a)).y - (gpToRat (pos v)).y) =
          l2 * ((gpToRat (pos b)).y - (gpToRat (pos v)).y) := by linarith
      by_cases hl1p : l1 = 0
      · obtain ⟨_, _, sa0, _, _, hsan0, hpa_eq0⟩ := reducePosR_endPt_param G pos hval hva
        have hse1_pt : reducePosR G pos e₁.1 = gpToRat (pos v) ∨
            reducePosR G pos e₁.2 = gpToRat (pos v) := by
          rcases hl1_z hl1p with ⟨_, hpt, hno5⟩ | ⟨_, hpt, hno5⟩
          · left; rw [hpt, hpa_eq0, hsan0 hno5]; simp [gpToRat]
          · right; rw [hpt, hpa_eq0, hsan0 hno5]; simp [gpToRat]
        have hl2p : l2 = 0 := by
          rw [hl1p, zero_mul] at hqx' hqy'
          have hvb_ne : gpToRat (pos v) ≠ gpToRat (pos b) := fun heq =>
            hval.1 v b (fun h => by subst h; simp [G.irrefl] at hvb) (by
              have hx'' : (pos v).x = (pos b).x := Int.cast_injective (congrArg RatPoint.x heq)
              have hy'' : (pos v).y = (pos b).y := Int.cast_injective (congrArg RatPoint.y heq)
              exact congrArg₂ GridPoint.mk hx'' hy'')
          by_contra hl2_ne
          have hpx : (gpToRat (pos b)).x = (gpToRat (pos v)).x := by
            linarith [(mul_eq_zero.mp hqx'.symm).resolve_left hl2_ne]
          have hpy : (gpToRat (pos b)).y = (gpToRat (pos v)).y := by
            linarith [(mul_eq_zero.mp hqy'.symm).resolve_left hl2_ne]
          exact hvb_ne (congrArg₂ RatPoint.mk hpx.symm hpy.symm)
        rcases hl1_z hl1p with ⟨_, hp1, hn1⟩ | ⟨_, hp1, hn1⟩ <;>
          rcases hl2_z hl2p with ⟨_, hp2, hn2⟩ | ⟨_, hp2, hn2⟩
        · have h1 := (reduceDegEndPt_loc G pos hva).2 hn1
          have h2 := (reduceDegEndPt_loc G pos hvb).2 hn2
          exact h11 (hp1.trans (Fin.ext (h1.trans h2.symm)) |>.trans hp2.symm)
        · have h1 := (reduceDegEndPt_loc G pos hva).2 hn1
          have h2 := (reduceDegEndPt_loc G pos hvb).2 hn2
          exact h12 (hp1.trans (Fin.ext (h1.trans h2.symm)) |>.trans hp2.symm)
        · have h1 := (reduceDegEndPt_loc G pos hva).2 hn1
          have h2 := (reduceDegEndPt_loc G pos hvb).2 hn2
          exact h21 (hp1.trans (Fin.ext (h1.trans h2.symm)) |>.trans hp2.symm)
        · have h1 := (reduceDegEndPt_loc G pos hva).2 hn1
          have h2 := (reduceDegEndPt_loc G pos hvb).2 hn2
          exact h22 (hp1.trans (Fin.ext (h1.trans h2.symm)) |>.trans hp2.symm)
      · have hl1_gt : 0 < l1 := lt_of_le_of_ne hl1_0 (Ne.symm hl1p)
        have hl2_gt : 0 < l2 := by
          by_contra hle; have hl2_z' : l2 = 0 := by linarith
          rw [hl2_z', zero_mul] at hqx' hqy'
          have hva_ne : gpToRat (pos v) ≠ gpToRat (pos a) := fun heq =>
            hval.1 v a (fun h => by subst h; simp [G.irrefl] at hva) (by
              have hx'' : (pos v).x = (pos a).x := Int.cast_injective (congrArg RatPoint.x heq)
              have hy'' : (pos v).y = (pos a).y := Int.cast_injective (congrArg RatPoint.y heq)
              exact congrArg₂ GridPoint.mk hx'' hy'')
          have hpx : (gpToRat (pos a)).x = (gpToRat (pos v)).x := by
            linarith [(mul_eq_zero.mp hqx').resolve_left hl1p]
          have hpy : (gpToRat (pos a)).y = (gpToRat (pos v)).y := by
            linarith [(mul_eq_zero.mp hqy').resolve_left hl1p]
          exact hva_ne (congrArg₂ RatPoint.mk hpx.symm hpy.symm)
        exact hshared_vec_contra v a b hva hvb hab l1 l2 hl1_gt hl2_gt hqx' hqy'
    by_cases h11_g : u₁ = u₂
    · subst h11_g
      exact hshared_disj_contra u₁ w₁ w₂ hw1 hw2 (fun h => hpair_ne.1 (Prod.ext rfl h)) h1dir h2dir
    · by_cases h12_g : u₁ = w₂
      · subst h12_g
        exact hshared_disj_contra u₁ w₁ u₂ hw1 (G.symm u₂ u₁ ▸ hw2)
          (fun h => hpair_ne.2 (Prod.ext rfl h)) h1dir h2dir.symm
      · by_cases h21_g : w₁ = u₂
        · subst h21_g
          exact hshared_disj_contra w₁ u₁ w₂ (G.symm u₁ w₁ ▸ hw1) hw2
            (fun h => hpair_ne.2 (Prod.ext h rfl)) h1dir.symm h2dir
        · by_cases h22_g : w₁ = w₂
          · subst h22_g
            exact hshared_disj_contra w₁ u₁ u₂ (G.symm u₁ w₁ ▸ hw1) (G.symm u₂ w₁ ▸ hw2)
              (fun h => hpair_ne.1 (Prod.ext h rfl)) h1dir.symm h2dir.symm
          · obtain ⟨l1, hl1_0, hl1_1, hx1, hy1, _⟩ := hnorm u₁ w₁ hw1 e₁ se1 hse1_0 hse1_1 h1dir
            obtain ⟨l2, hl2_0, hl2_1, hx2, hy2, _⟩ := hnorm u₂ w₂ hw2 e₂ se2 hse2_0 hse2_1 h2dir
            have hdj_gp := disjointSegsIntersect_of_common_rat (pos u₁) (pos w₁) (pos u₂) (pos w₂)
              (hval.1 u₁ w₁ hue1) (hval.1 u₂ w₂ hue2) hl1_0 hl1_1 hl2_0 hl2_1
              (by unfold gpToRat at hx1 hx2; linarith) (by unfold gpToRat at hy1 hy2; linarith)
            let g1 : Fin n × Fin n := if u₁.val < w₁.val then (u₁, w₁) else (w₁, u₁)
            let g2 : Fin n × Fin n := if u₂.val < w₂.val then (u₂, w₂) else (w₂, u₂)
            have hg1_mem : g1 ∈ orderedEdges G := by
              dsimp only [g1]; split_ifs with h
              · exact (mem_orderedEdges_iff G u₁ w₁).mpr ⟨h, hw1⟩
              · exact (mem_orderedEdges_iff G w₁ u₁).mpr
                  ⟨by have := Fin.val_ne_of_ne hue1; omega, G.symm u₁ w₁ ▸ hw1⟩
            have hg2_mem : g2 ∈ orderedEdges G := by
              dsimp only [g2]; split_ifs with h
              · exact (mem_orderedEdges_iff G u₂ w₂).mpr ⟨h, hw2⟩
              · exact (mem_orderedEdges_iff G w₂ u₂).mpr
                  ⟨by have := Fin.val_ne_of_ne hue2; omega, G.symm u₂ w₂ ▸ hw2⟩
            have hg_ne : g1 ≠ g2 := by
              dsimp only [g1, g2]; split_ifs <;>
                intro heq <;> first
                  | exact h11_g (congrArg Prod.fst heq)
                  | exact h12_g (congrArg Prod.fst heq)
                  | exact h21_g (congrArg Prod.fst heq)
                  | exact h22_g (congrArg Prod.fst heq)
            have hnd1 : g1.1 ≠ g1.2 := by dsimp only [g1]; split_ifs <;> first | exact hue1 | exact hue1.symm
            have hnd2 : g2.1 ≠ g2.2 := by dsimp only [g2]; split_ifs <;> first | exact hue2 | exact hue2.symm
            have hint0 : edgesIntersect pos g1 g2 = false := by
              unfold crossingCount at hzero
              rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at hzero
              rcases mem_allUnorderedPairs_of_ne_local _ hg1_mem hg2_mem hg_ne with hm | hm
              · exact Bool.eq_false_iff.mpr (hzero (g1, g2) hm)
              · rw [edgesIntersect_symm_local pos g1 g2 hnd1 hnd2]
                exact Bool.eq_false_iff.mpr (hzero (g2, g1) hm)
            have hdj_g : disjointSegsIntersect (pos g1.1) (pos g1.2) (pos g2.1) (pos g2.2) = true := by
              dsimp only [g1, g2]; split_ifs
              · exact hdj_gp
              · exact disjointSegsIntersect_of_common_rat (pos u₁) (pos w₁) (pos w₂) (pos u₂)
                  (hval.1 u₁ w₁ hue1) (hval.1 w₂ u₂ hue2.symm) hl1_0 hl1_1
                  (sub_nonneg.mpr hl2_1) (by linarith)
                  (by unfold gpToRat at hx1 hx2; linarith) (by unfold gpToRat at hy1 hy2; linarith)
              · exact disjointSegsIntersect_of_common_rat (pos w₁) (pos u₁) (pos u₂) (pos w₂)
                  (hval.1 w₁ u₁ hue1.symm) (hval.1 u₂ w₂ hue2) (sub_nonneg.mpr hl1_1) (by linarith)
                  hl2_0 hl2_1
                  (by unfold gpToRat at hx1 hx2; linarith) (by unfold gpToRat at hy1 hy2; linarith)
              · exact disjointSegsIntersect_of_common_rat (pos w₁) (pos u₁) (pos w₂) (pos u₂)
                  (hval.1 w₁ u₁ hue1.symm) (hval.1 w₂ u₂ hue2.symm)
                  (sub_nonneg.mpr hl1_1) (by linarith) (sub_nonneg.mpr hl2_1) (by linarith)
                  (by unfold gpToRat at hx1 hx2; linarith) (by unfold gpToRat at hy1 hy2; linarith)
            have hn11 : g1.1 ≠ g2.1 := by dsimp only [g1, g2]; split_ifs <;> assumption
            have hn12 : g1.1 ≠ g2.2 := by dsimp only [g1, g2]; split_ifs <;> assumption
            have hn21 : g1.2 ≠ g2.1 := by dsimp only [g1, g2]; split_ifs <;> assumption
            have hn22 : g1.2 ≠ g2.2 := by dsimp only [g1, g2]; split_ifs <;> assumption
            unfold edgesIntersect at hint0
            simp only [beq_iff_eq, hn11, hn12, hn21, hn22, ↓reduceIte] at hint0
            rw [hdj_g] at hint0; cases hint0

/-- `reducePosR G pos` has zero rational edge crossings (`ratCrossingCount = 0`). -/
theorem gjsReduceDegTo4_ratCrossingZero {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (hval : ValidDrawing G pos) (hzero : crossingCount G pos = 0) :
    ratCrossingCount (gjsReduceDegTo4 G pos) (reducePosR G pos) = 0 := by
  have hinj := (gjsReduceDegTo4_validRatDrawing G pos hval hzero).1
  unfold ratCrossingCount; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro ⟨e₁, e₂⟩ hmem
  obtain ⟨he1, he2, hne⟩ := allUnorderedPairs_mem_ne (orderedEdges_nodup _) hmem
  have he1_lt : e₁.1.val < e₁.2.val := ((mem_orderedEdges_iff _ _ _).mp he1).1
  have he2_lt : e₂.1.val < e₂.2.val := ((mem_orderedEdges_iff _ _ _).mp he2).1
  have h1ne : e₁.1 ≠ e₁.2 := Fin.ne_of_lt he1_lt
  have h2ne : e₂.1 ≠ e₂.2 := Fin.ne_of_lt he2_lt
  rw [Bool.not_eq_true]
  rcases mem_orderedEdges_reduce_isRed G pos he1 with
    ⟨v₁, h5_1, t₁, a₁, b₁, hab1, hlt1, h1dir⟩ | ⟨u₁, w₁, hw1, h1dir⟩
  · rcases mem_orderedEdges_reduce_isRed G pos he2 with
      ⟨v₂, h5_2, t₂, a₂, b₂, hab2, hlt2, h2dir⟩ | ⟨u₂, w₂, hw2, h2dir⟩
    · by_cases hveq : v₁ = v₂
      · subst hveq
        rcases le_total t₁.val t₂.val with htle | htle
        · exact h3_pair_same_vertex_noCross G pos hval hzero v₁ h5_1 t₁ t₂ a₁ b₁ a₂ b₂
            hab1 hab2 hlt1 hlt2 e₁ e₂ hne he1_lt he2_lt h1dir h2dir htle
        · rw [ratEdgesIntersect_symm _ e₁ e₂ h1ne h2ne]
          exact h3_pair_same_vertex_noCross G pos hval hzero v₁ h5_1 t₂ t₁ a₂ b₂ a₁ b₁
            hab2 hab1 hlt2 hlt1 e₂ e₁ hne.symm he2_lt he1_lt h2dir h1dir htle
      · have hR := reduceRadR_bounds pos
        have hsep : ∀ (w₁ : Fin (gjsReduceDegVerts G pos)), OwnsRedVert G pos w₁ v₁ →
            ∀ (w₂ : Fin (gjsReduceDegVerts G pos)), OwnsRedVert G pos w₂ v₂ →
            True := fun _ _ _ _ => trivial
        by_contra htrue; have hi := Bool.eq_true_of_not_eq_false htrue
        rcases ratEdgesIntersect_cases (reducePosR G pos) hi with ⟨s, o₁, o₂, ⟨hs1, hs2⟩, _⟩ |
            ⟨_, _, _, _, hdj⟩
        · have hs_1 : OwnsRedVert G pos s v₁ := by
            rcases hs1 with hs | hs <;> rcases h1dir with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · have : s = h3CopyVert G pos v₁ (vSlots G pos v₁).length (vSlots_length_le G pos v₁)
                  (vSlots_length_ge_5 G pos v₁ h5_1) t₁ a₁ := by cases hs; exact ha
              exact this ▸ Or.inr ⟨h5_1, t₁, a₁, rfl⟩
            · have : s = h3CopyVert G pos v₁ (vSlots G pos v₁).length (vSlots_length_le G pos v₁)
                  (vSlots_length_ge_5 G pos v₁ h5_1) t₁ b₁ := by cases hs; exact ha
              exact this ▸ Or.inr ⟨h5_1, t₁, b₁, rfl⟩
            · have : s = h3CopyVert G pos v₁ (vSlots G pos v₁).length (vSlots_length_le G pos v₁)
                  (vSlots_length_ge_5 G pos v₁ h5_1) t₁ b₁ := by cases hs; exact hb
              exact this ▸ Or.inr ⟨h5_1, t₁, b₁, rfl⟩
            · have : s = h3CopyVert G pos v₁ (vSlots G pos v₁).length (vSlots_length_le G pos v₁)
                  (vSlots_length_ge_5 G pos v₁ h5_1) t₁ a₁ := by cases hs; exact hb
              exact this ▸ Or.inr ⟨h5_1, t₁, a₁, rfl⟩
          have hs_2 : OwnsRedVert G pos s v₂ := by
            rcases hs2 with hs | hs <;> rcases h2dir with ⟨hc, hd⟩ | ⟨hc, hd⟩
            · have : s = h3CopyVert G pos v₂ (vSlots G pos v₂).length (vSlots_length_le G pos v₂)
                  (vSlots_length_ge_5 G pos v₂ h5_2) t₂ a₂ := by cases hs; exact hc
              exact this ▸ Or.inr ⟨h5_2, t₂, a₂, rfl⟩
            · have : s = h3CopyVert G pos v₂ (vSlots G pos v₂).length (vSlots_length_le G pos v₂)
                  (vSlots_length_ge_5 G pos v₂ h5_2) t₂ b₂ := by cases hs; exact hc
              exact this ▸ Or.inr ⟨h5_2, t₂, b₂, rfl⟩
            · have : s = h3CopyVert G pos v₂ (vSlots G pos v₂).length (vSlots_length_le G pos v₂)
                  (vSlots_length_ge_5 G pos v₂ h5_2) t₂ b₂ := by cases hs; exact hd
              exact this ▸ Or.inr ⟨h5_2, t₂, b₂, rfl⟩
            · have : s = h3CopyVert G pos v₂ (vSlots G pos v₂).length (vSlots_length_le G pos v₂)
                  (vSlots_length_ge_5 G pos v₂ h5_2) t₂ a₂ := by cases hs; exact hd
              exact this ▸ Or.inr ⟨h5_2, t₂, a₂, rfl⟩
          exact hveq (ownsRedVert_inj G pos hs_1 hs_2)
        · obtain ⟨s₁, s₂, hs1_0, hs1_1, hs2_0, hs2_1, hqx, hqy⟩ :=
            ratDisjointSegsIntersect_exists_common _ _ _ _ hdj
          let Q : RatPoint := ⟨(1 - s₁) * (reducePosR G pos e₁.1).x + s₁ * (reducePosR G pos e₁.2).x,
            (1 - s₁) * (reducePosR G pos e₁.1).y + s₁ * (reducePosR G pos e₁.2).y⟩
          have h1d : ratL1 (ratVec (gpToRat (pos v₁)) (reducePosR G pos e₁.1)) ≤ reduceRadR pos ∧
              ratL1 (ratVec (gpToRat (pos v₁)) (reducePosR G pos e₁.2)) ≤ reduceRadR pos := by
            rcases h1dir with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact ⟨ha ▸ ownsRedVert_dist_le G pos hval hzero (Or.inr ⟨h5_1, t₁, a₁, rfl⟩),
                hb ▸ ownsRedVert_dist_le G pos hval hzero (Or.inr ⟨h5_1, t₁, b₁, rfl⟩)⟩
            · exact ⟨ha ▸ ownsRedVert_dist_le G pos hval hzero (Or.inr ⟨h5_1, t₁, b₁, rfl⟩),
                hb ▸ ownsRedVert_dist_le G pos hval hzero (Or.inr ⟨h5_1, t₁, a₁, rfl⟩)⟩
          have h2d : ratL1 (ratVec (gpToRat (pos v₂)) (reducePosR G pos e₂.1)) ≤ reduceRadR pos ∧
              ratL1 (ratVec (gpToRat (pos v₂)) (reducePosR G pos e₂.2)) ≤ reduceRadR pos := by
            rcases h2dir with ⟨hc, hd⟩ | ⟨hc, hd⟩
            · exact ⟨hc ▸ ownsRedVert_dist_le G pos hval hzero (Or.inr ⟨h5_2, t₂, a₂, rfl⟩),
                hd ▸ ownsRedVert_dist_le G pos hval hzero (Or.inr ⟨h5_2, t₂, b₂, rfl⟩)⟩
            · exact ⟨hc ▸ ownsRedVert_dist_le G pos hval hzero (Or.inr ⟨h5_2, t₂, b₂, rfl⟩),
                hd ▸ ownsRedVert_dist_le G pos hval hzero (Or.inr ⟨h5_2, t₂, a₂, rfl⟩)⟩
          have hd1 := ratL1_convex_le _ _ _ hs1_0 hs1_1 h1d.1 h1d.2
          have hd2 := ratL1_convex_le _ _ _ hs2_0 hs2_1 h2d.1 h2d.2
          have hQ2 : Q = ⟨(1 - s₂) * (reducePosR G pos e₂.1).x + s₂ * (reducePosR G pos e₂.2).x,
              (1 - s₂) * (reducePosR G pos e₂.1).y + s₂ * (reducePosR G pos e₂.2).y⟩ := by
            unfold Q; congr 1
          change ratL1 (ratVec (gpToRat (pos v₁)) Q) ≤ reduceRadR pos at hd1
          rw [← hQ2] at hd2
          have h12 := ratL1_distinct_vertices pos hval.1 hveq
          have htri := ratL1_sub_tri' (gpToRat (pos v₁)) (gpToRat (pos v₂)) Q
          linarith [hR.2.2.2.1]
    · exact h3_orig_noCross G pos hval hzero hinj v₁ h5_1 t₁ a₁ b₁ hab1 hlt1 u₂ w₂ hw2 e₁ e₂ h1dir h2dir
  · rcases mem_orderedEdges_reduce_isRed G pos he2 with
      ⟨v₂, h5_2, t₂, a₂, b₂, hab2, hlt2, h2dir⟩ | ⟨u₂, w₂, hw2, h2dir⟩
    · rw [ratEdgesIntersect_symm _ e₁ e₂ h1ne h2ne]
      exact h3_orig_noCross G pos hval hzero hinj v₂ h5_2 t₂ a₂ b₂ hab2 hlt2 u₁ w₁ hw1 e₂ e₁ h2dir h1dir
    · exact orig_orig_noCross G pos hval hzero hinj u₁ w₁ u₂ w₂ hw1 hw2 e₁ e₂ hne he1_lt he2_lt h1dir h2dir

/-- Main geometric planarity theorem: `gjsReduceDegTo4 G pos` preserves `PlanarEmbedding` for
every valid crossing-free drawing `(G, pos)`. -/
theorem gjsReduceDegTo4_planar {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (hval : ValidDrawing G pos) (hzero : crossingCount G pos = 0) :
    PlanarEmbedding (gjsReduceDegTo4 G pos) :=
  planarEmbedding_of_ratDrawing (gjsReduceDegTo4 G pos) (reducePosR G pos)
    (gjsReduceDegTo4_validRatDrawing G pos hval hzero)
    (gjsReduceDegTo4_ratCrossingZero G pos hval hzero)

end PNP.GJS76ReducePlanarityCore

