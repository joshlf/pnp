/-
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 or MIT license; see LICENSE for details.
-/
import PNP.VSBRBalancedCompilation

/-!
# VSBR (1983) Main Depth-Reduction Theorems

This module compiles any well-formed `HomogArithDAG F n` (and, via Strassen homogenization, any
bounded-degree `ArithDAG F n`, `AlgCircuit F n`, or `GenAlgCirc F n`) into a degree-halving
`BalancedHomogDAG F n` (`vsbrCompile`) and lowers it to an equivalent binary `ArithDAG F n` of
multiplicative depth `≤ 3 * ceilLog2 d + 1`, binary depth `O(log d · log(s · d))`, and polynomial
size `poly(s, d)`.
-/

namespace PNP.VSBRMainTheorem

open scoped BigOperators
open PNP.AlgebraicNaturalProofsCore
open PNP.VSBRDepthReduction
open PNP.VSBRFrontierDecomp
open PNP.VSBRBalancedCompilation
open BalancedHomogDAG (degWires polyWires nodesValidFrom
  degWires_length polyWires_length degWires_getD_append_left polyWires_getD_append_left
  nodesValidFrom_append)

/-! ## Section 3: VSBR Balanced Compilation (`vsbrCompile`) -/

private theorem optionEquivLeft_rename_some_coeff_one {F : Type} [CommSemiring F] {n : Nat}
    (P : MvPolynomial (Fin n) F) :
    (MvPolynomial.optionEquivLeft F (Fin n) (MvPolynomial.rename some P)).coeff 1 = 0 := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, Polynomial.coeff_add, hp, hq, add_zero]
  | mul_X p i hp =>
      rw [map_mul, MvPolynomial.rename_X, map_mul,
        MvPolynomial.optionEquivLeft_X_some, Polynomial.coeff_mul_C, hp, zero_mul]

private theorem quotPoly_eq_zero_of_lt {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (hWF : C.WellFormed = true) {v w : Nat}
    (hv : v < C.gates.length) (hlt : C.gateDeg v < C.gateDeg w) :
    quotPoly C v w = 0 := by
  unfold quotPoly
  rw [substSingle_eq_rename_of_deg_lt C hWF hv hlt]
  exact optionEquivLeft_rename_some_coeff_one (C.wirePoly v)

private theorem frontierList_length_le {F : Type} {n : Nat} (C : HomogArithDAG F n) (m : Nat) :
    (frontierList C m).length ≤ C.gates.length := by
  unfold frontierList
  exact (List.length_filter_le _ _).trans (by simp [List.length_range])

private theorem nodup_sum_toFinset_filter {α M : Type} [DecidableEq α] [AddCommMonoid M]
    (l : List α) (hl : l.Nodup) (p : α → Bool) (f : α → M)
    (h0 : ∀ x ∈ l, p x = false → f x = 0) :
    ∑ x ∈ l.toFinset, f x = ((l.filter p).map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.nodup_cons] at hl
      rw [List.toFinset_cons, Finset.sum_insert (by simpa using hl.1)]
      have hih := ih hl.2 (fun y hy => h0 y (by simp [hy]))
      simp only [List.filter_cons]
      cases hpx : p x with
      | true => simp [hih]
      | false =>
          have hfx := h0 x (by simp) hpx
          simp [hfx, hih]

private theorem list_sum_flatten_map {α β M : Type} [AddCommMonoid M]
    (xs : List α) (g : α → List β) (f : β → M) :
    ((xs.flatMap g).map f).sum = (xs.map fun x => ((g x).map f).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem list_length_flatMap_le {α β : Type} (xs : List α) (g : α → List β) (K : Nat)
    (hg : ∀ x ∈ xs, (g x).length ≤ K) :
    (xs.flatMap g).length ≤ xs.length * K := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have hx := hg x (by simp)
      have hxs := ih (fun y hy => hg y (by simp [hy]))
      have : (xs.length + 1) * K = xs.length * K + K := by simp [Nat.add_mul]
      omega

private theorem sum_range_ite_le_one (k : Nat) :
    ∀ (ds : List Nat), ds.Nodup →
      (ds.map fun D => if k == D then 1 else 0).sum ≤ 1
  | [], _ => by simp
  | D :: ds, hnd => by
      simp only [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons]
      by_cases hD : k = D
      · have hzero : (ds.map fun E => if k == E then 1 else 0).sum = 0 := by
          have hmem : ∀ E ∈ ds, (if k == E then 1 else 0) = 0 := fun E hE => by
            have hne : k ≠ E := fun he => hnd.1 (hD ▸ he ▸ hE)
            simp [beq_false_of_ne hne]
          clear hD hnd
          induction ds with
          | nil => rfl
          | cons E es ihe =>
              simp only [List.map_cons, List.sum_cons, hmem E (by simp), Nat.zero_add]
              exact ihe (fun z hz => hmem z (by simp [hz]))
        simp only [beq_iff_eq.mpr hD, ↓reduceIte, hzero, Nat.add_zero]
        omega
      · simp only [beq_false_of_ne hD, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact sum_range_ite_le_one k ds hnd.2

private theorem list_range_sum_filter_eq_le {α : Type} (xs : List α) (key : α → Nat) (m : Nat) :
    ((List.range m).map fun D => (xs.filter fun x => key x == D).length).sum ≤ xs.length := by
  induction xs with
  | nil =>
      simp only [List.filter_nil, List.length_nil]
      have hz : ((List.range m).map fun _ : Nat => 0).sum = 0 := by
        induction (List.range m) <;> simp_all
      omega
  | cons x xs ih =>
      have hsplit : ∀ D, (xs.filter (fun y => key y == D)).length +
          (if key x == D then 1 else 0) = ((x :: xs).filter (fun y => key y == D)).length := by
        intro D
        simp only [List.filter_cons]
        by_cases hkx : key x = D
        · simp [beq_iff_eq.mpr hkx, Nat.add_comm]
        · simp [beq_false_of_ne hkx]
      have hsum_add :
          ((List.range m).map fun D => ((x :: xs).filter (fun y => key y == D)).length).sum =
          ((List.range m).map fun D => (xs.filter (fun y => key y == D)).length).sum +
          ((List.range m).map fun D => if key x == D then 1 else 0).sum := by
        clear ih
        induction (List.range m) with
        | nil => simp
        | cons D ds ihd =>
            simp only [List.map_cons, List.sum_cons, ihd, ← hsplit D]
            omega
      have hind := sum_range_ite_le_one (key x) (List.range m) List.nodup_range
      rw [hsum_add]
      simp only [List.length_cons]
      omega

private theorem foldr_max_append_single (xs : List Nat) (x M : Nat)
    (hxs : xs.foldr max 0 ≤ M) (hx : x ≤ M) :
    (xs ++ [x]).foldr max 0 ≤ M := by
  induction xs with
  | nil => simpa using hx
  | cons y ys ih =>
      simp only [List.cons_append, List.foldr_cons] at hxs ⊢
      exact max_le (le_trans (le_max_left _ _) hxs) (ih (le_trans (le_max_right _ _) hxs))

private def expandWireChildren {F : Type} {n : Nat} (C : HomogArithDAG F n)
    (wIdx qIdx : List Nat) (D z : Nat) : List (List Nat) :=
  let s := C.gates.length
  let qSlot (a b : Nat) := qIdx.getD (a * s + b) 0
  let wSlot (a : Nat) := wIdx.getD a 0
  if C.gateDeg z ≤ D / 2 then [[wSlot z]]
  else if C.gateDeg z ≤ 2 * (D / 2) then
    ((frontierList C (D / 2)).filter fun u => decide (C.gateDeg u ≤ C.gateDeg z)).map fun u =>
      [qSlot z u, wSlot (heavyChild C u), wSlot (lightChild C u)]
  else
    let m := (D + 1) / 2
    ((frontierList C m).filter fun u => decide (C.gateDeg u ≤ C.gateDeg z)).flatMap fun u =>
      let uH := heavyChild C u
      let uL := lightChild C u
      if C.gateDeg uH ≤ D / 2 then
        [[qSlot z u, wSlot uH, wSlot uL]]
      else
        ((frontierList C (D / 2)).filter fun u' => decide (C.gateDeg u' ≤ C.gateDeg uH)).map
          fun u' => [qSlot z u, qSlot uH u', wSlot (heavyChild C u'), wSlot (lightChild C u'), wSlot uL]

private theorem light_le_heavy_of_frontier {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) {u a b : Nat} (hu : u < C.gates.length)
    (hg : C.gates[u] = .mul a b) :
    C.gateDeg (lightChild C u) ≤ C.gateDeg (heavyChild C u) := by
  have hgd : C.gates.getD u (.zero 0) = .mul a b := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some, hg]
  dsimp only [heavyChild, lightChild]
  rw [hgd]
  dsimp only
  split_ifs <;> omega

private theorem expandWireChildren_spec {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (hWF : C.WellFormed = true)
    (degs : List Nat) (polys : List (MvPolynomial (Fin n) F))
    (wIdx qIdx : List Nat) (D : Nat) (hD2 : 2 ≤ D)
    (hw_ok : ∀ x < C.gates.length, C.gateDeg x ≤ D / 2 →
      wIdx.getD x 0 < degs.length ∧
      degs.getD (wIdx.getD x 0) 0 = C.gateDeg x ∧
      polys.getD (wIdx.getD x 0) 0 = C.wirePoly x)
    (hq_ok : ∀ a < C.gates.length, ∀ b < C.gates.length,
      1 ≤ C.gateDeg b → C.gateDeg b ≤ C.gateDeg a → C.gateDeg a < 2 * C.gateDeg b →
      C.gateDeg a - C.gateDeg b ≤ D / 2 →
      qIdx.getD (a * C.gates.length + b) 0 < degs.length ∧
      degs.getD (qIdx.getD (a * C.gates.length + b) 0) 0 = C.gateDeg a - C.gateDeg b ∧
      polys.getD (qIdx.getD (a * C.gates.length + b) 0) 0 = quotPoly C a b)
    {z : Nat} (hz : z < C.gates.length) (hzD : C.gateDeg z ≤ D) :
    let csList := expandWireChildren C wIdx qIdx D z
    csList.length ≤ max 1 (C.gates.length * C.gates.length) ∧
    (∀ cs ∈ csList,
      cs.length ≤ (if C.gateDeg z ≤ 2 * (D / 2) then 3 else 5) ∧
      (∀ c ∈ cs, c < degs.length ∧ degs.getD c 0 ≤ D / 2) ∧
      (cs.map fun c => degs.getD c 0).sum = C.gateDeg z) ∧
    (csList.map fun cs => (cs.map fun c => polys.getD c 0).prod).sum = C.wirePoly z := by
  dsimp only
  unfold expandWireChildren
  have hs1 : 1 ≤ C.gates.length := by
    have hwf := hWF
    simp only [HomogArithDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
    omega
  by_cases h1 : C.gateDeg z ≤ D / 2
  · simp only [h1, ↓reduceIte]
    have hok := hw_ok z hz h1
    refine ⟨by simp only [List.length_singleton, le_max_iff]; exact Or.inl (le_refl 1), ?_, ?_⟩
    · intro cs hcs
      simp only [List.mem_singleton] at hcs
      subst hcs
      refine ⟨by simp only [List.length_singleton]; split_ifs <;> omega, ?_, ?_⟩
      · intro c hc; simp only [List.mem_singleton] at hc; subst hc
        exact ⟨hok.1, hok.2.1.symm ▸ h1⟩
      · simp only [List.map_singleton, List.sum_singleton, hok.2.1]
    · simp only [List.map_singleton, List.prod_singleton, List.sum_singleton, hok.2.2]
  · simp only [h1, ↓reduceIte]
    have hm1_gt : D / 2 < C.gateDeg z := by omega
    by_cases h2 : C.gateDeg z ≤ 2 * (D / 2)
    · simp only [h2, ↓reduceIte]
      have hfl := frontierList_length_le C (D / 2)
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.length_map]
        calc ((frontierList C (D / 2)).filter _).length
            ≤ (frontierList C (D / 2)).length := List.length_filter_le _ _
          _ ≤ C.gates.length := hfl
          _ ≤ C.gates.length * C.gates.length := Nat.le_mul_of_pos_right _ hs1
          _ ≤ max 1 (C.gates.length * C.gates.length) := le_max_right _ _
      · intro cs hcs
        simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hcs
        obtain ⟨u, ⟨hu_mem, hu_le⟩, rfl⟩ := hcs
        obtain ⟨_, _, hu_lt, hg_u, hu_gt, _, hH_le, hL_le, huH_rel, huL_rel, hdeg_sum, _⟩ :=
          frontierList_spec C hWF hu_mem
        have hLH := light_le_heavy_of_frontier C hu_lt hg_u
        have huH_lt : heavyChild C u < C.gates.length := lt_trans huH_rel hu_lt
        have huL_lt : lightChild C u < C.gates.length := lt_trans huL_rel hu_lt
        have hD2_pos : 1 ≤ D / 2 := by omega
        have hq := hq_ok z hz u hu_lt (by omega) hu_le (by omega) (by omega)
        have hwH := hw_ok (heavyChild C u) huH_lt hH_le
        have hwL := hw_ok (lightChild C u) huL_lt hL_le
        refine ⟨by simp only [List.length_cons, List.length_nil]; omega, ?_, ?_⟩
        · intro c hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl
          · exact ⟨hq.1, hq.2.1.symm ▸ (by omega)⟩
          · exact ⟨hwH.1, hwH.2.1.symm ▸ hH_le⟩
          · exact ⟨hwL.1, hwL.2.1.symm ▸ hL_le⟩
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          rw [hq.2.1, hwH.2.1, hwL.2.1]
          omega
      · have hdecomp := vsbr_gate_decomp C hWF hz hm1_gt h2
        rw [hdecomp, nodup_sum_toFinset_filter (frontierList C (D / 2))
          (frontierList_nodup C (D / 2)) (fun u => decide (C.gateDeg u ≤ C.gateDeg z))]
        · simp only [List.map_map]
          congr 1
          refine List.map_congr_left fun u hu => ?_
          simp only [List.mem_filter, decide_eq_true_eq] at hu
          obtain ⟨_, _, hu_lt, _, hu_gt, _, hH_le, hL_le, huH_rel, huL_rel, _, _⟩ :=
            frontierList_spec C hWF hu.1
          have huH_lt : heavyChild C u < C.gates.length := lt_trans huH_rel hu_lt
          have huL_lt : lightChild C u < C.gates.length := lt_trans huL_rel hu_lt
          have hq := hq_ok z hz u hu_lt (by omega) hu.2 (by omega) (by omega)
          have hwH := hw_ok (heavyChild C u) huH_lt hH_le
          have hwL := hw_ok (lightChild C u) huL_lt hL_le
          simp only [Function.comp_apply, List.map_cons, List.map_nil, List.prod_cons,
            List.prod_nil, mul_one, hq.2.2, hwH.2.2, hwL.2.2, mul_assoc]
        · intro u hu hflt
          simp only [decide_eq_false_iff_not, not_le] at hflt
          rw [quotPoly_eq_zero_of_lt C hWF hz hflt, zero_mul, zero_mul]
    · simp only [h2, ↓reduceIte]
      have hz_eq_D : C.gateDeg z = D := by omega
      have hD_odd : 2 * (D / 2) + 1 = D := by omega
      have hm_lt : (D + 1) / 2 < C.gateDeg z := by omega
      have hz_2m : C.gateDeg z ≤ 2 * ((D + 1) / 2) := by omega
      have hflm := frontierList_length_le C ((D + 1) / 2)
      have hfld := frontierList_length_le C (D / 2)
      refine ⟨?_, ?_, ?_⟩
      · refine (list_length_flatMap_le _ _ C.gates.length fun u _ => ?_).trans ?_
        · split_ifs
          · simpa using hs1
          · simp only [List.length_map]
            exact (List.length_filter_le _ _).trans hfld
        · calc ((frontierList C ((D + 1) / 2)).filter _).length * C.gates.length
              ≤ (frontierList C ((D + 1) / 2)).length * C.gates.length :=
                Nat.mul_le_mul_right _ (List.length_filter_le _ _)
            _ ≤ C.gates.length * C.gates.length := Nat.mul_le_mul_right _ hflm
            _ ≤ max 1 (C.gates.length * C.gates.length) := le_max_right _ _
      · intro cs hcs
        simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq] at hcs
        obtain ⟨u, ⟨hu_mem, hu_le⟩, hcs_u⟩ := hcs
        obtain ⟨_, _, hu_lt, hg_u, hu_gt, _, hH_le, hL_le, huH_rel, huL_rel, hdeg_sum, _⟩ :=
          frontierList_spec C hWF hu_mem
        have hLH := light_le_heavy_of_frontier C hu_lt hg_u
        have huH_lt : heavyChild C u < C.gates.length := lt_trans huH_rel hu_lt
        have huL_lt : lightChild C u < C.gates.length := lt_trans huL_rel hu_lt
        have hq := hq_ok z hz u hu_lt (by omega) hu_le (by omega) (by omega)
        by_cases huH_half : C.gateDeg (heavyChild C u) ≤ D / 2
        · simp only [huH_half, ↓reduceIte] at hcs_u
          simp only [List.mem_singleton] at hcs_u
          subst hcs_u
          have huL_half : C.gateDeg (lightChild C u) ≤ D / 2 := by omega
          have hwH := hw_ok (heavyChild C u) huH_lt huH_half
          have hwL := hw_ok (lightChild C u) huL_lt huL_half
          refine ⟨by simp only [List.length_cons, List.length_nil]; omega, ?_, ?_⟩
          · intro c hc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl
            · exact ⟨hq.1, hq.2.1.symm ▸ (by omega)⟩
            · exact ⟨hwH.1, hwH.2.1.symm ▸ huH_half⟩
            · exact ⟨hwL.1, hwL.2.1.symm ▸ huL_half⟩
          · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
            rw [hq.2.1, hwH.2.1, hwL.2.1]
            omega
        · simp only [huH_half, ↓reduceIte] at hcs_u
          simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hcs_u
          obtain ⟨u', ⟨hu'_mem, hu'_le⟩, rfl⟩ := hcs_u
          obtain ⟨_, _, hu'_lt, _, hu'_gt, _, hH'_le, hL'_le, hu'H_rel, hu'L_rel, hdeg'_sum, _⟩ :=
            frontierList_spec C hWF hu'_mem
          have hu'H_lt : heavyChild C u' < C.gates.length := lt_trans hu'H_rel hu'_lt
          have hu'L_lt : lightChild C u' < C.gates.length := lt_trans hu'L_rel hu'_lt
          have huH_eq : C.gateDeg (heavyChild C u) = D / 2 + 1 := by omega
          have huL_half : C.gateDeg (lightChild C u) ≤ D / 2 := by omega
          have hq' := hq_ok (heavyChild C u) huH_lt u' hu'_lt (by omega) hu'_le (by omega) (by omega)
          have hwH' := hw_ok (heavyChild C u') hu'H_lt hH'_le
          have hwL' := hw_ok (lightChild C u') hu'L_lt hL'_le
          have hwL := hw_ok (lightChild C u) huL_lt huL_half
          refine ⟨by simp only [List.length_cons, List.length_nil]; omega, ?_, ?_⟩
          · intro c hc
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl | rfl | rfl | rfl
            · exact ⟨hq.1, hq.2.1.symm ▸ (by omega)⟩
            · exact ⟨hq'.1, hq'.2.1.symm ▸ (by omega)⟩
            · exact ⟨hwH'.1, hwH'.2.1.symm ▸ hH'_le⟩
            · exact ⟨hwL'.1, hwL'.2.1.symm ▸ hL'_le⟩
            · exact ⟨hwL.1, hwL.2.1.symm ▸ huL_half⟩
          · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
            rw [hq.2.1, hq'.2.1, hwH'.2.1, hwL'.2.1, hwL.2.1]
            omega
      · have hdecomp := vsbr_gate_decomp C hWF hz hm_lt hz_2m
        rw [hdecomp, nodup_sum_toFinset_filter (frontierList C ((D + 1) / 2))
          (frontierList_nodup C ((D + 1) / 2)) (fun u => decide (C.gateDeg u ≤ C.gateDeg z))]
        · rw [list_sum_flatten_map]
          congr 1
          refine List.map_congr_left fun u hu => ?_
          simp only [List.mem_filter, decide_eq_true_eq] at hu
          obtain ⟨_, _, hu_lt, hg_u, hu_gt, _, hH_le, hL_le, huH_rel, huL_rel, hdeg_sum, _⟩ :=
            frontierList_spec C hWF hu.1
          have hLH := light_le_heavy_of_frontier C hu_lt hg_u
          have huH_lt : heavyChild C u < C.gates.length := lt_trans huH_rel hu_lt
          have huL_lt : lightChild C u < C.gates.length := lt_trans huL_rel hu_lt
          have hq := hq_ok z hz u hu_lt (by omega) hu.2 (by omega) (by omega)
          by_cases huH_half : C.gateDeg (heavyChild C u) ≤ D / 2
          · have huL_half : C.gateDeg (lightChild C u) ≤ D / 2 := by omega
            have hwH := hw_ok (heavyChild C u) huH_lt huH_half
            have hwL := hw_ok (lightChild C u) huL_lt huL_half
            simp only [huH_half, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, add_zero, List.prod_cons, List.prod_nil, mul_one, hq.2.2,
              hwH.2.2, hwL.2.2, mul_assoc]
          · simp only [huH_half, ↓reduceIte, List.map_map]
            have huH_eq : C.gateDeg (heavyChild C u) = D / 2 + 1 := by omega
            have huL_half : C.gateDeg (lightChild C u) ≤ D / 2 := by omega
            have hwL := hw_ok (lightChild C u) huL_lt huL_half
            have hdH_lt : D / 2 < C.gateDeg (heavyChild C u) := by omega
            have hdH_2m : C.gateDeg (heavyChild C u) ≤ 2 * (D / 2) := by omega
            have hdecompH := vsbr_gate_decomp C hWF huH_lt hdH_lt hdH_2m
            rw [hdecompH, nodup_sum_toFinset_filter (frontierList C (D / 2))
              (frontierList_nodup C (D / 2)) (fun u' => decide (C.gateDeg u' ≤ C.gateDeg (heavyChild C u)))]
            · rw [← List.sum_map_mul_left, ← List.sum_map_mul_right]
              congr 1
              refine List.map_congr_left fun u' hu' => ?_
              simp only [List.mem_filter, decide_eq_true_eq] at hu'
              obtain ⟨_, _, hu'_lt, _, hu'_gt, _, hH'_le, hL'_le, hu'H_rel, hu'L_rel, _, _⟩ :=
                frontierList_spec C hWF hu'.1
              have hu'H_lt : heavyChild C u' < C.gates.length := lt_trans hu'H_rel hu'_lt
              have hu'L_lt : lightChild C u' < C.gates.length := lt_trans hu'L_rel hu'_lt
              have hq' := hq_ok (heavyChild C u) huH_lt u' hu'_lt (by omega) hu'.2 (by omega)
                (by omega)
              have hwH' := hw_ok (heavyChild C u') hu'H_lt hH'_le
              have hwL' := hw_ok (lightChild C u') hu'L_lt hL'_le
              simp only [Function.comp_apply, List.map_cons, List.map_nil, List.prod_cons,
                List.prod_nil, mul_one, hq.2.2, hq'.2.2, hwH'.2.2, hwL'.2.2, hwL.2.2]
              ring
            · intro u' hu' hflt'
              simp only [decide_eq_false_iff_not, not_le] at hflt'
              rw [quotPoly_eq_zero_of_lt C hWF huH_lt hflt', zero_mul, zero_mul]
        · intro u hu hflt
          simp only [decide_eq_false_iff_not, not_le] at hflt
          rw [quotPoly_eq_zero_of_lt C hWF hz hflt, zero_mul, zero_mul]

private def mkQuotTerms {F : Type} [One F] {n : Nat} (C : HomogArithDAG F n)
    (wIdx qIdx : List Nat) (D v w : Nat) : List (F × List Nat) :=
  let s := C.gates.length
  let qSlot (a b : Nat) := qIdx.getD (a * s + b) 0
  let wSlot (a : Nat) := wIdx.getD a 0
  let m := C.gateDeg w + (D + 1) / 2
  ((frontierList C m).filter fun u =>
      decide (C.gateDeg u ≤ C.gateDeg v) && decide (C.gateDeg w ≤ C.gateDeg (heavyChild C u))).flatMap
    fun u =>
      let uH := heavyChild C u
      let uL := lightChild C u
      if D / 2 < C.gateDeg uH - C.gateDeg w then
        let m₁ := C.gateDeg w + D / 2
        ((frontierList C m₁).filter fun u₁ =>
            decide (C.gateDeg u₁ ≤ C.gateDeg uH) &&
              decide (C.gateDeg w ≤ C.gateDeg (heavyChild C u₁))).flatMap
          fun u₁ =>
            let u₁H := heavyChild C u₁
            let u₁L := lightChild C u₁
            (expandWireChildren C wIdx qIdx D u₁L).map fun cs =>
              (1, [qSlot v u, qSlot uH u₁, qSlot u₁H w] ++ cs ++ [wSlot uL])
      else
        (expandWireChildren C wIdx qIdx D uL).map fun cs =>
          (1, [qSlot v u, qSlot uH w] ++ cs)

private theorem mkQuotTerms_spec {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (hWF : C.WellFormed = true)
    (degs : List Nat) (polys : List (MvPolynomial (Fin n) F))
    (wIdx qIdx : List Nat) (D : Nat) (hD2 : 2 ≤ D)
    (hw_ok : ∀ x < C.gates.length, C.gateDeg x ≤ D / 2 →
      wIdx.getD x 0 < degs.length ∧
      degs.getD (wIdx.getD x 0) 0 = C.gateDeg x ∧
      polys.getD (wIdx.getD x 0) 0 = C.wirePoly x)
    (hq_ok : ∀ a < C.gates.length, ∀ b < C.gates.length,
      1 ≤ C.gateDeg b → C.gateDeg b ≤ C.gateDeg a → C.gateDeg a < 2 * C.gateDeg b →
      C.gateDeg a - C.gateDeg b ≤ D / 2 →
      qIdx.getD (a * C.gates.length + b) 0 < degs.length ∧
      degs.getD (qIdx.getD (a * C.gates.length + b) 0) 0 = C.gateDeg a - C.gateDeg b ∧
      polys.getD (qIdx.getD (a * C.gates.length + b) 0) 0 = quotPoly C a b)
    {v w : Nat} (hv : v < C.gates.length) (hw : w < C.gates.length)
    (hw1 : 1 ≤ C.gateDeg w) (hwv : C.gateDeg w ≤ C.gateDeg v)
    (hv2w : C.gateDeg v < 2 * C.gateDeg w) (hvwD : C.gateDeg v - C.gateDeg w = D) :
    let terms := mkQuotTerms C wIdx qIdx D v w
    terms.length ≤ C.gates.length * C.gates.length * max 1 (C.gates.length * C.gates.length) ∧
    (∀ t ∈ terms,
      t.2.length ≤ 7 ∧
      (∀ c ∈ t.2, c < degs.length ∧ degs.getD c 0 ≤ D / 2) ∧
      (t.2.map fun c => degs.getD c 0).sum = D) ∧
    (terms.map fun (c, cs) => MvPolynomial.C c * (cs.map fun u => polys.getD u 0).prod).sum =
      quotPoly C v w := by
  dsimp only
  unfold mkQuotTerms
  set m := C.gateDeg w + (D + 1) / 2
  have hs1 : 1 ≤ C.gates.length := by
    have hwf := hWF
    simp only [HomogArithDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
    omega
  have hflm := frontierList_length_le C m
  refine ⟨?_, ?_, ?_⟩
  · refine (list_length_flatMap_le _ _ (C.gates.length * max 1 (C.gates.length * C.gates.length))
      fun u hu => ?_).trans ?_
    · simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hu
      dsimp only
      by_cases hgt : D / 2 < C.gateDeg (heavyChild C u) - C.gateDeg w
      · simp only [hgt, ↓reduceIte]
        refine (list_length_flatMap_le _ _ (max 1 (C.gates.length * C.gates.length))
          fun u₁ hu₁ => ?_).trans ?_
        · simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hu₁
          obtain ⟨_, _, hu_lt, _, _, _, _, _, huH_rel, _, _, _⟩ := frontierList_spec C hWF hu.1
          obtain ⟨_, _, hu₁_lt, _, _, _, _, _, _, hu₁L_rel, _, _⟩ := frontierList_spec C hWF hu₁.1
          have huH_lt : heavyChild C u < C.gates.length := lt_trans huH_rel hu_lt
          have hu₁L_lt : lightChild C u₁ < C.gates.length := lt_trans hu₁L_rel hu₁_lt
          have hD_odd : D / 2 + 1 = (D + 1) / 2 := by omega
          have hex := (expandWireChildren_spec C hWF degs polys wIdx qIdx D hD2 hw_ok hq_ok
            hu₁L_lt (by omega)).1
          simpa using hex
        · exact Nat.mul_le_mul_right _
            ((List.length_filter_le _ _).trans (frontierList_length_le C _))
      · simp only [hgt, ↓reduceIte]
        obtain ⟨_, _, hu_lt, _, _, _, _, _, _, huL_rel, _, _⟩ := frontierList_spec C hWF hu.1
        have huL_lt : lightChild C u < C.gates.length := lt_trans huL_rel hu_lt
        have hex := (expandWireChildren_spec C hWF degs polys wIdx qIdx D hD2 hw_ok hq_ok
          huL_lt (by omega)).1
        calc ((expandWireChildren C wIdx qIdx D (lightChild C u)).map _).length
            ≤ max 1 (C.gates.length * C.gates.length) := by simpa using hex
          _ ≤ C.gates.length * max 1 (C.gates.length * C.gates.length) :=
              Nat.le_mul_of_pos_left _ hs1
    · calc ((frontierList C m).filter _).length *
            (C.gates.length * max 1 (C.gates.length * C.gates.length))
          ≤ (frontierList C m).length *
              (C.gates.length * max 1 (C.gates.length * C.gates.length)) :=
            Nat.mul_le_mul_right _ (List.length_filter_le _ _)
        _ ≤ C.gates.length * (C.gates.length * max 1 (C.gates.length * C.gates.length)) :=
            Nat.mul_le_mul_right _ hflm
        _ = C.gates.length * C.gates.length * max 1 (C.gates.length * C.gates.length) := by
            rw [Nat.mul_assoc]
  · intro t ht
    simp only [List.mem_flatMap, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨u, ⟨hu_mem, hu_le, hw_uH⟩, ht_u⟩ := ht
    obtain ⟨_, _, hu_lt, _, hu_gt, _, hH_le, hL_le, huH_rel, huL_rel, hdeg_sum, _⟩ :=
      frontierList_spec C hWF hu_mem
    have huH_lt : heavyChild C u < C.gates.length := lt_trans huH_rel hu_lt
    have huL_lt : lightChild C u < C.gates.length := lt_trans huL_rel hu_lt
    have hq_vu := hq_ok v hv u hu_lt (by omega) hu_le (by omega) (by omega)
    by_cases hgt : D / 2 < C.gateDeg (heavyChild C u) - C.gateDeg w
    · simp only [hgt, ↓reduceIte] at ht_u
      simp only [List.mem_flatMap, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
        List.mem_map] at ht_u
      obtain ⟨u₁, ⟨hu₁_mem, hu₁_le, hw_u₁H⟩, cs, hcs, rfl⟩ := ht_u
      obtain ⟨_, _, hu₁_lt, _, hu₁_gt, _, hH₁_le, hL₁_le, hu₁H_rel, hu₁L_rel, hdeg₁_sum, _⟩ :=
        frontierList_spec C hWF hu₁_mem
      have hu₁H_lt : heavyChild C u₁ < C.gates.length := lt_trans hu₁H_rel hu₁_lt
      have hu₁L_lt : lightChild C u₁ < C.gates.length := lt_trans hu₁L_rel hu₁_lt
      have huL_half : C.gateDeg (lightChild C u) ≤ D / 2 := by omega
      have hq_uHu1 := hq_ok (heavyChild C u) huH_lt u₁ hu₁_lt (by omega) hu₁_le (by omega) (by omega)
      have hq_u1Hw := hq_ok (heavyChild C u₁) hu₁H_lt w hw hw1 hw_u₁H (by omega) (by omega)
      have hw_uL := hw_ok (lightChild C u) huL_lt huL_half
      have hu₁L_le2 : C.gateDeg (lightChild C u₁) ≤ 2 * (D / 2) := by omega
      have hex := (expandWireChildren_spec C hWF degs polys wIdx qIdx D hD2 hw_ok hq_ok
        hu₁L_lt (by omega)).2.1 cs hcs
      have hcs_le3 : cs.length ≤ 3 := by
        have := hex.1; simp only [hu₁L_le2, ↓reduceIte] at this; exact this
      refine ⟨by simp; omega, ?_, ?_⟩
      · intro c hc
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with ((rfl | rfl | rfl) | hc_cs) | rfl
        · exact ⟨hq_vu.1, hq_vu.2.1.symm ▸ (by omega)⟩
        · exact ⟨hq_uHu1.1, hq_uHu1.2.1.symm ▸ (by omega)⟩
        · exact ⟨hq_u1Hw.1, hq_u1Hw.2.1.symm ▸ (by omega)⟩
        · exact hex.2.1 c hc_cs
        · exact ⟨hw_uL.1, hw_uL.2.1.symm ▸ huL_half⟩
      · simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, Nat.add_zero]
        rw [hq_vu.2.1, hq_uHu1.2.1, hq_u1Hw.2.1, hex.2.2, hw_uL.2.1]
        omega
    · simp only [hgt, ↓reduceIte] at ht_u
      simp only [List.mem_map] at ht_u
      obtain ⟨cs, hcs, rfl⟩ := ht_u
      have huL_leD : C.gateDeg (lightChild C u) ≤ D := by omega
      have hq_uHw := hq_ok (heavyChild C u) huH_lt w hw hw1 hw_uH (by omega) (by omega)
      have hex := (expandWireChildren_spec C hWF degs polys wIdx qIdx D hD2 hw_ok hq_ok
        huL_lt huL_leD).2.1 cs hcs
      have hcs_le5 : cs.length ≤ 5 := by
        have := hex.1; split_ifs at this <;> omega
      refine ⟨by simp; omega, ?_, ?_⟩
      · intro c hc
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with (rfl | rfl) | hc_cs
        · exact ⟨hq_vu.1, hq_vu.2.1.symm ▸ (by omega)⟩
        · exact ⟨hq_uHw.1, hq_uHw.2.1.symm ▸ (by omega)⟩
        · exact hex.2.1 c hc_cs
      · simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, Nat.add_zero]
        rw [hq_vu.2.1, hq_uHw.2.1, hex.2.2]
        omega
  · have hwm : C.gateDeg w ≤ m := by omega
    have hmv : m < C.gateDeg v := by omega
    have hdecomp := vsbr_quotient_decomp C hWF hw hv hwm hmv hv2w
    rw [hdecomp, nodup_sum_toFinset_filter (frontierList C m) (frontierList_nodup C m)
      (fun u => decide (C.gateDeg u ≤ C.gateDeg v) && decide (C.gateDeg w ≤ C.gateDeg (heavyChild C u)))]
    · rw [list_sum_flatten_map]
      congr 1
      refine List.map_congr_left fun u hu => ?_
      simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hu
      obtain ⟨_, _, hu_lt, _, hu_gt, _, hH_le, hL_le, huH_rel, huL_rel, hdeg_sum, _⟩ :=
        frontierList_spec C hWF hu.1
      have huH_lt : heavyChild C u < C.gates.length := lt_trans huH_rel hu_lt
      have huL_lt : lightChild C u < C.gates.length := lt_trans huL_rel hu_lt
      have hq_vu := hq_ok v hv u hu_lt (by omega) hu.2.1 (by omega) (by omega)
      dsimp only
      by_cases hgt : D / 2 < C.gateDeg (heavyChild C u) - C.gateDeg w
      · simp only [hgt, ↓reduceIte, list_sum_flatten_map]
        have huL_half : C.gateDeg (lightChild C u) ≤ D / 2 := by omega
        have hw_uL := hw_ok (lightChild C u) huL_lt huL_half
        have hm1_w : C.gateDeg w ≤ C.gateDeg w + D / 2 := by omega
        have hm1_lt : C.gateDeg w + D / 2 < C.gateDeg (heavyChild C u) := by omega
        have huH_2w : C.gateDeg (heavyChild C u) < 2 * C.gateDeg w := by omega
        have hdecompH := vsbr_quotient_decomp C hWF hw huH_lt hm1_w hm1_lt huH_2w
        rw [hdecompH, nodup_sum_toFinset_filter (frontierList C (C.gateDeg w + D / 2))
          (frontierList_nodup C _) (fun u₁ => decide (C.gateDeg u₁ ≤ C.gateDeg (heavyChild C u)) &&
            decide (C.gateDeg w ≤ C.gateDeg (heavyChild C u₁)))]
        · rw [← List.sum_map_mul_left, ← List.sum_map_mul_right]
          simp only [List.map_map]
          congr 1
          refine List.map_congr_left fun u₁ hu₁ => ?_
          simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hu₁
          obtain ⟨_, _, hu₁_lt, _, hu₁_gt, _, hH₁_le, hL₁_le, hu₁H_rel, hu₁L_rel, hdeg₁_sum, _⟩ :=
            frontierList_spec C hWF hu₁.1
          have hu₁H_lt : heavyChild C u₁ < C.gates.length := lt_trans hu₁H_rel hu₁_lt
          have hu₁L_lt : lightChild C u₁ < C.gates.length := lt_trans hu₁L_rel hu₁_lt
          have hq_uHu1 := hq_ok (heavyChild C u) huH_lt u₁ hu₁_lt (by omega) hu₁.2.1 (by omega)
            (by omega)
          have hq_u1Hw := hq_ok (heavyChild C u₁) hu₁H_lt w hw hw1 hu₁.2.2 (by omega) (by omega)
          have hex := (expandWireChildren_spec C hWF degs polys wIdx qIdx D hD2 hw_ok hq_ok
            hu₁L_lt (by omega)).2.2
          have heq_in : ((expandWireChildren C wIdx qIdx D (lightChild C u₁)).map fun cs =>
              MvPolynomial.C (1 : F) * (([qIdx.getD (v * C.gates.length + u) 0,
                qIdx.getD (heavyChild C u * C.gates.length + u₁) 0,
                qIdx.getD (heavyChild C u₁ * C.gates.length + w) 0] ++ cs ++
                [wIdx.getD (lightChild C u) 0]).map fun c => polys.getD c 0).prod).sum =
              quotPoly C v u * (quotPoly C (heavyChild C u) u₁ * quotPoly C (heavyChild C u₁) w *
                C.wirePoly (lightChild C u₁)) * C.wirePoly (lightChild C u) := by
            have heq_f : (fun cs : List Nat =>
                MvPolynomial.C (1 : F) * (([qIdx.getD (v * C.gates.length + u) 0,
                  qIdx.getD (heavyChild C u * C.gates.length + u₁) 0,
                  qIdx.getD (heavyChild C u₁ * C.gates.length + w) 0] ++ cs ++
                  [wIdx.getD (lightChild C u) 0]).map fun c => polys.getD c 0).prod) =
                (fun cs : List Nat =>
                  (quotPoly C v u * quotPoly C (heavyChild C u) u₁ * quotPoly C (heavyChild C u₁) w *
                    C.wirePoly (lightChild C u)) * (cs.map fun c => polys.getD c 0).prod) := by
              funext cs
              simp only [map_one, one_mul, List.map_append, List.prod_append, List.map_cons,
                List.map_nil, List.prod_cons, List.prod_nil, mul_one,
                hq_vu.2.2, hq_uHu1.2.2, hq_u1Hw.2.2, hw_uL.2.2]
              ring
            rw [heq_f]
            change ((expandWireChildren C wIdx qIdx D (lightChild C u₁)).map
              (fun cs => (quotPoly C v u * quotPoly C (heavyChild C u) u₁ *
                quotPoly C (heavyChild C u₁) w * C.wirePoly (lightChild C u)) *
                (cs.map fun c => polys.getD c 0).prod)).sum = _
            have hmul_sum : ∀ (A : MvPolynomial (Fin n) F) (ls : List (List Nat)),
                (ls.map fun cs => A * (cs.map fun c => polys.getD c 0).prod).sum =
                  A * (ls.map fun cs => (cs.map fun c => polys.getD c 0).prod).sum := by
              intro A ls
              induction ls with
              | nil => simp
              | cons l ls ihl => simp only [List.map_cons, List.sum_cons]; rw [ihl, mul_add]
            rw [hmul_sum, hex]; ring
          exact heq_in
        · intro u₁ hu₁ hflt₁
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le] at hflt₁
          rcases hflt₁ with hlt_v | hlt_w
          · rw [quotPoly_eq_zero_of_lt C hWF huH_lt hlt_v, zero_mul, zero_mul]
          · obtain ⟨_, _, hu₁_lt, _, _, _, _, _, hu₁H_rel, _, _, _⟩ := frontierList_spec C hWF hu₁
            rw [quotPoly_eq_zero_of_lt C hWF (lt_trans hu₁H_rel hu₁_lt) hlt_w, mul_zero, zero_mul]
      · simp only [hgt, ↓reduceIte]
        have huL_leD : C.gateDeg (lightChild C u) ≤ D := by omega
        have hq_uHw := hq_ok (heavyChild C u) huH_lt w hw hw1 hu.2.2 (by omega) (by omega)
        have hex := (expandWireChildren_spec C hWF degs polys wIdx qIdx D hD2 hw_ok hq_ok
          huL_lt huL_leD).2.2
        simp only [List.map_map]
        have heq_f : (fun cs : List Nat =>
            MvPolynomial.C (1 : F) * (([qIdx.getD (v * C.gates.length + u) 0,
              qIdx.getD (heavyChild C u * C.gates.length + w) 0] ++ cs).map
              fun c => polys.getD c 0).prod) =
            (fun cs : List Nat =>
              (quotPoly C v u * quotPoly C (heavyChild C u) w) *
                (cs.map fun c => polys.getD c 0).prod) := by
          funext cs
          simp only [map_one, one_mul, List.map_append, List.prod_append, List.map_cons,
            List.map_nil, List.prod_cons, List.prod_nil, mul_one, hq_vu.2.2, hq_uHw.2.2, mul_assoc]
        change ((expandWireChildren C wIdx qIdx D (lightChild C u)).map
          (fun cs : List Nat =>
            MvPolynomial.C (1 : F) * (([qIdx.getD (v * C.gates.length + u) 0,
              qIdx.getD (heavyChild C u * C.gates.length + w) 0] ++ cs).map
              fun c => polys.getD c 0).prod)).sum = _
        rw [heq_f]
        have hmul_sum : ∀ (A : MvPolynomial (Fin n) F) (ls : List (List Nat)),
            (ls.map fun cs => A * (cs.map fun c => polys.getD c 0).prod).sum =
              A * (ls.map fun cs => (cs.map fun c => polys.getD c 0).prod).sum := by
          intro A ls
          induction ls with
          | nil => simp
          | cons l ls ihl => simp only [List.map_cons, List.sum_cons]; rw [ihl, mul_add]
        rw [hmul_sum, hex, mul_assoc]
    · intro u hu hflt
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le] at hflt
      rcases hflt with hlt_v | hlt_w
      · rw [quotPoly_eq_zero_of_lt C hWF hv hlt_v, zero_mul, zero_mul]
      · obtain ⟨_, _, hu_lt, _, _, _, _, _, huH_rel, _, _, _⟩ := frontierList_spec C hWF hu
        rw [quotPoly_eq_zero_of_lt C hWF (lt_trans huH_rel hu_lt) hlt_w, mul_zero, zero_mul]

private def mkWireNode {F : Type} [Zero F] [One F] [Add F] [Mul F] {n : Nat}
    (C : HomogArithDAG F n) (wIdx qIdx : List Nat) (D v : Nat) : BalNode F n :=
  if D == 0 then .const (constWire C v)
  else if D == 1 then .linear (varTermsOfVec C (rVecWire C none v))
  else .sumProds D ((expandWireChildren C wIdx qIdx D v).map fun cs => (1, cs))

private def mkQuotNode {F : Type} [Zero F] [One F] [Add F] [Mul F] {n : Nat}
    (C : HomogArithDAG F n) (wIdx qIdx : List Nat) (D v w : Nat) : BalNode F n :=
  if D == 0 then .const (quot0Wire C w v)
  else if D == 1 then .linear (varTermsOfVec C (quot1Wire C w v))
  else .sumProds D (mkQuotTerms C wIdx qIdx D v w)

private structure VSBRState (F : Type) (n : Nat) where
  nodes : List (BalNode F n)
  wIdx  : List Nat
  qIdx  : List Nat

private def vsbrWirePass {F : Type} [Zero F] [One F] [Add F] [Mul F] {n : Nat}
    (C : HomogArithDAG F n) (D : Nat) (st : VSBRState F n) : VSBRState F n :=
  let vs := (List.range C.gates.length).filter fun v => C.gateDeg v == D
  vs.foldl (fun st' v =>
    let b := mkWireNode C st.wIdx st.qIdx D v
    ⟨st'.nodes ++ [b], st'.wIdx.set v st'.nodes.length, st'.qIdx⟩) st

private def vsbrQuotPairs {F : Type} {n : Nat} (C : HomogArithDAG F n) (D : Nat) :
    List (Nat × Nat) :=
  ((List.range C.gates.length).flatMap fun v =>
    (List.range C.gates.length).map fun w => (v, w)).filter fun (v, w) =>
      decide (1 ≤ C.gateDeg w) && decide (C.gateDeg w ≤ C.gateDeg v) &&
      decide (C.gateDeg v < 2 * C.gateDeg w) && decide (C.gateDeg v - C.gateDeg w == D)

private def vsbrQuotPass {F : Type} [Zero F] [One F] [Add F] [Mul F] {n : Nat}
    (C : HomogArithDAG F n) (D : Nat) (st : VSBRState F n) : VSBRState F n :=
  let s := C.gates.length
  let ps := vsbrQuotPairs C D
  ps.foldl (fun st' (v, w) =>
    let b := mkQuotNode C st.wIdx st.qIdx D v w
    ⟨st'.nodes ++ [b], st'.wIdx, st'.qIdx.set (v * s + w) st'.nodes.length⟩) st

private def vsbrCompileState {F : Type} [Zero F] [One F] [Add F] [Mul F] {n : Nat}
    (C : HomogArithDAG F n) : VSBRState F n :=
  let s := C.gates.length
  let init : VSBRState F n := ⟨[], List.replicate s 0, List.replicate (s * s) 0⟩
  (List.range (C.degree + 1)).foldl (fun st D =>
    let st1 := vsbrWirePass C D st
    vsbrQuotPass C D st1) init

/-- Compiles a well-formed `HomogArithDAG F n` of size `s` and degree `d` into an equivalent
`BalancedHomogDAG F n` of size `≤ s + s ^ 2` and node fan-in `≤ s ^ 4 + s ^ 2 + s + 1`. -/
def vsbrCompile {F : Type} [Zero F] [One F] [Add F] [Mul F] {n : Nat}
    (C : HomogArithDAG F n) : BalancedHomogDAG F n :=
  let st := vsbrCompileState C
  ⟨st.nodes, st.wIdx.getD C.output 0⟩

private def vsbrFaninBound {F : Type} {n : Nat} (C : HomogArithDAG F n) : Nat :=
  let s := C.gates.length
  s * s * max 1 (s * s) + s + 1

private structure StageInv {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (K : Nat) (st : VSBRState F n) : Prop where
  nodes_valid : nodesValidFrom [] st.nodes = true
  wIdx_len    : st.wIdx.length = C.gates.length
  qIdx_len    : st.qIdx.length = C.gates.length * C.gates.length
  fanin_le    : (st.nodes.map BalNode.fanin).foldr max 0 ≤ vsbrFaninBound C
  w_ok        : ∀ v < C.gates.length, C.gateDeg v < K →
      st.wIdx.getD v 0 < st.nodes.length ∧
      (degWires st.nodes).getD (st.wIdx.getD v 0) 0 = C.gateDeg v ∧
      (polyWires st.nodes).getD (st.wIdx.getD v 0) 0 = C.wirePoly v
  q_ok        : ∀ v < C.gates.length, ∀ w < C.gates.length,
      1 ≤ C.gateDeg w → C.gateDeg w ≤ C.gateDeg v → C.gateDeg v < 2 * C.gateDeg w →
      C.gateDeg v - C.gateDeg w < K →
      st.qIdx.getD (v * C.gates.length + w) 0 < st.nodes.length ∧
      (degWires st.nodes).getD (st.qIdx.getD (v * C.gates.length + w) 0) 0 =
        C.gateDeg v - C.gateDeg w ∧
      (polyWires st.nodes).getD (st.qIdx.getD (v * C.gates.length + w) 0) 0 = quotPoly C v w

private theorem list_getD_set_eq {α : Type} (xs : List α) (i : Nat) (v d : α) (hi : i < xs.length) :
    (xs.set i v).getD i d = v := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem list_getD_set_ne {α : Type} (xs : List α) {i j : Nat} (v d : α) (hne : j ≠ i) :
    (xs.set i v).getD j d = xs.getD j d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne.symm, ← List.getD_eq_getElem?_getD]

private theorem mkWireNode_spec {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (hWF : C.WellFormed = true) (D : Nat)
    (wIdx qIdx : List Nat) (nodes : List (BalNode F n))
    (hw_ok : 2 ≤ D → ∀ x < C.gates.length, C.gateDeg x ≤ D / 2 →
      wIdx.getD x 0 < nodes.length ∧
      (degWires nodes).getD (wIdx.getD x 0) 0 = C.gateDeg x ∧
      (polyWires nodes).getD (wIdx.getD x 0) 0 = C.wirePoly x)
    (hq_ok : 2 ≤ D → ∀ a < C.gates.length, ∀ b < C.gates.length,
      1 ≤ C.gateDeg b → C.gateDeg b ≤ C.gateDeg a → C.gateDeg a < 2 * C.gateDeg b →
      C.gateDeg a - C.gateDeg b ≤ D / 2 →
      qIdx.getD (a * C.gates.length + b) 0 < nodes.length ∧
      (degWires nodes).getD (qIdx.getD (a * C.gates.length + b) 0) 0 =
        C.gateDeg a - C.gateDeg b ∧
      (polyWires nodes).getD (qIdx.getD (a * C.gates.length + b) 0) 0 = quotPoly C a b)
    {v : Nat} (hv : v < C.gates.length) (hvD : C.gateDeg v = D) :
    let b := mkWireNode C wIdx qIdx D v
    b.deg = D ∧ b.valid (degWires nodes) = true ∧ b.fanin ≤ vsbrFaninBound C ∧
    b.evalPolyStep (polyWires nodes) = C.wirePoly v := by
  dsimp only
  unfold mkWireNode
  have hs1 : 1 ≤ C.gates.length := by
    have hwf := hWF
    simp only [HomogArithDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf
    omega
  by_cases h0 : D = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte, BalNode.deg, BalNode.valid, BalNode.fanin,
      BalNode.evalPolyStep]
    refine ⟨trivial, trivial, by dsimp only [vsbrFaninBound]; omega, ?_⟩
    exact (wirePoly_eq_C_constWire C hWF v hv hvD).symm
  · by_cases h1 : D = 1
    · subst h1
      simp only [beq_false_of_ne (by omega : 1 ≠ 0), Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true, BalNode.deg, BalNode.valid, BalNode.fanin, BalNode.evalPolyStep]
      refine ⟨trivial, trivial, ?_, ?_⟩
      · have hlen := varTermsOfVec_length_le C (rVecWire C none v)
        dsimp only [vsbrFaninBound]; omega
      · rw [varTermsOfVec_eval]
        exact rVecWire_spec C hWF none v hv hvD
    · have hD2 : 2 ≤ D := by omega
      simp only [beq_false_of_ne h0, beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte,
        BalNode.deg, BalNode.valid, BalNode.fanin, BalNode.evalPolyStep]
      have hw_ok' : ∀ x < C.gates.length, C.gateDeg x ≤ D / 2 →
          wIdx.getD x 0 < (degWires nodes).length ∧
          (degWires nodes).getD (wIdx.getD x 0) 0 = C.gateDeg x ∧
          (polyWires nodes).getD (wIdx.getD x 0) 0 = C.wirePoly x := by
        intro x hx hxD; rw [degWires_length]; exact hw_ok hD2 x hx hxD
      have hq_ok' : ∀ a < C.gates.length, ∀ b < C.gates.length,
          1 ≤ C.gateDeg b → C.gateDeg b ≤ C.gateDeg a → C.gateDeg a < 2 * C.gateDeg b →
          C.gateDeg a - C.gateDeg b ≤ D / 2 →
          qIdx.getD (a * C.gates.length + b) 0 < (degWires nodes).length ∧
          (degWires nodes).getD (qIdx.getD (a * C.gates.length + b) 0) 0 =
            C.gateDeg a - C.gateDeg b ∧
          (polyWires nodes).getD (qIdx.getD (a * C.gates.length + b) 0) 0 = quotPoly C a b := by
        intro a ha b hb hb1 hba ha2b hdiff; rw [degWires_length]
        exact hq_ok hD2 a ha b hb hb1 hba ha2b hdiff
      obtain ⟨hlen, hterms, hev⟩ := expandWireChildren_spec C hWF (degWires nodes)
        (polyWires nodes) wIdx qIdx D hD2 hw_ok' hq_ok' hv (le_of_eq hvD)
      refine ⟨trivial, ?_, ?_, ?_⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_map]
        refine ⟨hD2, ?_⟩
        rintro _ ⟨cs, hcs, rfl⟩
        have hcs_spec := hterms cs hcs
        have hcs_len : cs.length ≤ 7 := by
          have := hcs_spec.1; split_ifs at this <;> omega
        refine ⟨⟨hcs_len, fun c hc => ?_⟩, ?_⟩
        · exact ⟨(hcs_spec.2.1 c hc).1, (hcs_spec.2.1 c hc).2⟩
        · exact hcs_spec.2.2.trans hvD
      · simp only [List.length_map]
        dsimp only [vsbrFaninBound]
        have : C.gates.length * C.gates.length * max 1 (C.gates.length * C.gates.length) ≥
            max 1 (C.gates.length * C.gates.length) :=
          Nat.le_mul_of_pos_left _ (Nat.mul_pos hs1 hs1)
        omega
      · simp only [List.map_map]
        have heq_fn :
            ((fun (x : F × List Nat) =>
                MvPolynomial.C x.1 * (x.2.map fun w => (polyWires nodes).getD w 0).prod) ∘
              fun cs => (1, cs)) =
            fun cs => (cs.map fun c => (polyWires nodes).getD c 0).prod := by
          funext cs; simp
        rw [heq_fn]
        exact hev

private theorem mkQuotNode_spec {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (hWF : C.WellFormed = true) (D : Nat)
    (wIdx qIdx : List Nat) (nodes : List (BalNode F n))
    (hw_ok : 2 ≤ D → ∀ x < C.gates.length, C.gateDeg x ≤ D / 2 →
      wIdx.getD x 0 < nodes.length ∧
      (degWires nodes).getD (wIdx.getD x 0) 0 = C.gateDeg x ∧
      (polyWires nodes).getD (wIdx.getD x 0) 0 = C.wirePoly x)
    (hq_ok : 2 ≤ D → ∀ a < C.gates.length, ∀ b < C.gates.length,
      1 ≤ C.gateDeg b → C.gateDeg b ≤ C.gateDeg a → C.gateDeg a < 2 * C.gateDeg b →
      C.gateDeg a - C.gateDeg b ≤ D / 2 →
      qIdx.getD (a * C.gates.length + b) 0 < nodes.length ∧
      (degWires nodes).getD (qIdx.getD (a * C.gates.length + b) 0) 0 =
        C.gateDeg a - C.gateDeg b ∧
      (polyWires nodes).getD (qIdx.getD (a * C.gates.length + b) 0) 0 = quotPoly C a b)
    {v w : Nat} (hv : v < C.gates.length) (hw : w < C.gates.length)
    (hw1 : 1 ≤ C.gateDeg w) (hwv : C.gateDeg w ≤ C.gateDeg v)
    (hv2w : C.gateDeg v < 2 * C.gateDeg w) (hvwD : C.gateDeg v - C.gateDeg w = D) :
    let b := mkQuotNode C wIdx qIdx D v w
    b.deg = D ∧ b.valid (degWires nodes) = true ∧ b.fanin ≤ vsbrFaninBound C ∧
    b.evalPolyStep (polyWires nodes) = quotPoly C v w := by
  dsimp only
  unfold mkQuotNode
  by_cases h0 : D = 0
  · subst h0
    simp only [beq_self_eq_true, ↓reduceIte, BalNode.deg, BalNode.valid, BalNode.fanin,
      BalNode.evalPolyStep]
    refine ⟨trivial, trivial, by dsimp only [vsbrFaninBound]; omega, ?_⟩
    exact quot0Wire_spec C hWF hw1 v hv (by omega)
  · by_cases h1 : D = 1
    · subst h1
      simp only [beq_false_of_ne (by omega : 1 ≠ 0), Bool.false_eq_true, ↓reduceIte,
        beq_self_eq_true, BalNode.deg, BalNode.valid, BalNode.fanin, BalNode.evalPolyStep]
      refine ⟨trivial, trivial, ?_, ?_⟩
      · have hlen := varTermsOfVec_length_le C (quot1Wire C w v)
        dsimp only [vsbrFaninBound]; omega
      · rw [varTermsOfVec_eval]
        exact quot1Wire_spec C hWF hw1 v hv (by omega)
    · have hD2 : 2 ≤ D := by omega
      simp only [beq_false_of_ne h0, beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte,
        BalNode.deg, BalNode.valid, BalNode.fanin, BalNode.evalPolyStep]
      have hw_ok' : ∀ x < C.gates.length, C.gateDeg x ≤ D / 2 →
          wIdx.getD x 0 < (degWires nodes).length ∧
          (degWires nodes).getD (wIdx.getD x 0) 0 = C.gateDeg x ∧
          (polyWires nodes).getD (wIdx.getD x 0) 0 = C.wirePoly x := by
        intro x hx hxD; rw [degWires_length]; exact hw_ok hD2 x hx hxD
      have hq_ok' : ∀ a < C.gates.length, ∀ b < C.gates.length,
          1 ≤ C.gateDeg b → C.gateDeg b ≤ C.gateDeg a → C.gateDeg a < 2 * C.gateDeg b →
          C.gateDeg a - C.gateDeg b ≤ D / 2 →
          qIdx.getD (a * C.gates.length + b) 0 < (degWires nodes).length ∧
          (degWires nodes).getD (qIdx.getD (a * C.gates.length + b) 0) 0 =
            C.gateDeg a - C.gateDeg b ∧
          (polyWires nodes).getD (qIdx.getD (a * C.gates.length + b) 0) 0 = quotPoly C a b := by
        intro a ha b hb hb1 hba ha2b hdiff; rw [degWires_length]
        exact hq_ok hD2 a ha b hb hb1 hba ha2b hdiff
      obtain ⟨hlen, hterms, hev⟩ := mkQuotTerms_spec C hWF (degWires nodes)
        (polyWires nodes) wIdx qIdx D hD2 hw_ok' hq_ok' hv hw hw1 hwv hv2w hvwD
      refine ⟨trivial, ?_, ?_, hev⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        refine ⟨hD2, fun t ht => ?_⟩
        have hts := hterms t ht
        exact ⟨⟨hts.1, hts.2.1⟩, hts.2.2⟩
      · dsimp only [vsbrFaninBound]; omega

private theorem append_valid_node {F : Type} [CommSemiring F] {n : Nat}
    (nodes : List (BalNode F n)) (b : BalNode F n)
    (hval : nodesValidFrom [] nodes = true) (hb : b.valid (degWires nodes) = true) :
    nodesValidFrom [] (nodes ++ [b]) = true ∧
    (degWires (nodes ++ [b])).getD nodes.length 0 = b.deg ∧
    (polyWires (nodes ++ [b])).getD nodes.length 0 = b.evalPolyStep (polyWires nodes) ∧
    (∀ u < nodes.length, (degWires (nodes ++ [b])).getD u 0 = (degWires nodes).getD u 0 ∧
      (polyWires (nodes ++ [b])).getD u 0 = (polyWires nodes).getD u 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [nodesValidFrom_append, hval, Bool.true_and]
    simp only [nodesValidFrom, Bool.and_true]
    exact hb
  · have hstep : degWires (nodes ++ [b]) = degWires nodes ++ [b.deg] := by
      unfold degWires BalancedHomogDAG.degWiresFrom
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hstep, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (degWires_length nodes).le, degWires_length, Nat.sub_self]
    rfl
  · have hstep : polyWires (nodes ++ [b]) = polyWires nodes ++ [b.evalPolyStep (polyWires nodes)] := by
      unfold polyWires BalancedHomogDAG.polyWiresFrom
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hstep, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (polyWires_length nodes).le, polyWires_length, Nat.sub_self]
    rfl
  · intro u hu
    exact ⟨degWires_getD_append_left nodes [b] hu, polyWires_getD_append_left nodes [b] hu⟩

private theorem foldl_append_node_spec {F α : Type} [CommSemiring F] {n : Nat}
    (mk : α → BalNode F n) (key : α → Nat) (targetDeg : α → Nat)
    (targetPoly : α → MvPolynomial (Fin n) F) (fanBound idxBound : Nat)
    (baseNodes : List (BalNode F n)) (allXs : List α)
    (hspec : ∀ (nodes : List (BalNode F n)),
      baseNodes.length ≤ nodes.length →
      (∀ u < baseNodes.length,
        (degWires nodes).getD u 0 = (degWires baseNodes).getD u 0 ∧
        (polyWires nodes).getD u 0 = (polyWires baseNodes).getD u 0) →
      ∀ x ∈ allXs,
        key x < idxBound ∧
        (mk x).deg = targetDeg x ∧
        (mk x).valid (degWires nodes) = true ∧
        (mk x).fanin ≤ fanBound ∧
        (mk x).evalPolyStep (polyWires nodes) = targetPoly x)
    (hkey_compat : ∀ x ∈ allXs, ∀ y ∈ allXs,
      key x = key y → targetDeg x = targetDeg y ∧ targetPoly x = targetPoly y) :
    ∀ (xs done : List α) (nodes : List (BalNode F n)) (idx : List Nat),
      (∀ x ∈ xs, x ∈ allXs) →
      (∀ x ∈ done, x ∈ allXs) →
      nodesValidFrom [] nodes = true →
      idx.length = idxBound →
      (nodes.map BalNode.fanin).foldr max 0 ≤ fanBound →
      baseNodes.length ≤ nodes.length →
      (∀ u < baseNodes.length,
        (degWires nodes).getD u 0 = (degWires baseNodes).getD u 0 ∧
        (polyWires nodes).getD u 0 = (polyWires baseNodes).getD u 0) →
      (∀ x ∈ done,
        idx.getD (key x) 0 < nodes.length ∧
        (degWires nodes).getD (idx.getD (key x) 0) 0 = targetDeg x ∧
        (polyWires nodes).getD (idx.getD (key x) 0) 0 = targetPoly x) →
      let res := xs.foldl (fun (p : List (BalNode F n) × List Nat) x =>
        (p.1 ++ [mk x], p.2.set (key x) p.1.length)) (nodes, idx)
      res.1.length = nodes.length + xs.length ∧
      res.2.length = idxBound ∧
      nodesValidFrom [] res.1 = true ∧
      (res.1.map BalNode.fanin).foldr max 0 ≤ fanBound ∧
      (∀ u < baseNodes.length,
        (degWires res.1).getD u 0 = (degWires baseNodes).getD u 0 ∧
        (polyWires res.1).getD u 0 = (polyWires baseNodes).getD u 0) ∧
      (∀ k, (∀ x ∈ xs, key x ≠ k) → res.2.getD k 0 = idx.getD k 0) ∧
      (∀ x ∈ done ++ xs,
        res.2.getD (key x) 0 < res.1.length ∧
        (degWires res.1).getD (res.2.getD (key x) 0) 0 = targetDeg x ∧
        (polyWires res.1).getD (res.2.getD (key x) 0) 0 = targetPoly x)
  | [], done, nodes, idx, _, _, hval, hlen, hfan, hbase_le, hpref, hdone => by
      refine ⟨rfl, hlen, hval, hfan, hpref, fun _ _ => rfl, ?_⟩
      simpa using hdone
  | x :: xs, done, nodes, idx, hsub, hdone_sub, hval, hlen, hfan, hbase_le, hpref, hdone => by
      have hx_in : x ∈ allXs := hsub x (by simp)
      obtain ⟨hx_key, hx_deg, hx_val, hx_fan, hx_pol⟩ :=
        hspec nodes hbase_le hpref x hx_in
      obtain ⟨hval', hdeg_snoc, hpol_snoc, hkeep⟩ :=
        append_valid_node nodes (mk x) hval hx_val
      have hfan' : ((nodes ++ [mk x]).map BalNode.fanin).foldr max 0 ≤ fanBound := by
        simp only [List.map_append, List.map_singleton]
        exact foldr_max_append_single _ _ _ hfan hx_fan
      have hpref' : ∀ u < baseNodes.length,
          (degWires (nodes ++ [mk x])).getD u 0 = (degWires baseNodes).getD u 0 ∧
          (polyWires (nodes ++ [mk x])).getD u 0 = (polyWires baseNodes).getD u 0 := by
        intro u hu
        have hk := hkeep u (lt_of_lt_of_le hu hbase_le)
        exact ⟨hk.1.trans (hpref u hu).1, hk.2.trans (hpref u hu).2⟩
      have hdone' : ∀ y ∈ done ++ [x],
          (idx.set (key x) nodes.length).getD (key y) 0 < (nodes ++ [mk x]).length ∧
          (degWires (nodes ++ [mk x])).getD ((idx.set (key x) nodes.length).getD (key y) 0) 0 =
            targetDeg y ∧
          (polyWires (nodes ++ [mk x])).getD ((idx.set (key x) nodes.length).getD (key y) 0) 0 =
            targetPoly y := by
        intro y hy
        simp only [List.mem_append, List.mem_singleton] at hy
        by_cases hky : key y = key x
        · rw [hky, list_getD_set_eq idx (key x) nodes.length 0 (by omega)]
          have hy_in : y ∈ allXs := by
            rcases hy with hy | rfl
            · exact hdone_sub y hy
            · exact hx_in
          obtain ⟨hdeg_eq, hpol_eq⟩ := hkey_compat x hx_in y hy_in hky.symm
          refine ⟨by simp, hdeg_snoc.trans (hx_deg.trans hdeg_eq), hpol_snoc.trans (hx_pol.trans hpol_eq)⟩
        · rw [list_getD_set_ne idx nodes.length 0 hky]
          rcases hy with hy | rfl
          · have hdy := hdone y hy
            have hk := hkeep _ hdy.1
            refine ⟨by simp only [List.length_append, List.length_singleton]; have := hdy.1; omega,
              hk.1.trans hdy.2.1, hk.2.trans hdy.2.2⟩
          · exact absurd rfl hky
      have hih := foldl_append_node_spec mk key targetDeg targetPoly fanBound idxBound baseNodes allXs
        hspec hkey_compat xs (done ++ [x]) (nodes ++ [mk x]) (idx.set (key x) nodes.length)
        (fun y hy => hsub y (by simp [hy]))
        (fun y hy => by
          simp only [List.mem_append, List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact hdone_sub y hy
          · exact hx_in)
        hval' (by simp [hlen]) hfan' (by simp; omega) hpref' hdone'
      simp only [List.foldl_cons]
      refine ⟨by rw [hih.1]; simp; omega, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, ?_, ?_⟩
      · intro k hk
        have hne : key x ≠ k := hk x (by simp)
        exact (hih.2.2.2.2.2.1 k (fun y hy => hk y (by simp [hy]))).trans
          (list_getD_set_ne idx nodes.length 0 (Ne.symm hne))
      · intro y hy
        exact hih.2.2.2.2.2.2 y (by simpa [List.append_assoc] using hy)

private theorem vsbrWirePass_foldl_eq {F : Type} [Zero F] [One F] [Add F] [Mul F] {n : Nat}
    (C : HomogArithDAG F n) (D : Nat) (wIdx qIdx : List Nat) :
    ∀ (xs : List Nat) (w : List Nat) (bnodes : List (BalNode F n)),
      let res1 := xs.foldl (fun (st' : VSBRState F n) v =>
        let b := mkWireNode C wIdx qIdx D v
        ⟨st'.nodes ++ [b], st'.wIdx.set v st'.nodes.length, st'.qIdx⟩) ⟨bnodes, w, qIdx⟩
      let res2 := xs.foldl (fun (p : List (BalNode F n) × List Nat) v =>
        (p.1 ++ [mkWireNode C wIdx qIdx D v], p.2.set v p.1.length)) (bnodes, w)
      res1.nodes = res2.1 ∧ res1.wIdx = res2.2 ∧ res1.qIdx = qIdx
  | [], _, _ => ⟨rfl, rfl, rfl⟩
  | x :: xs, w, bnodes => by
      simpa [List.foldl_cons] using vsbrWirePass_foldl_eq C D wIdx qIdx xs
        (w.set x bnodes.length) (bnodes ++ [mkWireNode C wIdx qIdx D x])

private theorem vsbrQuotPass_foldl_eq {F : Type} [Zero F] [One F] [Add F] [Mul F] {n : Nat}
    (C : HomogArithDAG F n) (D : Nat) (wIdx qIdx : List Nat) :
    ∀ (xs : List (Nat × Nat)) (q : List Nat) (bnodes : List (BalNode F n)),
      let res1 := xs.foldl (fun (st' : VSBRState F n) (v, w) =>
        let b := mkQuotNode C wIdx qIdx D v w
        ⟨st'.nodes ++ [b], st'.wIdx, st'.qIdx.set (v * C.gates.length + w) st'.nodes.length⟩)
        ⟨bnodes, wIdx, q⟩
      let res2 := xs.foldl (fun (p : List (BalNode F n) × List Nat) (v, w) =>
        (p.1 ++ [mkQuotNode C wIdx qIdx D v w],
          p.2.set (v * C.gates.length + w) p.1.length)) (bnodes, q)
      res1.nodes = res2.1 ∧ res1.wIdx = wIdx ∧ res1.qIdx = res2.2
  | [], _, _ => ⟨rfl, rfl, rfl⟩
  | (v, w) :: xs, q, bnodes => by
      simpa [List.foldl_cons] using vsbrQuotPass_foldl_eq C D wIdx qIdx xs
        (q.set (v * C.gates.length + w) bnodes.length) (bnodes ++ [mkQuotNode C wIdx qIdx D v w])

private theorem pair_key_inj {s a b c d : Nat} (hb : b < s) (hd : d < s)
    (h : a * s + b = c * s + d) : a = c ∧ b = d := by
  rcases lt_trichotomy a c with hlt | rfl | hgt
  · have hle : (a + 1) * s ≤ c * s := Nat.mul_le_mul_right s hlt
    have : a * s + b < c * s + d := by
      calc a * s + b < a * s + s := Nat.add_lt_add_left hb _
        _ = (a + 1) * s := by simp [Nat.add_mul]
        _ ≤ c * s := hle
        _ ≤ c * s + d := Nat.le_add_right _ _
    omega
  · exact ⟨rfl, by omega⟩
  · have hle : (c + 1) * s ≤ a * s := Nat.mul_le_mul_right s hgt
    have : c * s + d < a * s + b := by
      calc c * s + d < c * s + s := Nat.add_lt_add_left hd _
        _ = (c + 1) * s := by simp [Nat.add_mul]
        _ ≤ a * s := hle
        _ ≤ a * s + b := Nat.le_add_right _ _
    omega

private theorem vsbrStep_spec {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (hWF : C.WellFormed = true) (D : Nat) (st : VSBRState F n)
    (hinv : StageInv C D st) :
    let st1 := vsbrWirePass C D st
    let st2 := vsbrQuotPass C D st1
    st2.nodes.length = st.nodes.length +
      ((List.range C.gates.length).filter fun v => C.gateDeg v == D).length +
      (vsbrQuotPairs C D).length ∧
    StageInv C (D + 1) st2 := by
  dsimp only
  set vs := (List.range C.gates.length).filter fun v => C.gateDeg v == D
  have hvs_spec : ∀ (nodes : List (BalNode F n)),
      st.nodes.length ≤ nodes.length →
      (∀ u < st.nodes.length,
        (degWires nodes).getD u 0 = (degWires st.nodes).getD u 0 ∧
        (polyWires nodes).getD u 0 = (polyWires st.nodes).getD u 0) →
      ∀ v ∈ vs,
        v < C.gates.length ∧
        (mkWireNode C st.wIdx st.qIdx D v).deg = C.gateDeg v ∧
        (mkWireNode C st.wIdx st.qIdx D v).valid (degWires nodes) = true ∧
        (mkWireNode C st.wIdx st.qIdx D v).fanin ≤ vsbrFaninBound C ∧
        (mkWireNode C st.wIdx st.qIdx D v).evalPolyStep (polyWires nodes) = C.wirePoly v := by
    intro nodes hlen hpref v hv
    simp only [vs, List.mem_filter, List.mem_range, beq_iff_eq] at hv
    have hw_cur : 2 ≤ D → ∀ x < C.gates.length, C.gateDeg x ≤ D / 2 →
        st.wIdx.getD x 0 < nodes.length ∧
        (degWires nodes).getD (st.wIdx.getD x 0) 0 = C.gateDeg x ∧
        (polyWires nodes).getD (st.wIdx.getD x 0) 0 = C.wirePoly x := by
      intro hD2 x hx hxD
      have h := hinv.w_ok x hx (by omega)
      have hp := hpref _ h.1
      exact ⟨lt_of_lt_of_le h.1 hlen, hp.1.trans h.2.1, hp.2.trans h.2.2⟩
    have hq_cur : 2 ≤ D → ∀ a < C.gates.length, ∀ b < C.gates.length,
        1 ≤ C.gateDeg b → C.gateDeg b ≤ C.gateDeg a → C.gateDeg a < 2 * C.gateDeg b →
        C.gateDeg a - C.gateDeg b ≤ D / 2 →
        st.qIdx.getD (a * C.gates.length + b) 0 < nodes.length ∧
        (degWires nodes).getD (st.qIdx.getD (a * C.gates.length + b) 0) 0 =
          C.gateDeg a - C.gateDeg b ∧
        (polyWires nodes).getD (st.qIdx.getD (a * C.gates.length + b) 0) 0 = quotPoly C a b := by
      intro hD2 a ha b hb hb1 hba ha2b hdiff
      have h := hinv.q_ok a ha b hb hb1 hba ha2b (by omega)
      have hp := hpref _ h.1
      exact ⟨lt_of_lt_of_le h.1 hlen, hp.1.trans h.2.1, hp.2.trans h.2.2⟩
    have hm := mkWireNode_spec C hWF D st.wIdx st.qIdx nodes hw_cur hq_cur hv.1 hv.2
    exact ⟨hv.1, hm.1.trans hv.2.symm, hm.2.1, hm.2.2.1, hm.2.2.2⟩
  have hw_loop := foldl_append_node_spec (mkWireNode C st.wIdx st.qIdx D) id C.gateDeg C.wirePoly
    (vsbrFaninBound C) C.gates.length st.nodes vs hvs_spec
    (fun x _ y _ hxy => by cases hxy; exact ⟨rfl, rfl⟩)
    vs [] st.nodes st.wIdx (fun _ hx => hx) (fun _ hx => by cases hx)
    hinv.nodes_valid hinv.wIdx_len hinv.fanin_le (le_refl _)
    (fun _ _ => ⟨rfl, rfl⟩) (fun _ hx => by cases hx)
  set st1 := vsbrWirePass C D st
  have h1_fold := vsbrWirePass_foldl_eq C D st.wIdx st.qIdx vs st.wIdx st.nodes
  have h1_nodes : st1.nodes = (vs.foldl (fun (p : List (BalNode F n) × List Nat) v =>
      (p.1 ++ [mkWireNode C st.wIdx st.qIdx D v], p.2.set v p.1.length))
      (st.nodes, st.wIdx)).1 := h1_fold.1
  have h1_wIdx : st1.wIdx = (vs.foldl (fun (p : List (BalNode F n) × List Nat) v =>
      (p.1 ++ [mkWireNode C st.wIdx st.qIdx D v], p.2.set v p.1.length))
      (st.nodes, st.wIdx)).2 := h1_fold.2.1
  have h1_qIdx : st1.qIdx = st.qIdx := h1_fold.2.2
  have h1_len : st1.nodes.length = st.nodes.length + vs.length := by
    rw [h1_nodes]; exact hw_loop.1
  have h1_wlen : st1.wIdx.length = C.gates.length := by rw [h1_wIdx]; exact hw_loop.2.1
  have h1_val : nodesValidFrom [] st1.nodes = true := by rw [h1_nodes]; exact hw_loop.2.2.1
  have h1_fan : (st1.nodes.map BalNode.fanin).foldr max 0 ≤ vsbrFaninBound C := by
    rw [h1_nodes]; exact hw_loop.2.2.2.1
  have h1_pref : ∀ u < st.nodes.length,
      (degWires st1.nodes).getD u 0 = (degWires st.nodes).getD u 0 ∧
      (polyWires st1.nodes).getD u 0 = (polyWires st.nodes).getD u 0 := by
    rw [h1_nodes]; exact hw_loop.2.2.2.2.1
  have h1_w : ∀ v < C.gates.length, C.gateDeg v ≤ D →
      st1.wIdx.getD v 0 < st1.nodes.length ∧
      (degWires st1.nodes).getD (st1.wIdx.getD v 0) 0 = C.gateDeg v ∧
      (polyWires st1.nodes).getD (st1.wIdx.getD v 0) 0 = C.wirePoly v := by
    intro v hv hvD
    by_cases hlt : C.gateDeg v < D
    · have hw_eq : st1.wIdx.getD v 0 = st.wIdx.getD v 0 := by
        rw [h1_wIdx]
        refine hw_loop.2.2.2.2.2.1 v fun y hy hyeq => ?_
        simp only [vs, List.mem_filter, List.mem_range, beq_iff_eq] at hy
        dsimp only [id] at hyeq
        rw [hyeq] at hy; omega
      rw [hw_eq]
      have h := hinv.w_ok v hv hlt
      have hp := h1_pref _ h.1
      exact ⟨by omega, hp.1.trans h.2.1, hp.2.trans h.2.2⟩
    · have hmem : v ∈ [] ++ vs := by
        simp only [List.nil_append, vs, List.mem_filter, List.mem_range, beq_iff_eq]
        exact ⟨hv, by omega⟩
      have h := hw_loop.2.2.2.2.2.2 v hmem
      dsimp only [id] at h
      rwa [← h1_nodes, ← h1_wIdx] at h
  have h1_q : ∀ v < C.gates.length, ∀ w < C.gates.length,
      1 ≤ C.gateDeg w → C.gateDeg w ≤ C.gateDeg v → C.gateDeg v < 2 * C.gateDeg w →
      C.gateDeg v - C.gateDeg w < D →
      st1.qIdx.getD (v * C.gates.length + w) 0 < st1.nodes.length ∧
      (degWires st1.nodes).getD (st1.qIdx.getD (v * C.gates.length + w) 0) 0 =
        C.gateDeg v - C.gateDeg w ∧
      (polyWires st1.nodes).getD (st1.qIdx.getD (v * C.gates.length + w) 0) 0 =
        quotPoly C v w := by
    intro v hv w hw hw1 hwv hv2w hvwD
    rw [h1_qIdx]
    have h := hinv.q_ok v hv w hw hw1 hwv hv2w hvwD
    have hp := h1_pref _ h.1
    exact ⟨by omega, hp.1.trans h.2.1, hp.2.trans h.2.2⟩
  set ps := vsbrQuotPairs C D
  have hps_spec : ∀ (nodes : List (BalNode F n)),
      st1.nodes.length ≤ nodes.length →
      (∀ u < st1.nodes.length,
        (degWires nodes).getD u 0 = (degWires st1.nodes).getD u 0 ∧
        (polyWires nodes).getD u 0 = (polyWires st1.nodes).getD u 0) →
      ∀ p ∈ ps,
        p.1 * C.gates.length + p.2 < C.gates.length * C.gates.length ∧
        (mkQuotNode C st1.wIdx st1.qIdx D p.1 p.2).deg = C.gateDeg p.1 - C.gateDeg p.2 ∧
        (mkQuotNode C st1.wIdx st1.qIdx D p.1 p.2).valid (degWires nodes) = true ∧
        (mkQuotNode C st1.wIdx st1.qIdx D p.1 p.2).fanin ≤ vsbrFaninBound C ∧
        (mkQuotNode C st1.wIdx st1.qIdx D p.1 p.2).evalPolyStep (polyWires nodes) =
          quotPoly C p.1 p.2 := by
    intro nodes hlen hpref p hp
    simp only [ps, vsbrQuotPairs, List.mem_filter, List.mem_flatMap, List.mem_map,
      List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
    rcases hp with ⟨⟨v, hv, w, hw, heq⟩, ⟨⟨⟨hw1, hwv⟩, hv2w⟩, hdiff⟩⟩
    subst heq
    dsimp only at hdiff ⊢
    have hkey_lt : v * C.gates.length + w < C.gates.length * C.gates.length := by
      calc v * C.gates.length + w
          < v * C.gates.length + C.gates.length := Nat.add_lt_add_left hw _
        _ = (v + 1) * C.gates.length := by simp [Nat.add_mul]
        _ ≤ C.gates.length * C.gates.length := Nat.mul_le_mul_right _ hv
    have hw_cur : 2 ≤ D → ∀ x < C.gates.length, C.gateDeg x ≤ D / 2 →
        st1.wIdx.getD x 0 < nodes.length ∧
        (degWires nodes).getD (st1.wIdx.getD x 0) 0 = C.gateDeg x ∧
        (polyWires nodes).getD (st1.wIdx.getD x 0) 0 = C.wirePoly x := by
      intro hD2 x hx hxD
      have h := h1_w x hx (by omega)
      have hp1 := hpref _ h.1
      exact ⟨lt_of_lt_of_le h.1 hlen, hp1.1.trans h.2.1, hp1.2.trans h.2.2⟩
    have hq_cur : 2 ≤ D → ∀ a < C.gates.length, ∀ b < C.gates.length,
        1 ≤ C.gateDeg b → C.gateDeg b ≤ C.gateDeg a → C.gateDeg a < 2 * C.gateDeg b →
        C.gateDeg a - C.gateDeg b ≤ D / 2 →
        st1.qIdx.getD (a * C.gates.length + b) 0 < nodes.length ∧
        (degWires nodes).getD (st1.qIdx.getD (a * C.gates.length + b) 0) 0 =
          C.gateDeg a - C.gateDeg b ∧
        (polyWires nodes).getD (st1.qIdx.getD (a * C.gates.length + b) 0) 0 = quotPoly C a b := by
      intro hD2 a ha b hb hb1 hba ha2b hd
      have h := h1_q a ha b hb hb1 hba ha2b (by omega)
      have hp1 := hpref _ h.1
      exact ⟨lt_of_lt_of_le h.1 hlen, hp1.1.trans h.2.1, hp1.2.trans h.2.2⟩
    have hm := mkQuotNode_spec C hWF D st1.wIdx st1.qIdx nodes hw_cur hq_cur hv hw hw1 hwv hv2w hdiff
    exact ⟨hkey_lt, hm.1.trans hdiff.symm, hm.2.1, hm.2.2.1, hm.2.2.2⟩
  have hps_compat : ∀ x ∈ ps, ∀ y ∈ ps,
      x.1 * C.gates.length + x.2 = y.1 * C.gates.length + y.2 →
      C.gateDeg x.1 - C.gateDeg x.2 = C.gateDeg y.1 - C.gateDeg y.2 ∧
      quotPoly C x.1 x.2 = quotPoly C y.1 y.2 := by
    intro ⟨a, b⟩ hx ⟨c, d⟩ hy heq
    simp only [ps, vsbrQuotPairs, List.mem_filter, List.mem_flatMap, List.mem_map,
      List.mem_range] at hx hy
    rcases hx with ⟨⟨a', ha', b', hb', h1e⟩, _⟩; cases h1e
    rcases hy with ⟨⟨c', hc', d', hd', h2e⟩, _⟩; cases h2e
    obtain ⟨rfl, rfl⟩ := pair_key_inj hb' hd' heq
    exact ⟨rfl, rfl⟩
  have hq_loop := foldl_append_node_spec (fun (p : Nat × Nat) => mkQuotNode C st1.wIdx st1.qIdx D p.1 p.2)
    (fun p => p.1 * C.gates.length + p.2) (fun p => C.gateDeg p.1 - C.gateDeg p.2)
    (fun p => quotPoly C p.1 p.2) (vsbrFaninBound C) (C.gates.length * C.gates.length)
    st1.nodes ps hps_spec hps_compat ps [] st1.nodes st1.qIdx
    (fun _ hp => hp) (fun _ hp => by cases hp)
    h1_val (by rw [h1_qIdx]; exact hinv.qIdx_len) h1_fan (le_refl _)
    (fun _ _ => ⟨rfl, rfl⟩) (fun _ hp => by cases hp)
  set st2 := vsbrQuotPass C D st1
  have h2_fold := vsbrQuotPass_foldl_eq C D st1.wIdx st1.qIdx ps st1.qIdx st1.nodes
  have h2_nodes : st2.nodes = (ps.foldl (fun (p : List (BalNode F n) × List Nat) (v, w) =>
      (p.1 ++ [mkQuotNode C st1.wIdx st1.qIdx D v w],
        p.2.set (v * C.gates.length + w) p.1.length)) (st1.nodes, st1.qIdx)).1 := h2_fold.1
  have h2_wIdx : st2.wIdx = st1.wIdx := h2_fold.2.1
  have h2_qIdx : st2.qIdx = (ps.foldl (fun (p : List (BalNode F n) × List Nat) (v, w) =>
      (p.1 ++ [mkQuotNode C st1.wIdx st1.qIdx D v w],
        p.2.set (v * C.gates.length + w) p.1.length)) (st1.nodes, st1.qIdx)).2 := h2_fold.2.2
  have h2_len : st2.nodes.length = st1.nodes.length + ps.length := by
    rw [h2_nodes]; exact hq_loop.1
  have h2_pref : ∀ u < st1.nodes.length,
      (degWires st2.nodes).getD u 0 = (degWires st1.nodes).getD u 0 ∧
      (polyWires st2.nodes).getD u 0 = (polyWires st1.nodes).getD u 0 := by
    rw [h2_nodes]; exact hq_loop.2.2.2.2.1
  refine ⟨by rw [h2_len, h1_len], ?_⟩
  refine ⟨by rw [h2_nodes]; exact hq_loop.2.2.1, by rw [h2_wIdx]; exact h1_wlen,
    by rw [h2_qIdx]; exact hq_loop.2.1, by rw [h2_nodes]; exact hq_loop.2.2.2.1, ?_, ?_⟩
  · intro v hv hvD
    rw [h2_wIdx]
    have h := h1_w v hv (by omega)
    have hp := h2_pref _ h.1
    exact ⟨by omega, hp.1.trans h.2.1, hp.2.trans h.2.2⟩
  · intro v hv w hw hw1 hwv hv2w hvwD
    by_cases hlt : C.gateDeg v - C.gateDeg w < D
    · have hq_eq : st2.qIdx.getD (v * C.gates.length + w) 0 =
          st1.qIdx.getD (v * C.gates.length + w) 0 := by
        rw [h2_qIdx]
        refine hq_loop.2.2.2.2.2.1 _ fun p hab heq => ?_
        simp only [ps, vsbrQuotPairs, List.mem_filter, List.mem_flatMap, List.mem_map,
          List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hab
        rcases hab with ⟨⟨a', ha', b', hb', hpe⟩, ⟨_, hdiff⟩⟩
        subst hpe
        dsimp only at heq hdiff
        obtain ⟨rfl, rfl⟩ := pair_key_inj hb' hw heq
        omega
      rw [hq_eq]
      have h := h1_q v hv w hw hw1 hwv hv2w hlt
      have hp := h2_pref _ h.1
      exact ⟨by omega, hp.1.trans h.2.1, hp.2.trans h.2.2⟩
    · have hmem : (v, w) ∈ [] ++ ps := by
        simp only [List.nil_append, ps, vsbrQuotPairs, List.mem_filter, List.mem_flatMap,
          List.mem_map, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨⟨v, hv, w, hw, rfl⟩, ⟨⟨⟨hw1, hwv⟩, hv2w⟩, by omega⟩⟩
      have h := hq_loop.2.2.2.2.2.2 (v, w) hmem
      rwa [← h2_nodes, ← h2_qIdx] at h

/-- Complete specification of `vsbrCompile`: compiles any well-formed `HomogArithDAG F n` of
size `s` and degree `d` into a well-formed `BalancedHomogDAG F n` of size `≤ s + s ^ 2`, fan-in
bound `≤ s ^ 4 + s ^ 2 + s + 1`, exact syntactic degree `d`, and identical formal polynomial
`C.toMvPoly`. -/
theorem vsbrCompile_spec {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (hWF : C.WellFormed = true) :
    (vsbrCompile C).WellFormed = true ∧
    (vsbrCompile C).size ≤ C.size + C.size ^ 2 ∧
    (vsbrCompile C).faninBound ≤ C.size ^ 4 + C.size ^ 2 + C.size + 1 ∧
    (vsbrCompile C).degree = C.degree ∧
    (vsbrCompile C).toMvPoly = C.toMvPoly := by
  have hwf' := hWF
  simp only [HomogArithDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq] at hwf'
  set s := C.gates.length
  set init : VSBRState F n := ⟨[], List.replicate s 0, List.replicate (s * s) 0⟩
  have hinit : StageInv C 0 init := by
    refine ⟨rfl, by simp [init, s], by simp [init, s], by simp [init], ?_, ?_⟩
    · intro v _ hv0; cases hv0
    · intro v _ w _ _ _ _ h0; cases h0
  have hfold : ∀ (m : Nat),
      let st := (List.range m).foldl (fun st D =>
        vsbrQuotPass C D (vsbrWirePass C D st)) init
      st.nodes.length =
        ((List.range m).map fun D =>
          ((List.range s).filter fun v => C.gateDeg v == D).length +
          (vsbrQuotPairs C D).length).sum ∧
      StageInv C m st := by
    intro m
    induction m with
    | zero =>
        refine ⟨by simp [init], hinit⟩
    | succ k ih =>
        dsimp only at ih ⊢
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
        have hstep := vsbrStep_spec C hWF k _ ih.2
        refine ⟨by rw [hstep.1, ih.1]; dsimp only [s]; omega, hstep.2⟩
  obtain ⟨hlen, hinv⟩ := hfold (C.degree + 1)
  have hst_w := hinv.w_ok C.output hwf'.2 (Nat.lt_succ_self _)
  have hsum_v :
      ((List.range (C.degree + 1)).map fun D =>
        ((List.range s).filter fun v => C.gateDeg v == D).length).sum ≤ s := by
    simpa [List.length_range] using
      list_range_sum_filter_eq_le (List.range s) C.gateDeg (C.degree + 1)
  have hsum_q :
      ((List.range (C.degree + 1)).map fun D => (vsbrQuotPairs C D).length).sum ≤ s * s := by
    set allPairs := (List.range s).flatMap fun v => (List.range s).map fun w => (v, w)
    have hfilt : ∀ D, (vsbrQuotPairs C D).length ≤
        (allPairs.filter fun p => C.gateDeg p.1 - C.gateDeg p.2 == D).length := by
      intro D
      unfold vsbrQuotPairs
      have hlen_le : ∀ {α : Type} (xs : List α) (p q : α → Bool),
          (∀ x, p x = true → q x = true) → (xs.filter p).length ≤ (xs.filter q).length := by
        intro α xs p q hpq
        induction xs with
        | nil => simp
        | cons x xs ihx =>
            simp only [List.filter_cons]
            cases hpx : p x with
            | false =>
                cases hqx : q x <;> simp [List.length_cons] <;> omega
            | true =>
                have hqx := hpq x hpx
                simp [hqx, ihx]
      refine hlen_le allPairs _ _ fun ⟨v, w⟩ hp => ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      exact hp.2
    have hsum_le :
        ((List.range (C.degree + 1)).map fun D => (vsbrQuotPairs C D).length).sum ≤
        ((List.range (C.degree + 1)).map fun D =>
          (allPairs.filter fun p => C.gateDeg p.1 - C.gateDeg p.2 == D).length).sum := by
      clear hlen hinv hst_w hsum_v
      induction (List.range (C.degree + 1)) with
      | nil => simp
      | cons D ds ihd =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (hfilt D) ihd
    have hkey := list_range_sum_filter_eq_le allPairs (fun p => C.gateDeg p.1 - C.gateDeg p.2)
      (C.degree + 1)
    have hall_len : allPairs.length = s * s := by
      have hfm : ∀ (ls : List Nat),
          (ls.flatMap fun v => (List.range s).map fun w => (v, w)).length = ls.length * s := by
        intro ls
        induction ls with
        | nil => simp
        | cons v vs ih =>
            simp [List.flatMap_cons, List.length_map, List.length_range, ih,
              Nat.succ_mul, Nat.add_comm]
      dsimp only [allPairs]
      rw [hfm (List.range s), List.length_range]
    omega
  have hsum_split :
      ((List.range (C.degree + 1)).map fun D =>
        ((List.range s).filter fun v => C.gateDeg v == D).length +
        (vsbrQuotPairs C D).length).sum =
      ((List.range (C.degree + 1)).map fun D =>
        ((List.range s).filter fun v => C.gateDeg v == D).length).sum +
      ((List.range (C.degree + 1)).map fun D => (vsbrQuotPairs C D).length).sum := by
    clear hlen hinv hst_w hsum_v hsum_q
    induction (List.range (C.degree + 1)) with
    | nil => simp
    | cons D ds ihd => simp only [List.map_cons, List.sum_cons, ihd]; omega
  dsimp only [vsbrCompile, vsbrCompileState]
  refine ⟨?_, ?_, ?_, hst_w.2.1, hst_w.2.2⟩
  · simp only [BalancedHomogDAG.WellFormed, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hinv.nodes_valid, hst_w.1⟩
  · change (vsbrCompileState C).nodes.length ≤ s + s ^ 2
    dsimp only [vsbrCompileState]
    rw [hlen, hsum_split, sq]
    omega
  · change ((vsbrCompileState C).nodes.map BalNode.fanin).foldr max 0 ≤ s ^ 4 + s ^ 2 + s + 1
    have hfb : ((vsbrCompileState C).nodes.map BalNode.fanin).foldr max 0 ≤
        s * s * max 1 (s * s) + s + 1 := hinv.fanin_le
    have hs1 : 1 ≤ s := by omega
    have hsq1 : 1 ≤ s * s := Nat.mul_pos hs1 hs1
    have hmax : max 1 (s * s) = s * s := max_eq_right hsq1
    rw [hmax] at hfb
    have hpow4 : s * s * (s * s) = s ^ 4 := by ring
    have hpow2 : s * s = s ^ 2 := by ring
    rw [hpow4] at hfb
    exact le_trans hfb (by omega)

/-! ## Section 4: VSBR Logarithmic-Depth Reduction Theorems -/

/-- **VSBR (1983) Logarithmic-Depth Reduction (`vsbr_log_depth_reduction`):**
Every well-formed homogeneous arithmetic circuit `C : HomogArithDAG F n` of size `s` and degree
`d` compiles to a well-formed binary `ArithDAG F n` of size `O(s^6)`, multiplicative depth
`≤ 3 * ceilLog2 d + 1`, and binary depth `O(log d · log s)` computing `C.toMvPoly`. -/
theorem vsbr_log_depth_reduction {F : Type} [CommSemiring F] {n : Nat}
    (C : HomogArithDAG F n) (hWF : C.WellFormed = true) :
    let D := balancedHomogToArithDAG (vsbrCompile C)
    D.WellFormed ∧
    D.size ≤ (C.size + C.size ^ 2) * (9 * (C.size ^ 4 + C.size ^ 2 + C.size + 1) + 9) ∧
    arithDAGMultDepth D ≤ 3 * ceilLog2 C.degree + 1 ∧
    arithDAGBinaryDepth D ≤
      (3 + ceilLog2 (C.size ^ 4 + C.size ^ 2 + C.size + 2)) * ceilLog2 C.degree +
        ceilLog2 (C.size ^ 4 + C.size ^ 2 + C.size + 2) + 1 ∧
    D.toMvPoly = C.toMvPoly := by
  obtain ⟨hB_wf, hB_sz, hB_fan, hB_deg, hB_pol⟩ := vsbrCompile_spec C hWF
  obtain ⟨hD_wf, hD_sz, hD_md, hD_bd, hD_pol⟩ := balancedHomogToArithDAG_spec (vsbrCompile C) hB_wf
  refine ⟨hD_wf, ?_, ?_, ?_, hD_pol.trans hB_pol⟩
  · refine hD_sz.trans ?_
    gcongr
  · rwa [hB_deg] at hD_md
  · rw [hB_deg] at hD_bd
    refine hD_bd.trans ?_
    have hclog : ceilLog2 ((vsbrCompile C).faninBound + 1) ≤
        ceilLog2 (C.size ^ 4 + C.size ^ 2 + C.size + 2) := ceilLog2_mono (by omega)
    gcongr

/-- **VSBR General-Circuit Logarithmic-Depth Reduction (`vsbr_general_circuit_log_depth_reduction`):**
For any well-formed `ArithDAG F n` `C` of size `s` and target degree `d`:
if `C.toMvPoly.IsHomogeneous d`, `C` compiles (via Strassen homogenization + VSBR) to an
equivalent binary `ArithDAG F n` of multiplicative depth `≤ 3 * ceilLog2 d + 1`, binary depth
`O(log d · log(s · d))`, and size `poly(s, d)`. -/
theorem vsbr_general_circuit_log_depth_reduction {F : Type} [CommRing F] {n : Nat}
    (C : ArithDAG F n) (hWF : C.WellFormed) (d : Nat) (hhom : C.toMvPoly.IsHomogeneous d) :
    let H := strassenHomogenizeAt C d d
    let D := balancedHomogToArithDAG (vsbrCompile H)
    D.WellFormed ∧
    D.size ≤ (H.size + H.size ^ 2) * (9 * (H.size ^ 4 + H.size ^ 2 + H.size + 1) + 9) ∧
    H.size ≤ C.size * (d + 1) ^ 2 + 1 ∧
    arithDAGMultDepth D ≤ 3 * ceilLog2 d + 1 ∧
    arithDAGBinaryDepth D ≤
      (3 + ceilLog2 (H.size ^ 4 + H.size ^ 2 + H.size + 2)) * ceilLog2 d +
        ceilLog2 (H.size ^ 4 + H.size ^ 2 + H.size + 2) + 1 ∧
    D.toMvPoly = C.toMvPoly := by
  obtain ⟨hpart1, _, hhom_eq⟩ := strassen_homogenization C hWF d
  obtain ⟨hH_wf, hH_sz, hH_deg, _⟩ := hpart1 d (le_refl d)
  obtain ⟨hD_wf, hD_sz, hD_md, hD_bd, hD_pol⟩ :=
    vsbr_log_depth_reduction (strassenHomogenizeAt C d d) hH_wf
  rw [hH_deg] at hD_md hD_bd
  exact ⟨hD_wf, hD_sz, hH_sz, hD_md, hD_bd, hD_pol.trans (hhom_eq hhom)⟩

/-- **VSBR Reduction for `AlgCircuit F n` (`vsbr_alg_circuit_log_depth_reduction`):**
Every well-formed `AlgCircuit F n` computing a degree-`d` homogeneous polynomial compiles to an
equivalent binary `ArithDAG F n` of multiplicative depth `≤ 3 * ceilLog2 d + 1`, binary depth
`O(log d · log(C.numGates · d))`, and size `poly(C.numGates, d)`. -/
theorem vsbr_alg_circuit_log_depth_reduction {F : Type} [CommRing F] {n : Nat}
    (C : PNP.IdealProofSystem.AlgCircuit F n) (hWF : C.WellFormed = true)
    (d : Nat) (hhom : C.toMvPoly.IsHomogeneous d) :
    let A := algCircuitToArithDAG C
    let H := strassenHomogenizeAt A d d
    let D := balancedHomogToArithDAG (vsbrCompile H)
    D.WellFormed ∧
    D.size ≤ (H.size + H.size ^ 2) * (9 * (H.size ^ 4 + H.size ^ 2 + H.size + 1) + 9) ∧
    H.size ≤ C.numGates * (d + 1) ^ 2 + 1 ∧
    arithDAGMultDepth D ≤ 3 * ceilLog2 d + 1 ∧
    arithDAGBinaryDepth D ≤
      (3 + ceilLog2 (H.size ^ 4 + H.size ^ 2 + H.size + 2)) * ceilLog2 d +
        ceilLog2 (H.size ^ 4 + H.size ^ 2 + H.size + 2) + 1 ∧
    D.toMvPoly = C.toMvPoly := by
  obtain ⟨hA_wf, hA_sz, _, _, hA_pol⟩ := algCircuitToArithDAG_spec C
  have hhomA : (algCircuitToArithDAG C).toMvPoly.IsHomogeneous d := hA_pol ▸ hhom
  obtain ⟨hD_wf, hD_sz, hH_sz, hD_md, hD_bd, hD_pol⟩ :=
    vsbr_general_circuit_log_depth_reduction (algCircuitToArithDAG C) (hA_wf hWF) d hhomA
  rw [hA_sz] at hH_sz
  exact ⟨hD_wf, hD_sz, hH_sz, hD_md, hD_bd, hD_pol.trans hA_pol⟩

end PNP.VSBRMainTheorem
