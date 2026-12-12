/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Bollig08MultMSBInequalityCore
import PNP.Bollig08SeparatedPairFoolingCore
import PNP.Bryant86CanonicityAndApplyCore
import PNP.Bryant86OBDDCore
import PNP.Bryant86OrderingSeparationTheorem
import PNP.ROBDDCanonicityBryant86Atlas

/-!
# Bollig (`2008`) Arbitrary-Order Exponential `OBDD` & `DFA` Lower Bound for `mulMSB`

This module completes the proof of Beate Bollig, *"On the OBDD complexity of the most significant
bit of integer multiplication"*, *TAMC 2008*, LNCS Vol. 4978, pp. 306–317
(`doi:10.1007/978-3-540-79228-4_27`) / *Theoretical Computer Science* 412(18):1686–1695, 2011
(`doi:10.1016/j.tcs.2010.12.043`) / *ECCC TR08-056*, closing the integer-multiplication `OBDD`
scope boundary noted in `PNP.ROBDDCanonicityBryant86Atlas`.

## Main Theorems & Errata Repairs

1. **Repaired `Case 2.1` (`[BOLLIG08-E2]` & `[BOLLIG08-E6]`):**
   - `bollig08_case2_1_cofactors_lb`: retains pivot `i_min = F.min'` for local carry-free two's
     complement, varies `F_free = (F.erase i_min).erase i_max`, and shifts the guard bit to
     `y_{2m+5+i_max+d} = 1`, establishing `2 ^ (F.card - 2) ≤ (allCofactors π (mulMSB (2 * h)) k).card`.
   - `bollig08_e2_e6_refutations`: explicit `162`-bit witness (`m = 8, d = 4, I' = {0,1,2,3}, F = {1,3}`)
     refuting Bollig's colliding guard bit `y_{2m+5+max I'+d+1} = y_{29} = y_{2m+5+2d+min I'}`
     (`r' = 2816 < 2992 = u * w`), plus refutation of dropping pivot `i_min`.
2. **Repaired `Case 2.2` (`[BOLLIG08-E4]`):**
   - `bollig08_case2_2_cofactors_lb`: keeps `i_min = I.min'` pinned to `(w_{i_min}, w_{i_min+d}) = (1, 0)`
     and varies `I_free = I.erase i_min`, yielding `2 ^ (I.card - 1) ≤ (allCofactors π (mulMSB (2 * h)) k).card`.
   - `bollig08_e4_minI_conflict_refutation`: explicit witness showing why flipping `y_{h+min I+1}` to
     `!w_{min I}` violates two's complement `2 ^ (3 * m + 2)`.
3. **Full `3`-Way Dichotomy, General-`n` Parameterization (`[BOLLIG08-E3]`, `[BOLLIG08-E5]`), &
   Main Lower Bounds (`Theorem 1`):**
   - `bolligM (n : Nat) : Nat := (n / 6 - 3) / 3` (uniform across all `n : Nat`, avoiding any
     `(n / 6 - 1) % 3 = 2` divisibility restriction).
   - `bollig08_cofactors_exp_lb`: for every `n : Nat` and every ordering `π : Equiv.Perm (Fin (2 * n))`,
     there exists a cut `k ≤ 2 * n` with `2 ^ (bolligM n / 24 - 1) ≤ (allCofactors π (mulMSB n) k).card`.
   - `bollig08_mulMSB_obdd_exp_lb`, `bollig08_mulMSB_robdd_exp_lb`, `bollig08_mulMSB_dfa_exp_lb`,
     and `bollig08_const_vs_two_input_dichotomy`.

**Honest scope note (`[BOLLIG08-E3]`):** The `14`-line unproved remarks on page 14 of *ECCC TR08-056*
mentioning an improved `Ω(2^{n / 288})` exponent and Gergov's (`1994`) lower bound are outside the
proved theorem scope and intentionally not asserted.
-/

set_option autoImplicit false

namespace PNP.Bollig08MultMSBOBDDLowerBoundTheorem

open PNP.Bryant86OBDDCore
open PNP.Bryant86CanonicityAndApplyCore
open PNP.Bryant86OrderingSeparationTheorem
open PNP.ROBDDCanonicityBryant86Atlas
open PNP.Bollig08MultMSBInequalityCore
open PNP.Bollig08SeparatedPairFoolingCore

/-! ## Section 1: Bit-Window Helpers & Repaired `Case 2.1` (`[BOLLIG08-E2, E6]`) -/

private theorem natOfBits_dvd_of_low_zero {k s : Nat} (b : Fin k → Bool)
    (hlo : ∀ i : Fin k, i.val < s → b i = false) :
    2 ^ s ∣ natOfBits k b := by
  unfold natOfBits
  refine Finset.dvd_sum fun i _ => ?_
  by_cases hi : i.val < s
  · simp [hlo i hi]
  · split_ifs
    · exact Nat.pow_dvd_pow 2 (by omega)
    · exact dvd_zero _

private theorem natOfBits_lt_of_high_zero {k s : Nat} (b : Fin k → Bool) (hs : s ≤ k)
    (hhi : ∀ i : Fin k, s ≤ i.val → b i = false) :
    natOfBits k b < 2 ^ s := by
  rw [natOfBits_cast (show k = s + (k - s) by omega), natOfBits_add]
  have h0 : natOfBits (k - s) (fun i => b ⟨s + i.val, by omega⟩) = 0 := by
    unfold natOfBits; refine Finset.sum_eq_zero fun i _ => ?_
    exact congrArg (fun x => if x = true then 2 ^ i.val else 0)
      (hhi ⟨s + i.val, by omega⟩ (by dsimp only; omega))
  rw [h0, Nat.mul_zero, Nat.add_zero]
  exact natOfBits_lt s _

private theorem sum_shift_window {N a L : Nat} (hN : a + L ≤ N) (b : Fin N → Bool) :
    (∑ i : Fin L, if b ⟨a + i.val, by omega⟩ = true then 2 ^ (a + i.val) else 0) =
      2 ^ a * natOfBits L (fun i => b ⟨a + i.val, by omega⟩) := by
  unfold natOfBits; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [Nat.pow_add]
  · simp

private theorem sum_eq_shift_window {N a L : Nat} (hN : a + L ≤ N) (f : Fin N → Nat)
    (hzero : ∀ j : Fin N, ¬ (a ≤ j.val ∧ j.val < a + L) → f j = 0) :
    (∑ j : Fin N, f j) = ∑ i : Fin L, f ⟨a + i.val, by omega⟩ := by
  let S : Finset (Fin N) := Finset.univ.filter fun j => a ≤ j.val ∧ j.val < a + L
  have h1 : (∑ j : Fin N, f j) = ∑ j ∈ S, f j := by
    symm; refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact hzero j hj
  rw [h1]; symm
  refine Finset.sum_nbij (fun i : Fin L => (⟨a + i.val, by omega⟩ : Fin N))
    (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩)
    (fun i₁ _ i₂ _ h => Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
    (fun j hj => by
      have hj' : a ≤ j.val ∧ j.val < a + L := (Finset.mem_filter.mp hj).2
      exact ⟨⟨j.val - a, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩)
    (fun _ _ => rfl)

private theorem sum_bool_window {N a L : Nat} (hN : a + L ≤ N) (b : Fin N → Bool) :
    (∑ j : Fin N, if a ≤ j.val ∧ j.val < a + L then (if b j = true then 2 ^ j.val else 0) else 0) =
      (∑ t : Fin L, if b ⟨a + t.val, by omega⟩ = true then 2 ^ t.val else 0) * 2 ^ a := by
  rw [sum_eq_shift_window (a := a) (L := L) hN _ (fun j hj => by simp only [hj, ↓reduceIte])]
  have hc : (∑ i : Fin L, if a ≤ a + i.val ∧ a + i.val < a + L then
      (if b ⟨a + i.val, by omega⟩ = true then 2 ^ (a + i.val) else 0) else 0) =
      ∑ i : Fin L, if b ⟨a + i.val, by omega⟩ = true then 2 ^ (a + i.val) else 0 :=
    Finset.sum_congr rfl fun i _ => by
      have : a ≤ a + i.val ∧ a + i.val < a + L := by omega
      simp only [this, and_self, ↓reduceIte]
  rw [hc, sum_shift_window hN b, Nat.mul_comm]; rfl

private theorem sum_ones_window {N a L : Nat} (hN : a + L ≤ N) :
    (∑ j : Fin N, if a ≤ j.val ∧ j.val < a + L then 2 ^ j.val else 0) = (2 ^ L - 1) * 2 ^ a := by
  rw [sum_eq_shift_window (a := a) (L := L) hN _ (fun j hj => by simp only [hj, ↓reduceIte])]
  have h1 : (∑ i : Fin L, if a ≤ a + i.val ∧ a + i.val < a + L then 2 ^ (a + i.val) else 0) =
      2 ^ a * natOfBits L (fun _ => true) := by
    unfold natOfBits; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    have hc : a ≤ a + i.val ∧ a + i.val < a + L := by omega
    simp only [hc, and_self, ↓reduceIte, Nat.pow_add]
  rw [h1, natOfBits_true, Nat.mul_comm]

private theorem allCofactors_card_pos {N : Nat} (π : Equiv.Perm (Fin N))
    (f : (Fin N → Bool) → Bool) (k : Nat) : 1 ≤ (allCofactors π f k).card := by
  classical
  unfold allCofactors
  exact Finset.card_pos.mpr ⟨cofactor π f k (fun _ => false),
    Finset.mem_image.mpr ⟨fun _ => false, Finset.mem_univ _, rfl⟩⟩

private theorem wegenerAssign_eq_of_components {h m d : Nat}
    {w₁ w₂ y₁ y₂ : Fin m → Bool} {r₁ r₂ : Fin (2 * m) → Bool} (v : Fin (2 * (2 * h)))
    (hw : v.val < 2 * h → ∀ (h2 : h ≤ v.val ∧ v.val < h + m),
      w₁ ⟨v.val - h, by omega⟩ = w₂ ⟨v.val - h, by omega⟩)
    (hr : ¬ v.val < 2 * h → ∀ (h2 : 2 * m + 5 ≤ v.val - 2 * h ∧ v.val - 2 * h < 4 * m + 5),
      r₁ ⟨v.val - 2 * h - (2 * m + 5), by omega⟩ = r₂ ⟨v.val - 2 * h - (2 * m + 5), by omega⟩)
    (hy : ¬ v.val < 2 * h → ∀ (h2 : h + 1 ≤ v.val - 2 * h ∧ v.val - 2 * h < h + m + 1),
      y₁ ⟨v.val - 2 * h - (h + 1), by omega⟩ = y₂ ⟨v.val - 2 * h - (h + 1), by omega⟩) :
    wegenerAssign h m d w₁ y₁ r₁ v = wegenerAssign h m d w₂ y₂ r₂ v := by
  dsimp only [wegenerAssign]
  by_cases hlt : v.val < 2 * h
  · simp only [hlt, ↓reduceIte]
    by_cases htop : v.val = 2 * h - 1; · simp only [htop, ↓reduceIte]
    simp only [htop, ↓reduceIte]
    by_cases h1 : h ≤ v.val ∧ v.val < h + m; · simp only [h1, and_self, ↓reduceDIte]; exact hw hlt h1
    simp only [h1, ↓reduceDIte]
  · simp only [hlt, ↓reduceIte]
    by_cases c1 : 2 ≤ v.val - 2 * h ∧ v.val - 2 * h ≤ 2 * m + 1; · simp only [c1, and_self, ↓reduceIte]
    simp only [c1, ↓reduceIte]
    by_cases c2 : 2 * m + 5 ≤ v.val - 2 * h ∧ v.val - 2 * h < 4 * m + 5
    · simp only [c2, and_self, ↓reduceDIte]; exact hr hlt c2
    simp only [c2, ↓reduceDIte]
    by_cases c3 : 4 * m + 6 ≤ v.val - 2 * h ∧ v.val - 2 * h < 6 * m + 6; · simp only [c3, and_self, ↓reduceIte]
    simp only [c3, ↓reduceIte]
    by_cases c4 : h + 1 ≤ v.val - 2 * h ∧ v.val - 2 * h < h + m + 1
    · simp only [c4, and_self, ↓reduceDIte]; exact hy hlt c4
    simp only [c4, ↓reduceDIte]

-- Clean top-level `Case 2.1` bit constructors & standalone arithmetic evaluation lemmas.
private def c21WBits {m d : Nat} (i_min : Nat) (wFree : Fin m → Bool) : Fin m → Bool := fun j =>
  if j.val = i_min + d then true
  else if h : d ≤ j.val ∧ j.val - d < m then wFree ⟨j.val - d, h.2⟩
  else false

private def c21YWBits {m d : Nat} (i_min : Nat) (wFree : Fin m → Bool) : Fin m → Bool := fun j =>
  if j.val < i_min + d then false
  else if j.val = i_min + d then true
  else !c21WBits (d := d) i_min wFree j

private def c21RBits {m d : Nat} (i_min i_max : Nat) (rFree : Fin m → Bool) :
    Fin (2 * m) → Bool := fun j =>
  if j.val = i_max + d then true
  else if j.val = 2 * d + i_min then true
  else if h : 2 * d ≤ j.val ∧ j.val - 2 * d < m then rFree ⟨j.val - 2 * d, h.2⟩
  else false

private theorem c21_w_val {m d i_min i_max : Nat} (hi_max : i_max < m / 2)
    (hmin_d : m / 2 ≤ i_min + d) (hmax_d : i_max + d < m) (hmin_lt : i_min < i_max)
    (wFree : Fin m → Bool)
    (hsupp : ∀ i : Fin m, wFree i = true → i_min < i.val ∧ i.val < i_max) :
    natOfBits m (c21WBits (d := d) i_min wFree) = (2 ^ i_min + natOfBits m wFree) * 2 ^ d := by
  unfold natOfBits
  have hpt : ∀ j : Fin m,
      (if c21WBits (d := d) i_min wFree j = true then 2 ^ j.val else 0) =
      (if j = ⟨i_min + d, by omega⟩ then 2 ^ (i_min + d) else 0) +
      (if h : d ≤ j.val ∧ j.val - d < m then
        (if wFree ⟨j.val - d, h.2⟩ = true then 2 ^ j.val else 0) else 0) := by
    intro j; dsimp only [c21WBits]
    by_cases heq : j.val = i_min + d
    · have hf : j = ⟨i_min + d, by omega⟩ := Fin.ext heq
      have h1 : d ≤ i_min + d ∧ i_min + d - d < m := by omega
      have hwf : wFree ⟨i_min + d - d, h1.2⟩ = false := by
        by_contra ht; have := hsupp ⟨i_min + d - d, h1.2⟩ (Bool.eq_true_of_not_eq_false ht)
        dsimp at this; omega
      simp only [hf, ↓reduceIte, h1, and_self, ↓reduceDIte, hwf, Bool.false_eq_true, Nat.add_zero]
    · have hnf : j ≠ ⟨i_min + d, by omega⟩ := fun h => heq (congrArg Fin.val h)
      simp only [heq, hnf, ↓reduceIte, Nat.zero_add]
      by_cases h1 : d ≤ j.val ∧ j.val - d < m
      · simp only [h1, and_self, ↓reduceDIte]
      · simp only [h1, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
  simp_rw [hpt]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  have hshift : (∑ j : Fin m, if h : d ≤ j.val ∧ j.val - d < m then
      (if wFree ⟨j.val - d, h.2⟩ = true then 2 ^ j.val else 0) else 0) =
      2 ^ d * ∑ i : Fin m, if wFree i = true then 2 ^ i.val else 0 := by
    rw [sum_eq_shift_window (a := d) (L := m - d) (by omega) _ (fun j hj => by
      have : ¬ (d ≤ j.val ∧ j.val - d < m) := by omega
      simp only [this, ↓reduceDIte])]
    have h1 : (∑ i : Fin (m - d), if h : d ≤ d + i.val ∧ d + i.val - d < m then
        (if wFree ⟨d + i.val - d, h.2⟩ = true then 2 ^ (d + i.val) else 0) else 0) =
        2 ^ d * ∑ i : Fin (m - d), if wFree ⟨i.val, by omega⟩ = true then 2 ^ i.val else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      have hle : d ≤ d + i.val := by omega
      have hlt : i.val < m := by omega
      simp only [Nat.add_sub_cancel_left, hle, hlt, and_self, ↓reduceDIte]
      split_ifs <;> simp [Nat.pow_add]
    have h2 : (∑ i : Fin m, if wFree i = true then 2 ^ i.val else 0) =
        ∑ i : Fin (m - d), if wFree ⟨i.val, by omega⟩ = true then 2 ^ i.val else 0 := by
      rw [sum_eq_shift_window (a := 0) (L := m - d) (by omega) _ (fun i hi => by
        have hwf : wFree i = false := by
          by_contra ht; have := hsupp i (Bool.eq_true_of_not_eq_false ht); omega
        simp only [hwf, Bool.false_eq_true, ↓reduceIte])]
      refine Finset.sum_congr rfl fun i _ => by simp only [Nat.zero_add]
    rw [h1, h2]
  rw [hshift, Nat.pow_add, Nat.add_mul, Nat.mul_comm (2 ^ d)]

private theorem c21_r_val {m d i_min i_max : Nat} (hdm : d < m) (hi_max : i_max < m / 2)
    (hmin_d : m / 2 ≤ i_min + d) (hmax_d : i_max + d < m) (hmin_lt : i_min < i_max)
    (rFree : Fin m → Bool)
    (hsupp : ∀ i : Fin m, rFree i = true → i_min < i.val ∧ i.val < i_max) :
    natOfBits (2 * m) (c21RBits (d := d) i_min i_max rFree) =
      (2 ^ i_min + natOfBits m rFree) * 2 ^ (2 * d) + 2 ^ (i_max + d) := by
  unfold natOfBits
  have hpt : ∀ j : Fin (2 * m),
      (if c21RBits (d := d) i_min i_max rFree j = true then 2 ^ j.val else 0) =
      (if j = ⟨i_max + d, by omega⟩ then 2 ^ (i_max + d) else 0) +
      ((if j = ⟨2 * d + i_min, by omega⟩ then 2 ^ (2 * d + i_min) else 0) +
      (if h : 2 * d ≤ j.val ∧ j.val - 2 * d < m then
        (if rFree ⟨j.val - 2 * d, h.2⟩ = true then 2 ^ j.val else 0) else 0)) := by
    intro j; dsimp only [c21RBits]
    by_cases h1 : j.val = i_max + d
    · have hf1 : j = ⟨i_max + d, by omega⟩ := Fin.ext h1
      have hne2 : (⟨i_max + d, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * d + i_min, by omega⟩ := fun h => by
        have hv := congrArg Fin.val h; dsimp at hv; omega
      simp only [hf1, ↓reduceIte, hne2, Nat.zero_add]
      by_cases hc : 2 * d ≤ i_max + d ∧ i_max + d - 2 * d < m
      · have hrf : rFree ⟨i_max + d - 2 * d, hc.2⟩ = false := by
          by_contra ht; have := hsupp ⟨i_max + d - 2 * d, hc.2⟩ (Bool.eq_true_of_not_eq_false ht)
          dsimp at this; omega
        simp only [hc, and_self, ↓reduceDIte, hrf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      · simp only [hc, ↓reduceDIte, Nat.add_zero]
    · have hf1 : j ≠ ⟨i_max + d, by omega⟩ := fun h => h1 (congrArg Fin.val h)
      simp only [h1, hf1, ↓reduceIte, Nat.zero_add]
      by_cases h2 : j.val = 2 * d + i_min
      · have hf2 : j = ⟨2 * d + i_min, by omega⟩ := Fin.ext h2
        have hc : 2 * d ≤ 2 * d + i_min ∧ 2 * d + i_min - 2 * d < m := by omega
        have hrf : rFree ⟨2 * d + i_min - 2 * d, hc.2⟩ = false := by
          by_contra ht; have := hsupp ⟨2 * d + i_min - 2 * d, hc.2⟩ (Bool.eq_true_of_not_eq_false ht)
          dsimp at this; omega
        simp only [hf2, ↓reduceIte, hc, and_self, ↓reduceDIte, hrf, Bool.false_eq_true, Nat.add_zero]
      · have hf2 : j ≠ ⟨2 * d + i_min, by omega⟩ := fun h => h2 (congrArg Fin.val h)
        simp only [h2, hf2, ↓reduceIte, Nat.zero_add]
        by_cases hc : 2 * d ≤ j.val ∧ j.val - 2 * d < m
        · simp only [hc, and_self, ↓reduceDIte]
        · simp only [hc, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
  simp_rw [hpt]; rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  have hshift : (∑ j : Fin (2 * m), if h : 2 * d ≤ j.val ∧ j.val - 2 * d < m then
      (if rFree ⟨j.val - 2 * d, h.2⟩ = true then 2 ^ j.val else 0) else 0) =
      2 ^ (2 * d) * ∑ i : Fin m, if rFree i = true then 2 ^ i.val else 0 := by
    rw [sum_eq_shift_window (a := 2 * d) (L := 2 * m - 2 * d) (by omega) _ (fun j hj => by
      have : ¬ (2 * d ≤ j.val ∧ j.val - 2 * d < m) := by omega
      simp only [this, ↓reduceDIte])]
    have h1 : (∑ i : Fin (2 * m - 2 * d), if h : 2 * d ≤ 2 * d + i.val ∧ 2 * d + i.val - 2 * d < m then
        (if rFree ⟨2 * d + i.val - 2 * d, h.2⟩ = true then 2 ^ (2 * d + i.val) else 0) else 0) =
        2 ^ (2 * d) * ∑ i : Fin (2 * m - 2 * d),
          if hi : i.val < m then (if rFree ⟨i.val, hi⟩ = true then 2 ^ i.val else 0) else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      have hle : 2 * d ≤ 2 * d + i.val := by omega
      by_cases him : i.val < m
      · simp only [Nat.add_sub_cancel_left, hle, him, and_self, ↓reduceDIte]
        split_ifs <;> simp [Nat.pow_add]
      · simp only [Nat.add_sub_cancel_left, hle, him, and_false, ↓reduceDIte, Nat.mul_zero]
    let L := min (2 * m - 2 * d) m
    have hL1 : (∑ i : Fin (2 * m - 2 * d),
        if hi : i.val < m then (if rFree ⟨i.val, hi⟩ = true then 2 ^ i.val else 0) else 0) =
        ∑ i : Fin L, if rFree ⟨i.val, by omega⟩ = true then 2 ^ i.val else 0 := by
      rw [sum_eq_shift_window (a := 0) (L := L) (by omega) _ (fun i hi => by
        by_cases him : i.val < m
        · have hrf : rFree ⟨i.val, him⟩ = false := by
            by_contra ht; have := hsupp ⟨i.val, him⟩ (Bool.eq_true_of_not_eq_false ht); dsimp at this; omega
          simp only [him, ↓reduceDIte, hrf, Bool.false_eq_true, ↓reduceIte]
        · simp only [him, ↓reduceDIte])]
      refine Finset.sum_congr rfl fun i _ => by simp only [Nat.zero_add, show i.val < m by omega, ↓reduceDIte]
    have hL2 : (∑ i : Fin m, if rFree i = true then 2 ^ i.val else 0) =
        ∑ i : Fin L, if rFree ⟨i.val, by omega⟩ = true then 2 ^ i.val else 0 := by
      rw [sum_eq_shift_window (a := 0) (L := L) (by omega) _ (fun i hi => by
        have hrf : rFree i = false := by
          by_contra ht; have := hsupp i (Bool.eq_true_of_not_eq_false ht); omega
        simp only [hrf, Bool.false_eq_true, ↓reduceIte])]
      refine Finset.sum_congr rfl fun i _ => by simp only [Nat.zero_add]
    rw [h1, hL1, hL2]
  rw [hshift, show 2 ^ (2 * d + i_min) = 2 ^ i_min * 2 ^ (2 * d) by rw [← Nat.pow_add, Nat.add_comm]]
  ring

private theorem c21_mulMSB_iff {h m d i_min i_max : Nat} (hm : 2 ≤ m) (hh : 9 * m + 9 ≤ h)
    (hd1 : 1 ≤ d) (hdm : d < m) (hi_max : i_max < m / 2) (hmin_d : m / 2 ≤ i_min + d)
    (hmax_d : i_max + d < m) (hmin_lt : i_min < i_max)
    (wFree rFree : Fin m → Bool)
    (hw_supp : ∀ i : Fin m, wFree i = true → i_min < i.val ∧ i.val < i_max)
    (hr_supp : ∀ i : Fin m, rFree i = true → i_min < i.val ∧ i.val < i_max) :
    mulMSB (2 * h) (wegenerAssign h m d
      (c21WBits (d := d) i_min wFree) (c21YWBits (d := d) i_min wFree)
      (c21RBits (d := d) i_min i_max rFree)) =
      decide (natOfBits m wFree ≤ natOfBits m rFree) := by
  obtain ⟨hw1, hwm, hx, hy⟩ := wegenerAssign_xy hh hd1 hdm
    (c21WBits (d := d) i_min wFree) (c21YWBits (d := d) i_min wFree)
    (c21RBits (d := d) i_min i_max rFree) ⟨i_min + d, by omega⟩
    (fun j hj => by
      dsimp only [c21WBits, c21YWBits]
      have h1 : j.val ≠ i_min + d := by dsimp at hj; omega
      have h2 : j.val < i_min + d := by dsimp at hj; exact hj
      refine ⟨?_, by simp [h2]⟩
      simp only [h1, ↓reduceIte]
      split_ifs with h
      · by_contra ht; have := hw_supp ⟨j.val - d, h.2⟩ (Bool.eq_true_of_not_eq_false ht)
        dsimp at this; omega
      · rfl)
    ⟨by simp [c21WBits], by simp [c21YWBits]⟩
    (fun j hj => by
      dsimp only [c21YWBits]
      have h1 : ¬ (j.val < i_min + d) := by dsimp at hj; omega
      have h2 : j.val ≠ i_min + d := by dsimp at hj; omega
      simp [h1, h2])
  rw [wegenerSquare_mulMSB_iff (by omega) hh hd1 hdm hw1 hwm _ hx hy,
      c21_w_val hi_max hmin_d hmax_d hmin_lt wFree hw_supp,
      c21_r_val hdm hi_max hmin_d hmax_d hmin_lt rFree hr_supp]
  set W := natOfBits m wFree
  set R := natOfBits m rFree
  have hW_lt : 2 ^ i_min + W < 2 ^ i_max := by
    let comb : Fin m → Bool := fun i => decide (i.val = i_min) || wFree i
    have hcomb_eq : natOfBits m comb = 2 ^ i_min + W := by
      unfold natOfBits
      have hpt : ∀ i : Fin m,
          (if comb i = true then 2 ^ i.val else 0) =
          (if i = ⟨i_min, by omega⟩ then 2 ^ i_min else 0) +
          (if wFree i = true then 2 ^ i.val else 0) := by
        intro i; dsimp only [comb]
        by_cases hi : i.val = i_min
        · have hf : i = ⟨i_min, by omega⟩ := Fin.ext hi
          have hwf : wFree i = false := by
            by_contra ht; have := hw_supp i (Bool.eq_true_of_not_eq_false ht); omega
          simp only [hwf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          simp only [decide_true, Bool.true_or, hf, ↓reduceIte]
        · have hf : i ≠ ⟨i_min, by omega⟩ := fun h => hi (congrArg Fin.val h)
          simp only [hi, decide_false, Bool.false_or, hf, ↓reduceIte, Nat.zero_add]
      simp_rw [hpt]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp; rfl
    rw [← hcomb_eq]
    refine natOfBits_lt_of_high_zero comb (by omega) fun i hi => ?_
    dsimp only [comb]
    have h1 : i.val ≠ i_min := by omega
    have hwf : wFree i = false := by
      by_contra ht; have := hw_supp i (Bool.eq_true_of_not_eq_false ht); omega
    simp [h1, hwf]
  have hW_dvd : 2 ^ (i_min + 1) ∣ W := natOfBits_dvd_of_low_zero wFree fun i hi => by
    by_contra ht; have := hw_supp i (Bool.eq_true_of_not_eq_false ht); omega
  have hR_dvd : 2 ^ (i_min + 1) ∣ R := natOfBits_dvd_of_low_zero rFree fun i hi => by
    by_contra ht; have := hr_supp i (Bool.eq_true_of_not_eq_false ht); omega
  have hmul_expand : (2 ^ d + 1) * ((2 ^ i_min + W) * 2 ^ d) =
      (2 ^ i_min + W) * 2 ^ (2 * d) + (2 ^ i_min + W) * 2 ^ d := by
    rw [show 2 ^ (2 * d) = 2 ^ d * 2 ^ d by rw [show 2 * d = d + d by omega, Nat.pow_add]]; ring
  rw [hmul_expand]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
  constructor
  · intro hle; by_contra hlt; push Not at hlt
    obtain ⟨qW, hqW⟩ := hW_dvd; obtain ⟨qR, hqR⟩ := hR_dvd
    have hpos : 0 < 2 ^ (i_min + 1) := Nat.two_pow_pos _
    have hstep : R + 2 ^ (i_min + 1) ≤ W := by
      have : qR + 1 ≤ qW := by nlinarith
      nlinarith
    have hpow_step : (2 ^ i_min + R) * 2 ^ (2 * d) + 2 ^ (2 * d + (i_min + 1)) ≤
        (2 ^ i_min + W) * 2 ^ (2 * d) := by
      have h1 := Nat.mul_le_mul_right (2 ^ (2 * d)) (Nat.add_le_add_left hstep (2 ^ i_min))
      rw [← Nat.add_assoc, Nat.add_mul, show 2 ^ (i_min + 1) * 2 ^ (2 * d) =
          2 ^ (2 * d + (i_min + 1)) by rw [← Nat.pow_add, Nat.add_comm]] at h1
      nlinarith
    have hguard_lt : 2 ^ (i_max + d) < 2 ^ (2 * d + (i_min + 1)) :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  · intro hle
    have h1 : (2 ^ i_min + W) * 2 ^ (2 * d) ≤ (2 ^ i_min + R) * 2 ^ (2 * d) :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_left hle _)
    have h2 : (2 ^ i_min + W) * 2 ^ d ≤ 2 ^ (i_max + d) := by
      rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ (Nat.le_of_lt hW_lt)
    omega

/-- **Repaired `Case 2.1` Cofactor Lower Bound (`[BOLLIG08-E2]` & `[BOLLIG08-E6]`):**
For even `n = 2 * h` (`m ≥ 2`, `9 * m + 9 ≤ h`, `1 ≤ d < m`), any ordering `π`, cut `k ≤ 4 * h`,
and set `F` of cross-half indices (`i < m / 2 ≤ i + d < m`) where every `i ∈ F` has
`(x_{h+i+d}, y_{h+i+d+1})` on the SAME side of cut `k` while `(x_{h+i+d}, y_{2m+5+2d+i})` is
SEPARATED across cut `k`, `mulMSB (2 * h)` has at least `2 ^ (F.card - 2)` distinct cofactors at
cut `k`. Retains pivot `i_min = F.min'` for carry-free two's complement, varies
`F_free = (F.erase i_min).erase i_max`, and places the guard bit at `y_{2m+5+i_max+d} = 1`
(`max_{F_free}(i + d) < i_max + d < 2 * d + i_min`). -/
theorem bollig08_case2_1_cofactors_lb {h m d : Nat} (hm : 2 ≤ m) (hh : 9 * m + 9 ≤ h)
    (hd1 : 1 ≤ d) (hdm : d < m)
    (π : Equiv.Perm (Fin (2 * (2 * h)))) {k : Nat} (hk : k ≤ 2 * (2 * h))
    (F : Finset Nat)
    (hF_sub : ∀ i ∈ F, i < m / 2 ∧ m / 2 ≤ i + d ∧ i + d < m)
    (hF_sameXY : ∀ i (hi : i ∈ F),
      inPrefix π k (xVar (2 * h) (h + (i + d)) (by have := hF_sub i hi; omega)) =
      inPrefix π k (yVar (2 * h) (h + (i + d) + 1) (by have := hF_sub i hi; omega)))
    (hF_sepRY : ∀ i (hi : i ∈ F),
      IsSeparated π k
        (xVar (2 * h) (h + (i + d)) (by have := hF_sub i hi; omega))
        (yVar (2 * h) (2 * m + 5 + (2 * d + i)) (by have := hF_sub i hi; omega))) :
    2 ^ (F.card - 2) ≤ (allCofactors π (mulMSB (2 * h)) k).card := by
  classical
  by_cases hF3 : F.card < 3
  · rw [show F.card - 2 = 0 by omega, Nat.pow_zero]; exact allCofactors_card_pos π _ k
  · push Not at hF3
    have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
    let i_min := F.min' hFne
    let i_max := F.max' hFne
    have hmin_mem : i_min ∈ F := Finset.min'_mem F hFne
    have hmax_mem : i_max ∈ F := Finset.max'_mem F hFne
    have hmin_lt_max : i_min < i_max := by
      rcases lt_or_eq_of_le (Finset.min'_le F i_max hmax_mem) with hlt | heq
      · exact hlt
      · exfalso
        have hsub : F ⊆ {i_min} := fun j hj => Finset.mem_singleton.mpr (by
          have h1 := Finset.min'_le F j hj; have h2 := Finset.le_max' F j hj; omega)
        have := Finset.card_le_card hsub; simp at this; omega
    let F_free := (F.erase i_min).erase i_max
    have hF_free_card : F_free.card = F.card - 2 := by
      have hmax_in : i_max ∈ F.erase i_min := Finset.mem_erase.mpr ⟨by omega, hmax_mem⟩
      rw [Finset.card_erase_of_mem hmax_in, Finset.card_erase_of_mem hmin_mem]; omega
    have hF_free_sub : ∀ i ∈ F_free, i ∈ F ∧ i_min < i ∧ i < i_max := by
      intro i hi; have h1 := Finset.mem_erase.mp hi; have h2 := Finset.mem_erase.mp h1.2
      exact ⟨h2.2, by have := Finset.min'_le F i h2.2; omega, by have := Finset.le_max' F i h2.2; omega⟩
    have hmin_b := hF_sub i_min hmin_mem
    have hmax_b := hF_sub i_max hmax_mem
    let wFree (f₁ f₂ : {i // i ∈ F_free} → Bool) : Fin m → Bool := fun i =>
      if hi : i.val ∈ F_free then
        let vx := xVar (2 * h) (h + (i.val + d)) (by have := hF_sub i.val (hF_free_sub i.val hi).1; omega)
        if inPrefix π k vx then f₁ ⟨i.val, hi⟩ else f₂ ⟨i.val, hi⟩
      else false
    let rFree (f₁ f₂ : {i // i ∈ F_free} → Bool) : Fin m → Bool := fun i =>
      if hi : i.val ∈ F_free then
        let vy := yVar (2 * h) (2 * m + 5 + (2 * d + i.val))
          (by have := hF_sub i.val (hF_free_sub i.val hi).1; omega)
        if inPrefix π k vy then f₁ ⟨i.val, hi⟩ else f₂ ⟨i.val, hi⟩
      else false
    let build (f₁ f₂ : {i // i ∈ F_free} → Bool) : Fin (2 * (2 * h)) → Bool :=
      wegenerAssign h m d (c21WBits (d := d) i_min (wFree f₁ f₂))
        (c21YWBits (d := d) i_min (wFree f₁ f₂)) (c21RBits (d := d) i_min i_max (rFree f₁ f₂))
    have hmul_iff : ∀ f₁ f₂,
        mulMSB (2 * h) (build f₁ f₂) = decide (natOfBits m (wFree f₁ f₂) ≤ natOfBits m (rFree f₁ f₂)) :=
      fun f₁ f₂ => c21_mulMSB_iff hm hh hd1 hdm hmax_b.1 hmin_b.2.1 hmax_b.2.2 hmin_lt_max
        (wFree f₁ f₂) (rFree f₁ f₂)
        (fun i ht => by
          dsimp only [wFree] at ht
          by_cases hi : i.val ∈ F_free
          · exact (hF_free_sub i.val hi).2
          · simp [hi] at ht)
        (fun i ht => by
          dsimp only [rFree] at ht
          by_cases hi : i.val ∈ F_free
          · exact (hF_free_sub i.val hi).2
          · simp [hi] at ht)
    have hcut : ∀ (a b : {i // i ∈ F_free} → Bool) (v : Fin (2 * (2 * h))) (side : Bool),
        inPrefix π k v = side →
        build a b v = build (if side then a else b) (if side then a else b) v := by
      intro a b v side hp
      refine wegenerAssign_eq_of_components v ?_ ?_ ?_
      · intro _ _; dsimp only [c21WBits]
        by_cases h1 : v.val - h = i_min + d; · simp only [h1, ↓reduceIte]
        simp only [h1, ↓reduceIte]
        by_cases hw : d ≤ v.val - h ∧ v.val - h - d < m; swap; · simp only [hw, ↓reduceDIte]
        simp only [hw, and_self, ↓reduceDIte, wFree]
        by_cases hf : v.val - h - d ∈ F_free; swap; · simp only [hf, ↓reduceDIte]
        simp only [hf, ↓reduceDIte]
        have hvx : xVar (2 * h) (h + (v.val - h - d + d))
            (by have := hF_sub _ (hF_free_sub _ hf).1; omega) = v := Fin.ext (by dsimp [xVar]; omega)
        rw [hvx, hp]; cases side <;> simp
      · intro _ _; dsimp only [c21RBits]
        by_cases r1 : v.val - 2 * h - (2 * m + 5) = i_max + d; · simp only [r1, ↓reduceIte]
        simp only [r1, ↓reduceIte]
        by_cases r2 : v.val - 2 * h - (2 * m + 5) = 2 * d + i_min; · simp only [r2, ↓reduceIte]
        simp only [r2, ↓reduceIte]
        by_cases r3 : 2 * d ≤ v.val - 2 * h - (2 * m + 5) ∧ v.val - 2 * h - (2 * m + 5) - 2 * d < m
        swap; · simp only [r3, ↓reduceDIte]
        simp only [r3, and_self, ↓reduceDIte, rFree]
        by_cases hf : v.val - 2 * h - (2 * m + 5) - 2 * d ∈ F_free; swap; · simp only [hf, ↓reduceDIte]
        simp only [hf, ↓reduceDIte]
        have hvy : yVar (2 * h) (2 * m + 5 + (2 * d + (v.val - 2 * h - (2 * m + 5) - 2 * d)))
            (by have := hF_sub _ (hF_free_sub _ hf).1; omega) = v := Fin.ext (by dsimp [yVar]; omega)
        rw [hvy, hp]; cases side <;> simp
      · intro _ _; dsimp only [c21YWBits]
        by_cases y1 : v.val - 2 * h - (h + 1) < i_min + d; · simp only [y1, ↓reduceIte]
        simp only [y1, ↓reduceIte]
        by_cases y2 : v.val - 2 * h - (h + 1) = i_min + d; · simp only [y2, ↓reduceIte]
        simp only [y2, ↓reduceIte]; congr 1; dsimp only [c21WBits]; simp only [y2, ↓reduceIte]
        by_cases hw : d ≤ v.val - 2 * h - (h + 1) ∧ v.val - 2 * h - (h + 1) - d < m
        swap; · simp only [hw, ↓reduceDIte]
        simp only [hw, and_self, ↓reduceDIte, wFree]
        by_cases hf : v.val - 2 * h - (h + 1) - d ∈ F_free; swap; · simp only [hf, ↓reduceDIte]
        simp only [hf, ↓reduceDIte]
        have hsame := hF_sameXY (v.val - 2 * h - (h + 1) - d) (hF_free_sub _ hf).1
        have hvy : yVar (2 * h) (h + (v.val - 2 * h - (h + 1) - d + d) + 1)
            (by have := hF_sub _ (hF_free_sub _ hf).1; omega) = v := Fin.ext (by dsimp [yVar]; omega)
        rw [hsame, hvy, hp]; cases side <;> simp
    have hcard := cofactors_ge_of_fooling_family π (mulMSB (2 * h)) hk build
      (fun a b v hlt => hcut a b v true (decide_eq_true hlt))
      (fun a b v hge => hcut a b v false (decide_eq_false (by omega)))
      (fun a => by
        rw [hmul_iff]
        have heq : wFree a a = rFree a a := by funext i; dsimp only [wFree, rFree]; split_ifs <;> rfl
        rw [heq]; simp)
      (fun a b hne => by
        let D := F_free.filter fun i => if hi : i ∈ F_free then a ⟨i, hi⟩ ≠ b ⟨i, hi⟩ else false
        have hD : D.Nonempty := by
          by_contra hempty; apply hne; funext ⟨i, hi⟩; by_contra hdiff
          exact hempty ⟨i, Finset.mem_filter.mpr ⟨hi, by simp [hi, hdiff]⟩⟩
        let iStar := D.max' hD
        have hiStar_D : iStar ∈ D := Finset.max'_mem D hD
        have hiStar_F : iStar ∈ F_free := (Finset.mem_filter.mp hiStar_D).1
        have hiStar_ne : a ⟨iStar, hiStar_F⟩ ≠ b ⟨iStar, hiStar_F⟩ := by
          have h := (Finset.mem_filter.mp hiStar_D).2; simp only [hiStar_F, ↓reduceDIte] at h; exact h
        have hiStar_lt : iStar < m := by have := hF_sub iStar (hF_free_sub iStar hiStar_F).1; omega
        have hsep_dir : ∀ f₁ f₂ : {i // i ∈ F_free} → Bool,
            f₁ ⟨iStar, hiStar_F⟩ = true → f₂ ⟨iStar, hiStar_F⟩ = false →
            (∀ i (hi : i ∈ F_free), iStar < i → f₁ ⟨i, hi⟩ = f₂ ⟨i, hi⟩) →
            mulMSB (2 * h) (build f₁ f₂) = false ∨ mulMSB (2 * h) (build f₂ f₁) = false := by
          intro f₁ f₂ hf1 hf2 hagree
          let vx := xVar (2 * h) (h + (iStar + d)) (by have := hF_sub iStar (hF_free_sub iStar hiStar_F).1; omega)
          let vy := yVar (2 * h) (2 * m + 5 + (2 * d + iStar))
            (by have := hF_sub iStar (hF_free_sub iStar hiStar_F).1; omega)
          have hsep := hF_sepRY iStar (hF_free_sub iStar hiStar_F).1
          unfold IsSeparated at hsep
          have hfalse_of : ∀ g₁ g₂ : {i // i ∈ F_free} → Bool,
              (∀ i (hi : i ∈ F_free), iStar < i → g₁ ⟨i, hi⟩ = g₂ ⟨i, hi⟩) →
              rFree g₁ g₂ ⟨iStar, hiStar_lt⟩ = false → wFree g₁ g₂ ⟨iStar, hiStar_lt⟩ = true →
              mulMSB (2 * h) (build g₁ g₂) = false := by
            intro g₁ g₂ hag hr0 hw1
            rw [hmul_iff, decide_eq_false_iff_not, not_le]
            exact natOfBits_lt_of_highest_diff (⟨iStar, hiStar_lt⟩ : Fin m)
              (fun j hj => by
                dsimp only [rFree, wFree]
                by_cases hjF : j.val ∈ F_free
                · simp only [hjF, ↓reduceDIte]; rw [hag j.val hjF hj]; split_ifs <;> rfl
                · simp only [hjF, ↓reduceDIte]) hr0 hw1
          cases hxP : inPrefix π k vx
          · have hyP : inPrefix π k vy = true := by
              dsimp only [vx] at hxP; cases hy : inPrefix π k vy <;> simp_all [vy]
            refine Or.inr (hfalse_of f₂ f₁ (fun i hi hgt => (hagree i hi hgt).symm) ?_ ?_)
            · dsimp only [rFree]; simp only [hiStar_F, ↓reduceDIte]
              change (if inPrefix π k vy = true then f₂ ⟨iStar, hiStar_F⟩ else f₁ ⟨iStar, hiStar_F⟩) = false
              simp [hyP, hf2]
            · dsimp only [wFree]; simp only [hiStar_F, ↓reduceDIte]
              change (if inPrefix π k vx = true then f₂ ⟨iStar, hiStar_F⟩ else f₁ ⟨iStar, hiStar_F⟩) = true
              simp [hxP, hf1]
          · have hyP : inPrefix π k vy = false := by
              dsimp only [vx] at hxP; cases hy : inPrefix π k vy <;> simp_all [vy]
            refine Or.inl (hfalse_of f₁ f₂ hagree ?_ ?_)
            · dsimp only [rFree]; simp only [hiStar_F, ↓reduceDIte]
              change (if inPrefix π k vy = true then f₁ ⟨iStar, hiStar_F⟩ else f₂ ⟨iStar, hiStar_F⟩) = false
              simp [hyP, hf2]
            · dsimp only [wFree]; simp only [hiStar_F, ↓reduceDIte]
              change (if inPrefix π k vx = true then f₁ ⟨iStar, hiStar_F⟩ else f₂ ⟨iStar, hiStar_F⟩) = true
              simp [hxP, hf1]
        have hagree_ab : ∀ i (hi : i ∈ F_free), iStar < i → a ⟨i, hi⟩ = b ⟨i, hi⟩ := by
          intro i hi hgt; by_contra hdiff
          exact absurd hgt (not_lt.mpr (Finset.le_max' D i (Finset.mem_filter.mpr ⟨hi, by simp [hi, hdiff]⟩)))
        cases ha : a ⟨iStar, hiStar_F⟩
        · have hb : b ⟨iStar, hiStar_F⟩ = true := by cases h : b ⟨iStar, hiStar_F⟩ <;> simp_all
          rcases hsep_dir b a hb ha (fun i hi hgt => (hagree_ab i hi hgt).symm) with h1 | h2
          · exact Or.inr h1
          · exact Or.inl h2
        · have hb : b ⟨iStar, hiStar_F⟩ = false := by cases h : b ⟨iStar, hiStar_F⟩ <;> simp_all
          exact hsep_dir a b ha hb hagree_ab)
    have hcard_fun : Fintype.card ({i // i ∈ F_free} → Bool) = 2 ^ (F.card - 2) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hF_free_card]
    rw [hcard_fun] at hcard; exact hcard

/-- **Errata `[BOLLIG08-E2]` & `[BOLLIG08-E6]` Concrete Refutation Witnesses:**
1. **`[BOLLIG08-E2]` Guard Collision (`162`-bit `m = 8, d = 4, I' = {0,1,2,3}, F = {1,3}`):**
   Bollig's verbatim guard bit `2*m + 5 + max I' + d + 1 = 29` collides identically with pivot bit
   `2*m + 5 + 2*d + min I' = 29`, yielding `r' = 2816 < 2992 = u * w` (`mulMSB = false` on the
   diagonal!).
2. **`[BOLLIG08-E6]` Pivot-Drop Failure & Repaired Strict Gap:**
   Retaining pivot `i_min = min F`, varying `F_free = F \ {i_min, i_max}`, and guarding at
   `i_max + d` enforces `i + d < i_max + d < 2 * d + i_min < 2 * d + i < 2 * m` for all
   `i ∈ F_free`. -/
theorem bollig08_e2_e6_refutations :
    (2 * 8 + 5 + 3 + 4 + 1 = 29 ∧ 2 * 8 + 5 + 2 * 4 + 0 = 29 ∧
      (2 ^ 4 + 1) * (2 ^ 4 + 2 ^ 5 + 2 ^ 7 : Nat) = 2992 ∧
      (2 ^ 8 + 2 ^ 9 + 2 ^ 11 : Nat) = 2816 ∧ 2816 < 2992) ∧
    (∀ m d i_min i i_max : Nat, i_min < i → i < i_max → i_max < m / 2 → m / 2 ≤ i_min + d →
      i_max + d < m → d < m →
      i + d < i_max + d ∧ i_max + d < 2 * d + i_min ∧ 2 * d + i_min < 2 * d + i ∧
      2 * d + i < 2 * m) :=
  ⟨by decide, fun _ _ _ _ _ _ _ _ _ _ _ => ⟨by omega, by omega, by omega, by omega⟩⟩

/-! ## Section 2: Repaired `Case 2.2` (`[BOLLIG08-E4]`) & Conflict Witness -/

private theorem natOfBits_add_complement {L : Nat} (b c : Fin L → Bool)
    (hcomp : ∀ t : Fin L, c t = !b t) :
    natOfBits L b + natOfBits L c = 2 ^ L - 1 := by
  have hones := natOfBits_true L
  rw [← hones]; unfold natOfBits; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hcomp t]; cases b t <;> simp

private theorem natOfBits_add_ge_pow_of_both_true {L : Nat} (b c : Fin L → Bool) (tStar : Fin L)
    (hbt : b tStar = true) (hct : c tStar = true)
    (hhi : ∀ t : Fin L, tStar.val < t.val → c t = !b t) :
    2 ^ L ≤ natOfBits L b + natOfBits L c := by
  have hsum : natOfBits L b + natOfBits L c =
      ∑ t : Fin L, ((if b t = true then 2 ^ t.val else 0) + (if c t = true then 2 ^ t.val else 0)) := by
    unfold natOfBits; rw [Finset.sum_add_distrib]
  rw [hsum]
  let lowSum := ∑ t ∈ Finset.univ.filter (fun t : Fin L => t.val < tStar.val), 2 ^ t.val
  let hiSum := ∑ t ∈ Finset.univ.filter (fun t : Fin L => tStar.val < t.val), 2 ^ t.val
  have hpart : (∑ t : Fin L, 2 ^ t.val) = lowSum + 2 ^ tStar.val + hiSum := by
    have hsplit1 : (∑ t : Fin L, 2 ^ t.val) =
        lowSum + ∑ t ∈ Finset.univ.filter (fun t : Fin L => ¬ (t.val < tStar.val)), 2 ^ t.val := by
      dsimp only [lowSum]
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1),
          Finset.filter_union_filter_not_eq]
    have hsplit2 : (∑ t ∈ Finset.univ.filter (fun t : Fin L => ¬ (t.val < tStar.val)), 2 ^ t.val) =
        2 ^ tStar.val + hiSum := by
      have heq : Finset.univ.filter (fun t : Fin L => ¬ (t.val < tStar.val)) =
          insert tStar (Finset.univ.filter (fun t : Fin L => tStar.val < t.val)) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨fun hge => (eq_or_lt_of_le (not_lt.mp hge)).imp (fun h => Fin.ext h.symm) id,
          fun h => by rcases h with rfl | hlt <;> omega⟩
      rw [heq, Finset.sum_insert (by simp)]
    rw [hsplit1, hsplit2, Nat.add_assoc]
  have hall : (∑ t : Fin L, 2 ^ t.val) = 2 ^ L - 1 := by
    have := natOfBits_true L; unfold natOfBits at this; simpa using this
  have hlow_eq : lowSum = 2 ^ tStar.val - 1 := by
    have h1 : lowSum = ∑ i : Fin tStar.val, 2 ^ i.val := by
      dsimp only [lowSum]; symm
      refine Finset.sum_nbij (fun i : Fin tStar.val => (⟨i.val, by omega⟩ : Fin L))
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun _ _ _ _ h => Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
        (fun t ht => ⟨⟨t.val, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    have h2 := natOfBits_true tStar.val; unfold natOfBits at h2; simp only [↓reduceIte] at h2; rw [h1, h2]
  have hge_rhs : 2 ^ tStar.val + 2 ^ tStar.val + hiSum ≤
      ∑ t : Fin L, ((if b t = true then 2 ^ t.val else 0) + (if c t = true then 2 ^ t.val else 0)) := by
    let S := insert tStar (Finset.univ.filter (fun t : Fin L => tStar.val < t.val))
    have hle1 : (∑ t ∈ S, ((if b t = true then 2 ^ t.val else 0) + (if c t = true then 2 ^ t.val else 0))) ≤
        ∑ t : Fin L, ((if b t = true then 2 ^ t.val else 0) + (if c t = true then 2 ^ t.val else 0)) :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ S)
    have hS : (∑ t ∈ S, ((if b t = true then 2 ^ t.val else 0) + (if c t = true then 2 ^ t.val else 0))) =
        2 ^ tStar.val + 2 ^ tStar.val + hiSum := by
      dsimp only [S]; rw [Finset.sum_insert (by simp), hbt, hct]; simp only [↓reduceIte]; congr 1
      dsimp only [hiSum]; refine Finset.sum_congr rfl fun t ht => ?_
      rw [hhi t (Finset.mem_filter.mp ht).2]; cases b t <;> simp
    omega
  have hpos : 1 ≤ 2 ^ tStar.val := Nat.one_le_two_pow; have hposL : 1 ≤ 2 ^ L := Nat.one_le_two_pow; omega

private def c22YWBits {m : Nat} (i_min : Nat) (wBits : Fin m → Bool) : Fin m → Bool := fun j =>
  if j.val < i_min then false else if j.val = i_min then true else !wBits j

private def c22RBits {m d : Nat} (i_min i_max : Nat) (wBits : Fin m → Bool) : Fin (2 * m) → Bool := fun j =>
  if i_min ≤ j.val ∧ j.val ≤ i_max then true
  else if i_min + d ≤ j.val ∧ j.val ≤ i_max + d then true
  else if h : i_min + 2 * d ≤ j.val ∧ j.val ≤ i_max + 2 * d ∧ j.val - d < m then wBits ⟨j.val - d, h.2.2⟩
  else false

private theorem c22_w_val {m d i_min i_max : Nat} (hi_max : i_max < m / 2)
    (hmin_d : m / 2 ≤ i_min + d) (hmax_d : i_max + d < m) (hmin_lt : i_min < i_max)
    (wBits : Fin m → Bool)
    (hsupp : ∀ j : Fin m, wBits j = true →
      (i_min ≤ j.val ∧ j.val ≤ i_max) ∨ (i_min + d ≤ j.val ∧ j.val ≤ i_max + d)) :
    natOfBits m wBits =
      natOfBits (i_max - i_min + 1) (fun t => wBits ⟨i_min + t.val, by omega⟩) * 2 ^ i_min +
      natOfBits (i_max - i_min + 1) (fun t => wBits ⟨i_min + d + t.val, by omega⟩) * 2 ^ (i_min + d) := by
  set L := i_max - i_min + 1; unfold natOfBits
  have hpt : ∀ j : Fin m,
      (if wBits j = true then 2 ^ j.val else 0) =
      (if i_min ≤ j.val ∧ j.val < i_min + L then (if wBits j = true then 2 ^ j.val else 0) else 0) +
      (if i_min + d ≤ j.val ∧ j.val < i_min + d + L then (if wBits j = true then 2 ^ j.val else 0) else 0) := by
    intro j
    by_cases h1 : i_min ≤ j.val ∧ j.val < i_min + L
    · have h2 : ¬ (i_min + d ≤ j.val ∧ j.val < i_min + d + L) := by omega
      simp only [h1, h2, and_self, ↓reduceIte, Nat.add_zero]
    · by_cases h2 : i_min + d ≤ j.val ∧ j.val < i_min + d + L
      · simp only [h1, h2, and_self, ↓reduceIte, Nat.zero_add]
      · have hw0 : wBits j = false := by
          by_contra ht; rcases hsupp j (Bool.eq_true_of_not_eq_false ht) with h | h <;> omega
        simp only [h1, h2, hw0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  rw [Finset.sum_congr rfl fun j _ => hpt j, Finset.sum_add_distrib,
      sum_bool_window (a := i_min) (L := L) (by omega) wBits,
      sum_bool_window (a := i_min + d) (L := L) (by omega) wBits]

private theorem c22_r_val {m d i_min i_max : Nat} (hdm : d < m) (hi_max : i_max < m / 2)
    (hmin_d : m / 2 ≤ i_min + d) (hmax_d : i_max + d < m) (hmin_lt : i_min < i_max)
    (wBits : Fin m → Bool) :
    natOfBits (2 * m) (c22RBits (d := d) i_min i_max wBits) =
      natOfBits (i_max - i_min + 1) (fun t => wBits ⟨i_min + d + t.val, by omega⟩) * 2 ^ (i_min + 2 * d) +
        (2 ^ (i_max - i_min + 1) - 1) * 2 ^ (i_min + d) + (2 ^ (i_max - i_min + 1) - 1) * 2 ^ i_min := by
  set L := i_max - i_min + 1; unfold natOfBits
  have hpt : ∀ j : Fin (2 * m),
      (if c22RBits (d := d) i_min i_max wBits j = true then 2 ^ j.val else 0) =
      (if i_min ≤ j.val ∧ j.val < i_min + L then 2 ^ j.val else 0) +
      ((if i_min + d ≤ j.val ∧ j.val < i_min + d + L then 2 ^ j.val else 0) +
      (if i_min + 2 * d ≤ j.val ∧ j.val < i_min + 2 * d + L then
        (if c22RBits (d := d) i_min i_max wBits j = true then 2 ^ j.val else 0) else 0)) := by
    intro j
    by_cases h1 : i_min ≤ j.val ∧ j.val < i_min + L
    · have h1' : i_min ≤ j.val ∧ j.val ≤ i_max := by omega
      have h2 : ¬ (i_min + d ≤ j.val ∧ j.val < i_min + d + L) := by omega
      have h3 : ¬ (i_min + 2 * d ≤ j.val ∧ j.val < i_min + 2 * d + L) := by omega
      dsimp only [c22RBits]; simp only [h1, h1', h2, h3, and_self, ↓reduceIte, Nat.add_zero]
    · by_cases h2 : i_min + d ≤ j.val ∧ j.val < i_min + d + L
      · have h1' : ¬ (i_min ≤ j.val ∧ j.val ≤ i_max) := by omega
        have h2' : i_min + d ≤ j.val ∧ j.val ≤ i_max + d := by omega
        have h3 : ¬ (i_min + 2 * d ≤ j.val ∧ j.val < i_min + 2 * d + L) := by omega
        dsimp only [c22RBits]
        simp only [h1, h1', h2, h2', h3, and_self, ↓reduceIte, Nat.zero_add, Nat.add_zero]
      · by_cases h3 : i_min + 2 * d ≤ j.val ∧ j.val < i_min + 2 * d + L
        · simp only [h1, h2, h3, and_self, ↓reduceIte, Nat.zero_add]
        · have hr0 : c22RBits (d := d) i_min i_max wBits j = false := by
            dsimp only [c22RBits]
            have ha : ¬ (i_min ≤ j.val ∧ j.val ≤ i_max) := by omega
            have hb : ¬ (i_min + d ≤ j.val ∧ j.val ≤ i_max + d) := by omega
            have hc : ¬ (i_min + 2 * d ≤ j.val ∧ j.val ≤ i_max + 2 * d ∧ j.val - d < m) := by omega
            simp only [ha, hb, hc, ↓reduceIte, ↓reduceDIte]
          simp only [h1, h2, h3, hr0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  rw [Finset.sum_congr rfl fun j _ => hpt j, Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum_ones_window (N := 2 * m) (a := i_min) (L := L) (by omega),
      sum_ones_window (N := 2 * m) (a := i_min + d) (L := L) (by omega)]
  have hB3 : (∑ j : Fin (2 * m), if i_min + 2 * d ≤ j.val ∧ j.val < i_min + 2 * d + L then
        (if c22RBits (d := d) i_min i_max wBits j = true then 2 ^ j.val else 0) else 0) =
      (∑ t : Fin L, if wBits ⟨i_min + d + t.val, by omega⟩ = true then 2 ^ t.val else 0) *
        2 ^ (i_min + 2 * d) := by
    rw [sum_eq_shift_window (a := i_min + 2 * d) (L := L) (by omega) _
      (fun j hj => by simp only [hj, ↓reduceIte])]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => ?_
    have hc : i_min + 2 * d ≤ i_min + 2 * d + t.val ∧ i_min + 2 * d + t.val < i_min + 2 * d + L := by omega
    have hmatch : c22RBits (d := d) i_min i_max wBits ⟨i_min + 2 * d + t.val, by omega⟩ =
        wBits ⟨i_min + d + t.val, by omega⟩ := by
      dsimp only [c22RBits]
      have ha : ¬ (i_min ≤ i_min + 2 * d + t.val ∧ i_min + 2 * d + t.val ≤ i_max) := by omega
      have hb : ¬ (i_min + d ≤ i_min + 2 * d + t.val ∧ i_min + 2 * d + t.val ≤ i_max + d) := by omega
      have hd' : i_min + 2 * d ≤ i_min + 2 * d + t.val ∧ i_min + 2 * d + t.val ≤ i_max + 2 * d ∧
          i_min + 2 * d + t.val - d < m := by omega
      simp only [ha, hb, hd', and_self, ↓reduceIte, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp only; omega)
    simp only [hc, and_self, ↓reduceIte, hmatch]
    split_ifs <;> simp [Nat.pow_add, Nat.mul_comm]
  rw [hB3]; ring

private theorem c22_mulMSB_iff {h m d i_min i_max : Nat} (hm : 2 ≤ m) (hh : 9 * m + 9 ≤ h)
    (hd1 : 1 ≤ d) (hdm : d < m) (hi_max : i_max < m / 2) (hmin_d : m / 2 ≤ i_min + d)
    (hmax_d : i_max + d < m) (hmin_lt : i_min < i_max)
    (wBits : Fin m → Bool) (hpiv : wBits ⟨i_min, by omega⟩ = true)
    (hsupp : ∀ j : Fin m, wBits j = true →
      (i_min ≤ j.val ∧ j.val ≤ i_max) ∨ (i_min + d ≤ j.val ∧ j.val ≤ i_max + d)) :
    let L := i_max - i_min + 1
    mulMSB (2 * h) (wegenerAssign h m d wBits (c22YWBits i_min wBits)
      (c22RBits (d := d) i_min i_max wBits)) =
      decide (natOfBits L (fun t => wBits ⟨i_min + t.val, by omega⟩) +
        natOfBits L (fun t => wBits ⟨i_min + d + t.val, by omega⟩) ≤ 2 ^ L - 1) := by
  dsimp only
  obtain ⟨hw1, hwm, hx, hy⟩ := wegenerAssign_xy hh hd1 hdm wBits (c22YWBits i_min wBits)
    (c22RBits (d := d) i_min i_max wBits) ⟨i_min, by omega⟩
    (fun j hj => by
      dsimp only [c22YWBits]
      have h1 : j.val < i_min := by dsimp at hj; exact hj
      refine ⟨?_, by simp [h1]⟩
      by_contra ht; rcases hsupp j (Bool.eq_true_of_not_eq_false ht) with h | h <;> omega)
    ⟨hpiv, by simp [c22YWBits]⟩
    (fun j hj => by
      dsimp only [c22YWBits]
      have h1 : ¬ (j.val < i_min) := by dsimp at hj; omega
      have h2 : j.val ≠ i_min := by dsimp at hj; omega
      simp [h1, h2])
  rw [wegenerSquare_mulMSB_iff (by omega) hh hd1 hdm hw1 hwm _ hx hy,
      c22_w_val hi_max hmin_d hmax_d hmin_lt wBits hsupp,
      c22_r_val hdm hi_max hmin_d hmax_d hmin_lt wBits]
  set w1 := natOfBits (i_max - i_min + 1) (fun t => wBits ⟨i_min + t.val, by omega⟩)
  set w2 := natOfBits (i_max - i_min + 1) (fun t => wBits ⟨i_min + d + t.val, by omega⟩)
  have hw1_le : w1 ≤ 2 ^ (i_max - i_min + 1) - 1 := natOfBits_le_pred_pow (i_max - i_min + 1) _
  have hpow1 : (2 ^ d + 1) * (w1 * 2 ^ i_min + w2 * 2 ^ (i_min + d)) =
      w2 * 2 ^ (i_min + 2 * d) + (w1 + w2) * 2 ^ (i_min + d) + w1 * 2 ^ i_min := by
    rw [show 2 ^ (i_min + 2 * d) = 2 ^ d * 2 ^ (i_min + d) by rw [← Nat.pow_add]; congr 1; omega,
        show 2 ^ (i_min + d) = 2 ^ d * 2 ^ i_min by rw [← Nat.pow_add, Nat.add_comm]]
    ring
  rw [hpow1]
  set P := 2 ^ (i_max - i_min + 1)
  have h2L_le : P ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
  have hposL : 1 ≤ P := Nat.one_le_two_pow
  have hpos_imin : 0 < 2 ^ i_min := Nat.two_pow_pos _
  have hfac : 2 ^ (i_min + d) = 2 ^ d * 2 ^ i_min := by rw [← Nat.pow_add, Nat.add_comm]
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
  constructor
  · intro hle; by_contra hgt; push Not at hgt
    have h1 : P * 2 ^ (i_min + d) ≤ (w1 + w2) * 2 ^ (i_min + d) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (P - 1) * 2 ^ (i_min + d) + (P - 1) * 2 ^ i_min < P * 2 ^ (i_min + d) := by
      rw [hfac]
      have hsub : P * (2 ^ d * 2 ^ i_min) = (P - 1) * (2 ^ d * 2 ^ i_min) + 2 ^ d * 2 ^ i_min := by
        calc P * (2 ^ d * 2 ^ i_min)
            = ((P - 1) + 1) * (2 ^ d * 2 ^ i_min) := by rw [show (P - 1) + 1 = P by omega]
          _ = _ := by rw [Nat.add_mul, Nat.one_mul]
      have hlt : (P - 1) * 2 ^ i_min < 2 ^ d * 2 ^ i_min :=
        Nat.mul_lt_mul_of_pos_right (by omega) hpos_imin
      omega
    omega
  · intro hle
    have h1 : (w1 + w2) * 2 ^ (i_min + d) ≤ (P - 1) * 2 ^ (i_min + d) := Nat.mul_le_mul_right _ hle
    have h2 : w1 * 2 ^ i_min ≤ (P - 1) * 2 ^ i_min := Nat.mul_le_mul_right _ hw1_le
    omega

/-- **Repaired `Case 2.2` Cofactor Lower Bound (`[BOLLIG08-E4]`):**
For even `n = 2 * h` (`m ≥ 2`, `9 * m + 9 ≤ h`, `1 ≤ d < m`), any ordering `π`, cut `k ≤ 4 * h`,
and set `I` of cross-half shift pairs (`i < m / 2 ≤ i + d < m`) where for every `i ∈ I`:
1. `x_{h+i}` and `x_{h+i+d}` are SEPARATED across cut `k`,
2. `x_{h+i}` shares side with `y_{h+i+1}`,
3. `x_{h+i+d}` shares side with both `y_{h+i+d+1}` and `y_{2m+5+2d+i}`,
`mulMSB (2 * h)` has at least `2 ^ (I.card - 1)` pairwise distinct cofactors at cut `k`.
Keeps `i_min = I.min'` pinned to `(w_{i_min}, w_{i_min+d}) = (1, 0)` and varies `I_free = I.erase i_min`. -/
theorem bollig08_case2_2_cofactors_lb {h m d : Nat} (hm : 2 ≤ m) (hh : 9 * m + 9 ≤ h)
    (hd1 : 1 ≤ d) (hdm : d < m)
    (π : Equiv.Perm (Fin (2 * (2 * h)))) {k : Nat} (hk : k ≤ 2 * (2 * h))
    (I : Finset Nat)
    (hI_sub : ∀ i ∈ I, i < m / 2 ∧ m / 2 ≤ i + d ∧ i + d < m)
    (hI_sepW : ∀ i (hi : i ∈ I),
      IsSeparated π k
        (xVar (2 * h) (h + i) (by have := hI_sub i hi; omega))
        (xVar (2 * h) (h + (i + d)) (by have := hI_sub i hi; omega)))
    (hI_sameXY_lo : ∀ i (hi : i ∈ I),
      inPrefix π k (xVar (2 * h) (h + i) (by have := hI_sub i hi; omega)) =
      inPrefix π k (yVar (2 * h) (h + i + 1) (by have := hI_sub i hi; omega)))
    (hI_sameXY_hi : ∀ i (hi : i ∈ I),
      inPrefix π k (xVar (2 * h) (h + (i + d)) (by have := hI_sub i hi; omega)) =
      inPrefix π k (yVar (2 * h) (h + (i + d) + 1) (by have := hI_sub i hi; omega)))
    (hI_sameRY : ∀ i (hi : i ∈ I),
      inPrefix π k (xVar (2 * h) (h + (i + d)) (by have := hI_sub i hi; omega)) =
      inPrefix π k (yVar (2 * h) (2 * m + 5 + (2 * d + i)) (by have := hI_sub i hi; omega))) :
    2 ^ (I.card - 1) ≤ (allCofactors π (mulMSB (2 * h)) k).card := by
  classical
  by_cases hI2 : I.card < 2
  · rw [show I.card - 1 = 0 by omega, Nat.pow_zero]; exact allCofactors_card_pos π _ k
  · push Not at hI2
    have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
    let i_min := I.min' hIne
    let i_max := I.max' hIne
    have hmin_mem : i_min ∈ I := Finset.min'_mem I hIne
    have hmax_mem : i_max ∈ I := Finset.max'_mem I hIne
    have hmin_b := hI_sub i_min hmin_mem
    have hmax_b := hI_sub i_max hmax_mem
    have hmin_lt_max : i_min < i_max := by
      rcases lt_or_eq_of_le (Finset.min'_le I i_max hmax_mem) with hlt | heq
      · exact hlt
      · exfalso
        have hsub : I ⊆ {i_min} := fun j hj => Finset.mem_singleton.mpr (by
          have h1 := Finset.min'_le I j hj; have h2 := Finset.le_max' I j hj; omega)
        have := Finset.card_le_card hsub; simp at this; omega
    let I_free := I.erase i_min
    have hI_free_card : I_free.card = I.card - 1 := Finset.card_erase_of_mem hmin_mem
    have hI_free_sub : ∀ i ∈ I_free, i ∈ I ∧ i_min < i ∧ i ≤ i_max := by
      intro i hi; have h1 := Finset.mem_erase.mp hi
      exact ⟨h1.2, by have := Finset.min'_le I i h1.2; omega, Finset.le_max' I i h1.2⟩
    let L := i_max - i_min + 1
    let wBits (f₁ f₂ : {i // i ∈ I_free} → Bool) : Fin m → Bool := fun j =>
      if j.val = i_min then true
      else if hj : j.val ∈ I_free then
        let vx := xVar (2 * h) (h + j.val) (by have := hI_sub j.val (hI_free_sub j.val hj).1; omega)
        if inPrefix π k vx then f₁ ⟨j.val, hj⟩ else f₂ ⟨j.val, hj⟩
      else if i_min < j.val ∧ j.val < i_max then true
      else if hj : d ≤ j.val ∧ j.val - d ∈ I_free then
        let vx := xVar (2 * h) (h + j.val) (by have := hI_sub (j.val - d) (hI_free_sub _ hj.2).1; omega)
        if inPrefix π k vx then !f₁ ⟨j.val - d, hj.2⟩ else !f₂ ⟨j.val - d, hj.2⟩
      else false
    let build (f₁ f₂ : {i // i ∈ I_free} → Bool) : Fin (2 * (2 * h)) → Bool :=
      wegenerAssign h m d (wBits f₁ f₂) (c22YWBits i_min (wBits f₁ f₂))
        (c22RBits (d := d) i_min i_max (wBits f₁ f₂))
    let wLo (f₁ f₂ : {i // i ∈ I_free} → Bool) : Fin L → Bool := fun t =>
      wBits f₁ f₂ ⟨i_min + t.val, by omega⟩
    let wHi (f₁ f₂ : {i // i ∈ I_free} → Bool) : Fin L → Bool := fun t =>
      wBits f₁ f₂ ⟨i_min + d + t.val, by omega⟩
    have hmul_iff : ∀ f₁ f₂,
        mulMSB (2 * h) (build f₁ f₂) =
          decide (natOfBits L (wLo f₁ f₂) + natOfBits L (wHi f₁ f₂) ≤ 2 ^ L - 1) :=
      fun f₁ f₂ => c22_mulMSB_iff hm hh hd1 hdm hmax_b.1 hmin_b.2.1 hmax_b.2.2 hmin_lt_max
        (wBits f₁ f₂) (by simp [wBits]) (fun j ht => by
          dsimp only [wBits] at ht
          by_cases h1 : j.val = i_min
          · left; omega
          · by_cases h2 : j.val ∈ I_free
            · left; have := hI_free_sub j.val h2; omega
            · by_cases h3 : i_min < j.val ∧ j.val < i_max
              · left; omega
              · by_cases h4 : d ≤ j.val ∧ j.val - d ∈ I_free
                · right; have := hI_free_sub (j.val - d) h4.2; omega
                · simp [h1, h2, h3, h4] at ht)
    have hcut : ∀ (a b : {i // i ∈ I_free} → Bool) (v : Fin (2 * (2 * h))) (side : Bool),
        inPrefix π k v = side →
        build a b v = build (if side then a else b) (if side then a else b) v := by
      intro a b v side hp
      refine wegenerAssign_eq_of_components v ?_ ?_ ?_
      · intro _ _; dsimp only [wBits]
        by_cases w1 : v.val - h = i_min; · simp only [w1, ↓reduceIte]
        simp only [w1, ↓reduceIte]
        by_cases w2 : v.val - h ∈ I_free
        · simp only [w2, ↓reduceDIte]
          have hvx : xVar (2 * h) (h + (v.val - h))
              (by have := hI_sub _ (hI_free_sub _ w2).1; omega) = v := Fin.ext (by dsimp [xVar]; omega)
          rw [hvx, hp]; cases side <;> simp
        simp only [w2, ↓reduceDIte]
        by_cases w3 : i_min < v.val - h ∧ v.val - h < i_max; · simp only [w3, and_self, ↓reduceIte]
        simp only [w3, ↓reduceIte]
        by_cases w4 : d ≤ v.val - h ∧ v.val - h - d ∈ I_free; swap; · simp only [w4, ↓reduceDIte]
        simp only [w4, and_self, ↓reduceDIte]
        have hvx : xVar (2 * h) (h + (v.val - h))
            (by have := hI_sub _ (hI_free_sub _ w4.2).1; omega) = v := Fin.ext (by dsimp [xVar]; omega)
        rw [hvx, hp]; cases side <;> simp
      · intro _ _; dsimp only [c22RBits]
        by_cases r1 : i_min ≤ v.val - 2 * h - (2 * m + 5) ∧ v.val - 2 * h - (2 * m + 5) ≤ i_max
        · simp only [r1, and_self, ↓reduceIte]
        simp only [r1, ↓reduceIte]
        by_cases r2 : i_min + d ≤ v.val - 2 * h - (2 * m + 5) ∧ v.val - 2 * h - (2 * m + 5) ≤ i_max + d
        · simp only [r2, and_self, ↓reduceIte]
        simp only [r2, ↓reduceIte]
        by_cases r3 : i_min + 2 * d ≤ v.val - 2 * h - (2 * m + 5) ∧
            v.val - 2 * h - (2 * m + 5) ≤ i_max + 2 * d ∧ v.val - 2 * h - (2 * m + 5) - d < m
        swap; · simp only [r3, ↓reduceDIte]
        simp only [r3, and_self, ↓reduceDIte, wBits]
        have h1 : v.val - 2 * h - (2 * m + 5) - d ≠ i_min := by omega
        have h2' : v.val - 2 * h - (2 * m + 5) - d ∉ I_free := fun hm => by have := hI_free_sub _ hm; omega
        have h3 : ¬ (i_min < v.val - 2 * h - (2 * m + 5) - d ∧ v.val - 2 * h - (2 * m + 5) - d < i_max) := by
          omega
        simp only [h1, h2', h3, ↓reduceIte, ↓reduceDIte]
        by_cases h4 : d ≤ v.val - 2 * h - (2 * m + 5) - d ∧ v.val - 2 * h - (2 * m + 5) - d - d ∈ I_free
        swap; · simp only [h4, ↓reduceDIte]
        simp only [h4, and_self, ↓reduceDIte]
        have hsame := hI_sameRY (v.val - 2 * h - (2 * m + 5) - d - d) (hI_free_sub _ h4.2).1
        have hvx : xVar (2 * h) (h + (v.val - 2 * h - (2 * m + 5) - d))
            (by have := hI_sub _ (hI_free_sub _ h4.2).1; omega) =
            xVar (2 * h) (h + (v.val - 2 * h - (2 * m + 5) - d - d + d))
            (by have := hI_sub _ (hI_free_sub _ h4.2).1; omega) := Fin.ext (by dsimp [xVar]; omega)
        have hvy : yVar (2 * h) (2 * m + 5 + (2 * d + (v.val - 2 * h - (2 * m + 5) - d - d)))
            (by have := hI_sub _ (hI_free_sub _ h4.2).1; omega) = v := Fin.ext (by dsimp [yVar]; omega)
        rw [hvx, hsame, hvy, hp]; cases side <;> simp
      · intro _ _; dsimp only [c22YWBits]
        by_cases y1 : v.val - 2 * h - (h + 1) < i_min; · simp only [y1, ↓reduceIte]
        simp only [y1, ↓reduceIte]
        by_cases y2 : v.val - 2 * h - (h + 1) = i_min; · simp only [y2, ↓reduceIte]
        simp only [y2, ↓reduceIte]; congr 1; dsimp only [wBits]; simp only [y2, ↓reduceIte]
        by_cases w2 : v.val - 2 * h - (h + 1) ∈ I_free
        · simp only [w2, ↓reduceDIte]
          have hsame := hI_sameXY_lo (v.val - 2 * h - (h + 1)) (hI_free_sub _ w2).1
          have hvy : yVar (2 * h) (h + (v.val - 2 * h - (h + 1)) + 1)
              (by have := hI_sub _ (hI_free_sub _ w2).1; omega) = v := Fin.ext (by dsimp [yVar]; omega)
          rw [hsame, hvy, hp]; cases side <;> simp
        simp only [w2, ↓reduceDIte]
        by_cases w3 : i_min < v.val - 2 * h - (h + 1) ∧ v.val - 2 * h - (h + 1) < i_max
        · simp only [w3, and_self, ↓reduceIte]
        simp only [w3, ↓reduceIte]
        by_cases w4 : d ≤ v.val - 2 * h - (h + 1) ∧ v.val - 2 * h - (h + 1) - d ∈ I_free
        swap; · simp only [w4, ↓reduceDIte]
        simp only [w4, and_self, ↓reduceDIte]
        have hsame := hI_sameXY_hi (v.val - 2 * h - (h + 1) - d) (hI_free_sub _ w4.2).1
        have hvx : xVar (2 * h) (h + (v.val - 2 * h - (h + 1)))
            (by have := hI_sub _ (hI_free_sub _ w4.2).1; omega) =
            xVar (2 * h) (h + (v.val - 2 * h - (h + 1) - d + d))
            (by have := hI_sub _ (hI_free_sub _ w4.2).1; omega) := Fin.ext (by dsimp [xVar]; omega)
        have hvy : yVar (2 * h) (h + (v.val - 2 * h - (h + 1) - d + d) + 1)
            (by have := hI_sub _ (hI_free_sub _ w4.2).1; omega) = v := Fin.ext (by dsimp [yVar]; omega)
        rw [hvx, hsame, hvy, hp]; cases side <;> simp
    -- Shared pointwise complement relation whenever `g₁` and `g₂` agree at `i_min + t.val`.
    have hcomp_pt : ∀ (g₁ g₂ : {i // i ∈ I_free} → Bool) (t : Fin L),
        (∀ hi : i_min + t.val ∈ I_free, g₁ ⟨i_min + t.val, hi⟩ = g₂ ⟨i_min + t.val, hi⟩) →
        wHi g₁ g₂ t = !wLo g₁ g₂ t := by
      intro g₁ g₂ t hag; dsimp only [wLo, wHi, wBits]
      have hb1 : i_min + d + t.val ≠ i_min := by omega
      have hb2 : i_min + d + t.val ∉ I_free := fun hm => by have := hI_free_sub _ hm; omega
      have hb3 : ¬ (i_min < i_min + d + t.val ∧ i_min + d + t.val < i_max) := by omega
      by_cases ht0 : t.val = 0
      · have ha1 : i_min + t.val = i_min := by omega
        have hb4 : ¬ (d ≤ i_min + d + t.val ∧ i_min + d + t.val - d ∈ I_free) := fun h => by
          have := (hI_free_sub _ h.2).2.1; omega
        simp only [ha1, hb1, hb2, hb3, hb4, ↓reduceIte, ↓reduceDIte, Bool.not_true]
      · have ha1 : i_min + t.val ≠ i_min := by omega
        by_cases hF : i_min + t.val ∈ I_free
        · have hb4 : d ≤ i_min + d + t.val ∧ i_min + d + t.val - d ∈ I_free := by
            constructor; omega; rwa [show i_min + d + t.val - d = i_min + t.val by omega]
          simp only [ha1, hb1, hb2, hb3, hF, hb4, and_self, ↓reduceIte, ↓reduceDIte]
          have hfin : (⟨i_min + d + t.val - d, hb4.2⟩ : {i // i ∈ I_free}) = ⟨i_min + t.val, hF⟩ :=
            Subtype.ext (by dsimp; omega)
          rw [hfin, hag hF]; split_ifs <;> rfl
        · have ha3 : i_min < i_min + t.val ∧ i_min + t.val < i_max := by
            have hne_max : i_min + t.val ≠ i_max := fun heq => hF (by
              rw [heq]; exact Finset.mem_erase.mpr ⟨by omega, hmax_mem⟩)
            omega
          have hb4 : ¬ (d ≤ i_min + d + t.val ∧ i_min + d + t.val - d ∈ I_free) := fun h =>
            hF (by have := h.2; rwa [show i_min + d + t.val - d = i_min + t.val by omega] at this)
          simp only [ha1, hb1, hb2, hb3, hF, ha3, hb4, and_self, ↓reduceIte, ↓reduceDIte, Bool.not_true]
    have hcard := cofactors_ge_of_fooling_family π (mulMSB (2 * h)) hk build
      (fun a b v hlt => hcut a b v true (decide_eq_true hlt))
      (fun a b v hge => hcut a b v false (decide_eq_false (by omega)))
      (fun a => by
        rw [hmul_iff, natOfBits_add_complement (wLo a a) (wHi a a) (fun t => hcomp_pt a a t (fun _ => rfl))]
        simp)
      (fun a b hne => by
        let D := I_free.filter fun i => if hi : i ∈ I_free then a ⟨i, hi⟩ ≠ b ⟨i, hi⟩ else false
        have hD : D.Nonempty := by
          by_contra hempty; apply hne; funext ⟨i, hi⟩; by_contra hdiff
          exact hempty ⟨i, Finset.mem_filter.mpr ⟨hi, by simp [hi, hdiff]⟩⟩
        let iStar := D.max' hD
        have hiStar_D : iStar ∈ D := Finset.max'_mem D hD
        have hiStar_F : iStar ∈ I_free := (Finset.mem_filter.mp hiStar_D).1
        have hiStar_ne : a ⟨iStar, hiStar_F⟩ ≠ b ⟨iStar, hiStar_F⟩ := by
          have h := (Finset.mem_filter.mp hiStar_D).2; simp only [hiStar_F, ↓reduceDIte] at h; exact h
        have hiStar_b := hI_free_sub iStar hiStar_F
        let tStar : Fin L := ⟨iStar - i_min, by omega⟩
        have hsep_dir : ∀ f₁ f₂ : {i // i ∈ I_free} → Bool,
            f₁ ⟨iStar, hiStar_F⟩ = true → f₂ ⟨iStar, hiStar_F⟩ = false →
            (∀ i (hi : i ∈ I_free), iStar < i → f₁ ⟨i, hi⟩ = f₂ ⟨i, hi⟩) →
            mulMSB (2 * h) (build f₁ f₂) = false ∨ mulMSB (2 * h) (build f₂ f₁) = false := by
          intro f₁ f₂ hf1 hf2 hagree
          let vx1 := xVar (2 * h) (h + iStar) (by have := hI_sub iStar hiStar_b.1; omega)
          let vx2 := xVar (2 * h) (h + (iStar + d)) (by have := hI_sub iStar hiStar_b.1; omega)
          have hsep := hI_sepW iStar hiStar_b.1
          unfold IsSeparated at hsep
          have heval_star : ∀ g₁ g₂ : {i // i ∈ I_free} → Bool,
              wLo g₁ g₂ tStar = (if inPrefix π k vx1 then g₁ ⟨iStar, hiStar_F⟩ else g₂ ⟨iStar, hiStar_F⟩) ∧
              wHi g₁ g₂ tStar = (if inPrefix π k vx2 then !g₁ ⟨iStar, hiStar_F⟩ else !g₂ ⟨iStar, hiStar_F⟩) := by
            intro g₁ g₂; constructor
            · dsimp only [wLo, wBits, tStar]
              have heq : i_min + (iStar - i_min) = iStar := by omega
              have h1 : i_min + (iStar - i_min) ≠ i_min := by omega
              have h2 : i_min + (iStar - i_min) ∈ I_free := by rwa [heq]
              simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
              have hvx : xVar (2 * h) (h + (i_min + (iStar - i_min)))
                  (by have := hI_sub _ (hI_free_sub _ h2).1; omega) = vx1 :=
                Fin.ext (by dsimp [vx1, xVar]; omega)
              have hsub : (⟨i_min + (iStar - i_min), h2⟩ : {i // i ∈ I_free}) = ⟨iStar, hiStar_F⟩ :=
                Subtype.ext heq
              rw [hvx, hsub]
            · dsimp only [wHi, wBits, tStar]
              have h1 : i_min + d + (iStar - i_min) ≠ i_min := by omega
              have h2 : i_min + d + (iStar - i_min) ∉ I_free := fun hm => by have := hI_free_sub _ hm; omega
              have h3 : ¬ (i_min < i_min + d + (iStar - i_min) ∧ i_min + d + (iStar - i_min) < i_max) :=
                by omega
              have h4 : d ≤ i_min + d + (iStar - i_min) ∧ i_min + d + (iStar - i_min) - d ∈ I_free := by
                constructor; omega; rwa [show i_min + d + (iStar - i_min) - d = iStar by omega]
              simp only [h1, h2, h3, h4, and_self, ↓reduceIte, ↓reduceDIte]
              have hvx : xVar (2 * h) (h + (i_min + d + (iStar - i_min)))
                  (by have := hI_sub _ (hI_free_sub _ h4.2).1; omega) = vx2 :=
                Fin.ext (by dsimp [vx2, xVar]; omega)
              have hsub : (⟨i_min + d + (iStar - i_min) - d, h4.2⟩ : {i // i ∈ I_free}) =
                  ⟨iStar, hiStar_F⟩ := Subtype.ext (by dsimp; omega)
              rw [hvx, hsub]
          cases hx1 : inPrefix π k vx1
          · have hx2 : inPrefix π k vx2 = true := by
              dsimp only [vx1] at hx1; cases h : inPrefix π k vx2 <;> simp_all [vx2]
            refine Or.inr ?_; rw [hmul_iff, decide_eq_false_iff_not, not_le]
            have hge := natOfBits_add_ge_pow_of_both_true (wLo f₂ f₁) (wHi f₂ f₁) tStar
              (by rw [(heval_star f₂ f₁).1, hx1]; simp [hf1])
              (by rw [(heval_star f₂ f₁).2, hx2]; simp [hf2])
              (fun t ht => hcomp_pt f₂ f₁ t fun hi => (hagree _ hi (by dsimp [tStar] at ht; omega)).symm)
            have hposL : 1 ≤ 2 ^ L := Nat.one_le_two_pow; omega
          · have hx2 : inPrefix π k vx2 = false := by
              dsimp only [vx1] at hx1; cases h : inPrefix π k vx2 <;> simp_all [vx2]
            refine Or.inl ?_; rw [hmul_iff, decide_eq_false_iff_not, not_le]
            have hge := natOfBits_add_ge_pow_of_both_true (wLo f₁ f₂) (wHi f₁ f₂) tStar
              (by rw [(heval_star f₁ f₂).1, hx1]; simp [hf1])
              (by rw [(heval_star f₁ f₂).2, hx2]; simp [hf2])
              (fun t ht => hcomp_pt f₁ f₂ t fun hi => hagree _ hi (by dsimp [tStar] at ht; omega))
            have hposL : 1 ≤ 2 ^ L := Nat.one_le_two_pow; omega
        have hagree_ab : ∀ i (hi : i ∈ I_free), iStar < i → a ⟨i, hi⟩ = b ⟨i, hi⟩ := by
          intro i hi hgt; by_contra hdiff
          exact absurd hgt (not_lt.mpr (Finset.le_max' D i (Finset.mem_filter.mpr ⟨hi, by simp [hi, hdiff]⟩)))
        cases ha : a ⟨iStar, hiStar_F⟩
        · have hb : b ⟨iStar, hiStar_F⟩ = true := by cases h : b ⟨iStar, hiStar_F⟩ <;> simp_all
          rcases hsep_dir b a hb ha (fun i hi hgt => (hagree_ab i hi hgt).symm) with h1 | h2
          · exact Or.inr h1
          · exact Or.inl h2
        · have hb : b ⟨iStar, hiStar_F⟩ = false := by cases h : b ⟨iStar, hiStar_F⟩ <;> simp_all
          exact hsep_dir a b ha hb hagree_ab)
    have hcard_fun : Fintype.card ({i // i ∈ I_free} → Bool) = 2 ^ (I.card - 1) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hI_free_card]
    rw [hcard_fun] at hcard; exact hcard

/-- **Erratum `[BOLLIG08-E4]` Concrete Conflict Witness:**
At `k = 4`, if `w` has lowest `1`-bit at `j₀ = 0` (`w = 1`), setting `y = !w` at `j₀ = 0` (`y = 14`)
gives `w + y = 15 ≠ 16 = 2^4`, whereas keeping `y_0 = w_0 = true` (pinned `i_min`) gives
`1 + 15 = 16 = 2^4`. -/
theorem bollig08_e4_minI_conflict_refutation :
    let w : Fin 4 → Bool := fun i => decide (i.val = 0)
    let yBad : Fin 4 → Bool := fun i => !w i
    let yGood : Fin 4 → Bool := fun _ => true
    natOfBits 4 w + natOfBits 4 yBad = 15 ∧ natOfBits 4 w + natOfBits 4 yBad ≠ 2 ^ 4 ∧
    natOfBits 4 w + natOfBits 4 yGood = 2 ^ 4 := by
  decide

/-! ## Section 3: Full `3`-Way Dichotomy & Arbitrary-Order `OBDD` / `DFA` Lower Bounds -/

/-- General-`n` width parameter `m(n) := (n / 6 - 3) / 3` (`[BOLLIG08-E3]`):
satisfies `9 * bolligM (2 * h) + 9 ≤ h` whenever `bolligM (2 * h) ≥ 1`, avoids any
`(n / 6 - 1) % 3 = 2` divisibility restriction, and satisfies `bolligM (2 * h + 1) = bolligM (2 * h)`. -/
def bolligM (n : Nat) : Nat := (n / 6 - 3) / 3

/-- Exact parity invariance of `bolligM`: `(2 * h + 1) / 6 = (2 * h) / 6` for every `h : Nat`. -/
theorem bolligM_odd_eq_even (h : Nat) : bolligM (2 * h + 1) = bolligM (2 * h) := by
  unfold bolligM; rw [show (2 * h + 1) / 6 = (2 * h) / 6 by omega]

/-- **Bollig (`2008`) `Theorem 1` — Even-`n` Arbitrary-Order Cofactor Lower Bound:**
For every `h : Nat` and every variable ordering `π : Equiv.Perm (Fin (2 * (2 * h)))`, there exists
a cut `k ≤ 4 * h` with at least `2 ^ (bolligM (2 * h) / 24 - 1)` pairwise distinct cofactors of
`mulMSB (2 * h)`. -/
theorem bollig08_even_cofactors_exp_lb (h : Nat) (π : Equiv.Perm (Fin (2 * (2 * h)))) :
    ∃ k : Nat, k ≤ 2 * (2 * h) ∧
      2 ^ (bolligM (2 * h) / 24 - 1) ≤ (allCofactors π (mulMSB (2 * h)) k).card := by
  classical
  set m := bolligM (2 * h)
  set t := m / 24
  by_cases ht2 : t < 2
  · refine ⟨0, Nat.zero_le _, ?_⟩
    rw [show t - 1 = 0 by omega, Nat.pow_zero]; exact allCofactors_card_pos π _ 0
  · push Not at ht2
    have hm48 : 48 ≤ m := by omega
    have hm2 : 2 ≤ m := by omega
    have hh_bound : 9 * m + 9 ≤ h := by have hm_def : m = ((2 * h) / 6 - 3) / 3 := rfl; omega
    obtain ⟨k, hk, hbal⟩ := exists_balanced_w_cut (by omega : m ≤ h) π
    let I_S := wPrefixSet h m π k
    have hI_S_sub : I_S ⊆ Finset.range m := Finset.filter_subset _ _
    obtain ⟨d, hd1, hdm, hpd⟩ := bryant_shift_pigeonhole hm2 I_S hI_S_sub hbal
    set I'' := shiftPairs m I_S d
    have hI''_card : 3 * t ≤ I''.card := by omega
    have hI''_mem : ∀ i (hi : i ∈ I''), i < m / 2 ∧ m / 2 ≤ i + d ∧ i + d < m ∧
        IsSeparated π k (xVar (2 * h) (h + i) (by
            have h1 := (Finset.mem_filter.mp hi).1; rw [Finset.mem_range] at h1; omega))
          (xVar (2 * h) (h + (i + d)) (by
            have h2 := (Finset.mem_filter.mp hi).2; omega)) := by
      intro i hi
      simp only [I'', shiftPairs, Finset.mem_filter, Finset.mem_range] at hi
      have hsep_dec := hi.2.2.2
      have h1 : decide (i ∈ I_S) = inPrefix π k (xVar (2 * h) (h + i) (by omega)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [I_S, wPrefixSet, decide_eq_true_eq, Finset.mem_filter, Finset.mem_range,
          show i < m by omega, true_and, show h + i < 2 * h by omega, ↓reduceDIte]
      have h2 : decide (i + d ∈ I_S) = inPrefix π k (xVar (2 * h) (h + (i + d)) (by omega)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [I_S, wPrefixSet, decide_eq_true_eq, Finset.mem_filter, Finset.mem_range,
          show i + d < m by omega, true_and, show h + (i + d) < 2 * h by omega, ↓reduceDIte]
      rw [h1, h2] at hsep_dec
      exact ⟨hi.1, hi.2.1, hi.2.2.1, hsep_dec⟩
    let J_lo := I''.filter fun i =>
      if hi : i < m then
        IsSeparated π k (xVar (2 * h) (h + i) (by omega)) (yVar (2 * h) (h + i + 1) (by omega))
      else false
    let J_hi := (I''.image (· + d)).filter fun j =>
      if hj : j < m then
        IsSeparated π k (xVar (2 * h) (h + j) (by omega)) (yVar (2 * h) (h + j + 1) (by omega))
      else false
    let SepXY := J_lo ∪ J_hi
    have hdisj : Disjoint J_lo J_hi := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj2).1
      have := (hI''_mem _ (Finset.mem_filter.mp hj1).1).1; have := (hI''_mem i hi).2.1; omega
    have hSepXY_card : SepXY.card = J_lo.card + J_hi.card := Finset.card_union_of_disjoint hdisj
    refine ⟨k, hk, ?_⟩
    by_cases hcase1 : t ≤ SepXY.card
    · let J := SepXY.erase 0
      have hJ_card : t - 1 ≤ J.card :=
        Nat.le_trans (by omega) (Finset.pred_card_le_card_erase (s := SepXY) (a := 0))
      have hJ_range : ∀ j ∈ J, 1 ≤ j ∧ j ≤ h / 2 - 2 := by
        intro j hj
        have hne0 := (Finset.mem_erase.mp hj).1
        rcases Finset.mem_union.mp (Finset.mem_erase.mp hj).2 with h1 | h2
        · have := (hI''_mem j (Finset.mem_filter.mp h1).1).1; omega
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h2).1
          have := (hI''_mem i hi).2.2.1; omega
      have hJ_sep : ∀ j (hj : j ∈ J),
          IsSeparated π k
            (xVar (2 * h) (h + j) (by have := hJ_range j hj; omega))
            (yVar (2 * h) (h + j + 1) (by have := hJ_range j hj; omega)) := by
        intro j hj
        rcases Finset.mem_union.mp (Finset.mem_erase.mp hj).2 with h1 | h2
        · have hf := (Finset.mem_filter.mp h1).2
          have hjm : j < m := by have := (hI''_mem j (Finset.mem_filter.mp h1).1).1; omega
          simp only [hjm, ↓reduceDIte] at hf; exact hf
        · have hf := (Finset.mem_filter.mp h2).2
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h2).1
          have hjm : i + d < m := (hI''_mem i hi).2.2.1
          simp only [hjm, ↓reduceDIte] at hf; exact hf
      exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hJ_card)
        (bollig08_lemma1_cofactors_lb (by omega) π hk J hJ_range hJ_sep)
    · push Not at hcase1
      let I' := I''.filter fun i => i ∉ J_lo ∧ i + d ∉ J_hi
      have hI'_card : 2 * t + 1 ≤ I'.card := by
        have hcov : I'' ⊆ I' ∪ (J_lo ∪ J_hi.image (· - d)) := by
          intro i hi
          by_cases h1 : i ∈ J_lo
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ h1)
          · by_cases h2 : i + d ∈ J_hi
            · exact Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨i + d, h2, by omega⟩))
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, h1, h2⟩)
        have hle1 := Finset.card_le_card hcov
        have hle2 := Finset.card_union_le I' (J_lo ∪ J_hi.image (· - d))
        have hle3 := Finset.card_union_le J_lo (J_hi.image (· - d))
        have hle4 : (J_hi.image (· - d)).card ≤ J_hi.card := Finset.card_image_le
        omega
      let F := I'.filter fun i =>
        if hi : i + d < m then
          IsSeparated π k (xVar (2 * h) (h + (i + d)) (by omega))
            (yVar (2 * h) (2 * m + 5 + (2 * d + i)) (by omega))
        else false
      let I := I'.filter fun i =>
        ¬ (if hi : i + d < m then
          IsSeparated π k (xVar (2 * h) (h + (i + d)) (by omega))
            (yVar (2 * h) (2 * m + 5 + (2 * d + i)) (by omega))
        else false)
      have hFI_sum : F.card + I.card = I'.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1),
            Finset.filter_union_filter_not_eq]
      have hI'_props : ∀ i (hi : i ∈ I'),
          (i < m / 2 ∧ m / 2 ≤ i + d ∧ i + d < m) ∧
          IsSeparated π k (xVar (2 * h) (h + i) (by have := (hI''_mem i (Finset.mem_filter.mp hi).1).1; omega))
            (xVar (2 * h) (h + (i + d)) (by have := (hI''_mem i (Finset.mem_filter.mp hi).1).2.2.1; omega)) ∧
          inPrefix π k (xVar (2 * h) (h + i) (by have := (hI''_mem i (Finset.mem_filter.mp hi).1).1; omega)) =
            inPrefix π k (yVar (2 * h) (h + i + 1) (by have := (hI''_mem i (Finset.mem_filter.mp hi).1).1; omega)) ∧
          inPrefix π k (xVar (2 * h) (h + (i + d))
            (by have := (hI''_mem i (Finset.mem_filter.mp hi).1).2.2.1; omega)) =
          inPrefix π k (yVar (2 * h) (h + (i + d) + 1)
            (by have := (hI''_mem i (Finset.mem_filter.mp hi).1).2.2.1; omega)) := by
        intro i hi
        have hf := Finset.mem_filter.mp hi; have hm := hI''_mem i hf.1
        have hnot1 : ¬ IsSeparated π k (xVar (2 * h) (h + i) (by omega))
            (yVar (2 * h) (h + i + 1) (by omega)) := fun hsep =>
          hf.2.1 (Finset.mem_filter.mpr ⟨hf.1, by simp [show i < m by omega, hsep]⟩)
        have hnot2 : ¬ IsSeparated π k (xVar (2 * h) (h + (i + d)) (by omega))
            (yVar (2 * h) (h + (i + d) + 1) (by omega)) := fun hsep =>
          hf.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, hf.1, rfl⟩,
            by simp [show i + d < m by omega, hsep]⟩)
        unfold IsSeparated at hnot1 hnot2
        exact ⟨⟨hm.1, hm.2.1, hm.2.2.1⟩, hm.2.2.2, not_ne_iff.mp hnot1, not_ne_iff.mp hnot2⟩
      by_cases hcase21 : t + 1 ≤ F.card
      · refine Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : t - 1 ≤ F.card - 2)) ?_
        refine bollig08_case2_1_cofactors_lb hm2 hh_bound hd1 hdm π hk F
          (fun i hi => (hI'_props i (Finset.mem_filter.mp hi).1).1)
          (fun i hi => (hI'_props i (Finset.mem_filter.mp hi).1).2.2.2)
          (fun i hi => by
            have hf := (Finset.mem_filter.mp hi).2
            have him : i + d < m := (hI'_props i (Finset.mem_filter.mp hi).1).1.2.2
            simp only [him, ↓reduceDIte] at hf; exact hf)
      · refine Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : t - 1 ≤ I.card - 1)) ?_
        refine bollig08_case2_2_cofactors_lb hm2 hh_bound hd1 hdm π hk I
          (fun i hi => (hI'_props i (Finset.mem_filter.mp hi).1).1)
          (fun i hi => (hI'_props i (Finset.mem_filter.mp hi).1).2.1)
          (fun i hi => (hI'_props i (Finset.mem_filter.mp hi).1).2.2.1)
          (fun i hi => (hI'_props i (Finset.mem_filter.mp hi).1).2.2.2)
          (fun i hi => by
            have hf := (Finset.mem_filter.mp hi).2
            have him : i + d < m := (hI'_props i (Finset.mem_filter.mp hi).1).1.2.2
            simp only [him, ↓reduceDIte] at hf
            unfold IsSeparated at hf; exact not_ne_iff.mp hf)

/-- **Bollig (`2008`) `Theorem 1` — Universal Arbitrary-Order Cofactor Lower Bound (All `n : Nat`):**
For EVERY bit-width `n : Nat` (both even `2 * h` and odd `2 * h + 1`, via `[BOLLIG08-E5]` LSB
embedding) and EVERY variable ordering `π : Equiv.Perm (Fin (2 * n))`, there exists a cut
`k ≤ 2 * n` with `2 ^ (bolligM n / 24 - 1) ≤ (allCofactors π (mulMSB n) k).card`. -/
theorem bollig08_cofactors_exp_lb (n : Nat) (π : Equiv.Perm (Fin (2 * n))) :
    ∃ k : Nat, k ≤ 2 * n ∧
      2 ^ (bolligM n / 24 - 1) ≤ (allCofactors π (mulMSB n) k).card := by
  have hpar : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by omega
  rcases hpar with hev | hodd
  · generalize hh : n / 2 = h at hev; subst hev
    exact bollig08_even_cofactors_exp_lb h π
  · generalize hh : n / 2 = h at hodd; subst hodd
    by_cases hh0 : h = 0
    · subst hh0; refine ⟨0, Nat.zero_le _, ?_⟩
      rw [show bolligM (2 * 0 + 1) / 24 - 1 = 0 by decide, Nat.pow_zero]
      exact allCofactors_card_pos π _ 0
    · have hh1 : 1 ≤ h := by omega
      obtain ⟨pi1, hlift⟩ := exists_induced_order_cofactors_le (liftEvenToOddEmb h) (fun _ => false)
        π (mulMSB (2 * h + 1))
      obtain ⟨k₁, hk₁, hlb⟩ := bollig08_even_cofactors_exp_lb h pi1
      obtain ⟨k₂, hk₂, hle⟩ := hlift hk₁
      have hfeq : (fun z => mulMSB (2 * h + 1) (embedAssign (liftEvenToOddEmb h) (fun _ => false) z)) =
          mulMSB (2 * h) := funext fun z => by
        rw [embedAssign_liftEvenToOddEmb, mulMSB_liftEvenToOdd hh1]
      rw [hfeq] at hle
      refine ⟨k₂, hk₂, ?_⟩
      rw [bolligM_odd_eq_even h]
      exact Nat.le_trans hlb hle

/-- **Bollig (`2008`) `Theorem 1` — Order-Independent Exponential `OBDD` Lower Bound for `mulMSB`:**
For EVERY `n : Nat`, EVERY variable ordering `π : Equiv.Perm (Fin (2 * n))`, and EVERY well-ordered
`OBDD (2 * n)` computing `mulMSB n`, `2 ^ (bolligM n / 24 - 1) ≤ G.size` (with
`bolligM n = (n / 6 - 3) / 3 = Ω(n)`, so `G.size = 2 ^ Ω(n)` for all orderings `π`). -/
theorem bollig08_mulMSB_obdd_exp_lb (n : Nat) (π : Equiv.Perm (Fin (2 * n)))
    (G : OBDD (2 * n)) (hwo : WellOrdered π G) (heval : ∀ z, evalOBDD G z = mulMSB n z) :
    2 ^ (bolligM n / 24 - 1) ≤ G.size := by
  obtain ⟨k, hk, hcard⟩ := bollig08_cofactors_exp_lb n π
  have hlb := obdd_size_ge_distinct_cofactors hwo hk
  rw [funext heval] at hlb
  exact Nat.le_trans hcard hlb

/-- **Reduced `OBDD` (`ROBDD`) Corollary of Bollig (`2008`) `Theorem 1`:**
Every reduced `OBDD` computing `mulMSB n` under any variable ordering `π` has size at least
`2 ^ (bolligM n / 24 - 1)`. -/
theorem bollig08_mulMSB_robdd_exp_lb (n : Nat) (π : Equiv.Perm (Fin (2 * n)))
    (G : OBDD (2 * n)) (hred : IsReduced π G) (heval : ∀ z, evalOBDD G z = mulMSB n z) :
    2 ^ (bolligM n / 24 - 1) ≤ G.size :=
  bollig08_mulMSB_obdd_exp_lb n π G hred.1 heval

/-- **Myhill–Nerode Fixed-Length `DFA` State-Complexity Lower Bound for `mulMSB`:**
Bridges Bollig (`2008`) directly into `ROBDDCanonicityBryant86Atlas.dfa_state_count_ge_distinct_cofactors`:
1. Under ANY variable ordering `π`, every `DFA` accepting `fixedLenLang π (mulMSB n)` has at least
   `2 ^ (bolligM n / 24 - 1)` states.
2. Under the LSB-first ordering `interleavedOrder n`, every `DFA` accepting
   `fixedLenLang (interleavedOrder n) (mulMSB n)` has at least `2 ^ (n / 4 - 1)` states. -/
theorem bollig08_mulMSB_dfa_exp_lb :
    (∀ (n : Nat) {Q : Type} [Fintype Q] (π : Equiv.Perm (Fin (2 * n))) (D : DFA Bool Q),
      D.accepts = fixedLenLang π (mulMSB n) → 2 ^ (bolligM n / 24 - 1) ≤ Fintype.card Q) ∧
    (∀ (n : Nat) {Q : Type} [Fintype Q] (D : DFA Bool Q),
      D.accepts = fixedLenLang (interleavedOrder n) (mulMSB n) →
        2 ^ (n / 4 - 1) ≤ Fintype.card Q) := by
  constructor
  · intro n Q _ π D hacc
    obtain ⟨k, hk, hcard⟩ := bollig08_cofactors_exp_lb n π
    exact Nat.le_trans hcard (dfa_state_count_ge_distinct_cofactors π (mulMSB n) D hacc hk)
  · intro n Q _ D hacc
    obtain ⟨k, hk, hcard⟩ := bollig08_lsb_interleaved_cofactors n
    exact Nat.le_trans hcard
      (dfa_state_count_ge_distinct_cofactors (interleavedOrder n) (mulMSB n) D hacc hk)

/-- **Constant-Multiplicand Collapse vs. Two-Input Exponential Dichotomy (Wegener `2000` / Bollig `2008`):**
Unites the linear (`≤ 2 * n + 2` under `interleavedOrder n`, `≤ n + 2` under MSB order) and
arbitrary-ordering quadratic (`≤ n * (n + 1) / 2 + 2`) `ROBDD` upper bounds when one multiplicand
is fixed against the order-independent exponential lower bound (`2 ^ (bolligM n / 24 - 1)`) and
Sawitzki-improving LSB-first bound (`2 ^ (n / 4 - 1)`) for two-input `mulMSB n`. -/
theorem bollig08_const_vs_two_input_dichotomy :
    (∀ (n a : Nat), a < 2 ^ n →
      ∃ G : OBDD (2 * n), IsReduced (interleavedOrder n) G ∧
        (∀ z, evalOBDD G z = mulMSB n (joinXY (bitsOfNat n a) (fun i => z ⟨n + i.val, by omega⟩))) ∧
        G.size ≤ 2 * n + 2) ∧
    (∀ (n a : Nat), a < 2 ^ n → ∀ (π : Equiv.Perm (Fin n)),
      ∃ G : OBDD n, IsReduced π G ∧
        (∀ y, evalOBDD G y = mulMSB n (joinXY (bitsOfNat n a) y)) ∧ G.size ≤ n * (n + 1) / 2 + 2) ∧
    (∀ (n : Nat) (π : Equiv.Perm (Fin (2 * n))) (G : OBDD (2 * n)),
      WellOrdered π G → (∀ z, evalOBDD G z = mulMSB n z) → 2 ^ (bolligM n / 24 - 1) ≤ G.size) ∧
    (∀ (n : Nat) (G : OBDD (2 * n)),
      WellOrdered (interleavedOrder n) G → (∀ z, evalOBDD G z = mulMSB n z) →
        2 ^ (n / 4 - 1) ≤ G.size) :=
  ⟨mulMSB_const_left_interleaved_robdd_size_le,
   mulMSB_const_left_arbitrary_order_robdd_size_le,
   bollig08_mulMSB_obdd_exp_lb,
   bollig08_sawitzki_lsb_interleaved_obdd_lb⟩

/-- **Concrete Small-`n` & Parameter Witnesses (`decide`):**
Verifies exact `mulMSB` truth values on `n = 2, 3, 4` (including `3 * 3 = 9 ≥ 8`, `2 * 3 = 6 < 8`,
`11 * 12 = 132 ≥ 128`, `11 * 11 = 121 < 128`), `bolligM 882 = 48` (first nontrivial exponent
`2 ^ (48 / 24 - 1) = 2`), and `bolligM 883 = bolligM 882 = 48` (`[BOLLIG08-E3, E5]`). -/
theorem bollig08_concrete_small_n_witnesses :
    (mulMSB 2 (joinXY (bitsOfNat 2 3) (bitsOfNat 2 3)) = true ∧
      mulMSB 2 (joinXY (bitsOfNat 2 2) (bitsOfNat 2 3)) = false ∧
      mulMSB 3 (joinXY (bitsOfNat 3 6) (bitsOfNat 3 6)) = true ∧
      mulMSB 3 (joinXY (bitsOfNat 3 5) (bitsOfNat 3 6)) = false ∧
      mulMSB 4 (joinXY (bitsOfNat 4 11) (bitsOfNat 4 12)) = true ∧
      mulMSB 4 (joinXY (bitsOfNat 4 11) (bitsOfNat 4 11)) = false) ∧
    (bolligM 882 = 48 ∧ bolligM 883 = 48 ∧ 2 ^ (bolligM 882 / 24 - 1) = 2 ∧
      bolligM 1746 = 96 ∧ 2 ^ (bolligM 1746 / 24 - 1) = 8) := by
  decide

end PNP.Bollig08MultMSBOBDDLowerBoundTheorem
