/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import PNP.AW93TodaToranPHCollapseCore

/-!
# Allender–Wagner (1993): Toda Modulus Amplification and `PH ⊆ P^{PP} ⊆ C_2^P ⊆ CH ⊆ PSPACE`

This module completes the proof of Flagship Theorem 3 of Allender & Wagner (1993),
*"Counting Hierarchies: Polynomial Time and Constant Depth Circuits"*
(`doi:10.1142/9789812794499_0035`), proving Toda's second theorem (`BP · ⊕P ⊆ P^{PP}`) and chaining
it with `PNP.AW93TodaToranPHCollapseCore.ph_subset_bpExpParityP`:

1. **Modulus-amplifying polynomial (`todaPoly`, `todaIter`, `todaModVal`)**:
   Defines the nonnegative Toda polynomial `todaPoly y = 3 y^4 + 4 y^3`, proves quadratic modulus
   doubling modulo `2^{2^k}`, and derives `todaModVal k y % 2^{2^k} = y % 2`.
2. **Complete `4`-ary BFS tree representation (`bfsI`, `bfsEmb`, `bfsUnemb`, `bfsActive`,
   `bfsTreeOK`)**:
   Realizes `todaIter k y` as the exact number of valid node-tagged complete `4`-ary trees of depth
   `k` whose active leaves carry accepting witnesses from an arbitrary `⊕P` verifier.
3. **Polynomial-time `WordProg` witness counter & threshold language (`Th_S ∈ PP`)**:
   Evaluates node activity top-down in `WordProg.iterWit` over `bfsI k + 4^k` steps, yielding a
   `#P`-style witness count `S(x)` satisfying `S(x) % 2^E = N_odd(x)`, and places its MSB-first
   threshold language `Th_S` in `PP` via `inPPWith_of_msb_threshold` and `chLevel_one_iff_pp`.
4. **Adaptive binary search (`bpParityP_subset_pWithPP`) and Flagship Theorem 3
   (`aw93_ph_collapse_into_p_pp_and_ch`)**:
   Recovers `S(x)` bit-by-bit in `P^{Th_S}`, extracts `N_odd(x) = S(x) % 2^E`, and establishes
   `PH ⊆ BP_{exp} · ⊕P ⊆ BP · ⊕P ⊆ P^{PP} ⊆ C_2^P ⊆ CH ⊆ PSPACE`.
-/

namespace PNP.AW93TodaAmplificationCore

open PNP.AW93CountingOperatorAndCHCore
open PNP.AW93ThresholdCircuitAndCHEquivCore
open PNP.AW93CHEquivAndScalingCore
open PNP.AW93TodaToranPHCollapseCore

/-! ## Section 1: Toda's Modulus-Amplifying Polynomial (`3 y^4 + 4 y^3`) -/

/-- Toda's nonnegative modulus-amplifying polynomial `p(y) = 3 y^4 + 4 y^3`. -/
def todaPoly (y : Nat) : Nat :=
  3 * y ^ 4 + 4 * y ^ 3

/-- `k`-fold iterate of `todaPoly` starting at `y`. -/
def todaIter : Nat → Nat → Nat
  | 0, y => y
  | k + 1, y => todaPoly (todaIter k y)

/-- Shifted Toda count `(2^{2^k} - 1) * todaIter k y`, congruent to `y % 2` modulo `2^{2^k}`. -/
def todaModVal (k y : Nat) : Nat :=
  (2 ^ (2 ^ k) - 1) * todaIter k y

/-- If `2^m ∣ y`, then `2^{2m} ∣ todaPoly y`. -/
theorem todaPoly_dvd_zero (m y : Nat) (h : 2 ^ m ∣ y) :
    2 ^ (2 * m) ∣ todaPoly y := by
  obtain ⟨q, rfl⟩ := h
  refine ⟨3 * (2 ^ m) ^ 2 * q ^ 4 + 4 * 2 ^ m * q ^ 3, ?_⟩
  unfold todaPoly
  have h2m : 2 ^ (2 * m) = (2 ^ m) ^ 2 := by rw [Nat.mul_comm, pow_mul]
  rw [h2m]
  ring

/-- If `2^m ∣ y + 1`, then `2^{2m} ∣ todaPoly y + 1`. -/
theorem todaPoly_dvd_neg_one (m y : Nat) (h : 2 ^ m ∣ y + 1) :
    2 ^ (2 * m) ∣ todaPoly y + 1 := by
  have hI : ((2 ^ m : Nat) : Int) ∣ ((y + 1 : Nat) : Int) := Int.ofNat_dvd.mpr h
  obtain ⟨q, hq⟩ := hI
  have hfac : ((todaPoly y + 1 : Nat) : Int) =
      ((y + 1 : Nat) : Int) ^ 2 * (3 * (y : Int) ^ 2 - 2 * (y : Int) + 1) := by
    unfold todaPoly
    push_cast
    ring
  have h2m : ((2 ^ (2 * m) : Nat) : Int) = ((2 ^ m : Nat) : Int) ^ 2 := by
    have : 2 ^ (2 * m) = (2 ^ m) ^ 2 := by rw [Nat.mul_comm, pow_mul]
    exact_mod_cast this
  apply Int.ofNat_dvd.mp
  refine ⟨q ^ 2 * (3 * (y : Int) ^ 2 - 2 * (y : Int) + 1), ?_⟩
  rw [hfac, hq, h2m]
  ring

/-- For even `y`, `2^{2^k}` divides `todaIter k y`. -/
theorem todaIter_dvd_of_even : ∀ (k y : Nat), y % 2 = 0 → 2 ^ (2 ^ k) ∣ todaIter k y
  | 0, y, hy => by
      simp only [pow_zero, pow_one, todaIter]
      exact Nat.dvd_of_mod_eq_zero hy
  | k + 1, y, hy => by
      have ih := todaIter_dvd_of_even k y hy
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
      rw [hpow, todaIter]
      exact todaPoly_dvd_zero (2 ^ k) (todaIter k y) ih

/-- For odd `y`, `2^{2^k}` divides `todaIter k y + 1`. -/
theorem todaIter_add_one_dvd_of_odd : ∀ (k y : Nat), y % 2 = 1 → 2 ^ (2 ^ k) ∣ todaIter k y + 1
  | 0, y, hy => by
      simp only [pow_zero, pow_one, todaIter]
      omega
  | k + 1, y, hy => by
      have ih := todaIter_add_one_dvd_of_odd k y hy
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
      rw [hpow, todaIter]
      exact todaPoly_dvd_neg_one (2 ^ k) (todaIter k y) ih

/-- **Toda Modulus Amplification Identity:** `(2^{2^k} - 1) * todaIter k y ≡ y % 2 (mod 2^{2^k})`. -/
theorem todaModVal_mod_eq (k y : Nat) :
    todaModVal k y % 2 ^ (2 ^ k) = y % 2 := by
  set M := 2 ^ (2 ^ k)
  have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hM2 : 2 ≤ M := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by decide) h2k
  rcases Nat.mod_two_eq_zero_or_one y with hy | hy
  · rw [hy]
    have hdvd : M ∣ todaIter k y := todaIter_dvd_of_even k y hy
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd (M - 1))
  · rw [hy]
    obtain ⟨q, hq⟩ := todaIter_add_one_dvd_of_odd k y hy
    set z := todaIter k y
    change z + 1 = M * q at hq
    have hq1 : 1 ≤ q := by
      cases q with
      | zero => simp at hq
      | succ q' => omega
    have hzq : q ≤ z := by
      have h2q : 2 * q ≤ M * q := Nat.mul_le_mul_right q hM2
      omega
    have hEq : (M - 1) * z = M * (z - q) + 1 := by
      have h1 : (M - 1) * z + (z + 1) = M * z + 1 := by
        have hM1 : M - 1 + 1 = M := by omega
        calc (M - 1) * z + (z + 1) = ((M - 1) + 1) * z + 1 := by ring
          _ = M * z + 1 := by rw [hM1]
      have h2 : M * (z - q) + M * q = M * z := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hzq]
      omega
    unfold todaModVal
    change (M - 1) * z % M = 1
    rw [hEq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-! ## Section 2: Complete `4`-ary BFS Tree Representation of `todaIter k y` -/

/-- Number of internal nodes `(4^k - 1) / 3` in a complete `4`-ary tree of depth `k`. -/
def bfsI : Nat → Nat
  | 0 => 0
  | k + 1 => 4 * bfsI k + 1

/-- Identity `3 * bfsI k + 1 = 4 ^ k`. -/
theorem three_mul_bfsI_add_one : ∀ k : Nat, 3 * bfsI k + 1 = 4 ^ k
  | 0 => by decide
  | k + 1 => by
      have ih := three_mul_bfsI_add_one k
      simp only [bfsI, pow_succ]
      omega

/-- Exact division formula `bfsI k = (4 ^ k - 1) / 3`. -/
theorem bfsI_eq_div_three (k : Nat) : bfsI k = (4 ^ k - 1) / 3 := by
  have h := three_mul_bfsI_add_one k
  omega

/-- Adding the `4^k` leaves at depth `k` gives `bfsI (k + 1)`. -/
theorem bfsI_add_four_pow (k : Nat) : bfsI k + 4 ^ k = bfsI (k + 1) := by
  have h := three_mul_bfsI_add_one k
  simp only [bfsI]
  omega

/-- Embed local BFS node index `u` of child subtree `r ∈ Fin 4` into the parent tree's BFS
indexing (`≥ 1`). -/
def bfsEmb (r : Fin 4) : Nat → Nat
  | 0 => r.val + 1
  | u + 1 => 4 * bfsEmb r (u / 4) + 1 + u % 4
termination_by u => u

/-- Explicit inverse of `bfsEmb` on positive BFS node indices `v ≥ 1`. -/
def bfsUnemb (v : Nat) : Fin 4 × Nat :=
  if h0 : v = 0 then (0, 0)
  else if h4 : v ≤ 4 then (⟨v - 1, by omega⟩, 0)
  else
    let p := (v - 1) / 4
    let res := bfsUnemb p
    (res.1, 4 * res.2 + 1 + (v - 1) % 4)
termination_by v

private theorem bfsEmb_pos (r : Fin 4) : ∀ u : Nat, 1 ≤ bfsEmb r u
  | 0 => by simp [bfsEmb]
  | u + 1 => by rw [bfsEmb]; omega

private theorem bfsEmb_step (r : Fin 4) (u : Nat) :
    bfsEmb r (u + 1) = 4 * bfsEmb r (u / 4) + 1 + u % 4 := by
  rw [bfsEmb]

private theorem bfsUnemb_bfsEmb (r : Fin 4) : ∀ u : Nat, bfsUnemb (bfsEmb r u) = (r, u) := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
      cases u with
      | zero =>
          simp only [bfsEmb]
          rw [bfsUnemb]
          have h1 : ¬ r.val + 1 = 0 := by omega
          have h2 : r.val + 1 ≤ 4 := by omega
          simp only [h1, h2, ↓reduceDIte, Prod.mk.injEq, Fin.ext_iff, and_true]
          omega
      | succ u' =>
          rw [bfsEmb_step]
          have hpos : 1 ≤ bfsEmb r (u' / 4) := bfsEmb_pos r (u' / 4)
          set v := 4 * bfsEmb r (u' / 4) + 1 + u' % 4
          have hv0 : ¬ v = 0 := by omega
          have hv4 : ¬ v ≤ 4 := by omega
          have hdiv : (v - 1) / 4 = bfsEmb r (u' / 4) := by
            have : v - 1 = u' % 4 + 4 * bfsEmb r (u' / 4) := by omega
            rw [this, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (Nat.mod_lt u' (by decide)),
              Nat.zero_add]
          have hmod : (v - 1) % 4 = u' % 4 := by
            have : v - 1 = u' % 4 + 4 * bfsEmb r (u' / 4) := by omega
            rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.mod_lt u' (by decide))]
          rw [bfsUnemb]
          simp only [hv0, hv4, ↓reduceDIte, hdiv, hmod]
          rw [ih (u' / 4) (by omega)]
          simp only [Prod.mk.injEq, true_and]
          have := Nat.div_add_mod u' 4
          omega

private theorem bfsEmb_bfsUnemb : ∀ v : Nat, 1 ≤ v → bfsEmb (bfsUnemb v).1 (bfsUnemb v).2 = v := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
      intro hv1
      by_cases hv4 : v ≤ 4
      · have hv0 : ¬ v = 0 := by omega
        rw [bfsUnemb]
        simp only [hv0, hv4, ↓reduceDIte, bfsEmb]
        omega
      · have hv0 : ¬ v = 0 := by omega
        have hp1 : 1 ≤ (v - 1) / 4 := by omega
        have hplt : (v - 1) / 4 < v := by omega
        have hrec := ih ((v - 1) / 4) hplt hp1
        rw [bfsUnemb]
        simp only [hv0, hv4, ↓reduceDIte]
        set p := (v - 1) / 4
        set ru := bfsUnemb p
        have hstep : 4 * ru.2 + 1 + (v - 1) % 4 = (4 * ru.2 + (v - 1) % 4) + 1 := by omega
        rw [hstep, bfsEmb_step]
        have hdiv : (4 * ru.2 + (v - 1) % 4) / 4 = ru.2 := by
          rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.add_zero]
        have hmod : (4 * ru.2 + (v - 1) % 4) % 4 = (v - 1) % 4 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
        rw [hdiv, hmod, hrec]
        have := Nat.div_add_mod (v - 1) 4
        omega

private theorem bfsEmb_lt_bfsI_iff (r : Fin 4) :
    ∀ (u k : Nat), bfsEmb r u < bfsI (k + 1) ↔ u < bfsI k := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
      intro k
      cases u with
      | zero =>
          simp only [bfsEmb, bfsI]
          cases k with
          | zero => simp [bfsI]
          | succ k' => simp [bfsI]; omega
      | succ u' =>
          rw [bfsEmb_step]
          cases k with
          | zero => simp [bfsI]
          | succ k' =>
              have h1 : 4 * bfsEmb r (u' / 4) + 1 + u' % 4 < bfsI (k' + 2) ↔
                  bfsEmb r (u' / 4) < bfsI (k' + 1) := by
                have hmod : u' % 4 < 4 := Nat.mod_lt u' (by decide)
                simp only [bfsI]; omega
              have h2 : u' + 1 < bfsI (k' + 1) ↔ u' / 4 < bfsI k' := by
                have hdiv := Nat.div_add_mod u' 4
                have hmod : u' % 4 < 4 := Nat.mod_lt u' (by decide)
                simp only [bfsI]; omega
              rw [h1, ih (u' / 4) (by omega) k', h2]

private theorem bfsUnemb_lt_bfsI {v k : Nat} (hv1 : 1 ≤ v) (hv : v < bfsI (k + 1)) :
    (bfsUnemb v).2 < bfsI k := by
  have heq : bfsEmb (bfsUnemb v).1 (bfsUnemb v).2 = v := bfsEmb_bfsUnemb v hv1
  exact (bfsEmb_lt_bfsI_iff (bfsUnemb v).1 (bfsUnemb v).2 k).mp (heq.symm ▸ hv)

/-- Top-down node activity predicate in a complete `4`-ary tree of depth `k`:
root `0` has activity `rootAct`, and child `c ∈ {0, 1, 2, 3}` of node `p` is active iff `p` is
active and NOT (`tags p ≥ 3 ∧ c = 3`). -/
def bfsActive (k : Nat) (rootAct : Bool) (tags : Fin (bfsI k) → Fin 8) : Nat → Bool
  | 0 => rootAct
  | v + 1 =>
      let p := v / 4
      if hp : p < bfsI k then
        bfsActive k rootAct tags p && !(decide (3 ≤ (tags ⟨p, hp⟩).val ∧ v % 4 = 3))
      else false
termination_by v => v

private theorem bfsActive_false (k : Nat) (tags : Fin (bfsI k) → Fin 8) :
    ∀ v : Nat, bfsActive k false tags v = false := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
      cases v with
      | zero => simp [bfsActive]
      | succ v' =>
          rw [bfsActive]
          split_ifs with hp
          · rw [ih (v' / 4) (by omega)]; rfl
          · rfl

private theorem bfsActive_bfsEmb (k : Nat) (rootAct : Bool) (tags : Fin (bfsI (k + 1)) → Fin 8)
    (r : Fin 4) :
    ∀ u < bfsI (k + 1),
      bfsActive (k + 1) rootAct tags (bfsEmb r u) =
        bfsActive k (rootAct && !(decide (3 ≤ (tags ⟨0, by simp [bfsI]⟩).val ∧ r.val = 3)))
          (fun w : Fin (bfsI k) =>
            tags ⟨bfsEmb r w.val, (bfsEmb_lt_bfsI_iff r w.val k).mpr w.isLt⟩) u := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
      intro hu
      cases u with
      | zero =>
          simp only [bfsEmb]
          rw [bfsActive, bfsActive]
          have h0 : r.val / 4 = 0 := Nat.div_eq_of_lt r.isLt
          have hm : r.val % 4 = r.val := Nat.mod_eq_of_lt r.isLt
          have hpos : 0 < bfsI (k + 1) := by simp [bfsI]
          simp only [h0, hpos, ↓reduceDIte, hm, bfsActive]
      | succ u' =>
          rw [bfsEmb_step]
          have hu' : u' / 4 < bfsI k := by
            have hdiv := Nat.div_add_mod u' 4
            have hmod : u' % 4 < 4 := Nat.mod_lt u' (by decide)
            simp only [bfsI] at hu; omega
          have hpLt : bfsEmb r (u' / 4) < bfsI (k + 1) :=
            (bfsEmb_lt_bfsI_iff r (u' / 4) k).mpr hu'
          have hEqSucc : 4 * bfsEmb r (u' / 4) + 1 + u' % 4 =
              (4 * bfsEmb r (u' / 4) + u' % 4) + 1 := by omega
          rw [hEqSucc, bfsActive, bfsActive]
          have hdiv : (4 * bfsEmb r (u' / 4) + u' % 4) / 4 = bfsEmb r (u' / 4) := by
            rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt (Nat.mod_lt u' (by decide)),
              Nat.add_zero]
          have hmod : (4 * bfsEmb r (u' / 4) + u' % 4) % 4 = u' % 4 := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt u' (by decide))]
          simp only [hdiv, hpLt, ↓reduceDIte, hmod, hu']
          rw [ih (u' / 4) (by omega)
            (lt_trans hu' (by
              rw [← bfsI_add_four_pow]
              exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))))]

/-- Validity of a node-tagged depth-`k` complete `4`-ary tree `(tags, leaves)`:
active internal nodes carry tags `< 7`, inactive internal nodes carry tag `0`, active leaves satisfy
`leafOK`, and inactive leaves carry `0`. -/
def bfsTreeOK (k U : Nat) (leafOK : Fin (2 ^ U) → Bool) (rootAct : Bool)
    (tags : Fin (bfsI k) → Fin 8) (leaves : Fin (4 ^ k) → Fin (2 ^ U)) : Bool :=
  decide (∀ v : Fin (bfsI k),
    if bfsActive k rootAct tags v.val then (tags v).val < 7 else (tags v).val = 0) &&
  decide (∀ ℓ : Fin (4 ^ k),
    if bfsActive k rootAct tags (bfsI k + ℓ.val) then leafOK (leaves ℓ) = true
    else (leaves ℓ).val = 0)

/-- An inactive `4`-ary BFS tree has exactly `1` valid assignment (all-zero tags and leaves). -/
theorem card_bfsTreeOK_false (k U : Nat) (leafOK : Fin (2 ^ U) → Bool) :
    (Finset.univ.filter fun tl : (Fin (bfsI k) → Fin 8) × (Fin (4 ^ k) → Fin (2 ^ U)) =>
      bfsTreeOK k U leafOK false tl.1 tl.2 = true).card = 1 := by
  have hsing : (Finset.univ.filter fun tl : (Fin (bfsI k) → Fin 8) × (Fin (4 ^ k) → Fin (2 ^ U)) =>
      bfsTreeOK k U leafOK false tl.1 tl.2 = true) =
      {(fun _ => ⟨0, by decide⟩, fun _ => ⟨0, Nat.two_pow_pos U⟩)} := by
    ext ⟨tags, leaves⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq,
      bfsTreeOK, Bool.and_eq_true, decide_eq_true_eq, bfsActive_false, Bool.false_eq_true,
      ↓reduceIte, funext_iff, Fin.ext_iff]
  rw [hsing, Finset.card_singleton]

private def bfsTreeEquiv (k U : Nat) :
    ((Fin (bfsI (k + 1)) → Fin 8) × (Fin (4 ^ (k + 1)) → Fin (2 ^ U))) ≃
      Fin 8 × (Fin 4 → (Fin (bfsI k) → Fin 8) × (Fin (4 ^ k) → Fin (2 ^ U))) where
  toFun tl :=
    (tl.1 ⟨0, by simp [bfsI]⟩, fun r =>
      (fun u => tl.1 ⟨bfsEmb r u.val, (bfsEmb_lt_bfsI_iff r u.val k).mpr u.isLt⟩,
       fun ℓ => tl.2 ⟨bfsEmb r (bfsI k + ℓ.val) - bfsI (k + 1), by
         have hlt : bfsEmb r (bfsI k + ℓ.val) < bfsI ((k + 1) + 1) :=
           (bfsEmb_lt_bfsI_iff r (bfsI k + ℓ.val) (k + 1)).mpr
             (by rw [← bfsI_add_four_pow k]; exact Nat.add_lt_add_left ℓ.isLt (bfsI k))
         have hadd := bfsI_add_four_pow (k + 1)
         have hpos : 0 < 4 ^ (k + 1) := Nat.pow_pos (by decide)
         omega⟩))
  invFun p :=
    (fun v => if hv : v.val = 0 then p.1
      else
        let ru := bfsUnemb v.val
        (p.2 ru.1).1 ⟨ru.2, bfsUnemb_lt_bfsI (by omega) v.isLt⟩,
     fun ℓ =>
       let v := bfsI (k + 1) + ℓ.val
       let ru := bfsUnemb v
       (p.2 ru.1).2 ⟨ru.2 - bfsI k, by
         have hv1 : 1 ≤ v := by dsimp only [v, bfsI]; omega
         have hvLt : v < bfsI ((k + 1) + 1) := by
           rw [← bfsI_add_four_pow (k + 1)]; exact Nat.add_lt_add_left ℓ.isLt _
         have hruLt : ru.2 < bfsI (k + 1) := bfsUnemb_lt_bfsI hv1 hvLt
         have hadd := bfsI_add_four_pow k
         omega⟩)
  left_inv tl := by
    rcases tl with ⟨tags, leaves⟩
    apply Prod.ext <;> funext v
    · simp only
      by_cases hv0 : v.val = 0
      · simp only [hv0, ↓reduceDIte]
        congr 1; exact Fin.ext hv0.symm
      · simp only [hv0, ↓reduceDIte]
        congr 1; exact Fin.ext (bfsEmb_bfsUnemb v.val (by omega))
    · simp only
      set w := bfsI (k + 1) + v.val
      have hw1 : 1 ≤ w := by dsimp only [w, bfsI]; omega
      have hge : bfsI k ≤ (bfsUnemb w).2 := by
        by_contra hlt
        have hlt' : (bfsUnemb w).2 < bfsI k := lt_of_not_ge hlt
        have h1 : bfsEmb (bfsUnemb w).1 (bfsUnemb w).2 < bfsI (k + 1) :=
          (bfsEmb_lt_bfsI_iff _ _ k).mpr hlt'
        rw [bfsEmb_bfsUnemb w hw1] at h1
        omega
      congr 1
      apply Fin.ext
      dsimp only
      rw [Nat.add_sub_cancel' hge, bfsEmb_bfsUnemb w hw1]
      omega
  right_inv p := by
    rcases p with ⟨t0, sub⟩
    apply Prod.ext
    · simp
    · funext r
      apply Prod.ext
      · funext u
        have hpos : ¬ bfsEmb r u.val = 0 := by have := bfsEmb_pos r u.val; omega
        simp only [hpos, ↓reduceDIte, bfsUnemb_bfsEmb]
      · funext ℓ
        have hge : bfsI (k + 1) ≤ bfsEmb r (bfsI k + ℓ.val) := by
          by_contra hlt
          have hlt' : bfsEmb r (bfsI k + ℓ.val) < bfsI (k + 1) := lt_of_not_ge hlt
          have h1 := (bfsEmb_lt_bfsI_iff r (bfsI k + ℓ.val) k).mp hlt'
          omega
        simp only [Nat.add_sub_cancel' hge, bfsUnemb_bfsEmb, Nat.add_sub_cancel_left]

/-- **Exact `4`-ary BFS Tree Counting Theorem:**
For any depth `k` and leaf predicate `leafOK`, the number of valid active depth-`k` tagged `4`-ary
trees equals `todaIter k #{u : Fin (2^U) | leafOK u = true}`. -/
theorem card_bfsTreeOK_true (U : Nat) (leafOK : Fin (2 ^ U) → Bool) :
    ∀ k : Nat,
      (Finset.univ.filter fun tl : (Fin (bfsI k) → Fin 8) × (Fin (4 ^ k) → Fin (2 ^ U)) =>
        bfsTreeOK k U leafOK true tl.1 tl.2 = true).card =
      todaIter k (Finset.univ.filter fun u : Fin (2 ^ U) => leafOK u = true).card
  | 0 => by
      simp only [todaIter]
      let e0 : ((Fin (bfsI 0) → Fin 8) × (Fin (4 ^ 0) → Fin (2 ^ U))) ≃ Fin (2 ^ U) :=
        { toFun := fun tl => tl.2 ⟨0, by decide⟩
          invFun := fun u => (Fin.elim0, fun _ => u)
          left_inv := fun ⟨tags, leaves⟩ => by
            apply Prod.ext
            · funext i; exact Fin.elim0 i
            · funext i; fin_cases i; rfl
          right_inv := fun _ => rfl }
      refine Finset.card_bij (fun tl _ => e0 tl) (fun tl htl => ?_)
        (fun _ _ _ _ he => e0.injective he) (fun u hu => ⟨e0.symm u, ?_, e0.apply_symm_apply u⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, bfsTreeOK, Bool.and_eq_true,
          decide_eq_true_eq] at htl ⊢
        have h := htl.2 ⟨0, by decide⟩
        simp only [bfsI, Nat.zero_add, bfsActive, ↓reduceIte] at h
        exact h
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, bfsTreeOK, Bool.and_eq_true,
          decide_eq_true_eq] at hu ⊢
        refine ⟨fun v => Fin.elim0 v, fun ℓ => ?_⟩
        fin_cases ℓ
        change (if bfsActive 0 true (e0.symm u).1 (0 + 0) = true then leafOK u = true else u.val = 0)
        rw [Nat.zero_add, bfsActive]
        simp only [↓reduceIte]
        exact hu
  | k + 1 => by
      let e := bfsTreeEquiv k U
      have hSplit : ∀ (t0 : Fin 8) (sub : Fin 4 → (Fin (bfsI k) → Fin 8) × (Fin (4 ^ k) → Fin (2 ^ U))),
          bfsTreeOK (k + 1) U leafOK true (e.symm (t0, sub)).1 (e.symm (t0, sub)).2 = true ↔
            (t0.val < 7 ∧ ∀ r : Fin 4,
              bfsTreeOK k U leafOK (!(decide (3 ≤ t0.val ∧ r.val = 3)))
                (sub r).1 (sub r).2 = true) := by
        intro t0 sub
        set tl := e.symm (t0, sub)
        have ht0 : tl.1 ⟨0, by simp [bfsI]⟩ = t0 := by
          have := congrArg Prod.fst (e.apply_symm_apply (t0, sub))
          exact this
        have hsub : ∀ r : Fin 4,
            (fun u : Fin (bfsI k) =>
              tl.1 ⟨bfsEmb r u.val, (bfsEmb_lt_bfsI_iff r u.val k).mpr u.isLt⟩) = (sub r).1 ∧
            (fun ℓ : Fin (4 ^ k) =>
              tl.2 ⟨bfsEmb r (bfsI k + ℓ.val) - bfsI (k + 1), by
                have hlt : bfsEmb r (bfsI k + ℓ.val) < bfsI ((k + 1) + 1) :=
                  (bfsEmb_lt_bfsI_iff r (bfsI k + ℓ.val) (k + 1)).mpr
                    (by rw [← bfsI_add_four_pow k]; exact Nat.add_lt_add_left ℓ.isLt (bfsI k))
                have hadd := bfsI_add_four_pow (k + 1)
                have hpos : 0 < 4 ^ (k + 1) := Nat.pow_pos (by decide)
                omega⟩) = (sub r).2 := fun r => by
          have := congrFun (congrArg Prod.snd (e.apply_symm_apply (t0, sub))) r
          exact Prod.mk.inj this
        have hActSub : ∀ (r : Fin 4) (u : Nat), u < bfsI (k + 1) →
            bfsActive (k + 1) true tl.1 (bfsEmb r u) =
              bfsActive k (!(decide (3 ≤ t0.val ∧ r.val = 3))) (sub r).1 u := by
          intro r u hu
          have h1 := bfsActive_bfsEmb k true tl.1 r u hu
          rw [ht0, Bool.true_and] at h1
          rw [h1, (hsub r).1]
        simp only [bfsTreeOK, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨hInt, hLeaf⟩
          have h0 : t0.val < 7 := by
            have := hInt ⟨0, by simp [bfsI]⟩
            simpa [bfsActive, ht0] using this
          refine ⟨h0, fun r => ⟨fun u => ?_, fun ℓ => ?_⟩⟩
          · have h1 := hInt ⟨bfsEmb r u.val, (bfsEmb_lt_bfsI_iff r u.val k).mpr u.isLt⟩
            rw [hActSub r u.val (lt_trans u.isLt (by
              rw [← bfsI_add_four_pow]
              exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))))] at h1
            have htEq : tl.1 ⟨bfsEmb r u.val, (bfsEmb_lt_bfsI_iff r u.val k).mpr u.isLt⟩ =
                (sub r).1 u := congrFun (hsub r).1 u
            rwa [htEq] at h1
          · have hge : bfsI (k + 1) ≤ bfsEmb r (bfsI k + ℓ.val) := by
              by_contra hlt
              have hlt' : bfsEmb r (bfsI k + ℓ.val) < bfsI (k + 1) := lt_of_not_ge hlt
              have := (bfsEmb_lt_bfsI_iff r (bfsI k + ℓ.val) k).mp hlt'; omega
            have hlt : bfsEmb r (bfsI k + ℓ.val) < bfsI ((k + 1) + 1) :=
              (bfsEmb_lt_bfsI_iff r (bfsI k + ℓ.val) (k + 1)).mpr
                (by rw [← bfsI_add_four_pow k]; exact Nat.add_lt_add_left ℓ.isLt (bfsI k))
            have h1 := hLeaf ⟨bfsEmb r (bfsI k + ℓ.val) - bfsI (k + 1), by
              have hadd := bfsI_add_four_pow (k + 1)
              have hpos : 0 < 4 ^ (k + 1) := Nat.pow_pos (by decide)
              omega⟩
            rw [Nat.add_sub_cancel' hge,
              hActSub r (bfsI k + ℓ.val)
                (by rw [← bfsI_add_four_pow k]; exact Nat.add_lt_add_left ℓ.isLt _)] at h1
            have hlEq : tl.2 ⟨bfsEmb r (bfsI k + ℓ.val) - bfsI (k + 1), _⟩ = (sub r).2 ℓ :=
              congrFun (hsub r).2 ℓ
            rwa [hlEq] at h1
        · rintro ⟨h0, hSubOK⟩
          refine ⟨fun v => ?_, fun ℓ => ?_⟩
          · by_cases hv0 : v.val = 0
            · have hvEq : v = ⟨0, by simp [bfsI]⟩ := Fin.ext hv0
              subst hvEq; simpa [bfsActive, ht0] using h0
            · set ru := bfsUnemb v.val
              have hruLt : ru.2 < bfsI k := bfsUnemb_lt_bfsI (by omega) v.isLt
              have hEmbEq : bfsEmb ru.1 ru.2 = v.val := bfsEmb_bfsUnemb v.val (by omega)
              have h1 := (hSubOK ru.1).1 ⟨ru.2, hruLt⟩
              rw [← hActSub ru.1 ru.2
                (lt_trans hruLt (by rw [← bfsI_add_four_pow]; exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide)))),
                hEmbEq] at h1
              have htEq : (sub ru.1).1 ⟨ru.2, hruLt⟩ = tl.1 v := by
                have := congrFun (hsub ru.1).1 ⟨ru.2, hruLt⟩
                rw [← this]
                exact congrArg tl.1 (Fin.ext hEmbEq)
              rwa [htEq] at h1
          · set w := bfsI (k + 1) + ℓ.val
            have hw1 : 1 ≤ w := by dsimp only [w, bfsI]; omega
            have hwLt : w < bfsI ((k + 1) + 1) := by
              rw [← bfsI_add_four_pow (k + 1)]; exact Nat.add_lt_add_left ℓ.isLt _
            set ru := bfsUnemb w
            have hruLt : ru.2 < bfsI (k + 1) := bfsUnemb_lt_bfsI hw1 hwLt
            have hruGe : bfsI k ≤ ru.2 := by
              by_contra hlt
              have hlt' : ru.2 < bfsI k := lt_of_not_ge hlt
              have h1 := (bfsEmb_lt_bfsI_iff ru.1 ru.2 k).mpr hlt'
              rw [bfsEmb_bfsUnemb w hw1] at h1; omega
            have hEmbEq : bfsEmb ru.1 ru.2 = w := bfsEmb_bfsUnemb w hw1
            have hSubIdx : ru.2 - bfsI k < 4 ^ k := by
              have hadd := bfsI_add_four_pow k; omega
            have h1 := (hSubOK ru.1).2 ⟨ru.2 - bfsI k, hSubIdx⟩
            rw [Nat.add_sub_cancel' hruGe, ← hActSub ru.1 ru.2 hruLt, hEmbEq] at h1
            have hlEq : (sub ru.1).2 ⟨ru.2 - bfsI k, hSubIdx⟩ = tl.2 ℓ := by
              have := congrFun (hsub ru.1).2 ⟨ru.2 - bfsI k, hSubIdx⟩
              rw [← this]
              exact congrArg tl.2 (Fin.ext (by dsimp only; rw [Nat.add_sub_cancel' hruGe, hEmbEq]; omega))
            rwa [hlEq] at h1
      have hbij : (Finset.univ.filter fun tl : (Fin (bfsI (k + 1)) → Fin 8) × (Fin (4 ^ (k + 1)) → Fin (2 ^ U)) =>
          bfsTreeOK (k + 1) U leafOK true tl.1 tl.2 = true).card =
          (Finset.univ.filter fun p : Fin 8 × (Fin 4 → (Fin (bfsI k) → Fin 8) × (Fin (4 ^ k) → Fin (2 ^ U))) =>
            p.1.val < 7 ∧ ∀ r : Fin 4,
              bfsTreeOK k U leafOK (!(decide (3 ≤ p.1.val ∧ r.val = 3))) (p.2 r).1 (p.2 r).2 = true).card := by
        refine Finset.card_bij (fun tl _ => e tl) (fun tl htl => ?_)
          (fun _ _ _ _ he => e.injective he) (fun p hp => ⟨e.symm p, ?_, e.apply_symm_apply p⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htl ⊢
          have hback : tl = e.symm (e tl) := (e.symm_apply_apply tl).symm
          rw [hback] at htl
          exact (hSplit (e tl).1 (e tl).2).mp htl
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact (hSplit p.1 p.2).mpr hp
      rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
      set Y := todaIter k (Finset.univ.filter fun u : Fin (2 ^ U) => leafOK u = true).card
      have hRow : ∀ t0 : Fin 8,
          (∑ sub : Fin 4 → (Fin (bfsI k) → Fin 8) × (Fin (4 ^ k) → Fin (2 ^ U)),
            if t0.val < 7 ∧ ∀ r : Fin 4,
              bfsTreeOK k U leafOK (!(decide (3 ≤ t0.val ∧ r.val = 3))) (sub r).1 (sub r).2 = true
            then 1 else 0) =
          if t0.val < 3 then Y ^ 4 else if t0.val < 7 then Y ^ 3 else 0 := by
        intro t0
        by_cases h7 : t0.val < 7
        · simp only [h7, true_and, ← Finset.card_filter]
          have hpi : (Finset.univ.filter fun sub : Fin 4 → (Fin (bfsI k) → Fin 8) × (Fin (4 ^ k) → Fin (2 ^ U)) =>
              ∀ r : Fin 4, bfsTreeOK k U leafOK (!(decide (3 ≤ t0.val ∧ r.val = 3))) (sub r).1 (sub r).2 = true) =
              Fintype.piFinset (fun r : Fin 4 =>
                Finset.univ.filter fun tl : (Fin (bfsI k) → Fin 8) × (Fin (4 ^ k) → Fin (2 ^ U)) =>
                  bfsTreeOK k U leafOK (!(decide (3 ≤ t0.val ∧ r.val = 3))) tl.1 tl.2 = true) := by
            ext sub; simp [Fintype.mem_piFinset]
          rw [hpi, Fintype.card_piFinset, Fin.prod_univ_four]
          by_cases h3 : t0.val < 3
          · have hnot3 : ¬ 3 ≤ t0.val := by omega
            simp only [h3, ↓reduceIte, hnot3, false_and, decide_false, Bool.not_false,
              card_bfsTreeOK_true U leafOK k]
            ring
          · have hge3 : 3 ≤ t0.val := by omega
            simp only [h3, ↓reduceIte, hge3, true_and, Fin.isValue, Fin.val_zero, Fin.val_one,
              Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
              show ¬ (0 = 3) by decide, show ¬ (1 = 3) by decide, show ¬ (2 = 3) by decide,
              decide_false, decide_true, Bool.not_false, Bool.not_true,
              card_bfsTreeOK_true U leafOK k, card_bfsTreeOK_false k U leafOK]
            ring
        · have hnot3 : ¬ t0.val < 3 := by omega
          simp [h7, hnot3]
      simp_rw [hRow]
      rw [Fin.sum_univ_eight]
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
        show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
        show (7 : Fin 8).val = 7 from rfl]
      simp only [show (0 : Nat) < 3 by decide, show (1 : Nat) < 3 by decide,
        show (2 : Nat) < 3 by decide, show ¬ (3 : Nat) < 3 by decide,
        show ¬ (4 : Nat) < 3 by decide, show ¬ (5 : Nat) < 3 by decide,
        show ¬ (6 : Nat) < 3 by decide, show ¬ (7 : Nat) < 3 by decide,
        show (3 : Nat) < 7 by decide, show (4 : Nat) < 7 by decide,
        show (5 : Nat) < 7 by decide, show (6 : Nat) < 7 by decide,
        show ¬ (7 : Nat) < 7 by decide, ↓reduceIte]
      simp only [todaIter, todaPoly]
      ring

/-! ## Section 3: Helper Lemmas for Witness Splitting, `runIterWit`, and MSB Bits -/

private theorem runIterWit_getD (stepFn : Word → Bool) :
    ∀ (k : Nat) (acc : Word),
      (∀ i < acc.length, (runIterWit stepFn k acc).getD i false = acc.getD i false) ∧
      (runIterWit stepFn k acc).length = acc.length + k
  | 0, acc => by simp [runIterWit]
  | k + 1, acc => by
      have ⟨hget, hlen⟩ := runIterWit_getD stepFn k (acc ++ [stepFn acc])
      refine ⟨fun i hi => ?_, ?_⟩
      · simp only [runIterWit]
        rw [hget i (by simp; omega)]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      · simp only [runIterWit, hlen, List.length_append, List.length_singleton]; omega

private theorem runIterWit_eq_ofFn (N : Nat) (f : Nat → Bool) (stepFn : Word → Bool)
    (hstep : ∀ acc : Word, acc.length < N →
      (∀ i < acc.length, acc.getD i false = f i) → stepFn acc = f acc.length) :
    ∀ k ≤ N, runIterWit stepFn k [] = List.ofFn fun i : Fin k => f i.val := by
  have hgen : ∀ k (acc : Word), acc.length + k ≤ N →
      (∀ i < acc.length, acc.getD i false = f i) →
      runIterWit stepFn k acc = List.ofFn fun i : Fin (acc.length + k) => f i.val := by
    intro k
    induction k with
    | zero =>
        intro acc _ hacc
        apply List.ext_getElem
        · simp [runIterWit]
        · intro i hi1 _
          simp only [runIterWit, List.getElem_ofFn]
          have hiAcc : i < acc.length := hi1
          have h1 := hacc i hiAcc
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiAcc, Option.getD_some] at h1
          exact h1
    | succ k ih =>
        intro acc hk hacc
        simp only [runIterWit]
        have hlt : acc.length < N := by omega
        have hs := hstep acc hlt hacc
        rw [hs]
        have hacc' : ∀ i < (acc ++ [f acc.length]).length,
            (acc ++ [f acc.length]).getD i false = f i := by
          intro i hi
          simp only [List.length_append, List.length_singleton] at hi
          by_cases h1 : i < acc.length
          · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h1, ← List.getD_eq_getElem?_getD]
            exact hacc i h1
          · have heq : i = acc.length := by omega
            subst heq
            simp [List.getD_eq_getElem?_getD]
        have hlen' : (acc ++ [f acc.length]).length + k = acc.length + (k + 1) := by simp; omega
        have hrec := ih (acc ++ [f acc.length]) (by omega) hacc'
        rw [hrec]
        apply List.ext_getElem
        · simp only [List.length_ofFn, hlen']
        · intro i _ _; simp only [List.getElem_ofFn]
  intro k hk
  simpa using hgen k [] (by simpa using hk) (fun i hi => by simp at hi)

private theorem bitsOfFin_three_val (b0 b1 b2 : Bool) :
    (if b0 then 1 else 0) + 2 * (if b1 then 1 else 0) + 4 * (if b2 then 1 else 0) < 8 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

private theorem bitsOfFin3_predicates (t : Fin 8) :
    let w := bitsOfFin 3 t
    let b0 := w.getD 0 false
    let b1 := w.getD 1 false
    let b2 := w.getD 2 false
    ((!(b0 && b1 && b2)) = decide (t.val < 7)) ∧
    ((!b0 && !b1 && !b2) = decide (t.val = 0)) ∧
    ((b2 || (b1 && b0)) = decide (3 ≤ t.val)) := by
  fin_cases t <;> decide

private def splitVecEquiv (B : Nat) : ∀ T : Nat, Fin (2 ^ (T * B)) ≃ (Fin T → Fin (2 ^ B))
  | 0 =>
      { toFun := fun _ => Fin.elim0
        invFun := fun _ => ⟨0, by simp⟩
        left_inv := fun w => by
          apply Fin.ext; change 0 = w.val
          have h1 : w.val < 1 := by simpa using w.isLt
          omega
        right_inv := fun f => by funext i; exact Fin.elim0 i }
  | T + 1 =>
      have hMul : (T + 1) * B = B + T * B := by ring
      ((Equiv.cast (congrArg (fun k => Fin (2 ^ k)) hMul)).trans
        ((splitFinEquiv B (T * B)).trans
          (Equiv.prodCongr (Equiv.refl _) (splitVecEquiv B T)))).trans
        { toFun := fun p q => Fin.cases p.1 p.2 q
          invFun := fun f => (f 0, fun q => f q.succ)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun f => by funext q; refine Fin.cases rfl (fun _ => rfl) q }

private theorem bitsOfFin_splitVecEquiv_symm (B : Nat) :
    ∀ (T : Nat) (f : Fin T → Fin (2 ^ B)) (q : Fin T),
      ((bitsOfFin (T * B) ((splitVecEquiv B T).symm f)).drop (q.val * B)).take B =
        bitsOfFin B (f q)
  | 0, _, q => Fin.elim0 q
  | T + 1, f, q => by
      have hMul : (T + 1) * B = B + T * B := by ring
      have hbits : bitsOfFin ((T + 1) * B) ((splitVecEquiv B (T + 1)).symm f) =
          bitsOfFin B (f 0) ++ bitsOfFin (T * B) ((splitVecEquiv B T).symm (fun r => f r.succ)) := by
        dsimp only [splitVecEquiv]
        rw [Equiv.symm_trans_apply, Equiv.symm_trans_apply, Equiv.symm_trans_apply,
          bitsOfFin_equiv_cast_symm hMul, bitsOfFin_splitFinEquiv_symm]
        rfl
      rw [hbits]
      refine Fin.cases ?_ ?_ q
      · simp [List.take_left' (bitsOfFin_length B (f 0))]
      · intro r
        have hidx : r.succ.val * B = B + r.val * B := by simp only [Fin.val_succ]; ring
        rw [hidx, ← List.drop_drop, List.drop_left' (bitsOfFin_length B (f 0))]
        exact bitsOfFin_splitVecEquiv_symm B T (fun s => f s.succ) r

private theorem natOfBitsMSB_replicate_false_append (d : Nat) (w : Word) :
    natOfBitsMSB (List.replicate d false ++ w) = natOfBitsMSB w := by
  rw [natOfBitsMSB_append]
  have hz : natOfBitsMSB (List.replicate d false) = 0 := by
    unfold natOfBitsMSB
    have : (List.replicate d false).reverse = bitsOfFin d ⟨0, Nat.two_pow_pos d⟩ := by
      rw [List.reverse_replicate, bitsOfFin_zero]
    rw [this, natOfBits_bitsOfFin]
  rw [hz, Nat.zero_mul, Nat.zero_add]

private theorem testBit_natOfBitsMSB {w : Word} {j : Nat} (hj : j < w.length) :
    (natOfBitsMSB w).testBit j = w.getD (w.length - 1 - j) false := by
  unfold natOfBitsMSB
  have hjr : j < w.reverse.length := by simpa using hj
  have h1 : (natOfBits w.reverse).testBit j = w.reverse.getD j false := by
    have hlt := natOfBits_lt w.reverse
    have hbf := bitsOfFin_natOfBits w.reverse
    have hget := bitsOfFin_getElem? w.reverse.length ⟨natOfBits w.reverse, hlt⟩ hjr
    rw [hbf] at hget
    rw [List.getD_eq_getElem?_getD, hget, Option.getD_some]
  rw [h1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hjr, List.getElem?_eq_getElem (by omega : w.length - 1 - j < w.length),
    List.getElem_reverse]

private theorem gt_two_pow_iff_bits (E R N : Nat) (hRE : R + 1 < E) (hN : N < 2 ^ E) :
    (2 ^ R < 2 * N) ↔
      if R = 0 then ∃ j < E, N.testBit j = true
      else (∃ j < E, R ≤ j ∧ N.testBit j = true) ∨
           (N.testBit (R - 1) = true ∧ ∃ j < R - 1, N.testBit j = true) := by
  by_cases hR0 : R = 0
  · subst hR0
    simp only [↓reduceIte, pow_zero]
    constructor
    · intro hpos
      by_contra hall
      have hzero : N = 0 := by
        apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit]
        by_cases hj : j < E
        · cases htb : N.testBit j
          · rfl
          · exact False.elim (hall ⟨j, hj, htb⟩)
        · exact Nat.testBit_eq_false_of_lt
            (lt_of_lt_of_le hN (Nat.pow_le_pow_right (by decide) (by omega)))
      omega
    · rintro ⟨j, _, hj⟩
      have hne : N ≠ 0 := by intro h0; subst h0; simp at hj
      omega
  · simp only [hR0, ↓reduceIte]
    have hR1 : 2 ^ R = 2 * 2 ^ (R - 1) := by
      cases R with
      | zero => exact absurd rfl hR0
      | succ R' => rw [pow_succ, Nat.mul_comm]; simp
    have hltIff : 2 ^ R < 2 * N ↔ 2 ^ (R - 1) < N := by rw [hR1]; omega
    rw [hltIff]
    have hge_of_bit : ∀ k, N.testBit k = true → 2 ^ k ≤ N := by
      intro k hk
      by_contra hlt
      have hlt' : N < 2 ^ k := lt_of_not_ge hlt
      have := Nat.testBit_eq_false_of_lt hlt'
      rw [hk] at this; cases this
    constructor
    · intro hgt
      by_cases hhi : ∃ j < E, R ≤ j ∧ N.testBit j = true
      · exact Or.inl hhi
      · right
        have hlt2R : N < 2 ^ R := by
          by_contra hge
          have hge' : 2 ^ R ≤ N := not_lt.mp hge
          have hlogLt : Nat.log 2 N < E := (Nat.log_lt_of_lt_pow (by omega) hN)
          have hlogGe : R ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) hge'
          have htop : N.testBit (Nat.log 2 N) = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq]
            have h1 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
            have h2 : N < 2 * 2 ^ Nat.log 2 N := by
              rw [Nat.mul_comm, ← pow_succ]; exact Nat.lt_pow_succ_log_self (by decide) N
            have hdiv : N / 2 ^ Nat.log 2 N = 1 :=
              Nat.div_eq_of_lt_le (by simpa using h1) (by simpa [Nat.mul_comm] using h2)
            simp [hdiv]
          exact hhi ⟨Nat.log 2 N, hlogLt, hlogGe, htop⟩
        have hbitR1 : N.testBit (R - 1) = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : N / 2 ^ (R - 1) = 1 :=
            Nat.div_eq_of_lt_le (by omega) (by rw [← hR1]; omega)
          simp [hdiv]
        refine ⟨hbitR1, ?_⟩
        by_contra hnoLo
        have hEq : N = 2 ^ (R - 1) := by
          apply Nat.eq_of_testBit_eq; intro j
          rw [Nat.testBit_two_pow]
          by_cases hjeq : j = R - 1
          · subst hjeq; simp [hbitR1]
          · simp only [show ¬ (R - 1 = j) by omega, decide_false]
            by_cases hjlt : j < R - 1
            · cases htb : N.testBit j
              · rfl
              · exact False.elim (hnoLo ⟨j, hjlt, htb⟩)
            · by_cases hjE : j < E
              · cases htb : N.testBit j
                · rfl
                · exact False.elim (hhi ⟨j, hjE, by omega, htb⟩)
              · exact Nat.testBit_eq_false_of_lt
                  (lt_of_lt_of_le hN (Nat.pow_le_pow_right (by decide) (by omega)))
        omega
    · rintro (⟨j, _, hjR, htb⟩ | ⟨hR1b, j, hjLt, htb⟩)
      · have h1 := hge_of_bit j htb
        have h2 : 2 ^ (R - 1) < 2 ^ R :=
          Nat.pow_lt_pow_right (by decide) (by omega)
        have h3 : 2 ^ R ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hjR
        omega
      · have hmodPos : 0 < N % 2 ^ (R - 1) := by
          by_contra h0
          have hm0 : N % 2 ^ (R - 1) = 0 := by omega
          have htb' : (N % 2 ^ (R - 1)).testBit j = N.testBit j := by
            rw [Nat.testBit_mod_two_pow, decide_eq_true hjLt, Bool.true_and]
          rw [hm0, Nat.zero_testBit] at htb'
          rw [htb] at htb'; cases htb'
        have hdivPos : 1 ≤ N / 2 ^ (R - 1) := by
          rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hR1b
          by_contra h0
          have heq0 : N / 2 ^ (R - 1) = 0 :=
            Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (lt_of_not_ge h0))
          rw [heq0] at hR1b; simp at hR1b
        have hdm := Nat.div_add_mod N (2 ^ (R - 1))
        have h1 : 2 ^ (R - 1) ≤ 2 ^ (R - 1) * (N / 2 ^ (R - 1)) :=
          Nat.le_mul_of_pos_right _ hdivPos
        omega

/-! ## Section 4: Toda's Second Theorem (`BP · ⊕P ⊆ P^{PP}`) and Flagship Theorem 3 -/

private def todaEBnd (rB : PolyBound) : PolyBound :=
  (rB.add (PolyBound.const 1)).mul (PolyBound.const 2)

private def todaLBnd (rB : PolyBound) : PolyBound :=
  (todaEBnd rB).mul (todaEBnd rB)

private def todaNBnd (rB : PolyBound) : PolyBound :=
  (todaLBnd rB).mul (PolyBound.const 2)

private def todaUBnd (rB mA : PolyBound) : PolyBound :=
  mA.comp ((PolyBound.mk 2 1).add rB)

private def todaMTot (rB mA : PolyBound) : PolyBound :=
  (rB.add (todaEBnd rB)).add
    (((todaLBnd rB).mul (PolyBound.const 3)).add ((todaLBnd rB).mul (todaUBnd rB mA)))

private def todaStepBit (rB : PolyBound) : WordProg :=
  let rE : NatExpr := .poly rB .inLen
  let eE : NatExpr := .mul (.const 2) (.pow2Log (.add rE (.const 1)))
  let tagOffE : NatExpr := .add rE eE
  let wLenE : NatExpr := .firstFalseWit (.const 0)
  .letNat wLenE
    (.letNat (.sub .witLen (.add (.mul (.const 2) (.var 0)) (.const 1)))
      (.ite (.eq (.var 0) (.const 0))
        (.const true)
        (.letNat (.div (.sub (.var 0) (.const 1)) (.const 4))
          (.conj
            (.witBit (.add (.add (.mul (.const 2) (.var 2)) (.const 1)) (.var 0)))
            (.neg (.conj
              (.disj
                (.witBit (.add (.add (.var 2) (.const 1))
                  (.add tagOffE (.add (.mul (.const 3) (.var 0)) (.const 2)))))
                (.conj
                  (.witBit (.add (.add (.var 2) (.const 1))
                    (.add tagOffE (.add (.mul (.const 3) (.var 0)) (.const 1)))))
                  (.witBit (.add (.add (.var 2) (.const 1))
                    (.add tagOffE (.mul (.const 3) (.var 0)))))))
              (.eq (.mod (.sub (.var 1) (.const 1)) (.const 4)) (.const 3))))))))

private def todaRunPALeaf (rB : PolyBound) (pA : WordProg) (mA : PolyBound) : WordProg :=
  let rE : NatExpr := .poly rB .inLen
  let eE : NatExpr := .mul (.const 2) (.pow2Log (.add rE (.const 1)))
  let lE : NatExpr := .mul eE eE
  let iE : NatExpr := .div (.sub lE (.const 1)) (.const 3)
  let uE : NatExpr := .poly mA (.add (.mul (.const 2) .inLen) (.add (.const 1) rE))
  let leafOffE : NatExpr := .add (.add rE eE) (.mul (.const 3) iE)
  .buildWit (((PolyBound.mk 4 1).add (rB.mul (PolyBound.const 2))).add (todaUBnd rB mA))
    (.add (.mul (.const 2) (.add (.mul (.const 2) .inLen) (.add (.const 1) rE)))
      (.add (.const 1) uE))
    (.letNat (.add (.mul (.const 2) .inLen) (.add (.const 1) rE))
      (.ite (.neg (.le (.var 0) (.var 1)))
        (.const true)
        (.ite (.eq (.var 1) (.var 0))
          (.const false)
          (.ite (.neg (.le (.add (.mul (.const 2) (.var 0)) (.const 1)) (.var 1)))
            (.letNat (.sub (.var 1) (.add (.var 0) (.const 1)))
              (.ite (.neg (.le .inLen (.var 0)))
                (.const true)
                (.ite (.eq (.var 0) .inLen)
                  (.const false)
                  (.ite (.neg (.le (.add (.mul (.const 2) .inLen) (.const 1)) (.var 0)))
                    (.inBit (.sub (.var 0) (.add .inLen (.const 1))))
                    (.witBit (.add (.add (.var 4) (.const 1))
                      (.sub (.var 0) (.add (.mul (.const 2) .inLen) (.const 1)))))))))
            (.witBit (.add (.add (.var 3) (.const 1))
              (.add (.add leafOffE (.mul (.var 2) uE))
                (.sub (.var 1) (.add (.mul (.const 2) (.var 0)) (.const 1))))))))))
    (.swapWords (.subSlice (.const 0) .inLen (.const 0) (.const 0)
      (.withEnv0 (.unpackPairInClean pA))))

private def todaCheckPad (rB mA : PolyBound) : WordProg :=
  let rE : NatExpr := .poly rB .inLen
  let eE : NatExpr := .mul (.const 2) (.pow2Log (.add rE (.const 1)))
  let lE : NatExpr := .mul eE eE
  let iE : NatExpr := .div (.sub lE (.const 1)) (.const 3)
  let uE : NatExpr := .poly mA (.add (.mul (.const 2) .inLen) (.add (.const 1) rE))
  let tagOffE : NatExpr := .add rE eE
  let leafOffE : NatExpr := .add tagOffE (.mul (.const 3) iE)
  let totE : NatExpr := .add leafOffE (.mul lE uE)
  WordProg.allRange (todaMTot rB mA) (.sub (.var 0) totE)
    (.neg (.witBit (.add (.add (.var 1) (.const 1)) (.add totE (.var 0)))))

private def todaCheckD (rB : PolyBound) : WordProg :=
  let rE : NatExpr := .poly rB .inLen
  let eE : NatExpr := .mul (.const 2) (.pow2Log (.add rE (.const 1)))
  WordProg.anyRange (todaEBnd rB) eE
    (.neg (.witBit (.add (.add (.var 1) (.const 1)) (.add rE (.var 0)))))

private def todaCheckInt (rB : PolyBound) : WordProg :=
  let rE : NatExpr := .poly rB .inLen
  let eE : NatExpr := .mul (.const 2) (.pow2Log (.add rE (.const 1)))
  let lE : NatExpr := .mul eE eE
  let iE : NatExpr := .div (.sub lE (.const 1)) (.const 3)
  let tagOffE : NatExpr := .add rE eE
  WordProg.allRange (todaLBnd rB) iE
    (.ite (.witBit (.add (.add (.mul (.const 2) (.var 1)) (.const 1)) (.var 0)))
      (.neg (.conj
        (.witBit (.add (.add (.var 1) (.const 1)) (.add tagOffE (.mul (.const 3) (.var 0)))))
        (.conj
          (.witBit (.add (.add (.var 1) (.const 1))
            (.add tagOffE (.add (.mul (.const 3) (.var 0)) (.const 1)))))
          (.witBit (.add (.add (.var 1) (.const 1))
            (.add tagOffE (.add (.mul (.const 3) (.var 0)) (.const 2))))))))
      (.conj
        (.neg (.witBit (.add (.add (.var 1) (.const 1))
          (.add tagOffE (.mul (.const 3) (.var 0))))))
        (.conj
          (.neg (.witBit (.add (.add (.var 1) (.const 1))
            (.add tagOffE (.add (.mul (.const 3) (.var 0)) (.const 1))))))
          (.neg (.witBit (.add (.add (.var 1) (.const 1))
            (.add tagOffE (.add (.mul (.const 3) (.var 0)) (.const 2)))))))))

private def todaCheckLeaf (rB : PolyBound) (pA : WordProg) (mA : PolyBound) : WordProg :=
  let rE : NatExpr := .poly rB .inLen
  let eE : NatExpr := .mul (.const 2) (.pow2Log (.add rE (.const 1)))
  let lE : NatExpr := .mul eE eE
  let iE : NatExpr := .div (.sub lE (.const 1)) (.const 3)
  let uE : NatExpr := .poly mA (.add (.mul (.const 2) .inLen) (.add (.const 1) rE))
  let tagOffE : NatExpr := .add rE eE
  let leafOffE : NatExpr := .add tagOffE (.mul (.const 3) iE)
  WordProg.allRange (todaLBnd rB) lE
    (.ite (.witBit (.add (.add (.mul (.const 2) (.var 1)) (.const 1)) (.add iE (.var 0))))
      (todaRunPALeaf rB pA mA)
      (WordProg.allRange (todaUBnd rB mA) uE
        (.neg (.witBit (.add (.add (.var 2) (.const 1))
          (.add (.add leafOffE (.mul (.var 1) uE)) (.var 0)))))))

private def todaCheckBody (rB : PolyBound) (pA : WordProg) (mA : PolyBound) : WordProg :=
  .letNat (.firstFalseWit (.const 0))
    (.conj (todaCheckPad rB mA)
      (.conj (todaCheckD rB)
        (.conj (todaCheckInt rB) (todaCheckLeaf rB pA mA))))

private def todaCountProg (rB : PolyBound) (pA : WordProg) (mA : PolyBound) : WordProg :=
  let rE : NatExpr := .poly rB .inLen
  let eE : NatExpr := .mul (.const 2) (.pow2Log (.add rE (.const 1)))
  let lE : NatExpr := .mul eE eE
  let iE : NatExpr := .div (.sub lE (.const 1)) (.const 3)
  .iterWit (todaNBnd rB) (.add iE lE) (todaStepBit rB) (todaCheckBody rB pA mA)

private theorem todaStepBit_iterWit (rB : PolyBound) (x w : Word)
    (tags : Fin (bfsI (Nat.log 2 (rB.eval x.length + 1) + 1)) → Fin 8)
    (hTagOffW : rB.eval x.length + 2 ^ (Nat.log 2 (rB.eval x.length + 1) + 1) +
      3 * bfsI (Nat.log 2 (rB.eval x.length + 1) + 1) ≤ w.length)
    (hGetTag : ∀ (v : Fin (bfsI (Nat.log 2 (rB.eval x.length + 1) + 1))) (b : Nat), b < 3 →
      w.getD (rB.eval x.length + 2 ^ (Nat.log 2 (rB.eval x.length + 1) + 1) + 3 * v.val + b) false =
        (bitsOfFin 3 (tags v)).getD b false) :
    let k := Nat.log 2 (rB.eval x.length + 1) + 1
    let N_nodes := bfsI k + 4 ^ k
    runIterWit (fun a => (todaStepBit rB).eval x (pairWord w a) []) N_nodes [] =
      List.ofFn fun i : Fin N_nodes => bfsActive k true tags i.val := by
  dsimp only
  let n := x.length
  let R := rB.eval n
  let k := Nat.log 2 (R + 1) + 1
  let E := 2 ^ k
  let I_cnt := bfsI k
  let N_nodes := I_cnt + 4 ^ k
  let TagOff := R + E
  let W := w.length
  have hEeq : 2 * 2 ^ Nat.log 2 (R + 1) = E := by dsimp only [E, k]; rw [pow_succ, Nat.mul_comm]
  have hPWw : ∀ (acc : Word) (t : Nat), t < W →
      (pairWord w acc).getD (W + 1 + t) false = w.getD t false := fun acc t ht => by
    rw [getD_pairWord, show w.length = W from rfl]
    have h1 : ¬ W + 1 + t < W := by omega
    have h2 : W + 1 + t ≠ W := by omega
    have h3 : W + 1 + t < 2 * W + 1 := by omega
    simp [h1, h2, h3]
  have hPWa : ∀ (acc : Word) (t : Nat),
      (pairWord w acc).getD (2 * W + 1 + t) false = acc.getD t false := fun acc t => by
    rw [getD_pairWord, show w.length = W from rfl]
    have h1 : ¬ 2 * W + 1 + t < W := by omega
    have h2 : 2 * W + 1 + t ≠ W := by omega
    have h3 : ¬ 2 * W + 1 + t < 2 * W + 1 := by omega
    simp [h1, h2, h3]
  refine runIterWit_eq_ofFn N_nodes (bfsActive k true tags) _ (fun acc hlt hacc => ?_) N_nodes le_rfl
  simp only [todaStepBit, WordProg.eval, NatExpr.eval, List.drop_zero, firstFalseIdx_pairWord,
    List.getD_cons_zero, List.getD_cons_succ, pairWord_length, Nat.add_sub_cancel_left]
  cases hlen : acc.length with
  | zero => simp [bfsActive]
  | succ v' =>
      have hne0 : ¬ v' + 1 = 0 := by omega
      simp only [hne0, decide_false, Bool.false_eq_true, ↓reduceIte, show v' + 1 - 1 = v' from rfl]
      have hpLt : v' / 4 < bfsI k := by
        have hdiv := Nat.div_add_mod v' 4
        have hmod : v' % 4 < 4 := Nat.mod_lt v' (by decide)
        have hN : N_nodes = 4 * bfsI k + 1 := by
          dsimp only [N_nodes, I_cnt]; rw [bfsI_add_four_pow]; rfl
        omega
      have hpW : v' / 4 < acc.length := by omega
      rw [hPWa acc (v' / 4), hacc (v' / 4) hpW, bfsActive]
      simp only [hpLt, ↓reduceDIte]
      congr 1
      have hTagOff : rB.eval x.length + 2 * 2 ^ Nat.log 2 (rB.eval x.length + 1) = TagOff := by
        dsimp only [TagOff]; rw [show rB.eval x.length = R from rfl, hEeq]
      have hW0 : TagOff + 3 * (v' / 4) < W := by
        dsimp only [TagOff, W, R, E, k, n] at hTagOffW hpLt ⊢; omega
      have hW1 : TagOff + (3 * (v' / 4) + 1) < W := by
        dsimp only [TagOff, W, R, E, k, n] at hTagOffW hpLt ⊢; omega
      have hW2 : TagOff + (3 * (v' / 4) + 2) < W := by
        dsimp only [TagOff, W, R, E, k, n] at hTagOffW hpLt ⊢; omega
      rw [hTagOff, hPWw acc _ hW2, hPWw acc _ hW1, hPWw acc _ hW0,
        ← Nat.add_assoc TagOff (3 * (v' / 4)) 2, hGetTag ⟨v' / 4, hpLt⟩ 2 (by decide),
        ← Nat.add_assoc TagOff (3 * (v' / 4)) 1, hGetTag ⟨v' / 4, hpLt⟩ 1 (by decide),
        show TagOff + 3 * (v' / 4) = TagOff + 3 * (v' / 4) + 0 from rfl,
        hGetTag ⟨v' / 4, hpLt⟩ 0 (by decide)]
      have hp3 := (bitsOfFin3_predicates (tags ⟨v' / 4, hpLt⟩)).2.2
      rw [hp3]
      by_cases h1 : 3 ≤ (tags ⟨v' / 4, hpLt⟩).val <;>
        by_cases h2 : v' % 4 = 3 <;> simp [h1, h2]

private theorem todaRunPALeaf_eval (rB : PolyBound) (pA : WordProg) (mA : PolyBound)
    (x w acc rW uW : Word) (ℓ : Nat)
    (hrLen : rW.length = rB.eval x.length)
    (huLen : uW.length = mA.eval (2 * x.length + 1 + rB.eval x.length))
    (hℓLt : ℓ < 4 ^ (Nat.log 2 (rB.eval x.length + 1) + 1))
    (hTotW : rB.eval x.length + 2 ^ (Nat.log 2 (rB.eval x.length + 1) + 1) +
      3 * bfsI (Nat.log 2 (rB.eval x.length + 1) + 1) +
      4 ^ (Nat.log 2 (rB.eval x.length + 1) + 1) * mA.eval (2 * x.length + 1 + rB.eval x.length) ≤
      w.length)
    (hGetR : ∀ j < rB.eval x.length, w.getD j false = rW.getD j false)
    (hGetLeaf : ∀ j < mA.eval (2 * x.length + 1 + rB.eval x.length),
      w.getD (rB.eval x.length + 2 ^ (Nat.log 2 (rB.eval x.length + 1) + 1) +
        3 * bfsI (Nat.log 2 (rB.eval x.length + 1) + 1) +
        ℓ * mA.eval (2 * x.length + 1 + rB.eval x.length) + j) false = uW.getD j false) :
    (todaRunPALeaf rB pA mA).eval x (pairWord w acc) [ℓ, w.length] =
      pA.eval0 (pairWord x rW) uW := by
  set n := x.length
  set R := rB.eval n
  set k := Nat.log 2 (R + 1) + 1
  set E := 2 ^ k
  set L_cnt := 4 ^ k
  set I_cnt := bfsI k
  set U := mA.eval (2 * n + 1 + R)
  set LeafOff := R + E + 3 * I_cnt
  set W := w.length
  have hEeq : 2 * 2 ^ Nat.log 2 (R + 1) = E := by dsimp only [E, k]; rw [pow_succ, Nat.mul_comm]
  have hLeq : E * E = L_cnt := by
    dsimp only [L_cnt, E]; rw [← pow_add, ← Nat.two_mul, pow_mul]; rfl
  have hIeqL : (L_cnt - 1) / 3 = I_cnt := by dsimp only [I_cnt, L_cnt]; rw [bfsI_eq_div_three]
  have hUbndLe : U ≤ (todaUBnd rB mA).eval n := by
    dsimp only [U, todaUBnd]
    have h1 : 2 * n + 1 + R ≤ ((PolyBound.mk 2 1).add rB).eval n := by
      have h2 := PolyBound.eval_add_ge (PolyBound.mk 2 1) rB n
      have h21 : (PolyBound.mk 2 1).eval n = 2 * (n + 1) := by simp [PolyBound.eval]
      omega
    exact le_trans (mA.eval_mono h1) (mA.eval_comp_ge ((PolyBound.mk 2 1).add rB) n)
  have hPWw : ∀ t < W, (pairWord w acc).getD (W + 1 + t) false = w.getD t false := fun t ht => by
    rw [getD_pairWord, show w.length = W from rfl]
    have h1 : ¬ W + 1 + t < W := by omega
    have h2 : W + 1 + t ≠ W := by omega
    have h3 : W + 1 + t < 2 * W + 1 := by omega
    simp [h1, h2, h3]
  set z := pairWord x rW
  have hzLen : z.length = 2 * n + 1 + R := by simp [z, pairWord_length, n, hrLen]
  have hBndPA : 2 * (2 * n + 1 + R) + (1 + U) ≤
      (((PolyBound.mk 4 1).add (rB.mul (PolyBound.const 2))).add (todaUBnd rB mA)).eval
        (n + (pairWord w acc).length) := by
    have h1 := PolyBound.eval_add_ge ((PolyBound.mk 4 1).add (rB.mul (PolyBound.const 2)))
      (todaUBnd rB mA) (n + (pairWord w acc).length)
    have h2 := PolyBound.eval_add_ge (PolyBound.mk 4 1) (rB.mul (PolyBound.const 2))
      (n + (pairWord w acc).length)
    have h41 : (PolyBound.mk 4 1).eval (n + (pairWord w acc).length) =
        4 * (n + (pairWord w acc).length + 1) := by simp [PolyBound.eval]
    have hr2 : (rB.mul (PolyBound.const 2)).eval (n + (pairWord w acc).length) =
        rB.eval (n + (pairWord w acc).length) * 2 := by
      rw [PolyBound.eval_mul_eq, PolyBound.eval_const]
    have hRle : R ≤ rB.eval (n + (pairWord w acc).length) :=
      rB.eval_mono (Nat.le_add_right n _)
    have hUle' : U ≤ (todaUBnd rB mA).eval (n + (pairWord w acc).length) :=
      le_trans hUbndLe ((todaUBnd rB mA).eval_mono (Nat.le_add_right n _))
    omega
  have hLenE : 2 * (2 * n + (1 + R)) + (1 + mA.eval (2 * n + (1 + R))) =
      2 * (2 * n + 1 + R) + (1 + U) := by
    have h1 : 2 * n + (1 + R) = 2 * n + 1 + R := by omega
    rw [h1]
  have hmin : min ((((PolyBound.mk 4 1).add (rB.mul (PolyBound.const 2))).add (todaUBnd rB mA)).eval
      (n + (pairWord w acc).length)) (2 * (2 * n + 1 + R) + (1 + U)) =
      2 * (2 * n + 1 + R) + (1 + U) := Nat.min_eq_right hBndPA
  unfold todaRunPALeaf
  have hBuilt : (List.ofFn fun t : Fin (min
      ((((PolyBound.mk 4 1).add (rB.mul (PolyBound.const 2))).add (todaUBnd rB mA)).eval
        (x.length + (pairWord w acc).length))
      (2 * (2 * x.length + (1 + rB.eval x.length)) +
        (1 + mA.eval (2 * x.length + (1 + rB.eval x.length))))) =>
      (WordProg.letNat (.add (.mul (.const 2) .inLen) (.add (.const 1) (.poly rB .inLen)))
        (.ite (.neg (.le (.var 0) (.var 1)))
          (.const true)
          (.ite (.eq (.var 1) (.var 0))
            (.const false)
            (.ite (.neg (.le (.add (.mul (.const 2) (.var 0)) (.const 1)) (.var 1)))
              (.letNat (.sub (.var 1) (.add (.var 0) (.const 1)))
                (.ite (.neg (.le .inLen (.var 0)))
                  (.const true)
                  (.ite (.eq (.var 0) .inLen)
                    (.const false)
                    (.ite (.neg (.le (.add (.mul (.const 2) .inLen) (.const 1)) (.var 0)))
                      (.inBit (.sub (.var 0) (.add .inLen (.const 1))))
                      (.witBit (.add (.add (.var 4) (.const 1))
                        (.sub (.var 0) (.add (.mul (.const 2) .inLen) (.const 1)))))))))
              (.witBit (.add (.add (.var 3) (.const 1))
                (.add (.add (.add (.add (.poly rB .inLen)
                    (.mul (.const 2) (.pow2Log (.add (.poly rB .inLen) (.const 1)))))
                  (.mul (.const 3) (.div (.sub (.mul
                    (.mul (.const 2) (.pow2Log (.add (.poly rB .inLen) (.const 1))))
                    (.mul (.const 2) (.pow2Log (.add (.poly rB .inLen) (.const 1)))))
                    (.const 1)) (.const 3))))
                  (.mul (.var 2) (.poly mA (.add (.mul (.const 2) .inLen)
                    (.add (.const 1) (.poly rB .inLen))))))
                  (.sub (.var 1) (.add (.mul (.const 2) (.var 0)) (.const 1)))))))))).eval
        x (pairWord w acc) [t.val, ℓ, W]) = pairWord z uW := by
    apply List.ext_getElem
    · rw [List.length_ofFn, show x.length = n from rfl, show rB.eval n = R from rfl, hLenE, hmin,
        pairWord_length, hzLen, huLen]; omega
    · intro t ht1 ht2
      rw [List.getElem_ofFn]
      have hgetP : (pairWord z uW)[t]'ht2 = (pairWord z uW).getD t false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht2]
      rw [hgetP, getD_pairWord, hzLen]
      simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ,
        show x.length = n from rfl, show rB.eval n = R from rfl,
        show 2 * n + (1 + R) = 2 * n + 1 + R by omega, show mA.eval (2 * n + 1 + R) = U from rfl,
        hEeq, hLeq, hIeqL]
      by_cases h1 : t < 2 * n + 1 + R
      · simp [h1, show ¬ 2 * n + 1 + R ≤ t by omega]
      · by_cases h2 : t = 2 * n + 1 + R
        · subst h2; simp
        · by_cases h3 : t < 2 * (2 * n + 1 + R) + 1
          · simp only [h1, h2, h3, show 2 * n + 1 + R ≤ t by omega,
              show ¬ 2 * (2 * n + 1 + R) + 1 ≤ t by omega, decide_true, decide_false,
              Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
            set s := t - (2 * n + 1 + R + 1)
            conv_rhs => rw [show z.getD s false = (pairWord x rW).getD s false from rfl, getD_pairWord]
            by_cases hs1 : s < n
            · simp [show x.length = n from rfl, hs1, show ¬ n ≤ s by omega]
            · by_cases hs2 : s = n
              · simp [show x.length = n from rfl, hs2]
              · by_cases hs3 : s < 2 * n + 1
                · simp only [show x.length = n from rfl, hs1, hs2, hs3,
                    show n ≤ s by omega, show ¬ 2 * n + 1 ≤ s by omega, decide_true,
                    decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
                · simp only [show x.length = n from rfl, hs1, hs2, hs3,
                    show n ≤ s by omega, show 2 * n + 1 ≤ s by omega, decide_true,
                    decide_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  have hsR : s - (2 * n + 1) < R := by omega
                  rw [hPWw (s - (2 * n + 1)) (by omega), hGetR (s - (2 * n + 1)) hsR]
          · simp only [h1, h2, h3, show 2 * n + 1 + R ≤ t by omega,
              show 2 * (2 * n + 1 + R) + 1 ≤ t by omega, decide_true, decide_false,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have huIdx : t - (2 * (2 * n + 1 + R) + 1) < U := by
              rw [List.length_ofFn, show x.length = n from rfl, show rB.eval n = R from rfl,
                hLenE, hmin] at ht1
              omega
            have hℓU : ℓ * U + (t - (2 * (2 * n + 1 + R) + 1)) < L_cnt * U := by
              have : (ℓ + 1) * U ≤ L_cnt * U := Nat.mul_le_mul_right U hℓLt
              have : (ℓ + 1) * U = ℓ * U + U := Nat.succ_mul _ _
              omega
            rw [hPWw (LeafOff + ℓ * U + (t - (2 * (2 * n + 1 + R) + 1))) (by dsimp only [LeafOff] at *; omega),
              hGetLeaf (t - (2 * (2 * n + 1 + R) + 1)) huIdx]
  rw [WordProg.eval, WordProg.eval, WordProg.eval, WordProg.eval]
  dsimp only [NatExpr.eval]
  rw [hBuilt, List.drop_zero, List.drop_zero, List.take_length, List.take_zero]
  exact WordProg.eval_unpackPairInClean pA z uW [] []

private theorem todaCheckPad_iff (rB mA : PolyBound) (x w acc : Word)
    (pad : Fin (2 ^ ((todaMTot rB mA).eval x.length -
      (rB.eval x.length + 2 ^ (Nat.log 2 (rB.eval x.length + 1) + 1) +
        3 * bfsI (Nat.log 2 (rB.eval x.length + 1) + 1) +
        4 ^ (Nat.log 2 (rB.eval x.length + 1) + 1) *
          mA.eval (2 * x.length + 1 + rB.eval x.length)))))
    (hwLen : w.length = (todaMTot rB mA).eval x.length)
    (hTotLeW : rB.eval x.length + 2 ^ (Nat.log 2 (rB.eval x.length + 1) + 1) +
      3 * bfsI (Nat.log 2 (rB.eval x.length + 1) + 1) +
      4 ^ (Nat.log 2 (rB.eval x.length + 1) + 1) *
        mA.eval (2 * x.length + 1 + rB.eval x.length) ≤
      (todaMTot rB mA).eval x.length)
    (hGetPad : ∀ j < (todaMTot rB mA).eval x.length -
      (rB.eval x.length + 2 ^ (Nat.log 2 (rB.eval x.length + 1) + 1) +
        3 * bfsI (Nat.log 2 (rB.eval x.length + 1) + 1) +
        4 ^ (Nat.log 2 (rB.eval x.length + 1) + 1) *
          mA.eval (2 * x.length + 1 + rB.eval x.length)),
      w.getD (rB.eval x.length + 2 ^ (Nat.log 2 (rB.eval x.length + 1) + 1) +
        3 * bfsI (Nat.log 2 (rB.eval x.length + 1) + 1) +
        4 ^ (Nat.log 2 (rB.eval x.length + 1) + 1) *
          mA.eval (2 * x.length + 1 + rB.eval x.length) + j) false =
        (bitsOfFin ((todaMTot rB mA).eval x.length -
          (rB.eval x.length + 2 ^ (Nat.log 2 (rB.eval x.length + 1) + 1) +
            3 * bfsI (Nat.log 2 (rB.eval x.length + 1) + 1) +
            4 ^ (Nat.log 2 (rB.eval x.length + 1) + 1) *
              mA.eval (2 * x.length + 1 + rB.eval x.length))) pad).getD j false) :
    (todaCheckPad rB mA).eval x (pairWord w acc) [(todaMTot rB mA).eval x.length] = true ↔
      pad.val = 0 := by
  let n := x.length
  let R := rB.eval n
  let k := Nat.log 2 (R + 1) + 1
  let E := 2 ^ k
  let L_cnt := 4 ^ k
  let I_cnt := bfsI k
  let U := mA.eval (2 * n + 1 + R)
  let Tot := R + E + 3 * I_cnt + L_cnt * U
  let W := (todaMTot rB mA).eval n
  have hEeq : 2 * 2 ^ Nat.log 2 (R + 1) = E := by dsimp only [E, k]; rw [pow_succ, Nat.mul_comm]
  have hLeq : E * E = L_cnt := by
    dsimp only [L_cnt, E]; rw [← pow_add, ← Nat.two_mul, pow_mul]; rfl
  have hIeqL : (L_cnt - 1) / 3 = I_cnt := by dsimp only [I_cnt, L_cnt]; rw [bfsI_eq_div_three]
  have hwLenW : w.length = W := hwLen
  have hPWw : ∀ t < W, (pairWord w acc).getD (W + 1 + t) false = w.getD t false := fun t ht => by
    rw [getD_pairWord, hwLenW]
    have h1 : ¬ W + 1 + t < W := by omega
    have h2 : W + 1 + t ≠ W := by omega
    have h3 : W + 1 + t < 2 * W + 1 := by omega
    simp [h1, h2, h3]
  have hpadLt : pad.val < 2 ^ (W - Tot) := pad.isLt
  have hTotLeW' : Tot ≤ W := hTotLeW
  unfold todaCheckPad
  rw [WordProg.eval_allRange]
  simp only [NatExpr.eval, List.getD_cons_zero, show x.length = n from rfl,
    show rB.eval n = R from rfl, hEeq, hLeq, hIeqL,
    show 2 * n + (1 + R) = 2 * n + 1 + R by omega, show mA.eval (2 * n + 1 + R) = U from rfl,
    show R + E + 3 * I_cnt + L_cnt * U = Tot from rfl]
  have hBnd : W - Tot ≤ (todaMTot rB mA).eval (n + (pairWord w acc).length) :=
    le_trans (Nat.sub_le W Tot) ((todaMTot rB mA).eval_mono (Nat.le_add_right n _))
  constructor
  · intro hall
    apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit]
    by_cases hj : j < W - Tot
    · have h1 := hall j (lt_of_lt_of_le hj hBnd) hj
      simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ,
        show x.length = n from rfl, show rB.eval n = R from rfl, hEeq, hLeq, hIeqL,
        show 2 * n + (1 + R) = 2 * n + 1 + R by omega, show mA.eval (2 * n + 1 + R) = U from rfl,
        show R + E + 3 * I_cnt + L_cnt * U = Tot from rfl, Bool.not_eq_true'] at h1
      rw [hPWw (Tot + j) (by omega), hGetPad j hj, List.getD_eq_getElem?_getD,
        bitsOfFin_getElem? (W - Tot) pad hj, Option.getD_some] at h1
      exact h1
    · exact Nat.testBit_eq_false_of_lt
        (lt_of_lt_of_le hpadLt (Nat.pow_le_pow_right (by decide) (by omega)))
  · intro hp0 j _ hj
    simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ,
      show x.length = n from rfl, show rB.eval n = R from rfl, hEeq, hLeq, hIeqL,
      show 2 * n + (1 + R) = 2 * n + 1 + R by omega, show mA.eval (2 * n + 1 + R) = U from rfl,
      show R + E + 3 * I_cnt + L_cnt * U = Tot from rfl, Bool.not_eq_true']
    rw [hPWw (Tot + j) (by omega), hGetPad j hj, List.getD_eq_getElem?_getD,
      bitsOfFin_getElem? (W - Tot) pad hj, Option.getD_some, hp0, Nat.zero_testBit]

private theorem todaCheckD_iff (rB : PolyBound) (x w acc : Word)
    (d : Fin (2 ^ (2 ^ (Nat.log 2 (rB.eval x.length + 1) + 1))))
    (hREW : rB.eval x.length + 2 ^ (Nat.log 2 (rB.eval x.length + 1) + 1) ≤ w.length)
    (hGetD : ∀ j < 2 ^ (Nat.log 2 (rB.eval x.length + 1) + 1),
      w.getD (rB.eval x.length + j) false =
        (bitsOfFin (2 ^ (Nat.log 2 (rB.eval x.length + 1) + 1)) d).getD j false) :
    (todaCheckD rB).eval x (pairWord w acc) [w.length] = true ↔
      d.val + 1 ≠ 2 ^ (2 ^ (Nat.log 2 (rB.eval x.length + 1) + 1)) := by
  let n := x.length
  let R := rB.eval n
  let k := Nat.log 2 (R + 1) + 1
  let E := 2 ^ k
  let W := w.length
  change _ ↔ d.val + 1 ≠ 2 ^ E
  have hEeq : 2 * 2 ^ Nat.log 2 (R + 1) = E := by dsimp only [E, k]; rw [pow_succ, Nat.mul_comm]
  have hEle : E ≤ 2 * (R + 1) := by
    rw [← hEeq]; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have hEbndLe : E ≤ (todaEBnd rB).eval n := by
    dsimp only [todaEBnd]; rw [PolyBound.eval_mul_eq, PolyBound.eval_const]
    have h1 := PolyBound.eval_add_ge rB (PolyBound.const 1) n
    rw [PolyBound.eval_const] at h1; omega
  have hPWw : ∀ t < W, (pairWord w acc).getD (W + 1 + t) false = w.getD t false := fun t ht => by
    rw [getD_pairWord, show w.length = W from rfl]
    have h1 : ¬ W + 1 + t < W := by omega
    have h2 : W + 1 + t ≠ W := by omega
    have h3 : W + 1 + t < 2 * W + 1 := by omega
    simp [h1, h2, h3]
  have hdLt : d.val < 2 ^ E := d.isLt
  have hREW' : R + E ≤ W := hREW
  unfold todaCheckD
  rw [WordProg.eval_anyRange]
  simp only [NatExpr.eval, show x.length = n from rfl, show rB.eval n = R from rfl, hEeq]
  have hBnd : E ≤ (todaEBnd rB).eval (n + (pairWord w acc).length) :=
    le_trans hEbndLe ((todaEBnd rB).eval_mono (Nat.le_add_right n _))
  constructor
  · rintro ⟨j, _, hjE, hj⟩
    simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ,
      show x.length = n from rfl, show rB.eval n = R from rfl, Bool.not_eq_true'] at hj
    rw [hPWw (R + j) (by omega), hGetD j hjE, List.getD_eq_getElem?_getD,
      bitsOfFin_getElem? E d hjE, Option.getD_some] at hj
    intro heq
    have hAll1 : d.val = 2 ^ E - 1 := by omega
    have htb : (2 ^ E - 1).testBit j = true := by rw [Nat.testBit_two_pow_sub_one]; simp [hjE]
    rw [hAll1, htb] at hj; cases hj
  · intro hne
    have hlt1 : d.val < 2 ^ E - 1 := by omega
    have hex : ∃ j < E, d.val.testBit j = false := by
      by_contra hall
      have heq : d.val = 2 ^ E - 1 := by
        apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.testBit_two_pow_sub_one]
        by_cases hj : j < E
        · simp only [hj, decide_true]
          cases htb : d.val.testBit j
          · exact False.elim (hall ⟨j, hj, htb⟩)
          · rfl
        · simp only [hj, decide_false]
          exact Nat.testBit_eq_false_of_lt
            (lt_of_lt_of_le hdLt (Nat.pow_le_pow_right (by decide) (by omega)))
      omega
    obtain ⟨j, hjE, htb⟩ := hex
    refine ⟨j, lt_of_lt_of_le hjE hBnd, hjE, ?_⟩
    simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ,
      show x.length = n from rfl, show rB.eval n = R from rfl, Bool.not_eq_true']
    rw [hPWw (R + j) (by omega), hGetD j hjE, List.getD_eq_getElem?_getD,
      bitsOfFin_getElem? E d hjE, Option.getD_some]
    exact htb

private theorem todaCheckInt_iff (rB : PolyBound) (x w acc : Word)
    (tags : Fin (bfsI (Nat.log 2 (rB.eval x.length + 1) + 1)) → Fin 8)
    (hTagW : rB.eval x.length + 2 ^ (Nat.log 2 (rB.eval x.length + 1) + 1) +
      3 * bfsI (Nat.log 2 (rB.eval x.length + 1) + 1) ≤ w.length)
    (hGetTag : ∀ (v : Fin (bfsI (Nat.log 2 (rB.eval x.length + 1) + 1))) (b : Nat), b < 3 →
      w.getD (rB.eval x.length + 2 ^ (Nat.log 2 (rB.eval x.length + 1) + 1) + 3 * v.val + b) false =
        (bitsOfFin 3 (tags v)).getD b false)
    (hAccGet : ∀ v < bfsI (Nat.log 2 (rB.eval x.length + 1) + 1),
      acc.getD v false = bfsActive (Nat.log 2 (rB.eval x.length + 1) + 1) true tags v) :
    (todaCheckInt rB).eval x (pairWord w acc) [w.length] = true ↔
      ∀ v : Fin (bfsI (Nat.log 2 (rB.eval x.length + 1) + 1)),
        if bfsActive (Nat.log 2 (rB.eval x.length + 1) + 1) true tags v.val then
          (tags v).val < 7
        else (tags v).val = 0 := by
  let n := x.length
  let R := rB.eval n
  let k := Nat.log 2 (R + 1) + 1
  let E := 2 ^ k
  let L_cnt := 4 ^ k
  let I_cnt := bfsI k
  let TagOff := R + E
  let W := w.length
  change _ ↔ ∀ v : Fin I_cnt, if bfsActive k true tags v.val then (tags v).val < 7 else (tags v).val = 0
  have hEeq : 2 * 2 ^ Nat.log 2 (R + 1) = E := by dsimp only [E, k]; rw [pow_succ, Nat.mul_comm]
  have hEle : E ≤ 2 * (R + 1) := by
    rw [← hEeq]; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have hLeq : E * E = L_cnt := by
    dsimp only [L_cnt, E]; rw [← pow_add, ← Nat.two_mul, pow_mul]; rfl
  have hIeqL : (L_cnt - 1) / 3 = I_cnt := by dsimp only [I_cnt, L_cnt]; rw [bfsI_eq_div_three]
  have hEbndLe : E ≤ (todaEBnd rB).eval n := by
    dsimp only [todaEBnd]; rw [PolyBound.eval_mul_eq, PolyBound.eval_const]
    have h1 := PolyBound.eval_add_ge rB (PolyBound.const 1) n
    rw [PolyBound.eval_const] at h1; omega
  have hLbndLe : L_cnt ≤ (todaLBnd rB).eval n := by
    dsimp only [todaLBnd]; rw [PolyBound.eval_mul_eq, ← hLeq]
    exact Nat.mul_le_mul hEbndLe hEbndLe
  have hIltL : I_cnt < L_cnt := by have := three_mul_bfsI_add_one k; omega
  have hTagW' : TagOff + 3 * I_cnt ≤ W := hTagW
  have hPWw : ∀ t < W, (pairWord w acc).getD (W + 1 + t) false = w.getD t false := fun t ht => by
    rw [getD_pairWord, show w.length = W from rfl]
    have h1 : ¬ W + 1 + t < W := by omega
    have h2 : W + 1 + t ≠ W := by omega
    have h3 : W + 1 + t < 2 * W + 1 := by omega
    simp [h1, h2, h3]
  have hPWa : ∀ t, (pairWord w acc).getD (2 * W + 1 + t) false = acc.getD t false := fun t => by
    rw [getD_pairWord, show w.length = W from rfl]
    have h1 : ¬ 2 * W + 1 + t < W := by omega
    have h2 : 2 * W + 1 + t ≠ W := by omega
    have h3 : ¬ 2 * W + 1 + t < 2 * W + 1 := by omega
    simp [h1, h2, h3]
  unfold todaCheckInt
  rw [WordProg.eval_allRange]
  simp only [NatExpr.eval, show x.length = n from rfl, show rB.eval n = R from rfl, hEeq, hLeq, hIeqL]
  have hBnd : I_cnt ≤ (todaLBnd rB).eval (n + (pairWord w acc).length) :=
    le_trans (le_of_lt hIltL) (le_trans hLbndLe ((todaLBnd rB).eval_mono (Nat.le_add_right n _)))
  have hNode : ∀ v : Fin I_cnt,
      ((if (pairWord w acc).getD (2 * W + 1 + v.val) false then
          !((pairWord w acc).getD (W + 1 + (TagOff + 3 * v.val)) false &&
            ((pairWord w acc).getD (W + 1 + (TagOff + (3 * v.val + 1))) false &&
             (pairWord w acc).getD (W + 1 + (TagOff + (3 * v.val + 2))) false))
        else
          !(pairWord w acc).getD (W + 1 + (TagOff + 3 * v.val)) false &&
          (!(pairWord w acc).getD (W + 1 + (TagOff + (3 * v.val + 1))) false &&
           !(pairWord w acc).getD (W + 1 + (TagOff + (3 * v.val + 2))) false)) = true) ↔
      (if bfsActive k true tags v.val then (tags v).val < 7 else (tags v).val = 0) := by
    intro v
    have hvLt : v.val < I_cnt := v.isLt
    rw [hPWa v.val, hAccGet v.val hvLt,
      hPWw (TagOff + 3 * v.val) (by omega),
      hPWw (TagOff + (3 * v.val + 1)) (by omega),
      hPWw (TagOff + (3 * v.val + 2)) (by omega),
      show TagOff + 3 * v.val = TagOff + 3 * v.val + 0 from rfl, hGetTag v 0 (by decide),
      ← Nat.add_assoc TagOff (3 * v.val) 1, hGetTag v 1 (by decide),
      ← Nat.add_assoc TagOff (3 * v.val) 2, hGetTag v 2 (by decide)]
    have hp := bitsOfFin3_predicates (tags v)
    cases bfsActive k true tags v.val
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← Bool.and_assoc, hp.2.1, decide_eq_true_eq]
    · simp only [↓reduceIte]
      rw [← Bool.and_assoc, hp.1, decide_eq_true_eq]
  constructor
  · intro hall v
    have h1 := hall v.val (lt_of_lt_of_le v.isLt hBnd) v.isLt
    simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ,
      show x.length = n from rfl, show rB.eval n = R from rfl, hEeq,
      show R + E = TagOff from rfl] at h1
    exact (hNode v).mp h1
  · intro hall v _ hv
    simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ,
      show x.length = n from rfl, show rB.eval n = R from rfl, hEeq,
      show R + E = TagOff from rfl]
    exact (hNode ⟨v, hv⟩).mpr (hall ⟨v, hv⟩)

private theorem todaCheckLeaf_iff (rB : PolyBound) (pA : WordProg) (mA : PolyBound)
    (x w acc : Word)
    (r : Fin (2 ^ rB.eval x.length))
    (tags : Fin (bfsI (Nat.log 2 (rB.eval x.length + 1) + 1)) → Fin 8)
    (leaves : Fin (4 ^ (Nat.log 2 (rB.eval x.length + 1) + 1)) →
      Fin (2 ^ mA.eval (2 * x.length + 1 + rB.eval x.length)))
    (hTotW : rB.eval x.length + 2 ^ (Nat.log 2 (rB.eval x.length + 1) + 1) +
      3 * bfsI (Nat.log 2 (rB.eval x.length + 1) + 1) +
      4 ^ (Nat.log 2 (rB.eval x.length + 1) + 1) *
        mA.eval (2 * x.length + 1 + rB.eval x.length) ≤ w.length)
    (hGetR : ∀ j < rB.eval x.length, w.getD j false = (bitsOfFin (rB.eval x.length) r).getD j false)
    (hGetLeaf : ∀ (ℓ : Fin (4 ^ (Nat.log 2 (rB.eval x.length + 1) + 1))) (j : Nat),
      j < mA.eval (2 * x.length + 1 + rB.eval x.length) →
      w.getD (rB.eval x.length + 2 ^ (Nat.log 2 (rB.eval x.length + 1) + 1) +
        3 * bfsI (Nat.log 2 (rB.eval x.length + 1) + 1) +
        ℓ.val * mA.eval (2 * x.length + 1 + rB.eval x.length) + j) false =
        (bitsOfFin (mA.eval (2 * x.length + 1 + rB.eval x.length)) (leaves ℓ)).getD j false)
    (hAccGet : ∀ ℓ < 4 ^ (Nat.log 2 (rB.eval x.length + 1) + 1),
      acc.getD (bfsI (Nat.log 2 (rB.eval x.length + 1) + 1) + ℓ) false =
        bfsActive (Nat.log 2 (rB.eval x.length + 1) + 1) true tags
          (bfsI (Nat.log 2 (rB.eval x.length + 1) + 1) + ℓ)) :
    (todaCheckLeaf rB pA mA).eval x (pairWord w acc) [w.length] = true ↔
      ∀ ℓ : Fin (4 ^ (Nat.log 2 (rB.eval x.length + 1) + 1)),
        if bfsActive (Nat.log 2 (rB.eval x.length + 1) + 1) true tags
            (bfsI (Nat.log 2 (rB.eval x.length + 1) + 1) + ℓ.val) then
          pA.eval0 (pairWord x (bitsOfFin (rB.eval x.length) r))
            (bitsOfFin (mA.eval (2 * x.length + 1 + rB.eval x.length)) (leaves ℓ)) = true
        else (leaves ℓ).val = 0 := by
  let n := x.length
  let R := rB.eval n
  let k := Nat.log 2 (R + 1) + 1
  let E := 2 ^ k
  let L_cnt := 4 ^ k
  let I_cnt := bfsI k
  let U := mA.eval (2 * n + 1 + R)
  let LeafOff := R + E + 3 * I_cnt
  let W := w.length
  change _ ↔ ∀ ℓ : Fin L_cnt,
    if bfsActive k true tags (I_cnt + ℓ.val) then
      pA.eval0 (pairWord x (bitsOfFin R r)) (bitsOfFin U (leaves ℓ)) = true
    else (leaves ℓ).val = 0
  have hEeq : 2 * 2 ^ Nat.log 2 (R + 1) = E := by dsimp only [E, k]; rw [pow_succ, Nat.mul_comm]
  have hEle : E ≤ 2 * (R + 1) := by
    rw [← hEeq]; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have hLeq : E * E = L_cnt := by
    dsimp only [L_cnt, E]; rw [← pow_add, ← Nat.two_mul, pow_mul]; rfl
  have hIeqL : (L_cnt - 1) / 3 = I_cnt := by dsimp only [I_cnt, L_cnt]; rw [bfsI_eq_div_three]
  have hEbndLe : E ≤ (todaEBnd rB).eval n := by
    dsimp only [todaEBnd]; rw [PolyBound.eval_mul_eq, PolyBound.eval_const]
    have h1 := PolyBound.eval_add_ge rB (PolyBound.const 1) n
    rw [PolyBound.eval_const] at h1; omega
  have hLbndLe : L_cnt ≤ (todaLBnd rB).eval n := by
    dsimp only [todaLBnd]; rw [PolyBound.eval_mul_eq, ← hLeq]
    exact Nat.mul_le_mul hEbndLe hEbndLe
  have hUbndLe : U ≤ (todaUBnd rB mA).eval n := by
    dsimp only [U, todaUBnd]
    have h1 : 2 * n + 1 + R ≤ ((PolyBound.mk 2 1).add rB).eval n := by
      have h2 := PolyBound.eval_add_ge (PolyBound.mk 2 1) rB n
      have h21 : (PolyBound.mk 2 1).eval n = 2 * (n + 1) := by simp [PolyBound.eval]
      omega
    exact le_trans (mA.eval_mono h1) (mA.eval_comp_ge ((PolyBound.mk 2 1).add rB) n)
  have hTotW' : LeafOff + L_cnt * U ≤ W := hTotW
  have hPWw : ∀ t < W, (pairWord w acc).getD (W + 1 + t) false = w.getD t false := fun t ht => by
    rw [getD_pairWord, show w.length = W from rfl]
    have h1 : ¬ W + 1 + t < W := by omega
    have h2 : W + 1 + t ≠ W := by omega
    have h3 : W + 1 + t < 2 * W + 1 := by omega
    simp [h1, h2, h3]
  have hPWa : ∀ t, (pairWord w acc).getD (2 * W + 1 + t) false = acc.getD t false := fun t => by
    rw [getD_pairWord, show w.length = W from rfl]
    have h1 : ¬ 2 * W + 1 + t < W := by omega
    have h2 : 2 * W + 1 + t ≠ W := by omega
    have h3 : ¬ 2 * W + 1 + t < 2 * W + 1 := by omega
    simp [h1, h2, h3]
  unfold todaCheckLeaf
  rw [WordProg.eval_allRange]
  simp only [NatExpr.eval, show x.length = n from rfl, show rB.eval n = R from rfl, hEeq, hLeq]
  have hBndL : L_cnt ≤ (todaLBnd rB).eval (n + (pairWord w acc).length) :=
    le_trans hLbndLe ((todaLBnd rB).eval_mono (Nat.le_add_right n _))
  have hBndU : U ≤ (todaUBnd rB mA).eval (n + (pairWord w acc).length) :=
    le_trans hUbndLe ((todaUBnd rB mA).eval_mono (Nat.le_add_right n _))
  have hLeaf : ∀ ℓ : Fin L_cnt,
      ((if bfsActive k true tags (I_cnt + ℓ.val) then
          (todaRunPALeaf rB pA mA).eval x (pairWord w acc) [ℓ.val, W]
        else
          (WordProg.allRange (todaUBnd rB mA)
            (.poly mA (.add (.mul (.const 2) .inLen) (.add (.const 1) (.poly rB .inLen))))
            (.neg (.witBit (.add (.add (.var 2) (.const 1))
              (.add (.add (.add (.add (.poly rB .inLen)
                (.mul (.const 2) (.pow2Log (.add (.poly rB .inLen) (.const 1)))))
                (.mul (.const 3) (.div (.sub (.mul
                  (.mul (.const 2) (.pow2Log (.add (.poly rB .inLen) (.const 1))))
                  (.mul (.const 2) (.pow2Log (.add (.poly rB .inLen) (.const 1)))))
                  (.const 1)) (.const 3))))
                (.mul (.var 1) (.poly mA (.add (.mul (.const 2) .inLen)
                  (.add (.const 1) (.poly rB .inLen))))))
                (.var 0)))))).eval x (pairWord w acc) [ℓ.val, W]) = true) ↔
      (if bfsActive k true tags (I_cnt + ℓ.val) then
        pA.eval0 (pairWord x (bitsOfFin R r)) (bitsOfFin U (leaves ℓ)) = true
      else (leaves ℓ).val = 0) := by
    intro ℓ
    have hℓLt : ℓ.val < L_cnt := ℓ.isLt
    have hLvLt : (leaves ℓ).val < 2 ^ U := (leaves ℓ).isLt
    cases bfsActive k true tags (I_cnt + ℓ.val)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [WordProg.eval_allRange]
      simp only [NatExpr.eval, show x.length = n from rfl, show rB.eval n = R from rfl,
        show 2 * n + (1 + R) = 2 * n + 1 + R by omega, show mA.eval (2 * n + 1 + R) = U from rfl]
      constructor
      · intro hall
        apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit]
        by_cases hj : j < U
        · have h1 := hall j (lt_of_lt_of_le hj hBndU) hj
          simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ,
            show x.length = n from rfl, show rB.eval n = R from rfl, hEeq, hLeq, hIeqL,
            show 2 * n + (1 + R) = 2 * n + 1 + R by omega,
            show mA.eval (2 * n + 1 + R) = U from rfl,
            show R + E + 3 * I_cnt = LeafOff from rfl, Bool.not_eq_true'] at h1
          have hIdxW : LeafOff + ℓ.val * U + j < W := by
            have : (ℓ.val + 1) * U ≤ L_cnt * U := Nat.mul_le_mul_right U hℓLt
            have : (ℓ.val + 1) * U = ℓ.val * U + U := Nat.succ_mul _ _
            omega
          rw [hPWw (LeafOff + ℓ.val * U + j) hIdxW, hGetLeaf ℓ j hj,
            List.getD_eq_getElem?_getD, bitsOfFin_getElem? U (leaves ℓ) hj,
            Option.getD_some] at h1
          exact h1
        · exact Nat.testBit_eq_false_of_lt
            (lt_of_lt_of_le hLvLt (Nat.pow_le_pow_right (by decide) (by omega)))
      · intro h0 j _ hj
        simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ,
          show x.length = n from rfl, show rB.eval n = R from rfl, hEeq, hLeq, hIeqL,
          show 2 * n + (1 + R) = 2 * n + 1 + R by omega,
          show mA.eval (2 * n + 1 + R) = U from rfl,
          show R + E + 3 * I_cnt = LeafOff from rfl, Bool.not_eq_true']
        have hIdxW : LeafOff + ℓ.val * U + j < W := by
          have : (ℓ.val + 1) * U ≤ L_cnt * U := Nat.mul_le_mul_right U hℓLt
          have : (ℓ.val + 1) * U = ℓ.val * U + U := Nat.succ_mul _ _
          omega
        rw [hPWw (LeafOff + ℓ.val * U + j) hIdxW, hGetLeaf ℓ j hj,
          List.getD_eq_getElem?_getD, bitsOfFin_getElem? U (leaves ℓ) hj,
          Option.getD_some, h0, Nat.zero_testBit]
    · simp only [↓reduceIte]
      rw [todaRunPALeaf_eval rB pA mA x w acc (bitsOfFin R r) (bitsOfFin U (leaves ℓ)) ℓ.val
        (bitsOfFin_length R r) (bitsOfFin_length U (leaves ℓ)) ℓ.isLt hTotW hGetR (hGetLeaf ℓ)]
  constructor
  · intro hall ℓ
    have h1 := hall ℓ.val (lt_of_lt_of_le ℓ.isLt hBndL) ℓ.isLt
    rw [WordProg.eval] at h1
    simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ,
      show x.length = n from rfl, show rB.eval n = R from rfl, hEeq, hLeq, hIeqL] at h1
    rw [hPWa (I_cnt + ℓ.val), hAccGet ℓ.val ℓ.isLt] at h1
    exact (hLeaf ℓ).mp h1
  · intro hall ℓ _ hℓ
    rw [WordProg.eval]
    simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ,
      show x.length = n from rfl, show rB.eval n = R from rfl, hEeq, hLeq, hIeqL]
    rw [hPWa (I_cnt + ℓ), hAccGet ℓ hℓ]
    exact (hLeaf ⟨ℓ, hℓ⟩).mpr (hall ⟨ℓ, hℓ⟩)

private theorem todaCountProg_evalW (rB : PolyBound) (pA : WordProg) (mA : PolyBound) (x w : Word)
    (r : Fin (2 ^ rB.eval x.length))
    (d : Fin (2 ^ (2 ^ (Nat.log 2 (rB.eval x.length + 1) + 1))))
    (tags : Fin (bfsI (Nat.log 2 (rB.eval x.length + 1) + 1)) → Fin 8)
    (leaves : Fin (4 ^ (Nat.log 2 (rB.eval x.length + 1) + 1)) →
      Fin (2 ^ mA.eval (2 * x.length + 1 + rB.eval x.length)))
    (pad : Fin (2 ^ ((todaMTot rB mA).eval x.length -
      (rB.eval x.length + 2 ^ (Nat.log 2 (rB.eval x.length + 1) + 1) +
        3 * bfsI (Nat.log 2 (rB.eval x.length + 1) + 1) +
        4 ^ (Nat.log 2 (rB.eval x.length + 1) + 1) *
          mA.eval (2 * x.length + 1 + rB.eval x.length)))))
    (hwLen : w.length = (todaMTot rB mA).eval x.length)
    (hwEq : w =
      (bitsOfFin (rB.eval x.length) r ++
        (bitsOfFin (2 ^ (Nat.log 2 (rB.eval x.length + 1) + 1)) d ++
          (bitsOfFin (bfsI (Nat.log 2 (rB.eval x.length + 1) + 1) * 3)
              ((splitVecEquiv 3 (bfsI (Nat.log 2 (rB.eval x.length + 1) + 1))).symm tags) ++
           bitsOfFin (4 ^ (Nat.log 2 (rB.eval x.length + 1) + 1) *
              mA.eval (2 * x.length + 1 + rB.eval x.length))
              ((splitVecEquiv (mA.eval (2 * x.length + 1 + rB.eval x.length))
                (4 ^ (Nat.log 2 (rB.eval x.length + 1) + 1))).symm leaves)))) ++
      bitsOfFin ((todaMTot rB mA).eval x.length -
        (rB.eval x.length + 2 ^ (Nat.log 2 (rB.eval x.length + 1) + 1) +
          3 * bfsI (Nat.log 2 (rB.eval x.length + 1) + 1) +
          4 ^ (Nat.log 2 (rB.eval x.length + 1) + 1) *
            mA.eval (2 * x.length + 1 + rB.eval x.length))) pad) :
    let n := x.length
    let R := rB.eval n
    let k := Nat.log 2 (R + 1) + 1
    let E := 2 ^ k
    let U := mA.eval (2 * n + 1 + R)
    (todaCountProg rB pA mA).eval0 x w = true ↔
      (pad.val = 0 ∧ d.val + 1 ≠ 2 ^ E ∧
        bfsTreeOK k U (fun u => pA.eval0 (pairWord x (bitsOfFin R r)) (bitsOfFin U u))
          true tags leaves = true) := by
  dsimp only
  let n := x.length
  let R := rB.eval n
  let k := Nat.log 2 (R + 1) + 1
  let E := 2 ^ k
  let L_cnt := 4 ^ k
  let I_cnt := bfsI k
  let N_nodes := I_cnt + L_cnt
  let U := mA.eval (2 * n + 1 + R)
  let TagOff := R + E
  let LeafOff := TagOff + 3 * I_cnt
  let Tot := LeafOff + L_cnt * U
  let W := (todaMTot rB mA).eval n
  have hEeq : 2 * 2 ^ Nat.log 2 (R + 1) = E := by dsimp only [E, k]; rw [pow_succ, Nat.mul_comm]
  have hEle : E ≤ 2 * (R + 1) := by
    rw [← hEeq]; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have hLeq : E * E = L_cnt := by
    dsimp only [L_cnt, E]; rw [← pow_add, ← Nat.two_mul, pow_mul]; rfl
  have hIeqL : (L_cnt - 1) / 3 = I_cnt := by dsimp only [I_cnt, L_cnt]; rw [bfsI_eq_div_three]
  have hEbndLe : E ≤ (todaEBnd rB).eval n := by
    dsimp only [todaEBnd]
    rw [PolyBound.eval_mul_eq, PolyBound.eval_const]
    have h1 := PolyBound.eval_add_ge rB (PolyBound.const 1) n
    rw [PolyBound.eval_const] at h1; omega
  have hLbndLe : L_cnt ≤ (todaLBnd rB).eval n := by
    dsimp only [todaLBnd]; rw [PolyBound.eval_mul_eq, ← hLeq]
    exact Nat.mul_le_mul hEbndLe hEbndLe
  have hIltL : I_cnt < L_cnt := by have := three_mul_bfsI_add_one k; omega
  have hNbndLe : N_nodes ≤ (todaNBnd rB).eval n := by
    dsimp only [todaNBnd, N_nodes]; rw [PolyBound.eval_mul_eq, PolyBound.eval_const]; omega
  have hUbndLe : U ≤ (todaUBnd rB mA).eval n := by
    dsimp only [U, todaUBnd]
    have h1 : 2 * n + 1 + R ≤ ((PolyBound.mk 2 1).add rB).eval n := by
      have h2 := PolyBound.eval_add_ge (PolyBound.mk 2 1) rB n
      have h21 : (PolyBound.mk 2 1).eval n = 2 * (n + 1) := by simp [PolyBound.eval]
      omega
    exact le_trans (mA.eval_mono h1) (mA.eval_comp_ge ((PolyBound.mk 2 1).add rB) n)
  have hTotLeW : Tot ≤ W := by
    dsimp only [W, todaMTot]
    have h1 := PolyBound.eval_add_ge (rB.add (todaEBnd rB))
      (((todaLBnd rB).mul (PolyBound.const 3)).add ((todaLBnd rB).mul (todaUBnd rB mA))) n
    have h2 := PolyBound.eval_add_ge rB (todaEBnd rB) n
    have h3 := PolyBound.eval_add_ge ((todaLBnd rB).mul (PolyBound.const 3))
      ((todaLBnd rB).mul (todaUBnd rB mA)) n
    have h3a := PolyBound.eval_mul_eq (todaLBnd rB) (PolyBound.const 3) n
    rw [PolyBound.eval_const] at h3a
    have h3b := PolyBound.eval_mul_eq (todaLBnd rB) (todaUBnd rB mA) n
    have h3I : 3 * I_cnt ≤ (todaLBnd rB).eval n * 3 := by omega
    have hLU : L_cnt * U ≤ (todaLBnd rB).eval n * (todaUBnd rB mA).eval n :=
      Nat.mul_le_mul hLbndLe hUbndLe
    dsimp only [Tot, LeafOff, TagOff] at h1 h2 h3 ⊢; omega
  have hEvalW : (todaCountProg rB pA mA).eval0 x w = true ↔
      (pad.val = 0 ∧ d.val + 1 ≠ 2 ^ E ∧
        bfsTreeOK k U (fun u => pA.eval0 (pairWord x (bitsOfFin R r)) (bitsOfFin U u))
          true tags leaves = true) := by
    set tagW := bitsOfFin (I_cnt * 3) ((splitVecEquiv 3 I_cnt).symm tags)
    set leafW := bitsOfFin (L_cnt * U) ((splitVecEquiv U L_cnt).symm leaves)
    have htagLen : tagW.length = I_cnt * 3 := bitsOfFin_length _ _
    have hleafLen : leafW.length = L_cnt * U := bitsOfFin_length _ _
    have hwEq' : w = (bitsOfFin R r ++ (bitsOfFin E d ++ (tagW ++ leafW))) ++
        bitsOfFin (W - Tot) pad := hwEq
    have hwLen' : w.length = W := hwLen
    have hGetR : ∀ j < R, w.getD j false = (bitsOfFin R r).getD j false := fun j hj => by
      rw [hwEq', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp [htagLen, hleafLen]; omega),
        List.getElem?_append_left (by simp [hj])]
    have hGetD : ∀ j < E, w.getD (R + j) false = (bitsOfFin E d).getD j false := fun j hj => by
      rw [hwEq', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp [htagLen, hleafLen]; omega),
        List.getElem?_append_right (by simp), bitsOfFin_length, Nat.add_sub_cancel_left,
        List.getElem?_append_left (by simp [hj])]
    have hGetTag : ∀ (v : Fin I_cnt) (b : Nat), b < 3 →
        w.getD (TagOff + 3 * v.val + b) false = (bitsOfFin 3 (tags v)).getD b false := by
      intro v b hb
      have hv3 : v.val * 3 + b < I_cnt * 3 := by
        have : (v.val + 1) * 3 ≤ I_cnt * 3 := Nat.mul_le_mul_right 3 v.isLt; omega
      have h1 : w.getD (TagOff + 3 * v.val + b) false = tagW.getD (v.val * 3 + b) false := by
        rw [hwEq', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp [TagOff, htagLen, hleafLen]; omega),
          List.getElem?_append_right (by simp [TagOff]; omega), bitsOfFin_length,
          List.getElem?_append_right (by simp [TagOff]; omega), bitsOfFin_length,
          List.getElem?_append_left (by simp [TagOff, htagLen]; omega)]
        congr 2; dsimp only [TagOff]; omega
      rw [h1]
      have hslice := bitsOfFin_splitVecEquiv_symm 3 I_cnt tags v
      rw [← hslice]
      simp only [tagW, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hb, List.getElem?_drop]
    have hGetLeaf : ∀ (ℓ : Fin L_cnt) (j : Nat), j < U →
        w.getD (LeafOff + ℓ.val * U + j) false = (bitsOfFin U (leaves ℓ)).getD j false := by
      intro ℓ j hj
      have hℓU : ℓ.val * U + j < L_cnt * U := by
        have : (ℓ.val + 1) * U ≤ L_cnt * U := Nat.mul_le_mul_right U ℓ.isLt
        have : (ℓ.val + 1) * U = ℓ.val * U + U := Nat.succ_mul _ _
        omega
      have h1 : w.getD (LeafOff + ℓ.val * U + j) false = leafW.getD (ℓ.val * U + j) false := by
        rw [hwEq', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp [LeafOff, TagOff, htagLen, hleafLen]; omega),
          List.getElem?_append_right (by simp [LeafOff, TagOff]; omega), bitsOfFin_length,
          List.getElem?_append_right (by simp [LeafOff, TagOff]; omega), bitsOfFin_length,
          List.getElem?_append_right (by simp [LeafOff, TagOff, htagLen]; omega), htagLen]
        congr 2; dsimp only [LeafOff, TagOff]; omega
      rw [h1]
      have hslice := bitsOfFin_splitVecEquiv_symm U L_cnt leaves ℓ
      rw [← hslice]
      simp only [leafW, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, List.getElem?_drop]
    have hGetPad : ∀ j < W - Tot,
        w.getD (Tot + j) false = (bitsOfFin (W - Tot) pad).getD j false := fun j hj => by
      rw [hwEq', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp [Tot, LeafOff, TagOff, htagLen, hleafLen]; omega)]
      congr 2
      simp only [List.length_append, bitsOfFin_length, htagLen, hleafLen, Tot, LeafOff, TagOff]
      omega
    have hPWw : ∀ (acc : Word) (t : Nat), t < W →
        (pairWord w acc).getD (W + 1 + t) false = w.getD t false := fun acc t ht => by
      rw [getD_pairWord, hwLen']
      have h1 : ¬ W + 1 + t < W := by omega
      have h2 : W + 1 + t ≠ W := by omega
      have h3 : W + 1 + t < 2 * W + 1 := by omega
      simp [h1, h2, h3]
    have hPWa : ∀ (acc : Word) (t : Nat),
        (pairWord w acc).getD (2 * W + 1 + t) false = acc.getD t false := fun acc t => by
      rw [getD_pairWord, hwLen']
      have h1 : ¬ 2 * W + 1 + t < W := by omega
      have h2 : 2 * W + 1 + t ≠ W := by omega
      have h3 : ¬ 2 * W + 1 + t < 2 * W + 1 := by omega
      simp [h1, h2, h3]
    have hNmin : min ((todaNBnd rB).eval (n + W)) N_nodes = N_nodes :=
      Nat.min_eq_right (le_trans hNbndLe ((todaNBnd rB).eval_mono (Nat.le_add_right n W)))
    have hTagOffLeW : R + E + 3 * I_cnt ≤ w.length := by
      rw [hwLen']; dsimp only [Tot, LeafOff, TagOff] at hTotLeW ⊢; omega
    have hAccEq : runIterWit (fun a => (todaStepBit rB).eval x (pairWord w a) []) N_nodes [] =
        List.ofFn fun i : Fin N_nodes => bfsActive k true tags i.val :=
      todaStepBit_iterWit rB x w tags hTagOffLeW hGetTag
    have hStepCnt : (L_cnt - 1) / 3 + L_cnt = N_nodes := by rw [hIeqL]
    unfold WordProg.eval0 todaCountProg
    simp only [WordProg.eval, NatExpr.eval, show x.length = n from rfl, show rB.eval n = R from rfl,
      hEeq, hLeq, hIeqL, hwLen', show I_cnt + L_cnt = N_nodes from rfl, hNmin, hAccEq]
    set acc := List.ofFn fun i : Fin N_nodes => bfsActive k true tags i.val
    have hAccGet : ∀ v < N_nodes, acc.getD v false = bfsActive k true tags v := fun v hv => by
      simp [acc, List.getD_eq_getElem?_getD, hv]
    unfold todaCheckBody
    simp only [WordProg.eval, NatExpr.eval, List.drop_zero, firstFalseIdx_pairWord, hwLen',
      Bool.and_eq_true]
    have hC1 := todaCheckPad_iff rB mA x w acc pad hwLen hTotLeW hGetPad
    have hREW : R + E ≤ w.length := by
      rw [hwLen']; dsimp only [Tot, LeafOff, TagOff] at hTotLeW ⊢; omega
    have hC2 : (todaCheckD rB).eval x (pairWord w acc) [W] = true ↔ d.val + 1 ≠ 2 ^ E := by
      rw [← hwLen']
      exact todaCheckD_iff rB x w acc d hREW hGetD
    have hC3 : (todaCheckInt rB).eval x (pairWord w acc) [W] = true ↔
        ∀ v : Fin I_cnt,
          if bfsActive k true tags v.val then (tags v).val < 7 else (tags v).val = 0 := by
      rw [← hwLen']
      exact todaCheckInt_iff rB x w acc tags hTagOffLeW hGetTag
        (fun v hv => hAccGet v (by have hv' : v < I_cnt := hv; dsimp only [N_nodes]; omega))
    have hC4 : (todaCheckLeaf rB pA mA).eval x (pairWord w acc) [W] = true ↔
        ∀ ℓ : Fin L_cnt,
          if bfsActive k true tags (I_cnt + ℓ.val) then
            pA.eval0 (pairWord x (bitsOfFin R r)) (bitsOfFin U (leaves ℓ)) = true
          else (leaves ℓ).val = 0 := by
      rw [← hwLen']
      exact todaCheckLeaf_iff rB pA mA x w acc r tags leaves
        (by rw [hwLen']; exact hTotLeW) hGetR hGetLeaf
        (fun ℓ hℓ => hAccGet (I_cnt + ℓ) (by
          have hℓ' : ℓ < L_cnt := hℓ; dsimp only [N_nodes]; omega))
    rw [hC1, hC2, hC3, hC4, bfsTreeOK, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact Iff.rfl
  exact hEvalW

private theorem accCount_todaCountProg (rB : PolyBound) (pA : WordProg) (mA : PolyBound) (x : Word) :
    let n := x.length
    let R := rB.eval n
    let k := Nat.log 2 (R + 1) + 1
    accCount (todaCountProg rB pA mA) (todaMTot rB mA) x =
      ∑ r : Fin (2 ^ R), todaModVal k (accCount pA mA (pairWord x (bitsOfFin R r))) := by
  dsimp only
  let n := x.length
  let R := rB.eval n
  let k := Nat.log 2 (R + 1) + 1
  let E := 2 ^ k
  let L_cnt := 4 ^ k
  let I_cnt := bfsI k
  let U := mA.eval (2 * n + 1 + R)
  let TagOff := R + E
  let LeafOff := TagOff + 3 * I_cnt
  let Tot := LeafOff + L_cnt * U
  let W := (todaMTot rB mA).eval n
  have hEeq : 2 * 2 ^ Nat.log 2 (R + 1) = E := by dsimp only [E, k]; rw [pow_succ, Nat.mul_comm]
  have hEle : E ≤ 2 * (R + 1) := by
    rw [← hEeq]; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have hLeq : E * E = L_cnt := by
    dsimp only [L_cnt, E]; rw [← pow_add, ← Nat.two_mul, pow_mul]; rfl
  have hEbndLe : E ≤ (todaEBnd rB).eval n := by
    dsimp only [todaEBnd]
    rw [PolyBound.eval_mul_eq, PolyBound.eval_const]
    have h1 := PolyBound.eval_add_ge rB (PolyBound.const 1) n
    rw [PolyBound.eval_const] at h1; omega
  have hLbndLe : L_cnt ≤ (todaLBnd rB).eval n := by
    dsimp only [todaLBnd]; rw [PolyBound.eval_mul_eq, ← hLeq]
    exact Nat.mul_le_mul hEbndLe hEbndLe
  have hIltL : I_cnt < L_cnt := by have := three_mul_bfsI_add_one k; omega
  have hUbndLe : U ≤ (todaUBnd rB mA).eval n := by
    dsimp only [U, todaUBnd]
    have h1 : 2 * n + 1 + R ≤ ((PolyBound.mk 2 1).add rB).eval n := by
      have h2 := PolyBound.eval_add_ge (PolyBound.mk 2 1) rB n
      have h21 : (PolyBound.mk 2 1).eval n = 2 * (n + 1) := by simp [PolyBound.eval]
      omega
    exact le_trans (mA.eval_mono h1) (mA.eval_comp_ge ((PolyBound.mk 2 1).add rB) n)
  have hTotLeW : Tot ≤ W := by
    dsimp only [W, todaMTot]
    have h1 := PolyBound.eval_add_ge (rB.add (todaEBnd rB))
      (((todaLBnd rB).mul (PolyBound.const 3)).add ((todaLBnd rB).mul (todaUBnd rB mA))) n
    have h2 := PolyBound.eval_add_ge rB (todaEBnd rB) n
    have h3 := PolyBound.eval_add_ge ((todaLBnd rB).mul (PolyBound.const 3))
      ((todaLBnd rB).mul (todaUBnd rB mA)) n
    have h3a := PolyBound.eval_mul_eq (todaLBnd rB) (PolyBound.const 3) n
    rw [PolyBound.eval_const] at h3a
    have h3b := PolyBound.eval_mul_eq (todaLBnd rB) (todaUBnd rB mA) n
    have h3I : 3 * I_cnt ≤ (todaLBnd rB).eval n * 3 := by omega
    have hLU : L_cnt * U ≤ (todaLBnd rB).eval n * (todaUBnd rB mA).eval n :=
      Nat.mul_le_mul hLbndLe hUbndLe
    dsimp only [Tot, LeafOff, TagOff] at h1 h2 h3 ⊢; omega
  have hWsplit : W = (R + (E + (I_cnt * 3 + L_cnt * U))) + (W - Tot) := by
    dsimp only [Tot, LeafOff, TagOff]; omega
  let eW : Fin (2 ^ W) ≃
      (Fin (2 ^ R) × (Fin (2 ^ E) × ((Fin I_cnt → Fin 8) × (Fin L_cnt → Fin (2 ^ U))))) ×
        Fin (2 ^ (W - Tot)) :=
    (Equiv.cast (congrArg (fun m => Fin (2 ^ m)) hWsplit)).trans
      ((splitFinEquiv (R + (E + (I_cnt * 3 + L_cnt * U))) (W - Tot)).trans
        (Equiv.prodCongr
          ((splitFinEquiv R (E + (I_cnt * 3 + L_cnt * U))).trans
            (Equiv.prodCongr (Equiv.refl _)
              ((splitFinEquiv E (I_cnt * 3 + L_cnt * U)).trans
                (Equiv.prodCongr (Equiv.refl _)
                  ((splitFinEquiv (I_cnt * 3) (L_cnt * U)).trans
                    (Equiv.prodCongr (splitVecEquiv 3 I_cnt) (splitVecEquiv U L_cnt)))))))
          (Equiv.refl _)))
  have hBitsW : ∀ (r : Fin (2 ^ R)) (d : Fin (2 ^ E)) (tags : Fin I_cnt → Fin 8)
      (leaves : Fin L_cnt → Fin (2 ^ U)) (pad : Fin (2 ^ (W - Tot))),
      bitsOfFin W (eW.symm ((r, (d, (tags, leaves))), pad)) =
        (bitsOfFin R r ++ (bitsOfFin E d ++
          (bitsOfFin (I_cnt * 3) ((splitVecEquiv 3 I_cnt).symm tags) ++
           bitsOfFin (L_cnt * U) ((splitVecEquiv U L_cnt).symm leaves)))) ++
        bitsOfFin (W - Tot) pad := by
    intro r d tags leaves pad
    dsimp only [eW]
    simp only [Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
      Equiv.refl_symm, Prod.map_apply]
    rw [bitsOfFin_equiv_cast_symm hWsplit, bitsOfFin_splitFinEquiv_symm,
      bitsOfFin_splitFinEquiv_symm, bitsOfFin_splitFinEquiv_symm,
      bitsOfFin_splitFinEquiv_symm]
    rfl
  have hEvalW : ∀ (r : Fin (2 ^ R)) (d : Fin (2 ^ E)) (tags : Fin I_cnt → Fin 8)
      (leaves : Fin L_cnt → Fin (2 ^ U)) (pad : Fin (2 ^ (W - Tot))),
      (todaCountProg rB pA mA).eval0 x (bitsOfFin W (eW.symm ((r, (d, (tags, leaves))), pad))) = true ↔
        (pad.val = 0 ∧ d.val + 1 ≠ 2 ^ E ∧
          bfsTreeOK k U (fun u => pA.eval0 (pairWord x (bitsOfFin R r)) (bitsOfFin U u))
            true tags leaves = true) := fun r d tags leaves pad =>
    todaCountProg_evalW rB pA mA x (bitsOfFin W (eW.symm ((r, (d, (tags, leaves))), pad)))
      r d tags leaves pad (bitsOfFin_length _ _) (hBitsW r d tags leaves pad)
  conv_lhs => unfold accCount
  have hbij : (Finset.univ.filter fun w : Fin (2 ^ W) =>
      (todaCountProg rB pA mA).eval0 x (bitsOfFin W w) = true).card =
      (Finset.univ.filter fun p :
          (Fin (2 ^ R) × (Fin (2 ^ E) × ((Fin I_cnt → Fin 8) × (Fin L_cnt → Fin (2 ^ U))))) ×
          Fin (2 ^ (W - Tot)) =>
        p.2.val = 0 ∧ p.1.2.1.val + 1 ≠ 2 ^ E ∧
        bfsTreeOK k U (fun u => pA.eval0 (pairWord x (bitsOfFin R p.1.1)) (bitsOfFin U u))
          true p.1.2.2.1 p.1.2.2.2 = true).card := by
    refine Finset.card_bij (fun w _ => eW w) (fun w hw => ?_)
      (fun _ _ _ _ he => eW.injective he) (fun p hp => ⟨eW.symm p, ?_, eW.apply_symm_apply p⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      have hback : bitsOfFin W w = bitsOfFin W (eW.symm (eW w)) := by rw [eW.symm_apply_apply]
      rw [hback] at hw
      exact (hEvalW _ _ _ _ _).mp hw
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact (hEvalW _ _ _ _ _).mpr hp
  rw [show (todaMTot rB mA).eval x.length = W from rfl, hbij, Finset.card_filter,
    Fintype.sum_prod_type]
  have hSumPad : ∀ a : Fin (2 ^ R) × (Fin (2 ^ E) × ((Fin I_cnt → Fin 8) × (Fin L_cnt → Fin (2 ^ U)))),
      (∑ pad : Fin (2 ^ (W - Tot)),
        if pad.val = 0 ∧ a.2.1.val + 1 ≠ 2 ^ E ∧
          bfsTreeOK k U (fun u => pA.eval0 (pairWord x (bitsOfFin R a.1)) (bitsOfFin U u))
            true a.2.2.1 a.2.2.2 = true
        then 1 else 0) =
      if a.2.1.val + 1 ≠ 2 ^ E ∧
        bfsTreeOK k U (fun u => pA.eval0 (pairWord x (bitsOfFin R a.1)) (bitsOfFin U u))
          true a.2.2.1 a.2.2.2 = true
      then 1 else 0 := by
    intro a
    by_cases ha : a.2.1.val + 1 ≠ 2 ^ E ∧
        bfsTreeOK k U (fun u => pA.eval0 (pairWord x (bitsOfFin R a.1)) (bitsOfFin U u))
          true a.2.2.1 a.2.2.2 = true
    · simp only [eq_true ha.1, eq_true ha.2, and_true, ↓reduceIte, ← Finset.card_filter]
      have hsing : (Finset.univ.filter fun pad : Fin (2 ^ (W - Tot)) => pad.val = 0) =
          {⟨0, Nat.two_pow_pos _⟩} := by
        ext pad
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      rw [hsing, Finset.card_singleton]
    · simp [ha]
  simp_rw [hSumPad]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type]
  have hSumD : ∀ d : Fin (2 ^ E),
      (∑ tl : (Fin I_cnt → Fin 8) × (Fin L_cnt → Fin (2 ^ U)),
        if d.val + 1 ≠ 2 ^ E ∧
          bfsTreeOK k U (fun u => pA.eval0 (pairWord x (bitsOfFin R r)) (bitsOfFin U u))
            true tl.1 tl.2 = true
        then 1 else 0) =
      if d.val + 1 ≠ 2 ^ E then
        todaIter k (accCount pA mA (pairWord x (bitsOfFin R r)))
      else 0 := by
    intro d
    by_cases hd : d.val + 1 ≠ 2 ^ E
    · simp only [eq_true hd, true_and, ↓reduceIte, ← Finset.card_filter]
      rw [card_bfsTreeOK_true U _ k]
      congr 1
      have hUeq : mA.eval (pairWord x (bitsOfFin R r)).length = U := by
        dsimp only [U, n]; rw [pairWord_length, bitsOfFin_length]
      unfold accCount
      generalize mA.eval (pairWord x (bitsOfFin R r)).length = U' at hUeq ⊢
      subst hUeq; rfl
    · simp [hd]
  simp_rw [hSumD]
  have hDcard : (Finset.univ.filter fun d : Fin (2 ^ E) => d.val + 1 ≠ 2 ^ E).card = 2 ^ E - 1 := by
    have hSum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 ^ E)))) (p := fun d => d.val + 1 = 2 ^ E)
    rw [Finset.card_univ, Fintype.card_fin] at hSum
    have hsing : (Finset.univ.filter fun d : Fin (2 ^ E) => d.val + 1 = 2 ^ E) =
        {⟨2 ^ E - 1, by have := Nat.two_pow_pos E; omega⟩} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      have := d.isLt; omega
    rw [hsing, Finset.card_singleton] at hSum
    change 1 + (Finset.univ.filter fun d : Fin (2 ^ E) => d.val + 1 ≠ 2 ^ E).card = 2 ^ E at hSum
    omega
  have hSumConst : (∑ d : Fin (2 ^ E),
      if d.val + 1 ≠ 2 ^ E then todaIter k (accCount pA mA (pairWord x (bitsOfFin R r))) else 0) =
      (Finset.univ.filter fun d : Fin (2 ^ E) => d.val + 1 ≠ 2 ^ E).card *
        todaIter k (accCount pA mA (pairWord x (bitsOfFin R r))) := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  rw [hSumConst, hDcard, todaModVal]

private def thresholdLang (pC : WordProg) (mTot : PolyBound) : Lang := fun y =>
  let nX := firstFalseIdx y
  let Kx := mTot.eval nX
  if 2 * nX + 1 + (Kx + 1) ≤ y.length then
    let x := (y.drop (nX + 1)).take nX
    let tWord := List.ofFn fun j : Fin (Kx + 1) => y.getD (2 * nX + 1 + j.val) false
    decide (natOfBitsMSB tWord ≤ accCount pC mTot x)
  else false

private theorem thresholdLang_pair (pC : WordProg) (mTot : PolyBound) (x tBits : Word)
    (htLen : tBits.length = mTot.eval x.length + 1) :
    thresholdLang pC mTot (pairWord x tBits) =
      decide (natOfBitsMSB tBits ≤ accCount pC mTot x) := by
  dsimp only [thresholdLang]
  rw [firstFalseIdx_pairWord, pairWord_length, htLen]
  simp only [le_refl, ↓reduceIte]
  have hxEq : ((pairWord x tBits).drop (x.length + 1)).take x.length = x := by
    have h := congrArg Prod.fst (unpairWord_pairWord x tBits)
    simpa [unpairWord, firstFalseIdx_pairWord] using h
  have htEq : (List.ofFn fun j : Fin (mTot.eval x.length + 1) =>
      (pairWord x tBits).getD (2 * x.length + 1 + j.val) false) = tBits := by
    apply List.ext_getElem
    · simp [htLen]
    · intro j hj1 hj2
      rw [List.getElem_ofFn, getD_pairWord]
      have h1 : ¬ 2 * x.length + 1 + j < x.length := by omega
      have h2 : 2 * x.length + 1 + j ≠ x.length := by omega
      have h3 : ¬ 2 * x.length + 1 + j < 2 * x.length + 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hj2, Option.getD_some]
  rw [hxEq, htEq]

private theorem thresholdLang_inPP (pC : WordProg) (mTot : PolyBound) :
    InPP (thresholdLang pC mTot) := by
  let O0 : Lang := fun _ => false
  let nXE : NatExpr := .firstFalseIn (.const 0)
  let kXE : NatExpr := .poly mTot nXE
  let kYE : NatExpr := .poly mTot .inLen
  let wfCond : WordProg :=
    .le (.add (.add (.mul (.const 2) nXE) (.const 1)) (.add kXE (.const 1))) .inLen
  let finTh : WordProg :=
    .conj wfCond
      (.letNat (.firstFalseWit (.const 0))
        (.conj
          (WordProg.allRange mTot (.sub kYE kXE)
            (.neg (.witBit (.add (.add (.var 1) (.const 1)) (.add kXE (.var 0))))))
          (.subSlice (.add nXE (.const 1)) nXE (.add (.var 0) (.const 1)) kXE
            (.withEnv0 pC))))
  let Mth : OracleWordProg :=
    { queryCount := PolyBound.const 0
      queryLen := PolyBound.const 0
      queryInBounds := .const false
      queryBit := .const false
      finalize := finTh }
  let threshBit : WordProg :=
    .ite wfCond
      (.ite (.neg (.le (.sub kYE kXE) (.var 0)))
        (.const false)
        (.inBit (.add (.add (.mul (.const 2) nXE) (.const 1))
          (.sub (.var 0) (.sub kYE kXE)))))
      (.const true)
  have hPPWith0 : InPPWith O0 (thresholdLang pC mTot) := by
    refine inPPWith_of_msb_threshold O0 Mth mTot threshBit (thresholdLang pC mTot) (fun y => ?_)
    set nX := firstFalseIdx y
    set Kx := mTot.eval nX
    set Ky := mTot.eval y.length
    have hEvalMth : ∀ w : Word, w.length = Ky →
        Mth.evalOracle O0 y w =
          (decide (2 * nX + 1 + (Kx + 1) ≤ y.length) &&
            decide (∀ j < Ky - Kx, w.getD (Kx + j) false = false) &&
            pC.eval0 ((y.drop (nX + 1)).take nX) (w.take Kx)) := by
      intro w hwLen
      have hAns : Mth.evalAnswers O0 y w = [] := by
        simp [Mth, OracleWordProg.evalAnswers, OracleWordProg.evalAnswersAux]
      unfold OracleWordProg.evalOracle
      rw [hAns]
      simp only [Mth, finTh, wfCond, WordProg.eval, nXE, kXE, kYE, NatExpr.eval, List.drop_zero,
        List.getD_cons_zero, firstFalseIdx_pairWord, hwLen, Bool.and_assoc,
        show firstFalseIdx y = nX from rfl, show mTot.eval nX = Kx from rfl]
      by_cases hwf : 2 * nX + 1 + (Kx + 1) ≤ y.length
      · simp only [hwf, decide_true, Bool.true_and]
        have hKxy : Kx ≤ Ky := mTot.eval_mono (by omega)
        have hPwW : ∀ t < Ky, (pairWord w []).getD (Ky + 1 + t) false = w.getD t false := by
          intro t ht
          rw [getD_pairWord, hwLen]
          have h1 : ¬ Ky + 1 + t < Ky := by omega
          have h2 : Ky + 1 + t ≠ Ky := by omega
          have h3 : Ky + 1 + t < 2 * Ky + 1 := by omega
          simp [h1, h2, h3]
        have hSubW : ((pairWord w []).drop (Ky + 1)).take Kx = w.take Kx := by
          have h1 : ((pairWord w []).drop (Ky + 1)).take Ky = w := by
            have h := congrArg Prod.fst (unpairWord_pairWord w [])
            simpa [unpairWord, firstFalseIdx_pairWord, hwLen] using h
          conv_rhs => rw [← h1]
          rw [List.take_take, Nat.min_eq_left hKxy]
        rw [hSubW]
        congr 1
        rw [Bool.eq_iff_iff, WordProg.eval_allRange, decide_eq_true_eq]
        simp only [NatExpr.eval, List.drop_zero, show firstFalseIdx y = nX from rfl]
        have hBnd : Ky - Kx ≤ mTot.eval (y.length + (pairWord w []).length) :=
          le_trans (Nat.sub_le Ky Kx) (mTot.eval_mono (Nat.le_add_right y.length _))
        constructor
        · intro hall j hj
          have h1 := hall j (lt_of_lt_of_le hj hBnd) hj
          simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ,
            List.drop_zero, show firstFalseIdx y = nX from rfl, Bool.not_eq_true'] at h1
          rwa [hPwW (Kx + j) (by omega)] at h1
        · intro hall j _ hj
          simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ,
            List.drop_zero, show firstFalseIdx y = nX from rfl, Bool.not_eq_true']
          rw [hPwW (Kx + j) (by omega)]
          exact hall j hj
      · simp [hwf]
    by_cases hwf : 2 * nX + 1 + (Kx + 1) ≤ y.length
    · set x := (y.drop (nX + 1)).take nX
      have hxLen : x.length = nX := by simp only [x, List.length_take, List.length_drop]; omega
      have hKxy : Kx ≤ Ky := mTot.eval_mono (by omega)
      have htWord : (List.ofFn fun j : Fin (Ky + 1) => threshBit.eval y [] [j.val]) =
          List.replicate (Ky - Kx) false ++
            List.ofFn fun j : Fin (Kx + 1) => y.getD (2 * nX + 1 + j.val) false := by
        apply List.ext_getElem
        · simp; omega
        · intro j hj1 _
          rw [List.getElem_ofFn]
          simp only [threshBit, wfCond, WordProg.eval, nXE, kXE, kYE, NatExpr.eval,
            List.drop_zero, List.getD_cons_zero, show firstFalseIdx y = nX from rfl,
            show mTot.eval nX = Kx from rfl, show mTot.eval y.length = Ky from rfl,
            hwf, decide_true, ↓reduceIte]
          by_cases hj : j < Ky - Kx
          · have hnot : ¬ Ky - Kx ≤ j := by omega
            simp only [hnot, decide_false, Bool.not_false, ↓reduceIte]
            rw [List.getElem_append_left (by simp [hj])]
            simp
          · have hge : Ky - Kx ≤ j := by omega
            simp only [hge, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_replicate, List.getElem_ofFn]
      have hAccEq : accCountOracle Mth O0 mTot y = accCount pC mTot x := by
        have hKySplit : Ky = Kx + (Ky - Kx) := by omega
        let eY : Fin (2 ^ Ky) ≃ Fin (2 ^ Kx) × Fin (2 ^ (Ky - Kx)) :=
          (Equiv.cast (congrArg (fun m => Fin (2 ^ m)) hKySplit)).trans
            (splitFinEquiv Kx (Ky - Kx))
        have hBitsY : ∀ (u : Fin (2 ^ Kx)) (v : Fin (2 ^ (Ky - Kx))),
            bitsOfFin Ky (eY.symm (u, v)) = bitsOfFin Kx u ++ bitsOfFin (Ky - Kx) v := by
          intro u v
          dsimp only [eY]
          rw [Equiv.symm_trans_apply, bitsOfFin_equiv_cast_symm hKySplit,
            bitsOfFin_splitFinEquiv_symm]
        have hEvalY : ∀ (u : Fin (2 ^ Kx)) (v : Fin (2 ^ (Ky - Kx))),
            Mth.evalOracle O0 y (bitsOfFin Ky (eY.symm (u, v))) = true ↔
              (v.val = 0 ∧ pC.eval0 x (bitsOfFin Kx u) = true) := by
          intro u v
          rw [hEvalMth _ (bitsOfFin_length Ky _), hBitsY u v]
          simp only [hwf, decide_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
            List.take_left' (bitsOfFin_length Kx u)]
          refine and_congr_left fun _ => ?_
          constructor
          · intro hall
            apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit]
            by_cases hj : j < Ky - Kx
            · have h1 := hall j hj
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
                bitsOfFin_length, Nat.add_sub_cancel_left, bitsOfFin_getElem? (Ky - Kx) v hj,
                Option.getD_some] at h1
              exact h1
            · exact Nat.testBit_eq_false_of_lt
                (lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
          · intro hv0 j hj
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
              bitsOfFin_length, Nat.add_sub_cancel_left, bitsOfFin_getElem? (Ky - Kx) v hj,
              Option.getD_some, hv0, Nat.zero_testBit]
        unfold accCountOracle accCount
        have hbij : (Finset.univ.filter fun w : Fin (2 ^ Ky) =>
            Mth.evalOracle O0 y (bitsOfFin Ky w) = true).card =
            (Finset.univ.filter fun uv : Fin (2 ^ Kx) × Fin (2 ^ (Ky - Kx)) =>
              uv.2.val = 0 ∧ pC.eval0 x (bitsOfFin Kx uv.1) = true).card := by
          refine Finset.card_bij (fun w _ => eY w) (fun w hw => ?_)
            (fun _ _ _ _ he => eY.injective he) (fun p hp => ⟨eY.symm p, ?_, eY.apply_symm_apply p⟩)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
            have hback : bitsOfFin Ky w = bitsOfFin Ky (eY.symm (eY w)) := by rw [eY.symm_apply_apply]
            rw [hback] at hw
            exact (hEvalY (eY w).1 (eY w).2).mp hw
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            exact (hEvalY p.1 p.2).mpr hp
        have hKxEq : mTot.eval x.length = Kx := by rw [hxLen]
        rw [show mTot.eval y.length = Ky from rfl, hbij]
        have hproj : (Finset.univ.filter fun uv : Fin (2 ^ Kx) × Fin (2 ^ (Ky - Kx)) =>
            uv.2.val = 0 ∧ pC.eval0 x (bitsOfFin Kx uv.1) = true).card =
            (Finset.univ.filter fun u : Fin (2 ^ Kx) =>
              pC.eval0 x (bitsOfFin Kx u) = true).card := by
          refine Finset.card_bij (fun p _ => p.1) (fun p hp => ?_) (fun p1 hp1 p2 hp2 h => ?_)
            (fun u hu => ⟨(u, ⟨0, Nat.two_pow_pos _⟩), ?_, rfl⟩)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.2
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
            exact Prod.ext h (Fin.ext (by omega))
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu
        rw [hproj]
        generalize mTot.eval x.length = Kx' at hKxEq ⊢
        subst hKxEq; rfl
      dsimp only
      dsimp only [thresholdLang]
      simp only [show firstFalseIdx y = nX from rfl, show mTot.eval nX = Kx from rfl,
        hwf, ↓reduceIte, decide_eq_true_eq]
      rw [htWord, natOfBitsMSB_replicate_false_append, hAccEq]
      rfl
    · have hAcc0 : accCountOracle Mth O0 mTot y = 0 := by
        conv_lhs => unfold accCountOracle
        have hemp : (Finset.univ.filter fun w : Fin (2 ^ Ky) =>
            Mth.evalOracle O0 y (bitsOfFin Ky w) = true) = ∅ := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rw [hEvalMth _ (bitsOfFin_length Ky _)]
          simp [hwf]
        rw [show mTot.eval y.length = Ky from rfl, hemp, Finset.card_empty]
      have htPos : 0 < natOfBitsMSB (List.ofFn fun j : Fin (Ky + 1) => threshBit.eval y [] [j.val]) := by
        have hallT : (List.ofFn fun j : Fin (Ky + 1) => threshBit.eval y [] [j.val]) =
            List.replicate (Ky + 1) true := by
          apply List.ext_getElem
          · simp
          · intro j _ _
            rw [List.getElem_ofFn, List.getElem_replicate]
            simp only [threshBit, wfCond, WordProg.eval, nXE, kXE, NatExpr.eval,
              List.drop_zero, show firstFalseIdx y = nX from rfl, show mTot.eval nX = Kx from rfl,
              hwf, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [hallT]
        have htb : (natOfBitsMSB (List.replicate (Ky + 1) true)).testBit 0 = true := by
          rw [testBit_natOfBitsMSB (by simp)]
          simp [List.getD_eq_getElem?_getD]
        by_contra h0
        have heq0 : natOfBitsMSB (List.replicate (Ky + 1) true) = 0 := by omega
        rw [heq0, Nat.zero_testBit] at htb; cases htb
      dsimp only
      dsimp only [thresholdLang]
      simp only [show firstFalseIdx y = nX from rfl, show mTot.eval nX = Kx from rfl,
        hwf, ↓reduceIte, Bool.false_eq_true, false_iff, hAcc0]
      omega
  have hO0 : InCHLevel 0 O0 := ⟨.const false, fun _ => rfl⟩
  exact (chLevel_one_iff_pp (thresholdLang pC mTot)).mp ⟨O0, hO0, hPPWith0⟩

/-- **Toda's Second Theorem (`BP · ⊕P ⊆ P^{PP}`):**
Every language in `BP · ⊕P` is decided in deterministic polynomial time with adaptive access to a
single `PP` oracle. -/
theorem bpParityP_subset_pWithPP {L : Lang} (h : BPOp InParityP L) :
    ∃ O : Lang, InPP O ∧ InPWith O L := by
  obtain ⟨A, rB, ⟨pA, mA, hpA⟩, hErr⟩ := h
  let eBnd : PolyBound := todaEBnd rB
  let lBnd : PolyBound := todaLBnd rB
  let uBnd : PolyBound := todaUBnd rB mA
  let mTot : PolyBound := todaMTot rB mA
  let rE : NatExpr := .poly rB .inLen
  let eE : NatExpr := .mul (.const 2) (.pow2Log (.add rE (.const 1)))
  let todaCountProg : WordProg := todaCountProg rB pA mA
  let ThS : Lang := thresholdLang todaCountProg mTot
  have hCountEq := accCount_todaCountProg rB pA mA
  have hThS_pair := thresholdLang_pair todaCountProg mTot
  have hThSPP : InPP ThS := thresholdLang_inPP todaCountProg mTot
  -- Build the adaptive `OracleWordProg` binary search `Mbs` deciding `L` with oracle `ThS`!
  let qCntBnd : PolyBound := (PolyBound.const 1).add mTot
  let qLenBnd : PolyBound := (PolyBound.mk 2 1).add ((PolyBound.const 1).add mTot)
  let kE_bs : NatExpr := .poly mTot .inLen
  let qLenE : NatExpr := .add (.add (.mul (.const 2) .inLen) (.const 1)) (.add kE_bs (.const 1))
  -- Given `(x, pairWord [] ans, [t])`, `ans.length = witLen - 1`, `ans[j] = witBit (1 + j)`:
  let qBitProg : WordProg :=
    .ite (.neg (.le .inLen (.var 0)))
      (.const true)
      (.ite (.eq (.var 0) .inLen)
        (.const false)
        (.ite (.neg (.le (.add (.mul (.const 2) .inLen) (.const 1)) (.var 0)))
          (.inBit (.sub (.var 0) (.add .inLen (.const 1))))
          (.letNat (.sub (.var 0) (.add (.mul (.const 2) .inLen) (.const 1)))
            -- env: var 0 = j (bit of tWord), var 1 = t
            (.letNat (.sub .witLen (.const 1))
              -- env: var 0 = q = ans.length, var 1 = j, var 2 = t
              (.ite (.neg (.le (.var 0) (.var 1)))
                (.witBit (.add (.const 1) (.var 1)))
                (.ite (.eq (.var 1) (.var 0)) (.const true) (.const false)))))))
  -- Finalizer reads `N_odd.testBit j = ans[K - j] = witBit (1 + (K - j))` for `j < E`:
  let finBS : WordProg :=
    .ite (.eq rE (.const 0))
      (WordProg.anyRange eBnd eE
        -- env: var 0 = j
        (.witBit (.add (.const 1) (.sub kE_bs (.var 0)))))
      (.disj
        (WordProg.anyRange eBnd eE
          (.conj (.le rE (.var 0))
            (.witBit (.add (.const 1) (.sub kE_bs (.var 0))))))
        (.conj
          (.witBit (.add (.const 1) (.sub kE_bs (.sub rE (.const 1)))))
          (WordProg.anyRange eBnd (.sub rE (.const 1))
            (.witBit (.add (.const 1) (.sub kE_bs (.var 0)))))))
  let Mbs : OracleWordProg :=
    { queryCount := qCntBnd
      queryLen := qLenBnd
      queryInBounds := .neg (.le qLenE (.var 0))
      queryBit := qBitProg
      finalize := finBS }
  refine ⟨ThS, hThSPP, Mbs, fun x => ?_⟩
  set n := x.length
  set R := rB.eval n
  set k := Nat.log 2 (R + 1) + 1
  set E := 2 ^ k
  set K := mTot.eval n
  set S := accCount todaCountProg mTot x
  have hSlt : S < 2 ^ (K + 1) := by
    have hle : S ≤ 2 ^ K := by
      unfold S accCount
      calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin (2 ^ K))).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ K := by simp
    have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
    rw [pow_succ]; omega
  have hEeq : 2 * 2 ^ Nat.log 2 (R + 1) = E := by dsimp only [E, k]; rw [pow_succ, Nat.mul_comm]
  have hEgt : R + 1 < E := by dsimp only [E, k]; exact Nat.lt_pow_succ_log_self (by decide) (R + 1)
  have hEleK : E ≤ K := by
    have hEbnd : E ≤ eBnd.eval n := by
      dsimp only [eBnd, todaEBnd]; rw [PolyBound.eval_mul_eq, PolyBound.eval_const]
      have h1 := PolyBound.eval_add_ge rB (PolyBound.const 1) n
      rw [PolyBound.eval_const] at h1
      have hEle : E ≤ 2 * (R + 1) := by
        rw [← hEeq]; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
      omega
    have h1 := PolyBound.eval_add_ge (rB.add eBnd)
      ((lBnd.mul (PolyBound.const 3)).add (lBnd.mul uBnd)) n
    have h2 := PolyBound.eval_add_ge rB eBnd n
    change E ≤ (todaMTot rB mA).eval n
    dsimp only [todaMTot]
    dsimp only [eBnd, lBnd, uBnd] at h1 h2 hEbnd
    omega
  have hQge : K + 1 ≤ qCntBnd.eval n := by
    have h1 := PolyBound.eval_add_ge (PolyBound.const 1) mTot n
    rw [PolyBound.eval_const] at h1; dsimp only [qCntBnd, K] at h1 ⊢; omega
  have hQLenGe : 2 * n + 1 + (K + 1) ≤ qLenBnd.eval n := by
    have h1 := PolyBound.eval_add_ge (PolyBound.mk 2 1) ((PolyBound.const 1).add mTot) n
    have h2 := PolyBound.eval_add_ge (PolyBound.const 1) mTot n
    have h21 : (PolyBound.mk 2 1).eval n = 2 * (n + 1) := by simp [PolyBound.eval]
    rw [PolyBound.eval_const] at h2
    dsimp only [qLenBnd, K] at h1 h2 ⊢; omega
  -- Helper: MSB-first top `q` bits of `S` equal `S / 2 ^ (K + 1 - q)`!
  have hPrefVal : ∀ q ≤ K + 1,
      natOfBitsMSB (List.ofFn fun i : Fin q => S.testBit (K - i.val)) = S / 2 ^ (K + 1 - q) := by
    intro q
    induction q with
    | zero =>
        intro _
        simp only [Nat.sub_zero, Nat.div_eq_of_lt hSlt]
        rfl
    | succ q ih =>
        intro hq
        have hsplit : (List.ofFn fun i : Fin (q + 1) => S.testBit (K - i.val)) =
            (List.ofFn fun i : Fin q => S.testBit (K - i.val)) ++ [S.testBit (K - q)] := by
          apply List.ext_getElem
          · simp
          · intro j hj1 _
            rw [List.getElem_ofFn]
            by_cases h1 : j < q
            · rw [List.getElem_append_left (by simp [h1]), List.getElem_ofFn]
            · have heq : j = q := by simp at hj1; omega
              subst heq
              rw [List.getElem_append_right (by simp)]
              simp
        rw [hsplit, natOfBitsMSB_append, ih (by omega)]
        simp only [List.length_singleton, pow_one, natOfBitsMSB, List.reverse_singleton, natOfBits]
        have hdiv : S / 2 ^ (K + 1 - q) = (S / 2 ^ (K - q)) / 2 := by
          have hexp : K + 1 - q = (K - q) + 1 := by omega
          rw [hexp, pow_succ, ← Nat.div_div_eq_div_mul]
        have htb : S.testBit (K - q) = decide ((S / 2 ^ (K - q)) % 2 = 1) := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
        rw [hdiv, htb, show K + 1 - (q + 1) = K - q by omega]
        have hdm := Nat.div_add_mod (S / 2 ^ (K - q)) 2
        rcases Nat.mod_two_eq_zero_or_one (S / 2 ^ (K - q)) with hm | hm <;> simp [hm] <;> omega
  -- Helper: query `q < K + 1` on `ans = pref_q` returns `S.testBit (K - q)`!
  have hQueryBit : ∀ (q : Nat), q < K + 1 →
      let pref := List.ofFn fun i : Fin q => S.testBit (K - i.val)
      ThS (Mbs.queryAt x [] pref) = S.testBit (K - q) := by
    intro q hq
    set pref := List.ofFn fun i : Fin q => S.testBit (K - i.val)
    set tWord := pref ++ [true] ++ List.replicate (K - q) false
    have htLen : tWord.length = K + 1 := by simp [tWord, pref]; omega
    have hQueryEq : Mbs.queryAt x [] pref = pairWord x tWord := by
      unfold OracleWordProg.queryAt
      have hqlen : ((List.range (qLenBnd.eval n)).takeWhile
          fun j => Mbs.queryInBounds.eval x (pairWord [] pref) [j]).length =
          2 * n + 1 + (K + 1) := by
        have hpred : (fun j => Mbs.queryInBounds.eval x (pairWord [] pref) [j]) =
            (fun j => decide (j < 2 * n + 1 + (K + 1))) := by
          funext j
          simp only [Mbs, qLenE, kE_bs, WordProg.eval, NatExpr.eval, List.getD_cons_zero,
            show x.length = n from rfl, show mTot.eval n = K from rfl]
          by_cases hj : j < 2 * n + 1 + (K + 1) <;>
            simp [hj, show (2 * n + 1 + (K + 1) ≤ j) ↔ ¬ j < 2 * n + 1 + (K + 1) by omega]
        rw [hpred, takeWhile_lt_range_length, Nat.min_eq_right hQLenGe]
      apply List.ext_getElem
      · rw [List.length_ofFn, hqlen, pairWord_length, htLen]
      · intro t ht1 ht2
        rw [List.getElem_ofFn]
        have hgetP : (pairWord x tWord)[t]'ht2 = (pairWord x tWord).getD t false := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht2]
        rw [hgetP, getD_pairWord]
        have hpwLen : (pairWord [] pref).length = 1 + q := by simp [pairWord_length, pref]
        simp only [Mbs, qBitProg, WordProg.eval, NatExpr.eval, List.getD_cons_zero,
          List.getD_cons_succ, hpwLen, show 1 + q - 1 = q by omega, show x.length = n from rfl]
        by_cases h1 : t < n
        · simp [h1, show ¬ n ≤ t by omega]
        · by_cases h2 : t = n
          · subst h2; simp
          · by_cases h3 : t < 2 * n + 1
            · simp [h1, h2, h3, show n ≤ t by omega, show ¬ 2 * n + 1 ≤ t by omega]
            · simp only [h1, h2, h3, show n ≤ t by omega, show 2 * n + 1 ≤ t by omega,
                decide_true, decide_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              set j := t - (2 * n + 1)
              have hjLt : j < K + 1 := by rw [List.length_ofFn, hqlen] at ht1; omega
              by_cases hj1 : j < q
              · have hnot : ¬ q ≤ j := by omega
                simp only [hnot, decide_false, Bool.not_false, ↓reduceIte]
                have hpwGet : (pairWord [] pref).getD (1 + j) false = pref.getD j false := by
                  rw [getD_pairWord]; simp
                have hprefLen : pref.length = q := List.length_ofFn
                rw [hpwGet]
                simp only [tWord, List.append_assoc, List.getD_eq_getElem?_getD]
                rw [List.getElem?_append_left (by rw [hprefLen]; exact hj1)]
              · by_cases hj2 : j = q
                · have hprefLen : pref.length = q := List.length_ofFn
                  simp only [hj2, le_refl, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  simp only [tWord, List.append_assoc, List.cons_append, List.nil_append,
                    List.getD_eq_getElem?_getD]
                  rw [List.getElem?_append_right (by rw [hprefLen]), hprefLen, Nat.sub_self,
                    List.getElem?_cons_zero, Option.getD_some]
                · have hge : q ≤ j := by omega
                  simp only [hge, decide_true, Bool.not_true, Bool.false_eq_true, hj2,
                    decide_false, ↓reduceIte]
                  have hprefLen : pref.length = q := List.length_ofFn
                  simp only [tWord, List.append_assoc, List.cons_append, List.nil_append,
                    List.getD_eq_getElem?_getD]
                  rw [List.getElem?_append_right (by rw [hprefLen]; exact hge), hprefLen]
                  have hpos : j - q = (j - q - 1) + 1 := by omega
                  rw [hpos, List.getElem?_cons_succ, List.getElem?_replicate]
                  simp [show j - q - 1 < K - q by omega]
    dsimp only
    rw [hQueryEq]
    dsimp only [ThS]
    rw [hThS_pair x tWord htLen]
    have htVal : natOfBitsMSB tWord = (S / 2 ^ (K + 1 - q) * 2 + 1) * 2 ^ (K - q) := by
      simp only [tWord]
      rw [natOfBitsMSB_append, natOfBitsMSB_append]
      have hz : natOfBitsMSB (List.replicate (K - q) false) = 0 := by
        unfold natOfBitsMSB
        have : (List.replicate (K - q) false).reverse = bitsOfFin (K - q) ⟨0, Nat.two_pow_pos _⟩ := by
          rw [List.reverse_replicate, bitsOfFin_zero]
        rw [this, natOfBits_bitsOfFin]
      rw [hz, List.length_replicate, Nat.add_zero, List.length_singleton, pow_one, hPrefVal q (by omega)]
      simp [natOfBitsMSB, natOfBits]
    rw [htVal, Bool.eq_iff_iff, decide_eq_true_eq]
    have hdiv : S / 2 ^ (K + 1 - q) = (S / 2 ^ (K - q)) / 2 := by
      have hexp : K + 1 - q = (K - q) + 1 := by omega
      rw [hexp, pow_succ, ← Nat.div_div_eq_div_mul]
    rw [hdiv, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    change (S / 2 ^ (K - q) / 2 * 2 + 1) * 2 ^ (K - q) ≤ S ↔ _
    have hdm1 : (S / 2 ^ (K - q)) * 2 ^ (K - q) + S % 2 ^ (K - q) = S := by
      have := Nat.div_add_mod S (2 ^ (K - q))
      linarith [Nat.mul_comm (2 ^ (K - q)) (S / 2 ^ (K - q))]
    have hmodLt : S % 2 ^ (K - q) < 2 ^ (K - q) := Nat.mod_lt S (Nat.two_pow_pos _)
    have hdm2 := Nat.div_add_mod (S / 2 ^ (K - q)) 2
    rcases Nat.mod_two_eq_zero_or_one (S / 2 ^ (K - q)) with hm | hm
    · constructor
      · intro hle
        have : ((S / 2 ^ (K - q)) / 2 * 2 + 1) * 2 ^ (K - q) =
            (S / 2 ^ (K - q)) * 2 ^ (K - q) + 2 ^ (K - q) := by
          have : (S / 2 ^ (K - q)) / 2 * 2 = S / 2 ^ (K - q) := by omega
          rw [this]; ring
        rw [this] at hle
        linarith
      · intro h1; omega
    · constructor
      · intro _; exact hm
      · intro _
        have hEq : ((S / 2 ^ (K - q)) / 2 * 2 + 1) * 2 ^ (K - q) =
            (S / 2 ^ (K - q)) * 2 ^ (K - q) := by
          have : (S / 2 ^ (K - q)) / 2 * 2 + 1 = S / 2 ^ (K - q) := by omega
          rw [this]
        rw [hEq]
        calc (S / 2 ^ (K - q)) * 2 ^ (K - q)
            ≤ (S / 2 ^ (K - q)) * 2 ^ (K - q) + S % 2 ^ (K - q) := Nat.le_add_right _ _
          _ = S := hdm1
  -- Run `Mbs.evalAnswersAux` for `K + 1` steps, then note the remaining steps preserve the prefix:
  have hAnsAux_append : ∀ (m : Nat) (ans : Word),
      (Mbs.evalAnswersAux ThS x [] m ans).take ans.length = ans := by
    intro m
    induction m with
    | zero => intro ans; simp [OracleWordProg.evalAnswersAux]
    | succ m ih =>
        intro ans
        simp only [OracleWordProg.evalAnswersAux]
        have h1 := ih (ans ++ [ThS (Mbs.queryAt x [] ans)])
        have h2 := congrArg (List.take ans.length) h1
        rw [List.take_take, Nat.min_eq_left (by simp)] at h2
        rw [h2, List.take_left]
  have hAnsAux_add : ∀ (a b : Nat) (ans : Word),
      Mbs.evalAnswersAux ThS x [] (a + b) ans =
        Mbs.evalAnswersAux ThS x [] b (Mbs.evalAnswersAux ThS x [] a ans) := by
    intro a
    induction a with
    | zero => intro b ans; simp [OracleWordProg.evalAnswersAux]
    | succ a ih =>
        intro b ans
        rw [Nat.succ_add]
        simp only [OracleWordProg.evalAnswersAux]
        exact ih b _
  have hPrefSteps : ∀ q ≤ K + 1,
      Mbs.evalAnswersAux ThS x [] q [] = List.ofFn fun i : Fin q => S.testBit (K - i.val) := by
    intro q
    induction q with
    | zero => intro _; simp [OracleWordProg.evalAnswersAux]
    | succ q ih =>
        intro hq
        rw [show q + 1 = q + 1 from rfl, hAnsAux_add q 1 [], ih (by omega)]
        simp only [OracleWordProg.evalAnswersAux, hQueryBit q (by omega)]
        apply List.ext_getElem
        · simp
        · intro j hj1 _
          rw [List.getElem_ofFn]
          by_cases h1 : j < q
          · rw [List.getElem_append_left (by simp [h1]), List.getElem_ofFn]
          · have heq : j = q := by simp at hj1; omega
            subst heq
            rw [List.getElem_append_right (by simp)]
            simp
  have hAnsPref : (Mbs.evalAnswers ThS x []).take (K + 1) =
      List.ofFn fun i : Fin (K + 1) => S.testBit (K - i.val) := by
    unfold OracleWordProg.evalAnswers
    have hsplit : Mbs.queryCount.eval n = (K + 1) + (Mbs.queryCount.eval n - (K + 1)) := by
      dsimp only [Mbs]; omega
    rw [show x.length = n from rfl, hsplit, hAnsAux_add, hPrefSteps (K + 1) le_rfl]
    have h1 := hAnsAux_append (Mbs.queryCount.eval n - (K + 1))
      (List.ofFn fun i : Fin (K + 1) => S.testBit (K - i.val))
    simpa using h1
  have hAnsGet : ∀ j < E, (Mbs.evalAnswers ThS x []).getD (K - j) false = S.testBit j := by
    intro j hj
    have hlt : K - j < K + 1 := by omega
    have h1 := congrArg (fun l => l.getD (K - j) false) hAnsPref
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt,
      List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some] at h1
    rw [List.getD_eq_getElem?_getD, h1, show K - (K - j) = j by omega]
  -- Connect `S % 2 ^ E` to `N_odd := #{r : Fin (2^R) | A (pairWord x r) = true}`!
  set N_odd := (Finset.univ.filter fun r : Fin (2 ^ R) =>
    A (pairWord x (bitsOfFin R r)) = true).card
  have hN_le : N_odd ≤ 2 ^ R := by
    calc N_odd ≤ (Finset.univ : Finset (Fin (2 ^ R))).card := Finset.card_filter_le _ _
      _ = 2 ^ R := by simp
  have hN_lt : N_odd < 2 ^ E := lt_of_le_of_lt hN_le (Nat.pow_lt_pow_right (by decide) (by omega))
  have hSmod : S % 2 ^ E = N_odd := by
    have hC := hCountEq x
    dsimp only at hC
    rw [show S = accCount todaCountProg mTot x from rfl, hC, Finset.sum_nat_mod]
    have hEach : ∀ r : Fin (2 ^ R),
        todaModVal k (accCount pA mA (pairWord x (bitsOfFin R r))) % 2 ^ E =
          if A (pairWord x (bitsOfFin R r)) = true then 1 else 0 := by
      intro r
      rw [show E = 2 ^ k from rfl, todaModVal_mod_eq k _]
      have hiff := hpA (pairWord x (bitsOfFin R r))
      cases hAr : A (pairWord x (bitsOfFin R r))
      · simp only [hAr, Bool.false_eq_true, false_iff, ↓reduceIte] at hiff ⊢; omega
      · simp only [hAr, true_iff, ↓reduceIte] at hiff ⊢; exact hiff
    rw [Finset.sum_congr rfl fun r _ => hEach r, ← Finset.card_filter]
    exact Nat.mod_eq_of_lt hN_lt
  have hBitN : ∀ j < E, (Mbs.evalAnswers ThS x []).getD (K - j) false = N_odd.testBit j := by
    intro j hj
    rw [hAnsGet j hj, ← hSmod, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
  -- Connect `L x = true` to `2 ^ R < 2 * N_odd` via `BPOp` error bound `hErr x`:
  have hLiff : L x = true ↔ 2 ^ R < 2 * N_odd := by
    have he : 3 * 2 ^ R ≤ 4 * (Finset.univ.filter fun r : Fin (2 ^ R) =>
        A (pairWord x (bitsOfFin R r)) = L x).card := hErr x
    have hpos : 0 < 2 ^ R := Nat.two_pow_pos R
    cases hLx : L x
    · simp only [hLx, Bool.false_eq_true, false_iff] at he ⊢
      have hSum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 ^ R))))
        (p := fun r => A (pairWord x (bitsOfFin R r)) = true)
      rw [Finset.card_univ, Fintype.card_fin] at hSum
      have hF : (Finset.univ.filter fun r : Fin (2 ^ R) =>
          A (pairWord x (bitsOfFin R r)) = false) =
          (Finset.univ.filter fun r : Fin (2 ^ R) =>
            ¬ A (pairWord x (bitsOfFin R r)) = true) := by
        ext r; simp
      rw [hF] at he
      omega
    · simp only [hLx, true_iff] at he ⊢
      omega
  -- Verify `Mbs.evalOracle ThS x [] = L x` using `gt_two_pow_iff_bits`:
  rw [Bool.eq_iff_iff, hLiff, gt_two_pow_iff_bits E R N_odd hEgt hN_lt]
  unfold OracleWordProg.evalOracle
  set ans := Mbs.evalAnswers ThS x []
  have hPW : ∀ t, (pairWord [] ans).getD (1 + t) false = ans.getD t false := fun t => by
    rw [getD_pairWord]; simp
  have hEbnd : E ≤ eBnd.eval (n + (pairWord [] ans).length) := by
    have h1 : E ≤ eBnd.eval n := by
      dsimp only [eBnd, todaEBnd]; rw [PolyBound.eval_mul_eq, PolyBound.eval_const]
      have h2 := PolyBound.eval_add_ge rB (PolyBound.const 1) n
      rw [PolyBound.eval_const] at h2
      have hEle : E ≤ 2 * (R + 1) := by
        rw [← hEeq]; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
      omega
    exact le_trans h1 (eBnd.eval_mono (Nat.le_add_right n _))
  simp only [Mbs, finBS, WordProg.eval, rE, eE, kE_bs, NatExpr.eval, show x.length = n from rfl,
    show rB.eval n = R from rfl]
  by_cases hR0 : R = 0
  · simp only [hR0, decide_true, ↓reduceIte]
    rw [WordProg.eval_anyRange]
    simp only [NatExpr.eval, show x.length = n from rfl, show rB.eval n = 0 from hR0]
    rw [show 2 * 2 ^ Nat.log 2 (0 + 1) = E by rw [← hR0, hEeq]]
    constructor
    · rintro ⟨j, _, hjE, hj⟩
      simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero,
        show x.length = n from rfl, show mTot.eval n = K from rfl] at hj
      rw [hPW (K - j), hBitN j hjE] at hj
      exact ⟨j, hjE, hj⟩
    · rintro ⟨j, hjE, hj⟩
      refine ⟨j, lt_of_lt_of_le hjE hEbnd, hjE, ?_⟩
      simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero,
        show x.length = n from rfl, show mTot.eval n = K from rfl]
      rw [hPW (K - j), hBitN j hjE]
      exact hj
  · simp only [hR0, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true]
    rw [WordProg.eval_anyRange, WordProg.eval_anyRange]
    simp only [NatExpr.eval, show x.length = n from rfl, show rB.eval n = R from rfl,
      show mTot.eval n = K from rfl, hEeq, hPW (K - (R - 1)), hBitN (R - 1) (by omega)]
    constructor
    · rintro (⟨j, _, hjE, hj⟩ | ⟨hR1b, j, _, hjLt, hj⟩)
      · left
        simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero,
          show x.length = n from rfl, show rB.eval n = R from rfl, show mTot.eval n = K from rfl,
          Bool.and_eq_true, decide_eq_true_eq] at hj
        rw [hPW (K - j), hBitN j hjE] at hj
        exact ⟨j, hjE, hj.1, hj.2⟩
      · right
        simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero,
          show x.length = n from rfl, show mTot.eval n = K from rfl] at hj
        rw [hPW (K - j), hBitN j (by omega)] at hj
        exact ⟨hR1b, j, hjLt, hj⟩
    · rintro (⟨j, hjE, hjR, hj⟩ | ⟨hR1b, j, hjLt, hj⟩)
      · left
        refine ⟨j, lt_of_lt_of_le hjE hEbnd, hjE, ?_⟩
        simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero,
          show x.length = n from rfl, show rB.eval n = R from rfl, show mTot.eval n = K from rfl,
          Bool.and_eq_true, decide_eq_true_eq]
        rw [hPW (K - j), hBitN j hjE]
        exact ⟨hjR, hj⟩
      · right
        refine ⟨hR1b, j, lt_of_lt_of_le (by omega) hEbnd, hjLt, ?_⟩
        simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero,
          show x.length = n from rfl, show mTot.eval n = K from rfl]
        rw [hPW (K - j), hBitN j (by omega)]
        exact hj

/-- **Flagship Theorem 3 — Toda–Torán Polynomial Hierarchy Collapse
(`PH ⊆ BP_{exp} · ⊕P ⊆ BP · ⊕P ⊆ P^{PP} ⊆ C_2^P ⊆ CH ⊆ PSPACE`):**
Unites Valiant–Vazirani isolation (`ph_subset_bpExpParityP`), Toda modulus amplification
(`bpParityP_subset_pWithPP`), and Wagner–Torán Counting Hierarchy inclusions into a single
end-to-end theorem matching Allender & Wagner (1993), §3. -/
theorem aw93_ph_collapse_into_p_pp_and_ch :
    (∀ L : Lang, InPH L → BPExpOp InParityP L) ∧
    (∀ L : Lang, BPExpOp InParityP L → BPOp InParityP L) ∧
    (∀ L : Lang, BPOp InParityP L → ∃ O : Lang, InPP O ∧ InPWith O L) ∧
    (∀ L : Lang, InPH L → ∃ O : Lang, InPP O ∧ InPWith O L) ∧
    (∀ L : Lang, (∃ O : Lang, InPP O ∧ InPWith O L) → InCHLevel 2 L) ∧
    (∀ L : Lang, InPH L → InCHLevel 2 L) ∧
    (∀ L : Lang, InCHLevel 2 L → InCH L) ∧
    (∀ L : Lang, InCH L → InPSPACE L) := by
  refine ⟨fun _ h => ph_subset_bpExpParityP h,
    fun _ h => AW93CountingOperatorAndCHCore.bpExpOp_subset_bpOp h,
    fun _ h => bpParityP_subset_pWithPP h,
    fun _ h => bpParityP_subset_pWithPP
      (AW93CountingOperatorAndCHCore.bpExpOp_subset_bpOp (ph_subset_bpExpParityP h)),
    fun _ ⟨O, hO, hP⟩ => inPWith_pp_subset_chLevel2 hO hP,
    fun _ h =>
      let ⟨_, hO, hP⟩ := bpParityP_subset_pWithPP
        (AW93CountingOperatorAndCHCore.bpExpOp_subset_bpOp (ph_subset_bpExpParityP h))
      inPWith_pp_subset_chLevel2 hO hP,
    fun _ h => ⟨2, h⟩,
    fun _ h => ch_subset_pspace h⟩

end PNP.AW93TodaAmplificationCore
