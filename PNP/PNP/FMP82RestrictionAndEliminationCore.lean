/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.FMP82FullBasisFormulaCore

/-!
# Fischer–Meyer–Paterson (1982) Central Restriction and Weighted Elimination Core

This module proves the core Fischer–Meyer–Paterson (1982) `Ω(n log n)` lower bound on
full-basis `B_2` Boolean formula length via central restrictions (`ecc ∈ {0, 1}`),
exact `Nat`-scaled weighted occurrence potentials, and affine diameter bounds:

1. **Central Restriction Extensions & Balancing (`Section 1`):**
   - Constructive central extension `extendCentralPred` fixing any subset of free
     variables while maintaining `ecc ∈ {0, 1}` (`IsCentral true`).
   - Single-variable forcing plus at-most-one-variable balancing (`fixOneAndBalance`),
     and minimum-weight selection over free variable subsets (`exists_minWeight_in_mask`).
2. **4-Way Affine Combination Lemma (`Section 2`):**
   - Given any two affine functions `L, R` under a central restriction `ρ` and any
     AND-type gate `op`, partitioning the active free variables into the four support
     classes `U_{00}, U_{10}, U_{01}, U_{11}` yields a central extension making
     `op(L, R)` affine while preserving at least `1 / 4` of the active weight (and
     leaving all inactive variables completely untouched).
3. **Weighted-Payoff Structural Induction (`Section 3`):**
   - Exact integer-scaled occurrence weight
     `scaledWeight M k = if k = 0 then 64 ^ M else 8 * 64 ^ (M - k)`.
   - Main structural induction `fmp82_weighted_affine_central_restriction`: every
     `B_2` formula `φ` extends any central restriction `ρ₀` (touching only variables
     appearing in `φ`) to a central restriction `ρ` on which `φ` is affine with
     `64 ^ φ.leafSize * sumFree w ρ ≥ sumFree (fun i => w i * scaledWeight φ.leafSize (φ.occCount i)) ρ₀`.
4. **Markov Conversion & Affine Diameter Lower Bound (`Section 4`):**
   - `fmp82_affine_diameter_lb`: any function `f` whose affine central restrictions all
     have dimension `≤ D` (`D ≥ 1`) requires `12 * φ.leafSize ≥ n * Nat.log2 (n / D)`.
5. **Symmetric Function Lower Bounds (`Section 5`):**
   - `fmp82_maj_b2_formula_nlogn_lb`: `12 * φ.leafSize ≥ n * Nat.log2 n` for `MAJ_n` (`n ≥ 2`).
   - `fmp82_mod3_b2_formula_nlogn_lb` and `fmp82_mod_m_b2_formula_nlogn_lb`:
     `12 * φ.leafSize ≥ n * Nat.log2 (n / (m - 1))` for `MOD_m^n` (`m ≥ 3`).
   - `fmp82_symmetric_non_affine_nlogn_lb`: general middle-window theorem for any
     symmetric function with a non-period-2 triple `σ(w) ≠ σ(w + 2)` at boundary
     distance `r = min (w + 1) (n - w - 1)`.
-/

namespace PNP.FMP82RestrictionAndEliminationCore

open PNP.FMP82FullBasisFormulaCore

/-! ## Section 1: Weighted Free Sums, Central Extensions, and Minimum-Weight Selection -/

/-- Sum of weights `w i` over all variables `i : Fin n` that are free under restriction `ρ`. -/
def sumFree {n : Nat} (w : Fin n → Nat) (ρ : Restriction n) : Nat :=
  finSum (fun i => if ρ.isFree i then w i else 0)

/-- Sum of weights `w i` over all indices `i : Fin n` satisfying mask `p : Fin n → Bool`. -/
def sumMask {n : Nat} (p : Fin n → Bool) (w : Fin n → Nat) : Nat :=
  finSum (fun i => if p i then w i else 0)

/-- `sumFree` with unit weights equals `ρ.freeCount`. -/
theorem sumFree_ones {n : Nat} (ρ : Restriction n) :
    sumFree (fun _ => 1) ρ = ρ.freeCount := rfl

/-- `sumMask` with unit weights equals `finCount p`. -/
theorem sumMask_ones {n : Nat} (p : Fin n → Bool) :
    sumMask p (fun _ => 1) = finCount p := rfl

/-- `sumFree` is monotone under pointwise weight bounds. -/
theorem sumFree_le_of_le {n : Nat} {w₁ w₂ : Fin n → Nat} {ρ : Restriction n}
    (h : ∀ i, ρ.isFree i = true → w₁ i ≤ w₂ i) : sumFree w₁ ρ ≤ sumFree w₂ ρ :=
  finSum_le_finSum fun i => by
    cases hf : ρ.isFree i
    · simp
    · simpa using h i hf

/-- `sumFree` is antitone under restriction extension. -/
theorem sumFree_le_of_extends {n : Nat} (w : Fin n → Nat) {ρ' ρ : Restriction n}
    (hext : ρ'.Extends ρ) : sumFree w ρ' ≤ sumFree w ρ :=
  finSum_le_finSum fun i => by
    cases hf' : ρ'.isFree i
    · simp
    · simp [Restriction.isFree_of_extends hext hf']

/-- `sumMask` is monotone in the mask. -/
theorem sumMask_le_of_imp {n : Nat} {p q : Fin n → Bool} (w : Fin n → Nat)
    (h : ∀ i, p i = true → q i = true) : sumMask p w ≤ sumMask q w :=
  finSum_le_finSum fun i => by
    cases hp : p i
    · simp
    · simp [h i hp]

/-- `sumMask` over a subset of free variables is bounded by `sumFree`. -/
theorem sumMask_le_sumFree {n : Nat} {p : Fin n → Bool} {ρ : Restriction n} (w : Fin n → Nat)
    (h : ∀ i, p i = true → ρ.isFree i = true) : sumMask p w ≤ sumFree w ρ :=
  sumMask_le_of_imp w h

/-- `sumFree` splits over a Boolean predicate `p`. -/
theorem sumFree_split {n : Nat} (w : Fin n → Nat) (ρ : Restriction n) (p : Fin n → Bool) :
    sumFree w ρ =
      sumMask (fun i => ρ.isFree i && p i) w +
      sumMask (fun i => ρ.isFree i && !p i) w := by
  have h := finSum_split_pred p (fun i => if ρ.isFree i then w i else 0)
  rw [sumFree, h]
  congr 1
  · exact finSum_congr fun i => by cases hf : ρ.isFree i <;> cases hp : p i <;> simp [hf, hp]
  · exact finSum_congr fun i => by cases hf : ρ.isFree i <;> cases hp : p i <;> simp [hf, hp]

/-- Constant left scalar pulls out of `sumFree`. -/
theorem sumFree_mul_left {n : Nat} (c : Nat) (w : Fin n → Nat) (ρ : Restriction n) :
    sumFree (fun i => c * w i) ρ = c * sumFree w ρ := by
  rw [sumFree, sumFree, ← finSum_mul_left]
  exact finSum_congr fun i => by cases ρ.isFree i <;> simp

/-- Constant right scalar pulls out of `sumFree`. -/
theorem sumFree_mul_right {n : Nat} (w : Fin n → Nat) (c : Nat) (ρ : Restriction n) :
    sumFree (fun i => w i * c) ρ = sumFree w ρ * c := by
  rw [sumFree, sumFree, ← finSum_mul_right]
  exact finSum_congr fun i => by cases ρ.isFree i <;> simp

/-- `sumMask` of pointwise sums equals sum of `sumMask`s. -/
theorem sumMask_add_disjoint {n : Nat} {p q : Fin n → Bool} (w : Fin n → Nat)
    (hdisj : ∀ i, p i = true → q i = false) :
    sumMask (fun i => p i || q i) w = sumMask p w + sumMask q w := by
  rw [sumMask, sumMask, sumMask, ← finSum_add]
  exact finSum_congr fun i => by
    cases hp : p i
    · simp
    · simp [hdisj i hp]

/-- Setting a free variable `i` to `b` drops its term from `sumFree`. -/
theorem sumFree_set {n : Nat} (w : Fin n → Nat) {ρ : Restriction n} {i : Fin n}
    (hi : ρ i = none) (b : Bool) :
    sumFree w (ρ.set i b) + w i = sumFree w ρ := by
  have h1 : finSum (fun j => (if (ρ.set i b).isFree j then w j else 0) +
      (if j = i then w i else 0)) = sumFree w ρ := by
    apply finSum_congr
    intro j
    by_cases hji : j = i
    · subst hji; simp [Restriction.isFree, Restriction.set, hi]
    · simp [Restriction.isFree, Restriction.set, hji]
  have h2 : finSum (fun j : Fin n => if j = i then w i else 0) = w i := by
    have heq : (fun j : Fin n => if j = i then w i else 0) =
        (fun j : Fin n => w i * (if j = i then 1 else 0)) := by
      funext j; by_cases hji : j = i <;> simp [hji]
    rw [heq, finSum_mul_left, finSum_indicator, Nat.mul_one]
  rw [← h1, finSum_add, h2]; rfl

/-- Extend a positive-central restriction `ρ` (`ecc ∈ {0, 1}`) by fixing every variable in
list `l` that is currently free, alternating `true` and `false` to preserve `ecc ∈ {0, 1}`. -/
def extendCentralList {n : Nat} : Restriction n → List (Fin n) → Restriction n
  | ρ, [] => ρ
  | ρ, i :: rest =>
    let ρ' := match ρ i with
      | some _ => ρ
      | none => ρ.set i (decide (ρ.ecc = 0))
    extendCentralList ρ' rest

/-- `extendCentralList` preserves `Extends`, `IsCentral true`, fixes every element of `l`,
and leaves every variable not in `l` completely untouched. -/
theorem extendCentralList_spec {n : Nat} (ρ : Restriction n) (l : List (Fin n))
    (hcent : ρ.IsCentral true) :
    let ρ' := extendCentralList ρ l
    ρ'.Extends ρ ∧ ρ'.IsCentral true ∧
    (∀ i ∈ l, ρ'.isFree i = false) ∧
    (∀ i, i ∉ l → ρ' i = ρ i) := by
  induction l generalizing ρ with
  | nil =>
    exact ⟨Restriction.extends_refl ρ, hcent,
      fun _ h => False.elim (List.not_mem_nil h), fun _ _ => rfl⟩
  | cons a rest ih =>
    simp only [extendCentralList]
    cases hρa : ρ a with
    | some b =>
      have ⟨hext, hcr, hfix, hunt⟩ := ih ρ hcent
      refine ⟨hext, hcr, ?_, ?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hrest
        · have hb := hext i b hρa
          simp [Restriction.isFree, hb]
        · exact hfix i hrest
      · intro i hni
        exact hunt i (fun hm => hni (List.mem_cons_of_mem a hm))
    | none =>
      let bit : Bool := decide (ρ.ecc = 0)
      let ρ₁ : Restriction n := ρ.set a bit
      have hext1 : ρ₁.Extends ρ := Restriction.extends_set hρa bit
      have hcent1 : ρ₁.IsCentral true := by
        have hecc := Restriction.ecc_set hρa bit
        rcases hcent with h0 | h1
        · have hb : bit = true := by simp [bit, h0]
          right
          change (ρ.set a bit).ecc = 1
          rw [hecc, h0, hb]; rfl
        · have h1' : ρ.ecc = 1 := h1
          have hne : ρ.ecc ≠ 0 := by omega
          have hb : bit = false := by simp [bit, hne]
          left
          change (ρ.set a bit).ecc = 0
          rw [hecc, h1', hb]; rfl
      have ⟨hext2, hcr, hfix, hunt⟩ := ih ρ₁ hcent1
      refine ⟨Restriction.extends_trans hext2 hext1, hcr, ?_, ?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hrest
        · have hb : ρ₁ i = some bit := by simp [ρ₁, Restriction.set]
          have hb2 : extendCentralList (ρ.set i (decide (ρ.ecc = 0))) rest i = some bit :=
            hext2 i bit hb
          simp [Restriction.isFree, hb2]
        · exact hfix i hrest
      · intro i hni
        have hia : i ≠ a := fun h => hni (h ▸ List.mem_cons_self)
        have hnr : i ∉ rest := fun h => hni (List.mem_cons_of_mem a h)
        rw [hunt i hnr]
        simp [ρ₁, Restriction.set, hia]

/-- Extend a central restriction `ρ` (`ecc ∈ {0, 1}`) by fixing all variables `i` with
`fixMask i = true` while leaving all variables with `fixMask i = false` untouched. -/
def extendCentralPred {n : Nat} (ρ : Restriction n) (fixMask : Fin n → Bool) : Restriction n :=
  extendCentralList ρ ((List.finRange n).filter fixMask)

/-- Specification of `extendCentralPred`. -/
theorem extendCentralPred_spec {n : Nat} (ρ : Restriction n) (fixMask : Fin n → Bool)
    (hcent : ρ.IsCentral true) :
    let ρ' := extendCentralPred ρ fixMask
    ρ'.Extends ρ ∧ ρ'.IsCentral true ∧
    (∀ i, fixMask i = true → ρ'.isFree i = false) ∧
    (∀ i, fixMask i = false → ρ' i = ρ i) := by
  have ⟨hext, hcr, hfix, hunt⟩ :=
    extendCentralList_spec ρ ((List.finRange n).filter fixMask) hcent
  refine ⟨hext, hcr, ?_, ?_⟩
  · intro i hi
    apply hfix i
    exact List.mem_filter.mpr ⟨List.mem_finRange i, hi⟩
  · intro i hi
    apply hunt i
    intro hmem
    have htrue := (List.mem_filter.mp hmem).2
    rw [hi] at htrue
    cases htrue

/-- Fix a single free variable `v` to a forced bit `b`, and use at most one distinct free
variable `vBal` to restore `IsCentral true` (`ecc ∈ {0, 1}`). -/
def fixOneAndBalance {n : Nat} (ρ : Restriction n) (v vBal : Fin n) (b : Bool) : Restriction n :=
  let ρ₁ := ρ.set v b
  if ρ₁.ecc = -1 then ρ₁.set vBal true
  else if ρ₁.ecc = 2 then ρ₁.set vBal false
  else ρ₁

/-- Specification of `fixOneAndBalance`: extends `ρ`, restores `IsCentral true`, fixes `v`
to `b`, and leaves every variable outside `{v, vBal}` completely untouched. -/
theorem fixOneAndBalance_spec {n : Nat} {ρ : Restriction n} (hcent : ρ.IsCentral true)
    {v vBal : Fin n} (hv : ρ v = none) (hvBal : ρ vBal = none) (hne : vBal ≠ v) (b : Bool) :
    let ρ' := fixOneAndBalance ρ v vBal b
    ρ'.Extends ρ ∧ ρ'.IsCentral true ∧ ρ' v = some b ∧
    (∀ j, j ≠ v → j ≠ vBal → ρ' j = ρ j) := by
  have hext1 : (ρ.set v b).Extends ρ := Restriction.extends_set hv b
  have hecc1 : (ρ.set v b).ecc = ρ.ecc + if b then 1 else -1 := Restriction.ecc_set hv b
  have hBal1 : (ρ.set v b) vBal = none := by simp [Restriction.set, hne, hvBal]
  have hv1 : (ρ.set v b) v = some b := by simp [Restriction.set]
  unfold fixOneAndBalance
  dsimp only
  by_cases hm1 : (ρ.set v b).ecc = -1
  · simp only [hm1, ↓reduceIte]
    refine ⟨Restriction.extends_trans (Restriction.extends_set hBal1 true) hext1, ?_, ?_, ?_⟩
    · left
      have hecc2 := Restriction.ecc_set hBal1 true
      simp only [↓reduceIte] at hecc2
      omega
    · simp [Restriction.set, Ne.symm hne]
    · intro j hjv hjB
      simp [Restriction.set, hjv, hjB]
  · simp only [hm1, ↓reduceIte]
    by_cases h2 : (ρ.set v b).ecc = 2
    · simp only [h2, ↓reduceIte]
      refine ⟨Restriction.extends_trans (Restriction.extends_set hBal1 false) hext1, ?_, ?_, ?_⟩
      · right
        change ((ρ.set v b).set vBal false).ecc = 1
        have hecc2 := Restriction.ecc_set hBal1 false
        simp only [Bool.false_eq_true, ↓reduceIte] at hecc2
        omega
      · simp [Restriction.set, Ne.symm hne]
      · intro j hjv hjB
        simp [Restriction.set, hjv, hjB]
    · simp only [h2, ↓reduceIte]
      refine ⟨hext1, ?_, hv1, ?_⟩
      · rcases hcent with h0 | h1
        · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hecc1
          · exfalso; omega
          · right; simp; omega
        · simp only [↓reduceIte] at h1
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hecc1
          · left; omega
          · exfalso; omega
      · intro j hjv _
        simp [Restriction.set, hjv]

private def minByWeightAux {n : Nat} (w : Fin n → Nat) : Fin n → List (Fin n) → Fin n
  | best, [] => best
  | best, a :: rest =>
    if w a < w best then minByWeightAux w a rest else minByWeightAux w best rest

private theorem minByWeightAux_spec {n : Nat} (w : Fin n → Nat) (best : Fin n)
    (l : List (Fin n)) :
    (minByWeightAux w best l = best ∨ minByWeightAux w best l ∈ l) ∧
    w (minByWeightAux w best l) ≤ w best ∧
    (∀ x ∈ l, w (minByWeightAux w best l) ≤ w x) := by
  induction l generalizing best with
  | nil =>
    exact ⟨Or.inl rfl, Nat.le_refl _, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons a rest ih =>
    simp only [minByWeightAux]
    by_cases hlt : w a < w best
    · simp only [hlt, ↓reduceIte]
      have ⟨hmem, hleA, hall⟩ := ih a
      refine ⟨?_, Nat.le_trans hleA (Nat.le_of_lt hlt), ?_⟩
      · rcases hmem with heq | hmr
        · exact Or.inr (heq.symm ▸ List.mem_cons_self)
        · exact Or.inr (List.mem_cons_of_mem a hmr)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxr
        · exact hleA
        · exact hall x hxr
    · simp only [hlt, ↓reduceIte]
      have ⟨hmem, hleB, hall⟩ := ih best
      refine ⟨?_, hleB, ?_⟩
      · rcases hmem with heq | hmr
        · exact Or.inl heq
        · exact Or.inr (List.mem_cons_of_mem a hmr)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxr
        · exact Nat.le_trans hleB (Nat.not_lt.mp hlt)
        · exact hall x hxr

/-- For any mask `p` with `finCount p ≥ 2` and weights `w : Fin n → Nat`, there exists a
minimum-weight element `vMin` with `p vMin = true` whose removal preserves at least half
the total weight of `p`. -/
theorem exists_minWeight_in_mask {n : Nat} (p : Fin n → Bool) (w : Fin n → Nat)
    (hge2 : 2 ≤ finCount p) :
    ∃ vMin : Fin n, p vMin = true ∧
      sumMask p w ≤ 2 * sumMask (fun j => p j && decide (j ≠ vMin)) w := by
  have hpos : 0 < finCount p := by omega
  rcases exists_of_finCount_pos p hpos with ⟨v0, hv0⟩
  let l := (List.finRange n).filter p
  let vMin := minByWeightAux w v0 l
  have ⟨hmem, hv0le, hall⟩ := minByWeightAux_spec w v0 l
  have hvMinP : p vMin = true := by
    rcases hmem with heq | hml
    · change p (minByWeightAux w v0 l) = true; rw [heq]; exact hv0
    · exact (List.mem_filter.mp hml).2
  have hminAll : ∀ x, p x = true → w vMin ≤ w x := fun x hx =>
    hall x (List.mem_filter.mpr ⟨List.mem_finRange x, hx⟩)
  let pRest : Fin n → Bool := fun j => p j && decide (j ≠ vMin)
  have hRestPos : 0 < finCount pRest := by
    have hdec := finCount_update_false p vMin hvMinP
    have heq : (fun j => if j = vMin then false else p j) = pRest := by
      funext j; by_cases h : j = vMin <;> simp [pRest, h]
    rw [heq] at hdec
    omega
  rcases exists_of_finCount_pos pRest hRestPos with ⟨v2, hv2⟩
  have hv2P : p v2 = true := (Bool.and_eq_true _ _).mp hv2 |>.1
  have hvMinLeV2 : w vMin ≤ w v2 := hminAll v2 hv2P
  have hv2LeRest : w v2 ≤ sumMask pRest w := by
    have hle : (if pRest v2 then w v2 else 0) ≤ sumMask pRest w :=
      le_finSum (fun j => if pRest j then w j else 0) v2
    simpa [hv2] using hle
  have hsplit : sumMask p w = w vMin + sumMask pRest w := by
    have h1 : finSum (fun j => (if j = vMin then w vMin else 0) +
        (if pRest j then w j else 0)) = sumMask p w := by
      apply finSum_congr
      intro j
      by_cases h : j = vMin
      · subst h; simp [pRest, hvMinP]
      · simp [pRest, h]
    have h2 : finSum (fun j : Fin n => if j = vMin then w vMin else 0) = w vMin := by
      have heq : (fun j : Fin n => if j = vMin then w vMin else 0) =
          (fun j : Fin n => w vMin * (if j = vMin then 1 else 0)) := by
        funext j; by_cases h : j = vMin <;> simp [h]
      rw [heq, finSum_mul_left, finSum_indicator, Nat.mul_one]
    rw [← h1, finSum_add, h2]
    rfl
  exact ⟨vMin, hvMinP, by change sumMask p w ≤ 2 * sumMask pRest w; omega⟩

/-! ## Section 2: Support Locality and the 4-Way Affine Combination Lemma -/

/-- If `φ.eval` is affine under `ρ` with support mask `mask`, then every variable in `mask`
must actually occur in `φ` (`0 < φ.occCount i`). -/
theorem mask_true_implies_occCount_pos {n : Nat} {φ : B2Form n} {ρ : Restriction n}
    {c : Bool} {mask : Fin n → Bool}
    (hfree : ∀ i, mask i = true → ρ.isFree i = true)
    (heval : ∀ x, ρ.Matches x → φ.eval x = xor c (xorMask mask x))
    {i : Fin n} (hmi : mask i = true) : 0 < φ.occCount i := by
  cases Nat.eq_zero_or_pos (φ.occCount i) with
  | inr hpos => exact hpos
  | inl hzero =>
    exfalso
    have hfi : ρ i = none := Option.isNone_iff_eq_none.mp (hfree i hmi)
    let x : Fin n → Bool := ρ.apply (fun _ => false)
    let y : Fin n → Bool := fun j => if j = i then !x j else x j
    have hmx : ρ.Matches x := Restriction.matches_apply ρ _
    have hmy : ρ.Matches y := by
      intro j b hj
      have hji : j ≠ i := fun h => by rw [h, hfi] at hj; cases hj
      simp [y, hji, hmx j b hj]
    have hsame : φ.eval x = φ.eval y := by
      apply B2Form.eval_eq_of_occCount_zero
      intro j hj
      have hji : j ≠ i := fun h => hj (h ▸ hzero)
      simp [y, hji]
    rw [heval x hmx, heval y hmy, xorMask_flip_coord, hmi] at hsame
    cases hc : c <;> cases hxm : xorMask mask x <;> simp [hc, hxm] at hsame

/-- If `f` is affine under `ρ` with nonempty support `mask`, then for any target bit `target`
there exists a variable `v` with `mask v = true` such that fixing `mask \ {v}` centrally
and setting `v` appropriately forces `f` to be constant `target`. -/
theorem affine_force_const_on_support {n : Nat} {f : (Fin n → Bool) → Bool}
    {ρ : Restriction n} (hcent : ρ.IsCentral true)
    {c : Bool} {mask : Fin n → Bool}
    (hfree : ∀ i, mask i = true → ρ.isFree i = true)
    (heval : ∀ x, ρ.Matches x → f x = xor c (xorMask mask x))
    {v : Fin n} (hv : mask v = true) (target : Bool) :
    ∃ (ρ₁ : Restriction n) (bStar : Bool),
      ρ₁.Extends ρ ∧ ρ₁.IsCentral true ∧ ρ₁ v = none ∧
      (∀ j, mask j = false → ρ₁ j = ρ j) ∧
      (∀ x, (ρ₁.set v bStar).Matches x → f x = target) := by
  let fixOthers : Fin n → Bool := fun j => mask j && decide (j ≠ v)
  let ρ₁ := extendCentralPred ρ fixOthers
  have ⟨hext1, hcent1, hfix1, hunt1⟩ := extendCentralPred_spec ρ fixOthers hcent
  have hvNone : ρ₁ v = none := by
    have hfv : fixOthers v = false := by simp [fixOthers]
    change extendCentralPred ρ fixOthers v = none
    rw [hunt1 v hfv]
    exact Option.isNone_iff_eq_none.mp (hfree v hv)
  have hkeep : ∀ j, mask j = false → ρ₁ j = ρ j := fun j hj => by
    apply hunt1 j
    simp [fixOthers, hj]
  -- Evaluate `f` at `v = false` to determine the required bit `bStar`
  let x0 : Fin n → Bool := (ρ₁.set v false).apply (fun _ => false)
  let bStar : Bool := xor (f x0) target
  refine ⟨ρ₁, bStar, hext1, hcent1, hvNone, hkeep, ?_⟩
  intro x hx
  have hxρ : ρ.Matches x :=
    Restriction.matches_of_extends (Restriction.extends_trans (Restriction.extends_set hvNone bStar) hext1) hx
  have hx0ρ : ρ.Matches x0 :=
    Restriction.matches_of_extends
      (Restriction.extends_trans (Restriction.extends_set hvNone false) hext1)
      (Restriction.matches_apply _ _)
  have hxmDiff : xorMask mask x = xor (xorMask mask x0) bStar := by
    have hmv : mask v = true := hv
    have hx0v : x0 v = false := by simp [x0, Restriction.apply, Restriction.set]
    have hxv : x v = bStar := hx v bStar (by simp [Restriction.set])
    let x' : Fin n → Bool := fun j => if j = v then false else x j
    have hxx0 : xorMask mask x' = xorMask mask x0 := by
      rw [xorMask_eq_listXor, xorMask_eq_listXor]
      apply listXor_congr
      intro j _
      by_cases hjv : j = v
      · subst hjv; simp [x', hx0v]
      · cases hmj : mask j
        · simp
        · have hf1 := hfix1 j (by simp [fixOthers, hmj, hjv])
          simp only [Restriction.isFree, Option.isNone_eq_false_iff, Option.isSome_iff_exists] at hf1
          rcases hf1 with ⟨b, hb⟩
          have hb' : ρ₁ j = some b := hb
          have hxj : x j = b := hx j b (by simp [Restriction.set, hjv, hb'])
          have hx0j : x0 j = b := by simp [x0, Restriction.apply, Restriction.set, hjv, hb']
          simp [x', hjv, hxj, hx0j]
    cases hb : bStar
    · have heqx : x = x' := by
        funext j; by_cases hjv : j = v
        · subst hjv; simp [x', hxv, hb]
        · simp [x', hjv]
      rw [heqx, hxx0, Bool.xor_false]
    · have heqx : x = fun j => if j = v then !x' j else x' j := by
        funext j; by_cases hjv : j = v
        · subst hjv; simp [x', hxv, hb]
        · simp [x', hjv]
      have hf := xorMask_flip_coord mask x' v
      rw [← heqx, hxx0, hmv] at hf
      exact hf
  rw [heval x hxρ, hxmDiff]
  have hf0 := heval x0 hx0ρ
  simp only [bStar, hf0]
  cases c <;> cases xorMask mask x0 <;> cases target <;> rfl

/-- **4-Way Affine Combination Lemma:** Given two affine functions `L, R` under a central
restriction `ρ` (`ecc ∈ {0, 1}`), any binary gate `op`, and an active-variable predicate
`act` containing both affine supports, there exists a central extension `ρ'` that fixes
only variables in `act`, makes `op(L, R)` affine under `ρ'`, and preserves at least `1/4`
of the total free weight (`4 * sumFree w ρ' ≥ sumFree w ρ`). -/
theorem affine_gate_four_way {n : Nat} {L R : (Fin n → Bool) → Bool}
    {ρ : Restriction n} (hcent : ρ.IsCentral true)
    (op : Bool → Bool → Bool) (act : Fin n → Bool) (w : Fin n → Nat)
    {cL cR : Bool} {mL mR : Fin n → Bool}
    (hfL : ∀ i, mL i = true → ρ.isFree i = true)
    (heL : ∀ x, ρ.Matches x → L x = xor cL (xorMask mL x))
    (hfR : ∀ i, mR i = true → ρ.isFree i = true)
    (heR : ∀ x, ρ.Matches x → R x = xor cR (xorMask mR x))
    (hactL : ∀ i, mL i = true → act i = true)
    (hactR : ∀ i, mR i = true → act i = true) :
    ∃ ρ' : Restriction n,
      ρ'.Extends ρ ∧ ρ'.IsCentral true ∧
      (∀ i, act i = false → ρ' i = ρ i) ∧
      IsAffineOn (fun x => op (L x) (R x)) ρ' ∧
      sumFree w ρ ≤ 4 * sumFree w ρ' := by
  let aFree : Fin n → Bool := fun i => ρ.isFree i && act i
  let u00 : Fin n → Bool := fun i => aFree i && !mL i && !mR i
  let u10 : Fin n → Bool := fun i => aFree i && mL i && !mR i
  let u01 : Fin n → Bool := fun i => aFree i && !mL i && mR i
  let u11 : Fin n → Bool := fun i => aFree i && mL i && mR i
  have hpart : sumMask aFree w =
      sumMask u00 w + sumMask u10 w + sumMask u01 w + sumMask u11 w := by
    rw [sumMask, sumMask, sumMask, sumMask, sumMask,
        ← finSum_add, ← finSum_add, ← finSum_add]
    apply finSum_congr
    intro i
    cases ha : aFree i <;> cases hl : mL i <;> cases hr : mR i <;>
      simp [u00, u10, u01, u11, ha, hl, hr]
  -- Helper: given a chosen bucket `u` among `{u00, u10, u01, u11}` whose weight is at least
  -- `sumMask aFree w / 4`, fixing `aFree \ u` centrally preserves `≥ sumFree w ρ / 4`.
  have hweight : ∀ (u : Fin n → Bool),
      (∀ i, u i = true → aFree i = true) →
      sumMask aFree w ≤ 4 * sumMask u w →
      let ρ' := extendCentralPred ρ (fun i => aFree i && !u i)
      sumFree w ρ ≤ 4 * sumFree w ρ' := by
    intro u huSub h4u
    let fixM : Fin n → Bool := fun i => aFree i && !u i
    let ρ' := extendCentralPred ρ fixM
    have ⟨_, _, _, hunt⟩ := extendCentralPred_spec ρ fixM hcent
    have hsplit := sumFree_split w ρ act
    have hInact : sumMask (fun i => ρ.isFree i && !act i) w ≤
        sumMask (fun i => ρ'.isFree i && !act i) w := by
      apply sumMask_le_of_imp
      intro i hi
      have ⟨hfi, hna⟩ := (Bool.and_eq_true _ _).mp hi
      have hna' : act i = false := by cases h : act i <;> simp_all
      have hfx : fixM i = false := by simp [fixM, aFree, hna']
      have heq : ρ' i = ρ i := hunt i hfx
      simp [Restriction.isFree, heq, Option.isNone_iff_eq_none.mp hfi, hna']
    have hAct : sumMask u w ≤ sumMask (fun i => ρ'.isFree i && act i) w := by
      apply sumMask_le_of_imp
      intro i hi
      have haf := huSub i hi
      have ⟨hfi, hai⟩ := (Bool.and_eq_true _ _).mp haf
      have hfx : fixM i = false := by simp [fixM, hi]
      have heq : ρ' i = ρ i := hunt i hfx
      simp [Restriction.isFree, heq, Option.isNone_iff_eq_none.mp hfi, hai]
    have hsplit' := sumFree_split w ρ' act
    have hactEq : sumMask (fun i => ρ.isFree i && act i) w = sumMask aFree w := rfl
    change sumFree w ρ ≤ 4 * sumFree w ρ'
    omega
  -- Helper: any function `op (c₁ ⊕ X) (c₂ ⊕ X)` (same `xorMask`!) is affine.
  have hdiag : ∀ (ρ' : Restriction n) (c₁ c₂ : Bool) (m : Fin n → Bool),
      (∀ i, m i = true → ρ'.isFree i = true) →
      (∀ x, ρ'.Matches x → L x = xor c₁ (xorMask m x)) →
      (∀ x, ρ'.Matches x → R x = xor c₂ (xorMask m x)) →
      IsAffineOn (fun x => op (L x) (R x)) ρ' := by
    intro ρ' c₁ c₂ m hfm hL' hR'
    let b0 := op c₁ c₂
    let b1 := op (!c₁) (!c₂)
    by_cases h01 : b0 = b1
    · refine ⟨b0, fun _ => false, fun _ h => Bool.noConfusion h, fun x hx => ?_⟩
      dsimp only
      rw [hL' x hx, hR' x hx, xorMask_false_mask, Bool.xor_false]
      cases xorMask m x
      · simp [b0]
      · simp [b1, h01]
    · refine ⟨b0, m, hfm, fun x hx => ?_⟩
      dsimp only
      rw [hL' x hx, hR' x hx]
      cases hxval : xorMask m x
      · simp [b0]
      · simp only [Bool.xor_true]
        change b1 = !b0
        cases hb0 : b0 <;> cases hb1 : b1
        · exact False.elim (h01 (hb0.trans hb1.symm))
        · rfl
        · rfl
        · exact False.elim (h01 (hb0.trans hb1.symm))
  -- Helper: `op (const a₀) (affine)` and `op (affine) (const b₀)` are affine.
  have hleftConst : ∀ (ρ' : Restriction n) (a₀ : Bool),
      (∀ x, ρ'.Matches x → L x = a₀) → IsAffineOn R ρ' →
      IsAffineOn (fun x => op (L x) (R x)) ρ' := by
    intro ρ' a₀ hLc hRa
    by_cases h01 : op a₀ false = op a₀ true
    · refine ⟨op a₀ false, fun _ => false, fun _ h => Bool.noConfusion h, fun x hx => ?_⟩
      dsimp only
      rw [hLc x hx, xorMask_false_mask, Bool.xor_false]
      cases R x <;> simp [h01]
    · rcases isAffineOn_xor_const hRa (op a₀ false) with ⟨c', m', hfm', hme'⟩
      refine ⟨c', m', hfm', fun x hx => ?_⟩
      dsimp only
      have hmx : xor (R x) (op a₀ false) = xor c' (xorMask m' x) := hme' x hx
      rw [hLc x hx, ← hmx]
      cases hr : R x <;> cases h0 : op a₀ false <;> cases h1 : op a₀ true <;>
        simp [h0, h1] at h01 ⊢
  have hrightConst : ∀ (ρ' : Restriction n) (b₀ : Bool),
      IsAffineOn L ρ' → (∀ x, ρ'.Matches x → R x = b₀) →
      IsAffineOn (fun x => op (L x) (R x)) ρ' := by
    intro ρ' b₀ hLa hRc
    by_cases h01 : op false b₀ = op true b₀
    · refine ⟨op false b₀, fun _ => false, fun _ h => Bool.noConfusion h, fun x hx => ?_⟩
      dsimp only
      rw [hRc x hx, xorMask_false_mask, Bool.xor_false]
      cases L x <;> simp [h01]
    · rcases isAffineOn_xor_const hLa (op false b₀) with ⟨c', m', hfm', hme'⟩
      refine ⟨c', m', hfm', fun x hx => ?_⟩
      dsimp only
      have hmx : xor (L x) (op false b₀) = xor c' (xorMask m' x) := hme' x hx
      rw [hRc x hx, ← hmx]
      cases hl : L x <;> cases h0 : op false b₀ <;> cases h1 : op true b₀ <;>
        simp [h0, h1] at h01 ⊢
  -- Pick the heaviest of the 4 buckets
  have hmax : sumMask aFree w ≤ 4 * sumMask u00 w ∨
              sumMask aFree w ≤ 4 * sumMask u10 w ∨
              sumMask aFree w ≤ 4 * sumMask u01 w ∨
              sumMask aFree w ≤ 4 * sumMask u11 w := by omega
  rcases hmax with h00 | h10 | h01 | h11
  · -- Bucket u00: both L and R become constant
    let fixM : Fin n → Bool := fun i => aFree i && !u00 i
    let ρ' := extendCentralPred ρ fixM
    have ⟨hext', hcent', hfix', hunt'⟩ := extendCentralPred_spec ρ fixM hcent
    have hLaff : IsAffineOn L ρ' := isAffineOn_of_extends hext' ⟨cL, mL, hfL, heL⟩
    have hRaff : IsAffineOn R ρ' := isAffineOn_of_extends hext' ⟨cR, mR, hfR, heR⟩
    have hLconst : ∃ a₀, ∀ x, ρ'.Matches x → L x = a₀ := by
      let hx0 := ρ'.apply (fun _ => false)
      refine ⟨L hx0, fun x hx => ?_⟩
      rw [heL x (Restriction.matches_of_extends hext' hx),
          heL hx0 (Restriction.matches_of_extends hext' (Restriction.matches_apply _ _))]
      congr 1; rw [xorMask_eq_listXor, xorMask_eq_listXor]
      apply listXor_congr; intro i _
      cases hm : mL i
      · simp
      · have hfixi : fixM i = true := by
          simp [fixM, aFree, u00, hfL i hm, hactL i hm, hm]
        have hni := hfix' i hfixi
        simp only [Restriction.isFree, Option.isNone_eq_false_iff, Option.isSome_iff_exists] at hni
        rcases hni with ⟨b, hb⟩
        have hb' : ρ' i = some b := hb
        rw [hx i b hb']
        simp [hx0, Restriction.apply, hb']
    rcases hLconst with ⟨a₀, ha₀⟩
    refine ⟨ρ', hext', hcent', ?_, hleftConst ρ' a₀ ha₀ hRaff, hweight u00 ?_ h00⟩
    · intro i hi; exact hunt' i (by simp [fixM, aFree, hi])
    · intro i hi; exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hi).1).1
  · -- Bucket u10: R becomes constant
    let fixM : Fin n → Bool := fun i => aFree i && !u10 i
    let ρ' := extendCentralPred ρ fixM
    have ⟨hext', hcent', hfix', hunt'⟩ := extendCentralPred_spec ρ fixM hcent
    have hLaff : IsAffineOn L ρ' := isAffineOn_of_extends hext' ⟨cL, mL, hfL, heL⟩
    have hRconst : ∃ b₀, ∀ x, ρ'.Matches x → R x = b₀ := by
      let hx0 := ρ'.apply (fun _ => false)
      refine ⟨R hx0, fun x hx => ?_⟩
      rw [heR x (Restriction.matches_of_extends hext' hx),
          heR hx0 (Restriction.matches_of_extends hext' (Restriction.matches_apply _ _))]
      congr 1; rw [xorMask_eq_listXor, xorMask_eq_listXor]
      apply listXor_congr; intro i _
      cases hm : mR i
      · simp
      · have hfixi : fixM i = true := by
          simp [fixM, aFree, u10, hfR i hm, hactR i hm, hm]
        have hni := hfix' i hfixi
        simp only [Restriction.isFree, Option.isNone_eq_false_iff, Option.isSome_iff_exists] at hni
        rcases hni with ⟨b, hb⟩
        have hb' : ρ' i = some b := hb
        rw [hx i b hb']
        simp [hx0, Restriction.apply, hb']
    rcases hRconst with ⟨b₀, hb₀⟩
    refine ⟨ρ', hext', hcent', ?_, hrightConst ρ' b₀ hLaff hb₀, hweight u10 ?_ h10⟩
    · intro i hi; exact hunt' i (by simp [fixM, aFree, hi])
    · intro i hi; exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hi).1).1
  · -- Bucket u01: L becomes constant
    let fixM : Fin n → Bool := fun i => aFree i && !u01 i
    let ρ' := extendCentralPred ρ fixM
    have ⟨hext', hcent', hfix', hunt'⟩ := extendCentralPred_spec ρ fixM hcent
    have hRaff : IsAffineOn R ρ' := isAffineOn_of_extends hext' ⟨cR, mR, hfR, heR⟩
    have hLconst : ∃ a₀, ∀ x, ρ'.Matches x → L x = a₀ := by
      let hx0 := ρ'.apply (fun _ => false)
      refine ⟨L hx0, fun x hx => ?_⟩
      rw [heL x (Restriction.matches_of_extends hext' hx),
          heL hx0 (Restriction.matches_of_extends hext' (Restriction.matches_apply _ _))]
      congr 1; rw [xorMask_eq_listXor, xorMask_eq_listXor]
      apply listXor_congr; intro i _
      cases hm : mL i
      · simp
      · have hfixi : fixM i = true := by
          simp [fixM, aFree, u01, hfL i hm, hactL i hm, hm]
        have hni := hfix' i hfixi
        simp only [Restriction.isFree, Option.isNone_eq_false_iff, Option.isSome_iff_exists] at hni
        rcases hni with ⟨b, hb⟩
        have hb' : ρ' i = some b := hb
        rw [hx i b hb']
        simp [hx0, Restriction.apply, hb']
    rcases hLconst with ⟨a₀, ha₀⟩
    refine ⟨ρ', hext', hcent', ?_, hleftConst ρ' a₀ ha₀ hRaff, hweight u01 ?_ h01⟩
    · intro i hi; exact hunt' i (by simp [fixM, aFree, hi])
    · intro i hi; exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hi).1).1
  · -- Bucket u11: L and R have identical support mask on free variables
    let fixM : Fin n → Bool := fun i => aFree i && !u11 i
    let ρ' := extendCentralPred ρ fixM
    have ⟨hext', hcent', hfix', hunt'⟩ := extendCentralPred_spec ρ fixM hcent
    let mShared : Fin n → Bool := fun i => mL i && ρ'.isFree i
    have hmEq : ∀ i, (mR i && ρ'.isFree i) = mShared i := by
      intro i
      dsimp only [mShared]
      by_cases hfi : ρ'.isFree i = true
      · simp only [hfi, Bool.and_true]
        cases hmL : mL i <;> cases hmR : mR i
        · rfl
        · exfalso
          have hfx : fixM i = true := by
            simp [fixM, aFree, u11, hfR i hmR, hactR i hmR, hmL, hmR]
          have hnf : ρ'.isFree i = false := hfix' i hfx
          rw [hfi] at hnf; cases hnf
        · exfalso
          have hfx : fixM i = true := by
            simp [fixM, aFree, u11, hfL i hmL, hactL i hmL, hmL, hmR]
          have hnf : ρ'.isFree i = false := hfix' i hfx
          rw [hfi] at hnf; cases hnf
        · rfl
      · have hff : ρ'.isFree i = false := by cases h : ρ'.isFree i <;> simp_all
        simp [hff]
    let fixedVal : Fin n → Bool := fun i => match ρ' i with | some b => b | none => false
    let cL' := xor cL (xorMask (fun i => mL i && !ρ'.isFree i) fixedVal)
    let cR' := xor cR (xorMask (fun i => mR i && !ρ'.isFree i) fixedVal)
    have hL' : ∀ x, ρ'.Matches x → L x = xor cL' (xorMask mShared x) := by
      intro x hx
      rw [heL x (Restriction.matches_of_extends hext' hx)]
      have hsp : mL = fun i => xor (mL i && ρ'.isFree i) (mL i && !ρ'.isFree i) := by
        funext i; cases mL i <;> cases ρ'.isFree i <;> rfl
      have hfx : xorMask (fun i => mL i && !ρ'.isFree i) x =
          xorMask (fun i => mL i && !ρ'.isFree i) fixedVal := by
        rw [xorMask_eq_listXor, xorMask_eq_listXor]
        apply listXor_congr; intro i _
        cases hρ' : ρ' i with
        | none => simp [Restriction.isFree, hρ']
        | some b => simp [fixedVal, hρ', hx i b hρ']
      have hxm : xorMask mL x =
          xor (xorMask mShared x) (xorMask (fun i => mL i && !ρ'.isFree i) fixedVal) := by
        rw [← hfx, ← xorMask_xor_mask]
        exact congrArg (fun m => xorMask m x) hsp
      rw [hxm]
      simp only [cL']
      cases cL <;> cases xorMask mShared x <;>
        cases xorMask (fun i => mL i && !ρ'.isFree i) fixedVal <;> rfl
    have hR' : ∀ x, ρ'.Matches x → R x = xor cR' (xorMask mShared x) := by
      intro x hx
      rw [heR x (Restriction.matches_of_extends hext' hx)]
      have hsp : mR = fun i => xor (mR i && ρ'.isFree i) (mR i && !ρ'.isFree i) := by
        funext i; cases mR i <;> cases ρ'.isFree i <;> rfl
      have hfx : xorMask (fun i => mR i && !ρ'.isFree i) x =
          xorMask (fun i => mR i && !ρ'.isFree i) fixedVal := by
        rw [xorMask_eq_listXor, xorMask_eq_listXor]
        apply listXor_congr; intro i _
        cases hρ' : ρ' i with
        | none => simp [Restriction.isFree, hρ']
        | some b => simp [fixedVal, hρ', hx i b hρ']
      have hsh : (fun i => mR i && ρ'.isFree i) = mShared := funext hmEq
      have hxm : xorMask mR x =
          xor (xorMask mShared x) (xorMask (fun i => mR i && !ρ'.isFree i) fixedVal) := by
        rw [← hfx, ← hsh, ← xorMask_xor_mask]
        exact congrArg (fun m => xorMask m x) hsp
      rw [hxm]
      simp only [cR']
      cases cR <;> cases xorMask mShared x <;>
        cases xorMask (fun i => mR i && !ρ'.isFree i) fixedVal <;> rfl
    have hfm : ∀ i, mShared i = true → ρ'.isFree i = true := fun i hi =>
      ((Bool.and_eq_true _ _).mp hi).2
    refine ⟨ρ', hext', hcent', ?_, hdiag ρ' cL' cR' mShared hfm hL' hR', hweight u11 ?_ h11⟩
    · intro i hi; exact hunt' i (by simp [fixM, aFree, hi])
    · intro i hi; exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hi).1).1

/-! ## Section 3: Exact Integer-Scaled Occurrence Weight & Core FMP Structural Induction -/

/-- Exact integer-scaled occurrence weight `64^M * w(k)` where `w(0) = 1` and
`w(k) = 8 * 64^(-k)` for `k ≥ 1`. -/
def scaledWeight (M k : Nat) : Nat :=
  if k = 0 then 64 ^ M else 8 * 64 ^ (M - k)

/-- `scaledWeight M 0 = 64 ^ M`. -/
@[simp] theorem scaledWeight_zero (M : Nat) : scaledWeight M 0 = 64 ^ M := rfl

/-- Exact upper bound `scaledWeight M k ≤ 64 ^ M` whenever `k ≤ M`. -/
theorem scaledWeight_le_pow_of_le {M k : Nat} (hk : k ≤ M) : scaledWeight M k ≤ 64 ^ M := by
  unfold scaledWeight
  split
  · exact Nat.le_refl _
  · rename_i hne
    have hle : M - k + 1 ≤ M := by omega
    have hpow : 64 ^ (M - k) * 64 ≤ 64 ^ M := by
      rw [← Nat.pow_succ]
      exact Nat.pow_le_pow_right (by omega) hle
    omega

/-- For `1 ≤ k ≤ M`, `8 * scaledWeight M k ≤ 64 ^ M`. -/
theorem eight_mul_scaledWeight_le_of_pos {M k : Nat} (hpos : 0 < k) (hk : k ≤ M) :
    8 * scaledWeight M k ≤ 64 ^ M := by
  have hne : k ≠ 0 := by omega
  simp only [scaledWeight, hne, ↓reduceIte]
  have hle : M - k + 1 ≤ M := by omega
  have hpow : 64 ^ (M - k) * 64 ≤ 64 ^ M := by
    rw [← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by omega) hle
  omega

/-- Monotonicity of `scaledWeight M k` in `k` (for `k₁ ≤ k₂ ≤ M`). -/
theorem scaledWeight_anti {M k₁ k₂ : Nat} (h12 : k₁ ≤ k₂) (h2M : k₂ ≤ M) :
    scaledWeight M k₂ ≤ scaledWeight M k₁ := by
  unfold scaledWeight
  by_cases h1 : k₁ = 0
  · subst h1
    simp only [↓reduceIte]
    exact scaledWeight_le_pow_of_le h2M
  · have h2 : k₂ ≠ 0 := by omega
    simp only [h1, h2, ↓reduceIte]
    exact Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by omega) (by omega))

/-- Exact scaling law for `scaledWeight`: multiplying by `64 ^ D` shifts `M` to `M + D`. -/
theorem scaledWeight_mul_pow {M k : Nat} (hk : k ≤ M) (D : Nat) :
    scaledWeight M k * 64 ^ D = scaledWeight (M + D) k := by
  unfold scaledWeight
  split
  · rw [Nat.pow_add]
  · have hsub : M - k + D = M + D - k := by omega
    rw [Nat.mul_assoc, ← Nat.pow_add, hsub]

/-- Exact multiplicativity of `scaledWeight` for disjoint/shared occurrences:
- if `a = 0` or `b = 0`: `scaledWeight M₁ a * scaledWeight M₂ b = scaledWeight (M₁ + M₂) (a + b)`;
- if `a > 0` and `b > 0`: `scaledWeight M₁ a * scaledWeight M₂ b = 8 * scaledWeight (M₁ + M₂) (a + b)`. -/
theorem scaledWeight_mul_eq {M₁ M₂ a b : Nat} (ha : a ≤ M₁) (hb : b ≤ M₂) :
    scaledWeight M₁ a * scaledWeight M₂ b =
      (if 0 < a ∧ 0 < b then 8 else 1) * scaledWeight (M₁ + M₂) (a + b) := by
  by_cases ha0 : a = 0
  · subst ha0
    simp only [Nat.lt_irrefl, false_and, ↓reduceIte, Nat.one_mul, Nat.zero_add, scaledWeight_zero]
    rw [Nat.mul_comm, scaledWeight_mul_pow hb M₁, Nat.add_comm]
  · by_cases hb0 : b = 0
    · subst hb0
      simp only [Nat.lt_irrefl, and_false, ↓reduceIte, Nat.one_mul, Nat.add_zero, scaledWeight_zero]
      exact scaledWeight_mul_pow ha M₂
    · have hpos : 0 < a ∧ 0 < b := ⟨by omega, by omega⟩
      have hab : a + b ≠ 0 := by omega
      simp only [hpos, and_self, ↓reduceIte, scaledWeight, ha0, hb0, hab]
      have hsub : M₁ - a + (M₂ - b) = M₁ + M₂ - (a + b) := by omega
      calc 8 * 64 ^ (M₁ - a) * (8 * 64 ^ (M₂ - b))
          = 8 * (8 * (64 ^ (M₁ - a) * 64 ^ (M₂ - b))) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (64 ^ (M₁ - a)) 8, ← Nat.mul_assoc, Nat.mul_assoc]
        _ = 8 * (8 * 64 ^ (M₁ + M₂ - (a + b))) := by rw [← Nat.pow_add, hsub]

/-- Helper for the AND-type gate case when side `B` (exclusive to `R`) carries at least `1/4`
of the active target weight `T = T_A + T_B + T_C`. -/
private theorem andType_heavy_right_step {n : Nat}
    (L R : B2Form n) (p q r : Bool) (ρ₀ : Restriction n) (hcent₀ : ρ₀.IsCentral true)
    (w : Fin n → Nat)
    (ihL : ∀ (ρ : Restriction n) (w' : Fin n → Nat), ρ.IsCentral true →
      ∃ ρ' : Restriction n,
        ρ'.Extends ρ ∧ ρ'.IsCentral true ∧
        (∀ i, L.occCount i = 0 → ρ' i = ρ i) ∧
        IsAffineOn L.eval ρ' ∧
        sumFree (fun i => w' i * scaledWeight L.leafSize (L.occCount i)) ρ ≤
          64 ^ L.leafSize * sumFree w' ρ')
    (ihR : ∀ (ρ : Restriction n) (w' : Fin n → Nat), ρ.IsCentral true →
      ∃ ρ' : Restriction n,
        ρ'.Extends ρ ∧ ρ'.IsCentral true ∧
        (∀ i, R.occCount i = 0 → ρ' i = ρ i) ∧
        IsAffineOn R.eval ρ' ∧
        sumFree (fun i => w' i * scaledWeight R.leafSize (R.occCount i)) ρ ≤
          64 ^ R.leafSize * sumFree w' ρ')
    (hBheavy :
      let M := L.leafSize + R.leafSize
      let T := sumMask (fun i => ρ₀.isFree i && decide (0 < L.occCount i + R.occCount i))
                 (fun i => w i * scaledWeight M (L.occCount i + R.occCount i))
      let TB := sumMask (fun i => ρ₀.isFree i && decide (L.occCount i = 0) && decide (0 < R.occCount i))
                  (fun i => w i * scaledWeight M (L.occCount i + R.occCount i))
      T ≤ 4 * TB) :
    ∃ ρ' : Restriction n,
      ρ'.Extends ρ₀ ∧ ρ'.IsCentral true ∧
      (∀ i, L.occCount i + R.occCount i = 0 → ρ' i = ρ₀ i) ∧
      IsAffineOn (fun x => (B2GateClass.andType p q r).eval (L.eval x) (R.eval x)) ρ' ∧
      sumFree (fun i => w i * scaledWeight (L.leafSize + R.leafSize) (L.occCount i + R.occCount i)) ρ₀ ≤
        64 ^ (L.leafSize + R.leafSize) * sumFree w ρ' := by
  let M₁ := L.leafSize
  let M₂ := R.leafSize
  let M := M₁ + M₂
  let isU : Fin n → Bool := fun i => ρ₀.isFree i && decide (L.occCount i + R.occCount i = 0)
  let isAct : Fin n → Bool := fun i => ρ₀.isFree i && decide (0 < L.occCount i + R.occCount i)
  let isB : Fin n → Bool := fun i => ρ₀.isFree i && decide (L.occCount i = 0) && decide (0 < R.occCount i)
  let T := sumMask isAct (fun i => w i * scaledWeight M (L.occCount i + R.occCount i))
  let TB := sumMask isB (fun i => w i * scaledWeight M (L.occCount i + R.occCount i))
  have hUsplit :
      sumFree (fun i => w i * scaledWeight M (L.occCount i + R.occCount i)) ρ₀ =
        64 ^ M * sumMask isU w + T := by
    rw [sumFree_split _ ρ₀ (fun i => decide (L.occCount i + R.occCount i = 0))]
    congr 1
    · rw [sumMask, sumMask, ← finSum_mul_left]
      apply finSum_congr; intro i
      by_cases hf : ρ₀.isFree i = true
      · by_cases hz : L.occCount i + R.occCount i = 0
        · have hL0 : L.occCount i = 0 := by omega
          have hR0 : R.occCount i = 0 := by omega
          simp [isU, hf, hL0, hR0, scaledWeight, Nat.mul_comm]
        · have hne : ¬ (L.occCount i = 0 ∧ R.occCount i = 0) := by omega
          simp [isU, hf, hne]
      · have hff : ρ₀.isFree i = false := by cases h : ρ₀.isFree i <;> simp_all
        simp [isU, hff]
    · dsimp only [T, sumMask]
      apply finSum_congr; intro i
      by_cases hf : ρ₀.isFree i = true
      · by_cases hz : L.occCount i + R.occCount i = 0
        · have hL0 : L.occCount i = 0 := by omega
          have hR0 : R.occCount i = 0 := by omega
          simp [isAct, hf, hL0, hR0]
        · have hne : ¬ (L.occCount i = 0 ∧ R.occCount i = 0) := by omega
          have hpos : 0 < L.occCount i + R.occCount i := by omega
          simp [isAct, hf, hne, hpos]
      · have hff : ρ₀.isFree i = false := by cases h : ρ₀.isFree i <;> simp_all
        simp [isAct, hff]
  have h8TB : 8 * TB ≤ 64 ^ M * sumMask isB w := by
    dsimp only [TB]
    rw [sumMask, sumMask, ← finSum_mul_left, ← finSum_mul_left]
    apply finSum_le_finSum; intro i
    cases hbi : isB i
    · simp
    · simp only [↓reduceIte]
      have hpos : 0 < L.occCount i + R.occCount i := by
        have h := ((Bool.and_eq_true _ _).mp hbi).2
        have h' := of_decide_eq_true h
        omega
      have hleM : L.occCount i + R.occCount i ≤ M :=
        Nat.add_le_add (L.occCount_le_leafSize i) (R.occCount_le_leafSize i)
      have h8 := eight_mul_scaledWeight_le_of_pos hpos hleM
      calc 8 * (w i * scaledWeight M (L.occCount i + R.occCount i))
          = w i * (8 * scaledWeight M (L.occCount i + R.occCount i)) := by
            rw [Nat.mul_left_comm]
        _ ≤ w i * 64 ^ M := Nat.mul_le_mul_left (w i) h8
        _ = 64 ^ M * w i := Nat.mul_comm _ _
  have hBheavy' : T ≤ 4 * TB := hBheavy
  -- Check `finCount isB`: 0, 1, or ≥ 2
  by_cases hB0 : finCount isB = 0
  · have hallB : ∀ i, isB i = false := (finCount_eq_zero_iff isB).mp hB0
    have hTB0 : TB = 0 := by
      dsimp only [TB]
      rw [sumMask, finSum_congr (g := fun _ => 0)]
      · exact finSum_zero
      · intro i; simp [hallB i]
    have hT0 : T = 0 := by omega
    let ρ' := extendCentralPred ρ₀ isAct
    have ⟨hext', hcent', hfix', hunt'⟩ := extendCentralPred_spec ρ₀ isAct hcent₀
    have hconst : IsAffineOn (fun x => (B2GateClass.andType p q r).eval (L.eval x) (R.eval x)) ρ' := by
      let x0 := ρ'.apply (fun _ => false)
      refine ⟨(B2GateClass.andType p q r).eval (L.eval x0) (R.eval x0), fun _ => false,
        fun _ h => Bool.noConfusion h, fun x hx => ?_⟩
      simp only [xorMask_false_mask, Bool.xor_false]
      have hEq : ∀ (ψ : B2Form n), (∀ i, ψ.occCount i ≤ L.occCount i + R.occCount i) →
          ψ.eval x = ψ.eval x0 := by
        intro ψ hψ
        apply B2Form.eval_eq_of_occCount_zero
        intro j hj
        have hpos : 0 < L.occCount j + R.occCount j := by have := hψ j; omega
        cases hf0 : ρ₀.isFree j
        · simp only [Restriction.isFree, Option.isNone_eq_false_iff, Option.isSome_iff_exists] at hf0
          rcases hf0 with ⟨b, hb⟩
          have hb' : ρ' j = some b := hext' j b hb
          rw [hx j b hb']; simp [x0, Restriction.apply, hb']
        · have hactj : isAct j = true := by simp [isAct, hf0, hpos]
          have hnf := hfix' j hactj
          simp only [Restriction.isFree, Option.isNone_eq_false_iff, Option.isSome_iff_exists] at hnf
          rcases hnf with ⟨b, hb⟩
          have hb' : ρ' j = some b := hb
          rw [hx j b hb']; simp [x0, Restriction.apply, hb']
      rw [hEq L (fun i => Nat.le_add_right _ _), hEq R (fun i => Nat.le_add_left _ _)]
    have hUfree : sumMask isU w ≤ sumFree w ρ' := by
      apply sumMask_le_sumFree
      intro i hi
      have hfi := ((Bool.and_eq_true _ _).mp hi).1
      have hz := of_decide_eq_true ((Bool.and_eq_true _ _).mp hi).2
      have hna : isAct i = false := by simp [isAct, hz]
      have hρ' : ρ' i = ρ₀ i := hunt' i hna
      rw [Restriction.isFree, hρ']
      exact hfi
    refine ⟨ρ', hext', hcent', ?_, hconst, ?_⟩
    · intro i hi; exact hunt' i (by simp [isAct, hi])
    · rw [hUsplit, hT0, Nat.add_zero]
      exact Nat.mul_le_mul_left (64 ^ M) hUfree
  · by_cases hB1 : finCount isB = 1
    · rcases exists_of_finCount_pos isB (by omega) with ⟨vB, hvB⟩
      have hOnlyB : ∀ j, isB j = true → j = vB := by
        intro j hj
        by_cases hne : j = vB
        · exact hne
        · exfalso
          have hdec := finCount_update_false isB vB hvB
          have hpos : 0 < finCount (fun k => if k = vB then false else isB k) :=
            finCount_pos_of_mem (fun k => if k = vB then false else isB k) (i := j) (by simp [hne, hj])
          omega
      let fixM : Fin n → Bool := fun i => isAct i && !isB i
      let ρ' := extendCentralPred ρ₀ fixM
      have ⟨hext', hcent', hfix', hunt'⟩ := extendCentralPred_spec ρ₀ fixM hcent₀
      have haff : IsAffineOn (fun x => (B2GateClass.andType p q r).eval (L.eval x) (R.eval x)) ρ' := by
        let x0 := ρ'.apply (fun _ => false)
        let x1 := ρ'.apply (fun _ => true)
        have hvBfree : ρ' vB = none := by
          have h1 : ρ' vB = ρ₀ vB := hunt' vB (by simp [fixM, hvB])
          rw [h1]
          exact Option.isNone_iff_eq_none.mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hvB).1).1
        have hDep : ∀ (ψ : B2Form n), (∀ i, ψ.occCount i ≤ L.occCount i + R.occCount i) →
            ∀ x, ρ'.Matches x → ψ.eval x = if x vB then ψ.eval x1 else ψ.eval x0 := by
          intro ψ hψ x hx
          cases hxv : x vB <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · apply B2Form.eval_eq_of_occCount_zero
            intro j hj
            by_cases hjv : j = vB
            · subst hjv; simp [x0, Restriction.apply, hvBfree, hxv]
            · have hpos : 0 < L.occCount j + R.occCount j := by have := hψ j; omega
              cases hf0 : ρ₀.isFree j
              · simp only [Restriction.isFree, Option.isNone_eq_false_iff, Option.isSome_iff_exists] at hf0
                rcases hf0 with ⟨b, hb⟩
                have hb' : ρ' j = some b := hext' j b hb
                rw [hx j b hb']; simp [x0, Restriction.apply, hb']
              · have hnb : isB j = false := by
                  cases hbj : isB j
                  · rfl
                  · exact False.elim (hjv (hOnlyB j hbj))
                have hnf := hfix' j (by simp [fixM, isAct, hf0, hpos, hnb])
                simp only [Restriction.isFree, Option.isNone_eq_false_iff, Option.isSome_iff_exists] at hnf
                rcases hnf with ⟨b, hb⟩
                have hb' : ρ' j = some b := hb
                rw [hx j b hb']; simp [x0, Restriction.apply, hb']
          · apply B2Form.eval_eq_of_occCount_zero
            intro j hj
            by_cases hjv : j = vB
            · subst hjv; simp [x1, Restriction.apply, hvBfree, hxv]
            · have hpos : 0 < L.occCount j + R.occCount j := by have := hψ j; omega
              cases hf0 : ρ₀.isFree j
              · simp only [Restriction.isFree, Option.isNone_eq_false_iff, Option.isSome_iff_exists] at hf0
                rcases hf0 with ⟨b, hb⟩
                have hb' : ρ' j = some b := hext' j b hb
                rw [hx j b hb']; simp [x1, Restriction.apply, hb']
              · have hnb : isB j = false := by
                  cases hbj : isB j
                  · rfl
                  · exact False.elim (hjv (hOnlyB j hbj))
                have hnf := hfix' j (by simp [fixM, isAct, hf0, hpos, hnb])
                simp only [Restriction.isFree, Option.isNone_eq_false_iff, Option.isSome_iff_exists] at hnf
                rcases hnf with ⟨b, hb⟩
                have hb' : ρ' j = some b := hb
                rw [hx j b hb']; simp [x1, Restriction.apply, hb']
        let f := fun x => (B2GateClass.andType p q r).eval (L.eval x) (R.eval x)
        have hfChar : ∀ x, ρ'.Matches x → f x = if x vB then f x1 else f x0 := by
          intro x hx
          dsimp only [f]
          rw [hDep L (fun i => Nat.le_add_right _ _) x hx,
              hDep R (fun i => Nat.le_add_left _ _) x hx]
          cases x vB <;> rfl
        by_cases h01 : f x0 = f x1
        · refine ⟨f x0, fun _ => false, fun _ h => Bool.noConfusion h, fun x hx => ?_⟩
          change f x = xor (f x0) (xorMask (fun _ => false) x)
          rw [hfChar x hx]; cases x vB <;> simp [h01]
        · rcases isAffineOn_xor_const (isAffineOn_var vB ρ') (f x0) with ⟨c, m, hfm, hme⟩
          refine ⟨c, m, hfm, fun x hx => ?_⟩
          change f x = xor c (xorMask m x)
          have hmx : xor (x vB) (f x0) = xor c (xorMask m x) := hme x hx
          rw [hfChar x hx, ← hmx]
          cases hxv : x vB
          · simp
          · simp only [↓reduceIte, Bool.true_xor]
            cases h0 : f x0 <;> cases h1 : f x1
            · exact False.elim (h01 (h0.trans h1.symm))
            · rfl
            · rfl
            · exact False.elim (h01 (h0.trans h1.symm))
      have hUBdisj : ∀ i, isU i = true → isB i = false := by
        intro i hi
        have hz := of_decide_eq_true ((Bool.and_eq_true _ _).mp hi).2
        simp only [isB]
        have hzr : R.occCount i = 0 := by omega
        simp [hzr]
      have hUBfree : sumMask isU w + sumMask isB w ≤ sumFree w ρ' := by
        rw [← sumMask_add_disjoint w hUBdisj]
        apply sumMask_le_sumFree
        intro i hi
        rcases (Bool.or_eq_true _ _).mp hi with hu | hb
        · have hfi := ((Bool.and_eq_true _ _).mp hu).1
          have hz := of_decide_eq_true ((Bool.and_eq_true _ _).mp hu).2
          have hρ' : ρ' i = ρ₀ i := hunt' i (by simp [fixM, isAct, hz])
          rw [Restriction.isFree, hρ']
          exact hfi
        · have hfi := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hb).1).1
          have hρ' : ρ' i = ρ₀ i := hunt' i (by simp [fixM, hb])
          rw [Restriction.isFree, hρ']
          exact hfi
      refine ⟨ρ', hext', hcent', ?_, haff, ?_⟩
      · intro i hi; exact hunt' i (by simp [fixM, isAct, hi])
      · change sumFree (fun i => w i * scaledWeight M (L.occCount i + R.occCount i)) ρ₀ ≤
          64 ^ M * sumFree w ρ'
        rw [hUsplit]
        have hmul : 64 ^ M * sumMask isU w + 64 ^ M * sumMask isB w ≤ 64 ^ M * sumFree w ρ' := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left (64 ^ M) hUBfree
        omega
    · -- `|B| ≥ 2`: run `ihL` with `μ_i = w i * scaledWeight M₂ (R.occCount i)`
      have hBge2 : 2 ≤ finCount isB := by omega
      let μ : Fin n → Nat := fun i => w i * scaledWeight M₂ (R.occCount i)
      rcases ihL ρ₀ μ hcent₀ with ⟨ρ₁, hext₁, hcent₁, hunt₁, ⟨cL, mL, hfL, heL⟩, hpay₁⟩
      -- Case split on whether `mL` is empty (L is constant) or nonempty (kill L via Option 1!)
      by_cases hmL0 : finCount mL = 0
      · have hallm : ∀ i, mL i = false := (finCount_eq_zero_iff mL).mp hmL0
        have hLconst : ∀ x, ρ₁.Matches x → L.eval x = cL := by
          intro x hx
          rw [heL x hx]
          have hxm : xorMask mL x = false := by
            rw [xorMask_eq_listXor, listXor_congr (g := fun _ => false)]
            · exact listXor_false _
            · intro i _; simp [hallm i]
          simp [hxm]
        by_cases hkill : cL = p
        · -- Subcase A: `L ≡ p` (killing value!) -> `φ ≡ r` (constant!) on `ρ₁`!
          have haff : IsAffineOn (fun x => (B2GateClass.andType p q r).eval (L.eval x) (R.eval x)) ρ₁ := by
            refine ⟨r, fun _ => false, fun _ h => Bool.noConfusion h, fun x hx => ?_⟩
            dsimp only
            rw [hLconst x hx, hkill, andType_kill_left, xorMask_false_mask, Bool.xor_false]
          have hpay : sumFree (fun i => w i * scaledWeight M (L.occCount i + R.occCount i)) ρ₀ ≤
              64 ^ M * sumFree w ρ₁ := by
            have hstep1 : sumFree (fun i => w i * scaledWeight M (L.occCount i + R.occCount i)) ρ₀ ≤
                sumFree (fun i => μ i * scaledWeight M₁ (L.occCount i)) ρ₀ := by
              apply sumFree_le_of_le
              intro i _
              simp only [μ, Nat.mul_assoc]
              apply Nat.mul_le_mul_left (w i)
              rw [Nat.mul_comm, scaledWeight_mul_eq (L.occCount_le_leafSize i) (R.occCount_le_leafSize i)]
              split <;> simp [M, M₁, M₂]
              · exact Nat.le_mul_of_pos_left _ (by omega)
            have hstep2 : sumFree μ ρ₁ ≤ 64 ^ M₂ * sumFree w ρ₁ := by
              rw [← sumFree_mul_left]
              apply sumFree_le_of_le
              intro i _
              simp only [μ]
              rw [Nat.mul_comm (64 ^ M₂)]
              exact Nat.mul_le_mul_left (w i) (scaledWeight_le_pow_of_le (R.occCount_le_leafSize i))
            have hmul := Nat.mul_le_mul_left (64 ^ M₁) hstep2
            rw [← Nat.mul_assoc, ← Nat.pow_add] at hmul
            exact Nat.le_trans hstep1 (Nat.le_trans hpay₁ hmul)
          refine ⟨ρ₁, hext₁, hcent₁, ?_, haff, hpay⟩
          intro i hi
          exact hunt₁ i (by omega)
        · -- Subcase B: `L ≡ !p` (non-killing value!) -> apply `ihR` to `R` starting from `ρ₁`!
          have hcp : cL = !p := by cases cL <;> cases p <;> simp_all
          rcases ihR ρ₁ w hcent₁ with ⟨ρ₂, hext₂, hcent₂, hunt₂, hRaff, hpay₂⟩
          have haff : IsAffineOn (fun x => (B2GateClass.andType p q r).eval (L.eval x) (R.eval x)) ρ₂ := by
            rcases isAffineOn_xor_const hRaff (xor q r) with ⟨c', m', hfm', hme'⟩
            refine ⟨c', m', hfm', fun x hx => ?_⟩
            dsimp only
            rw [hLconst x (Restriction.matches_of_extends hext₂ hx), hcp,
                andType_nonkill_left, ← hme' x hx]
          have hpay : sumFree (fun i => w i * scaledWeight M (L.occCount i + R.occCount i)) ρ₀ ≤
              64 ^ M * sumFree w ρ₂ := by
            have hstep1 : sumFree (fun i => w i * scaledWeight M (L.occCount i + R.occCount i)) ρ₀ ≤
                sumFree (fun i => μ i * scaledWeight M₁ (L.occCount i)) ρ₀ := by
              apply sumFree_le_of_le
              intro i _
              simp only [μ, Nat.mul_assoc]
              apply Nat.mul_le_mul_left (w i)
              rw [Nat.mul_comm, scaledWeight_mul_eq (L.occCount_le_leafSize i) (R.occCount_le_leafSize i)]
              split <;> simp [M, M₁, M₂]
              · exact Nat.le_mul_of_pos_left _ (by omega)
            have hmul := Nat.mul_le_mul_left (64 ^ M₁) hpay₂
            rw [← Nat.mul_assoc, ← Nat.pow_add] at hmul
            exact Nat.le_trans hstep1 (Nat.le_trans hpay₁ hmul)
          refine ⟨ρ₂, Restriction.extends_trans hext₂ hext₁, hcent₂, ?_, haff, hpay⟩
          intro i hi
          rw [hunt₂ i (by omega), hunt₁ i (by omega)]
      · -- Subcase C: `mL` is nonempty! Kill `L` to `p` using `affine_force_const_on_support`
        -- and balance with minimum-weight `vMin ∈ B`!
        rcases exists_of_finCount_pos mL (by omega) with ⟨vStar, hvStar⟩
        rcases affine_force_const_on_support hcent₁ hfL heL hvStar p with
          ⟨ρ₂, bStar, hext₂, hcent₂, hvStarNone, hkeep₂, hforce⟩
        rcases exists_minWeight_in_mask isB w hBge2 with ⟨vMin, hvMinB, hminHalf⟩
        have hvMinL0 : L.occCount vMin = 0 :=
          of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hvMinB).1).2
        have hvStarLpos : 0 < L.occCount vStar := mask_true_implies_occCount_pos hfL heL hvStar
        have hne : vMin ≠ vStar := fun h => by rw [h] at hvMinL0; omega
        have hvMinFree0 : ρ₀ vMin = none :=
          Option.isNone_iff_eq_none.mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hvMinB).1).1
        have hvMinFree1 : ρ₁ vMin = none := by rw [hunt₁ vMin hvMinL0]; exact hvMinFree0
        have hvMinMaskF : mL vMin = false := by
          cases hm : mL vMin
          · rfl
          · exfalso
            have hpos := mask_true_implies_occCount_pos hfL heL hm
            omega
        have hvMinFree2 : ρ₂ vMin = none := by rw [hkeep₂ vMin hvMinMaskF]; exact hvMinFree1
        let ρ₃ := fixOneAndBalance ρ₂ vStar vMin bStar
        have ⟨hext₃, hcent₃, hvStar3, hkeep₃⟩ :=
          fixOneAndBalance_spec hcent₂ hvStarNone hvMinFree2 hne bStar
        have haff : IsAffineOn (fun x => (B2GateClass.andType p q r).eval (L.eval x) (R.eval x)) ρ₃ := by
          refine ⟨r, fun _ => false, fun _ h => Bool.noConfusion h, fun x hx => ?_⟩
          dsimp only
          have hxm : (ρ₂.set vStar bStar).Matches x := by
            intro j b hj
            simp only [Restriction.set] at hj
            by_cases hjv : j = vStar
            · subst j
              simp only [↓reduceIte, Option.some.injEq] at hj
              rw [← hj]
              exact hx vStar bStar hvStar3
            · simp only [hjv, ↓reduceIte] at hj
              exact hx j b (hext₃ j b hj)
          rw [hforce x hxm, andType_kill_left, xorMask_false_mask, Bool.xor_false]
        have hUntouch : ∀ i, L.occCount i + R.occCount i = 0 → ρ₃ i = ρ₀ i := by
          intro i hi
          have hLi : L.occCount i = 0 := by omega
          have hRi : R.occCount i = 0 := by omega
          have hneS : i ≠ vStar := fun h => by rw [h] at hLi; omega
          have hneM : i ≠ vMin := fun h => by
            have hpos := of_decide_eq_true ((Bool.and_eq_true _ _).mp hvMinB).2
            rw [h] at hRi; omega
          have hmi : mL i = false := by
            cases hm : mL i
            · rfl
            · exfalso; have := mask_true_implies_occCount_pos hfL heL hm; omega
          have h32 : ρ₃ i = ρ₂ i := hkeep₃ i hneS hneM
          rw [h32, hkeep₂ i hmi, hunt₁ i hLi]
        let isBRest : Fin n → Bool := fun j => isB j && decide (j ≠ vMin)
        have hUBdisj : ∀ i, isU i = true → isBRest i = false := by
          intro i hi
          have hz := of_decide_eq_true ((Bool.and_eq_true _ _).mp hi).2
          have hzr : R.occCount i = 0 := by omega
          simp [isBRest, isB, hzr]
        have hUBfree : sumMask isU w + sumMask isBRest w ≤ sumFree w ρ₃ := by
          rw [← sumMask_add_disjoint w hUBdisj]
          apply sumMask_le_sumFree
          intro i hi
          rcases (Bool.or_eq_true _ _).mp hi with hu | hb
          · have hfi := ((Bool.and_eq_true _ _).mp hu).1
            have hz := of_decide_eq_true ((Bool.and_eq_true _ _).mp hu).2
            rw [Restriction.isFree, hUntouch i hz]
            exact hfi
          · have hbB := ((Bool.and_eq_true _ _).mp hb).1
            have hneM : i ≠ vMin := of_decide_eq_true ((Bool.and_eq_true _ _).mp hb).2
            have hLi : L.occCount i = 0 :=
              of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hbB).1).2
            have hfi0 := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hbB).1).1
            have hneS : i ≠ vStar := fun h => by rw [h] at hLi; omega
            have hmi : mL i = false := by
              cases hm : mL i
              · rfl
              · exfalso; have := mask_true_implies_occCount_pos hfL heL hm; omega
            have h32 : ρ₃ i = ρ₂ i := hkeep₃ i hneS hneM
            rw [Restriction.isFree, h32, hkeep₂ i hmi, hunt₁ i hLi]
            exact hfi0
        refine ⟨ρ₃, Restriction.extends_trans hext₃ (Restriction.extends_trans hext₂ hext₁),
          hcent₃, hUntouch, haff, ?_⟩
        change sumFree (fun i => w i * scaledWeight M (L.occCount i + R.occCount i)) ρ₀ ≤
          64 ^ M * sumFree w ρ₃
        rw [hUsplit]
        have hmul1 : 64 ^ M * sumMask isU w + 64 ^ M * sumMask isBRest w ≤ 64 ^ M * sumFree w ρ₃ := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left (64 ^ M) hUBfree
        have hmul2 : 64 ^ M * sumMask isB w ≤ 2 * (64 ^ M * sumMask isBRest w) := by
          rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left (64 ^ M) hminHalf
        omega

/-- **Main Structural Induction of Fischer–Meyer–Paterson (1982) (Weighted Form):**
Every `B_2` formula `φ` extends any central restriction `ρ₀` (`ecc ∈ {0, 1}`), touching only
variables occurring in `φ`, to a central restriction `ρ` on which `φ.eval` is affine and
`64 ^ φ.leafSize * sumFree w ρ ≥ sumFree (fun i => w i * scaledWeight φ.leafSize (φ.occCount i)) ρ₀`. -/
theorem fmp82_weighted_affine_central_restriction {n : Nat} (φ : B2Form n) :
    ∀ (ρ₀ : Restriction n) (w : Fin n → Nat), ρ₀.IsCentral true →
      ∃ ρ : Restriction n,
        ρ.Extends ρ₀ ∧ ρ.IsCentral true ∧
        (∀ i, φ.occCount i = 0 → ρ i = ρ₀ i) ∧
        IsAffineOn φ.eval ρ ∧
        sumFree (fun i => w i * scaledWeight φ.leafSize (φ.occCount i)) ρ₀ ≤
          64 ^ φ.leafSize * sumFree w ρ := by
  induction φ with
  | const b =>
    intro ρ₀ w hcent₀
    refine ⟨ρ₀, Restriction.extends_refl ρ₀, hcent₀, fun _ _ => rfl, isAffineOn_const b ρ₀, ?_⟩
    simp [B2Form.leafSize, B2Form.occCount]
  | var j =>
    intro ρ₀ w hcent₀
    refine ⟨ρ₀, Restriction.extends_refl ρ₀, hcent₀, fun _ _ => rfl, isAffineOn_var j ρ₀, ?_⟩
    rw [← sumFree_mul_left]
    apply sumFree_le_of_le
    intro i _
    rw [Nat.mul_comm (64 ^ (B2Form.var j).leafSize)]
    exact Nat.mul_le_mul_left (w i) (scaledWeight_le_pow_of_le (B2Form.occCount_le_leafSize _ i))
  | gate op L R ihL ihR =>
    intro ρ₀ w hcent₀
    have hspec : ∀ x, (B2Form.gate op L R).eval x =
        (classifyB2Op op).eval (L.eval x) (R.eval x) := fun x => (classifyB2Op_spec op _ _).symm
    cases hcls : classifyB2Op op with
    | constGate c =>
      refine ⟨ρ₀, Restriction.extends_refl ρ₀, hcent₀, fun _ _ => rfl, ?_, ?_⟩
      · rcases isAffineOn_const c ρ₀ with ⟨c', m', hfm', hme'⟩
        exact ⟨c', m', hfm', fun x hx => by rw [hspec x, hcls]; exact hme' x hx⟩
      · rw [← sumFree_mul_left]
        apply sumFree_le_of_le; intro i _
        rw [Nat.mul_comm (64 ^ _)]
        exact Nat.mul_le_mul_left (w i)
          (scaledWeight_le_pow_of_le (B2Form.occCount_le_leafSize (.gate op L R) i))
    | leftUnary flip =>
      rcases ihL ρ₀ w hcent₀ with ⟨ρ, hext, hcent, hunt, hLaff, hpay⟩
      refine ⟨ρ, hext, hcent, fun i hi => hunt i (by simp only [B2Form.occCount] at hi; omega), ?_, ?_⟩
      · rcases isAffineOn_xor_const hLaff flip with ⟨c', m', hfm', hme'⟩
        exact ⟨c', m', hfm', fun x hx => by rw [hspec x, hcls]; exact hme' x hx⟩
      · simp only [B2Form.leafSize, B2Form.occCount]
        have hstep : sumFree (fun i => w i * scaledWeight (L.leafSize + R.leafSize)
            (L.occCount i + R.occCount i)) ρ₀ ≤
            sumFree (fun i => w i * scaledWeight (L.leafSize + R.leafSize) (L.occCount i)) ρ₀ := by
          apply sumFree_le_of_le; intro i _
          exact Nat.mul_le_mul_left (w i)
            (scaledWeight_anti (Nat.le_add_right _ _)
              (Nat.add_le_add (L.occCount_le_leafSize i) (R.occCount_le_leafSize i)))
        have hsc : sumFree (fun i => w i * scaledWeight (L.leafSize + R.leafSize) (L.occCount i)) ρ₀ =
            sumFree (fun i => w i * scaledWeight L.leafSize (L.occCount i)) ρ₀ * 64 ^ R.leafSize := by
          rw [← sumFree_mul_right]
          apply finSum_congr; intro i
          cases ρ₀.isFree i
          · simp
          · simp [Nat.mul_assoc, scaledWeight_mul_pow (L.occCount_le_leafSize i) R.leafSize]
        rw [Nat.pow_add, Nat.mul_right_comm]
        exact Nat.le_trans hstep (by rw [hsc]; exact Nat.mul_le_mul_right (64 ^ R.leafSize) hpay)
    | rightUnary flip =>
      rcases ihR ρ₀ w hcent₀ with ⟨ρ, hext, hcent, hunt, hRaff, hpay⟩
      refine ⟨ρ, hext, hcent, fun i hi => hunt i (by simp only [B2Form.occCount] at hi; omega), ?_, ?_⟩
      · rcases isAffineOn_xor_const hRaff flip with ⟨c', m', hfm', hme'⟩
        exact ⟨c', m', hfm', fun x hx => by rw [hspec x, hcls]; exact hme' x hx⟩
      · simp only [B2Form.leafSize, B2Form.occCount]
        have hstep : sumFree (fun i => w i * scaledWeight (L.leafSize + R.leafSize)
            (L.occCount i + R.occCount i)) ρ₀ ≤
            sumFree (fun i => w i * scaledWeight (L.leafSize + R.leafSize) (R.occCount i)) ρ₀ := by
          apply sumFree_le_of_le; intro i _
          exact Nat.mul_le_mul_left (w i)
            (scaledWeight_anti (Nat.le_add_left _ _)
              (Nat.add_le_add (L.occCount_le_leafSize i) (R.occCount_le_leafSize i)))
        have hsc : sumFree (fun i => w i * scaledWeight (L.leafSize + R.leafSize) (R.occCount i)) ρ₀ =
            sumFree (fun i => w i * scaledWeight R.leafSize (R.occCount i)) ρ₀ * 64 ^ L.leafSize := by
          rw [← sumFree_mul_right]
          apply finSum_congr; intro i
          cases ρ₀.isFree i
          · simp
          · simp only [↓reduceIte, Nat.mul_assoc]
            rw [scaledWeight_mul_pow (R.occCount_le_leafSize i) L.leafSize, Nat.add_comm]
        rw [Nat.pow_add, Nat.mul_comm (64 ^ L.leafSize), Nat.mul_right_comm]
        exact Nat.le_trans hstep (by rw [hsc]; exact Nat.mul_le_mul_right (64 ^ L.leafSize) hpay)
    | xorGate flip =>
      let μ : Fin n → Nat := fun i => w i * scaledWeight R.leafSize (R.occCount i)
      rcases ihL ρ₀ μ hcent₀ with ⟨ρ₁, hext₁, hcent₁, hunt₁, hLaff₁, hpay₁⟩
      rcases ihR ρ₁ w hcent₁ with ⟨ρ₂, hext₂, hcent₂, hunt₂, hRaff₂, hpay₂⟩
      have hLaff₂ : IsAffineOn L.eval ρ₂ := isAffineOn_of_extends hext₂ hLaff₁
      refine ⟨ρ₂, Restriction.extends_trans hext₂ hext₁, hcent₂, ?_, ?_, ?_⟩
      · intro i hi
        simp only [B2Form.occCount] at hi
        rw [hunt₂ i (by omega), hunt₁ i (by omega)]
      · rcases isAffineOn_xor hLaff₂ hRaff₂ flip with ⟨c', m', hfm', hme'⟩
        exact ⟨c', m', hfm', fun x hx => by rw [hspec x, hcls]; exact hme' x hx⟩
      · simp only [B2Form.leafSize, B2Form.occCount]
        have hstep1 : sumFree (fun i => w i * scaledWeight (L.leafSize + R.leafSize)
            (L.occCount i + R.occCount i)) ρ₀ ≤
            sumFree (fun i => μ i * scaledWeight L.leafSize (L.occCount i)) ρ₀ := by
          apply sumFree_le_of_le; intro i _
          simp only [μ, Nat.mul_assoc]
          apply Nat.mul_le_mul_left (w i)
          rw [Nat.mul_comm, scaledWeight_mul_eq (L.occCount_le_leafSize i) (R.occCount_le_leafSize i)]
          split
          · exact Nat.le_mul_of_pos_left _ (by omega)
          · simp
        have hmul := Nat.mul_le_mul_left (64 ^ L.leafSize) hpay₂
        rw [← Nat.mul_assoc, ← Nat.pow_add] at hmul
        exact Nat.le_trans hstep1 (Nat.le_trans hpay₁ hmul)
    | andType p q r =>
      let M₁ := L.leafSize
      let M₂ := R.leafSize
      let M := M₁ + M₂
      let isAct : Fin n → Bool := fun i => ρ₀.isFree i && decide (0 < L.occCount i + R.occCount i)
      let isA : Fin n → Bool := fun i => ρ₀.isFree i && decide (0 < L.occCount i) && decide (R.occCount i = 0)
      let isB : Fin n → Bool := fun i => ρ₀.isFree i && decide (L.occCount i = 0) && decide (0 < R.occCount i)
      let isC : Fin n → Bool := fun i => ρ₀.isFree i && decide (0 < L.occCount i) && decide (0 < R.occCount i)
      let fT : Fin n → Nat := fun i => w i * scaledWeight M (L.occCount i + R.occCount i)
      let T := sumMask isAct fT
      let TA := sumMask isA fT
      let TB := sumMask isB fT
      let TC := sumMask isC fT
      have hTpart : T = TA + TB + TC := by
        dsimp only [T, TA, TB, TC]
        rw [sumMask, sumMask, sumMask, sumMask, ← finSum_add, ← finSum_add]
        apply finSum_congr; intro i
        cases hf : ρ₀.isFree i
        · simp [isAct, isA, isB, isC, hf]
        · cases hL : L.occCount i <;> cases hR : R.occCount i <;>
            simp [isAct, isA, isB, isC, hf, hL, hR]
      by_cases hBh : T ≤ 4 * TB
      · rcases andType_heavy_right_step L R p q r ρ₀ hcent₀ w ihL ihR hBh with
          ⟨ρ, hext, hcent, hunt, haff, hpay⟩
        refine ⟨ρ, hext, hcent, hunt, ?_, hpay⟩
        rcases haff with ⟨c', m', hfm', hme'⟩
        exact ⟨c', m', hfm', fun x hx => by rw [hspec x, hcls]; exact hme' x hx⟩
      · by_cases hAh : T ≤ 4 * TA
        · -- Symmetric case: swap L and R (`andType q p r`)!
          have hAh' :
              let M' := R.leafSize + L.leafSize
              let T' := sumMask (fun i => ρ₀.isFree i && decide (0 < R.occCount i + L.occCount i))
                          (fun i => w i * scaledWeight M' (R.occCount i + L.occCount i))
              let TA' := sumMask (fun i => ρ₀.isFree i && decide (R.occCount i = 0) && decide (0 < L.occCount i))
                           (fun i => w i * scaledWeight M' (R.occCount i + L.occCount i))
              T' ≤ 4 * TA' := by
            have heqT :
                sumMask (fun i => ρ₀.isFree i && decide (0 < R.occCount i + L.occCount i))
                  (fun i => w i * scaledWeight (R.leafSize + L.leafSize) (R.occCount i + L.occCount i)) = T := by
              dsimp only [T, sumMask, isAct, fT, M, M₁, M₂]
              apply finSum_congr; intro i
              have hc1 : R.occCount i + L.occCount i = L.occCount i + R.occCount i := Nat.add_comm _ _
              have hc2 : R.leafSize + L.leafSize = L.leafSize + R.leafSize := Nat.add_comm _ _
              simp [hc1, hc2]
            have heqA :
                sumMask (fun i => ρ₀.isFree i && decide (R.occCount i = 0) && decide (0 < L.occCount i))
                  (fun i => w i * scaledWeight (R.leafSize + L.leafSize) (R.occCount i + L.occCount i)) = TA := by
              dsimp only [TA, sumMask, isA, fT, M, M₁, M₂]
              apply finSum_congr; intro i
              have hc1 : R.occCount i + L.occCount i = L.occCount i + R.occCount i := Nat.add_comm _ _
              have hc2 : R.leafSize + L.leafSize = L.leafSize + R.leafSize := Nat.add_comm _ _
              by_cases hf : ρ₀.isFree i = true
              · simp [hf, hc1, hc2, Bool.and_comm]
              · have hff : ρ₀.isFree i = false := by cases h : ρ₀.isFree i <;> simp_all
                simp [hff]
            dsimp only
            rw [heqT, heqA]; exact hAh
          rcases andType_heavy_right_step R L q p r ρ₀ hcent₀ w ihR ihL hAh' with
            ⟨ρ, hext, hcent, hunt, haff, hpay⟩
          refine ⟨ρ, hext, hcent, ?_, ?_, ?_⟩
          · intro i hi; simp only [B2Form.occCount] at hi; exact hunt i (by omega)
          · rcases haff with ⟨c', m', hfm', hme'⟩
            refine ⟨c', m', hfm', fun x hx => ?_⟩
            rw [hspec x, hcls]
            have hswap : (B2GateClass.andType p q r).eval (L.eval x) (R.eval x) =
                (B2GateClass.andType q p r).eval (R.eval x) (L.eval x) := by
              cases p <;> cases q <;> cases r <;> cases L.eval x <;> cases R.eval x <;> rfl
            rw [hswap]; exact hme' x hx
          · simp only [B2Form.leafSize, B2Form.occCount]
            rw [Nat.add_comm L.leafSize R.leafSize]
            have heqSum : sumFree (fun i => w i * scaledWeight (R.leafSize + L.leafSize)
                (L.occCount i + R.occCount i)) ρ₀ =
                sumFree (fun i => w i * scaledWeight (R.leafSize + L.leafSize)
                (R.occCount i + L.occCount i)) ρ₀ := by
              dsimp only [sumFree]
              apply finSum_congr; intro i; rw [Nat.add_comm (L.occCount i)]
            rw [heqSum]; exact hpay
        · -- Subcase `T_C > T / 2`: run `ihL`, then `ihR`, then 4-way affine lemma!
          let μ : Fin n → Nat := fun i => w i * scaledWeight M₂ (R.occCount i)
          rcases ihL ρ₀ μ hcent₀ with ⟨ρ₁, hext₁, hcent₁, hunt₁, hLaff₁, hpay₁⟩
          rcases ihR ρ₁ w hcent₁ with ⟨ρ₂, hext₂, hcent₂, hunt₂, ⟨cR, mR, hfR, heR⟩, hpay₂⟩
          rcases isAffineOn_of_extends hext₂ hLaff₁ with ⟨cL, mL, hfL, heL⟩
          let act : Fin n → Bool := fun i => decide (0 < L.occCount i + R.occCount i)
          have hactL : ∀ i, mL i = true → act i = true := fun i hm => by
            have hp := mask_true_implies_occCount_pos hfL heL hm
            simp [act, show 0 < L.occCount i + R.occCount i by omega]
          have hactR : ∀ i, mR i = true → act i = true := fun i hm => by
            have hp := mask_true_implies_occCount_pos hfR heR hm
            simp [act, show 0 < L.occCount i + R.occCount i by omega]
          -- Compute the exact payoff from `hpay₁` + `hpay₂`:
          -- `64^M * sumFree w ρ₂ ≥ 64^M * sumMask isU w + TA + TB + 8 * TC`!
          have hExact :
              let isU : Fin n → Bool := fun i => ρ₀.isFree i && decide (L.occCount i + R.occCount i = 0)
              64 ^ M * sumMask isU w + TA + TB + 8 * TC =
                sumFree (fun i => μ i * scaledWeight M₁ (L.occCount i)) ρ₀ := by
            intro isU
            have h1 : 64 ^ M * sumMask isU w + TA + TB + 8 * TC =
                finSum (fun i =>
                  (if isU i then 64 ^ M * w i else 0) +
                  (if isA i then fT i else 0) +
                  (if isB i then fT i else 0) +
                  (if isC i then 8 * fT i else 0)) := by
              dsimp only [TA, TB, TC]
              rw [finSum_add, finSum_add, finSum_add]
              congr 1
              · congr 1
                · congr 1
                  rw [sumMask, ← finSum_mul_left]
                  exact finSum_congr fun i => by cases isU i <;> simp
              · rw [sumMask, ← finSum_mul_left]
                exact finSum_congr fun i => by cases isC i <;> simp
            rw [h1, sumFree]
            apply finSum_congr; intro i
            cases hf : ρ₀.isFree i
            · simp [isU, isA, isB, isC, hf]
            · simp only [↓reduceIte, μ, fT]
              have hmul := scaledWeight_mul_eq (L.occCount_le_leafSize i) (R.occCount_le_leafSize i)
              cases hL : L.occCount i <;> cases hR : R.occCount i
              · simp only [isU, isA, isB, isC, hf, hL, hR, M, M₁, M₂, scaledWeight,
                  Nat.add_zero, Nat.lt_irrefl, decide_true, decide_false,
                  Bool.and_true, Bool.and_false, ↓reduceIte, Bool.false_eq_true]
                rw [Nat.pow_add, Nat.mul_comm (64 ^ L.leafSize * 64 ^ R.leafSize),
                    Nat.mul_assoc, Nat.mul_comm (64 ^ L.leafSize)]
              · simp only [isU, isA, isB, isC, hf, hL, hR, Nat.zero_add, Nat.add_zero, Nat.lt_irrefl,
                  Nat.succ_pos, decide_true, decide_false, Bool.and_true, Bool.and_false,
                  ↓reduceIte, Bool.false_eq_true, Nat.add_eq_zero_iff, Nat.succ_ne_zero, and_false]
                simp only [hL, hR, Nat.lt_irrefl, false_and, ↓reduceIte, Nat.one_mul, Nat.zero_add] at hmul
                rw [Nat.mul_assoc, Nat.mul_comm (scaledWeight M₂ _), hmul]
              · simp only [isU, isA, isB, isC, hf, hL, hR, Nat.zero_add, Nat.add_zero, Nat.lt_irrefl,
                  Nat.succ_pos, decide_true, decide_false, Bool.and_true, Bool.and_false,
                  ↓reduceIte, Bool.false_eq_true, Nat.add_eq_zero_iff, Nat.succ_ne_zero, false_and]
                simp only [hL, hR, Nat.lt_irrefl, and_false, ↓reduceIte, Nat.one_mul, Nat.add_zero] at hmul
                rw [Nat.mul_assoc, Nat.mul_comm (scaledWeight M₂ _), hmul]
              · simp only [isU, isA, isB, isC, hf, hL, hR, Nat.succ_pos, decide_true, decide_false,
                  Bool.and_true, Bool.and_false, ↓reduceIte, Bool.false_eq_true, Nat.zero_add,
                  Nat.add_eq_zero_iff, Nat.succ_ne_zero, and_false]
                simp only [hL, hR, Nat.succ_pos, and_self, ↓reduceIte] at hmul
                rw [Nat.mul_assoc, Nat.mul_comm (scaledWeight M₂ _), hmul, Nat.mul_left_comm]
          let isU : Fin n → Bool := fun i => ρ₀.isFree i && decide (L.occCount i + R.occCount i = 0)
          have hUsplit :
              sumFree (fun i => w i * scaledWeight M (L.occCount i + R.occCount i)) ρ₀ =
                64 ^ M * sumMask isU w + T := by
            rw [sumFree_split _ ρ₀ (fun i => decide (L.occCount i + R.occCount i = 0))]
            congr 1
            · rw [sumMask, sumMask, ← finSum_mul_left]
              apply finSum_congr; intro i
              by_cases hf : ρ₀.isFree i = true
              · by_cases hz : L.occCount i + R.occCount i = 0
                · have hL0 : L.occCount i = 0 := by omega
                  have hR0 : R.occCount i = 0 := by omega
                  simp [isU, hf, hL0, hR0, scaledWeight, Nat.mul_comm]
                · have hne : ¬ (L.occCount i = 0 ∧ R.occCount i = 0) := by omega
                  simp [isU, hf, hne]
              · have hff : ρ₀.isFree i = false := by cases h : ρ₀.isFree i <;> simp_all
                simp [isU, hff]
            · dsimp only [T, sumMask, fT]
              apply finSum_congr; intro i
              by_cases hf : ρ₀.isFree i = true
              · by_cases hz : L.occCount i + R.occCount i = 0
                · have hL0 : L.occCount i = 0 := by omega
                  have hR0 : R.occCount i = 0 := by omega
                  simp [isAct, hf, hL0, hR0]
                · have hne : ¬ (L.occCount i = 0 ∧ R.occCount i = 0) := by omega
                  have hp : 0 < L.occCount i + R.occCount i := by omega
                  simp [isAct, hf, hne, hp]
              · have hff : ρ₀.isFree i = false := by cases h : ρ₀.isFree i <;> simp_all
                simp [isAct, hff]
          have hUeq2 : sumMask (fun i => ρ₂.isFree i && !act i) w = sumMask isU w := by
            dsimp only [sumMask]
            apply finSum_congr; intro i
            by_cases hz : L.occCount i + R.occCount i = 0
            · have hL0 : L.occCount i = 0 := by omega
              have hR0 : R.occCount i = 0 := by omega
              have h20 : ρ₂ i = ρ₀ i := by rw [hunt₂ i hR0, hunt₁ i hL0]
              simp [isU, act, hL0, hR0, Restriction.isFree, h20]
            · have hne : ¬ (L.occCount i = 0 ∧ R.occCount i = 0) := by omega
              have hp : 0 < L.occCount i + R.occCount i := by omega
              simp [isU, act, hne, hp]
          -- Call `affine_gate_four_way` with weight `wAct i := if act i then w i else 0`
          -- so inactive variables `isU` survive untouched at full factor `1`!
          let wAct : Fin n → Nat := fun i => if act i then w i else 0
          rcases affine_gate_four_way hcent₂ (B2GateClass.andType p q r).eval act wAct
              hfL heL hfR heR hactL hactR with
            ⟨ρ₄, hext₄, hcent₄, hunt₄, haff₄, hfourAct⟩
          have hUntouch4 : ∀ i, (B2Form.gate op L R).occCount i = 0 → ρ₄ i = ρ₀ i := by
            intro i hi
            simp only [B2Form.occCount] at hi
            rw [hunt₄ i (by simp [act, hi]), hunt₂ i (by omega), hunt₁ i (by omega)]
          have hUeq4 : sumMask (fun i => ρ₄.isFree i && !act i) w = sumMask isU w := by
            dsimp only [sumMask]
            apply finSum_congr; intro i
            by_cases hz : L.occCount i + R.occCount i = 0
            · have hL0 : L.occCount i = 0 := by omega
              have hR0 : R.occCount i = 0 := by omega
              have h40 : ρ₄ i = ρ₀ i := hUntouch4 i hz
              simp [isU, act, hL0, hR0, Restriction.isFree, h40]
            · have hne : ¬ (L.occCount i = 0 ∧ R.occCount i = 0) := by omega
              have hp : 0 < L.occCount i + R.occCount i := by omega
              simp [isU, act, hne, hp]
          have hActEq2 : sumFree wAct ρ₂ = sumMask (fun i => ρ₂.isFree i && act i) w := by
            dsimp only [sumFree, sumMask]
            apply finSum_congr; intro i
            by_cases h1 : ρ₂.isFree i = true
            · by_cases h2 : act i = true
              · simp [wAct, h1, h2]
              · have h2f : act i = false := by cases h : act i <;> simp_all
                simp [wAct, h1, h2f]
            · have h1f : ρ₂.isFree i = false := by cases h : ρ₂.isFree i <;> simp_all
              simp [wAct, h1f]
          have hActEq4 : sumFree wAct ρ₄ = sumMask (fun i => ρ₄.isFree i && act i) w := by
            dsimp only [sumFree, sumMask]
            apply finSum_congr; intro i
            by_cases h1 : ρ₄.isFree i = true
            · by_cases h2 : act i = true
              · simp [wAct, h1, h2]
              · have h2f : act i = false := by cases h : act i <;> simp_all
                simp [wAct, h1, h2f]
            · have h1f : ρ₄.isFree i = false := by cases h : ρ₄.isFree i <;> simp_all
              simp [wAct, h1f]
          have hsp2 := sumFree_split w ρ₂ act
          have hsp4 := sumFree_split w ρ₄ act
          rw [hUeq2] at hsp2
          rw [hUeq4] at hsp4
          rw [hActEq2, hActEq4] at hfourAct
          have hcomb : 64 ^ M * sumMask isU w + TA + TB + 8 * TC ≤ 64 ^ M * sumFree w ρ₂ := by
            rw [hExact]
            have hmul := Nat.mul_le_mul_left (64 ^ M₁) hpay₂
            rw [← Nat.mul_assoc, ← Nat.pow_add] at hmul
            exact Nat.le_trans hpay₁ hmul
          rw [hsp2, Nat.mul_add] at hcomb
          have hActBound : TA + TB + 8 * TC ≤ 64 ^ M * sumMask (fun i => ρ₂.isFree i && act i) w := by
            omega
          have hActBound4 : TA + TB + 8 * TC ≤ 4 * (64 ^ M * sumMask (fun i => ρ₄.isFree i && act i) w) := by
            have hmul := Nat.mul_le_mul_left (64 ^ M) hfourAct
            rw [Nat.mul_left_comm] at hmul
            exact Nat.le_trans hActBound hmul
          -- Since `4 * TA < T` and `4 * TB < T` and `T = TA + TB + TC`, we have `4 * T ≤ TA + TB + 8 * TC`!
          have h4T : 4 * T ≤ TA + TB + 8 * TC := by omega
          have hTle : T ≤ 64 ^ M * sumMask (fun i => ρ₄.isFree i && act i) w := by omega
          refine ⟨ρ₄, Restriction.extends_trans hext₄ (Restriction.extends_trans hext₂ hext₁),
            hcent₄, hUntouch4, ?_, ?_⟩
          · rcases haff₄ with ⟨c', m', hfm', hme'⟩
            exact ⟨c', m', hfm', fun x hx => by rw [hspec x, hcls]; exact hme' x hx⟩
          · simp only [B2Form.leafSize, B2Form.occCount]
            change sumFree (fun i => w i * scaledWeight M (L.occCount i + R.occCount i)) ρ₀ ≤
              64 ^ M * sumFree w ρ₄
            rw [hUsplit, hsp4, Nat.mul_add]
            omega

/-! ## Section 4: Markov Conversion and the FMP Affine-Diameter Lower Bound -/

/-- Unweighted corollary of `fmp82_weighted_affine_central_restriction`: every `B_2` formula `φ`
admits a central restriction `ρ` (`ecc ∈ {0, 1}`) on which `φ.eval` is affine and
`64 ^ φ.leafSize * ρ.freeCount ≥ ∑ i, scaledWeight φ.leafSize (φ.occCount i)`. -/
theorem fmp82_unweighted_affine_central_restriction {n : Nat} (φ : B2Form n) :
    ∃ ρ : Restriction n,
      ρ.IsCentral true ∧ IsAffineOn φ.eval ρ ∧
      finSum (fun i => scaledWeight φ.leafSize (φ.occCount i)) ≤
        64 ^ φ.leafSize * ρ.freeCount := by
  rcases fmp82_weighted_affine_central_restriction φ (Restriction.empty n) (fun _ => 1)
      (Restriction.empty_isCentral n true) with ⟨ρ, _, hcent, _, haff, hpay⟩
  refine ⟨ρ, hcent, haff, ?_⟩
  rw [sumFree_ones] at hpay
  have heq : sumFree (fun i => 1 * scaledWeight φ.leafSize (φ.occCount i)) (Restriction.empty n) =
      finSum (fun i => scaledWeight φ.leafSize (φ.occCount i)) := by
    apply finSum_congr; intro i; simp [Restriction.isFree, Restriction.empty]
  rw [heq] at hpay
  exact hpay

/-- **Fischer–Meyer–Paterson (1982) Affine-Diameter Lower Bound:**
If every central restriction (`ecc ∈ {0, 1}`) making `f` affine has at most `D` free
variables (`1 ≤ D`), then every `B_2` formula `φ` computing `f` satisfies
`12 * φ.leafSize ≥ n * Nat.log2 (n / D)`. -/
theorem fmp82_affine_diameter_lb {n D : Nat} {f : (Fin n → Bool) → Bool} (hD : 1 ≤ D)
    (hdiam : ∀ ρ : Restriction n, ρ.IsCentral true → IsAffineOn f ρ → ρ.freeCount ≤ D)
    (φ : B2Form n) (hφ : φ.eval = f) :
    n * Nat.log2 (n / D) ≤ 12 * φ.leafSize := by
  by_cases hsmall : n < 2 * D
  · have hdiv : n / D ≤ 1 := by
      have hlt : n / D < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      omega
    have hlog : Nat.log2 (n / D) = 0 := by
      cases hq : n / D with
      | zero => rfl
      | succ q' =>
        have hq0 : q' = 0 := by omega
        subst hq0; rfl
    rw [hlog, Nat.mul_zero]
    exact Nat.zero_le _
  · have hn2D : 2 * D ≤ n := by omega
    have hn2 : 2 ≤ n := by omega
    rcases fmp82_unweighted_affine_central_restriction φ with ⟨ρ, hcent, haff, hpay⟩
    rw [hφ] at haff
    have hfreeD : ρ.freeCount ≤ D := hdiam ρ hcent haff
    let r := (2 * φ.leafSize) / n
    let isLow : Fin n → Bool := fun i => decide (φ.occCount i ≤ r)
    let isHigh : Fin n → Bool := fun i => !isLow i
    -- Markov inequality: at least `n / 2` (in fact `> n / 2`) variables have `occCount ≤ r`!
    have hMarkov : n < 2 * finCount isLow := by
      have hsumHigh : (r + 1) * finCount isHigh ≤ φ.leafSize := by
        rw [← B2Form.sum_occCount_eq_leafSize, finCount, ← finSum_mul_left]
        apply finSum_le_finSum; intro i
        cases hl : isLow i
        · have hgt : r < φ.occCount i := by
            have h := of_decide_eq_false hl; omega
          simp [isHigh, hl]; omega
        · simp [isHigh, hl]
      have hrn : 2 * φ.leafSize < (r + 1) * n := by
        have hdm := Nat.div_add_mod (2 * φ.leafSize) n
        have hmod : (2 * φ.leafSize) % n < n := Nat.mod_lt _ (by omega)
        have : r * n + (2 * φ.leafSize) % n = 2 * φ.leafSize := by
          simpa [r, Nat.mul_comm] using hdm
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hcompl := finCount_add_compl isLow
      have h2H : (r + 1) * (2 * finCount isHigh) < (r + 1) * n := by
        calc (r + 1) * (2 * finCount isHigh)
            = 2 * ((r + 1) * finCount isHigh) := by rw [Nat.mul_left_comm]
          _ ≤ 2 * φ.leafSize := Nat.mul_le_mul_left 2 hsumHigh
          _ < (r + 1) * n := hrn
      have hHlt : 2 * finCount isHigh < n := Nat.lt_of_mul_lt_mul_left h2H
      change finCount isLow + finCount isHigh = n at hcompl
      omega
    -- Check `r = 0` vs `r ≥ 1`
    by_cases hr0 : r = 0
    · -- If `r = 0`, every `isLow` variable has `occCount = 0`, so `scaledWeight = 64 ^ L`,
      -- forcing `ρ.freeCount ≥ finCount isLow > n / 2 ≥ D`, contradicting `ρ.freeCount ≤ D`!
      exfalso
      have hlow : finCount isLow * 64 ^ φ.leafSize ≤
          finSum (fun i => scaledWeight φ.leafSize (φ.occCount i)) := by
        rw [finCount, ← finSum_mul_right]
        apply finSum_le_finSum; intro i
        cases hl : isLow i
        · simp
        · have hle : φ.occCount i = 0 := by
            have := of_decide_eq_true hl; omega
          simp [hle]
      have hle : finCount isLow * 64 ^ φ.leafSize ≤ 64 ^ φ.leafSize * ρ.freeCount :=
        Nat.le_trans hlow hpay
      rw [Nat.mul_comm (64 ^ φ.leafSize)] at hle
      have hfreeGe : finCount isLow ≤ ρ.freeCount :=
        Nat.le_of_mul_le_mul_right hle (Nat.pow_pos (by omega))
      omega
    · -- `r ≥ 1`: notice `r = 2 * L / n ≤ L` since `n ≥ 2`!
      have hrPos : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hrLeL : r ≤ φ.leafSize := by
        have hmul : r * n ≤ 2 * φ.leafSize := by
          have := Nat.div_mul_le_self (2 * φ.leafSize) n
          exact this
        have h2r : 2 * r ≤ r * n := by
          rw [Nat.mul_comm 2 r]; exact Nat.mul_le_mul_left r hn2
        omega
      have hlow : finCount isLow * (8 * 64 ^ (φ.leafSize - r)) ≤
          finSum (fun i => scaledWeight φ.leafSize (φ.occCount i)) := by
        rw [finCount, ← finSum_mul_right]
        apply finSum_le_finSum; intro i
        cases hl : isLow i
        · simp
        · have hle : φ.occCount i ≤ r := of_decide_eq_true hl
          have hanti := scaledWeight_anti hle hrLeL
          have hsc : scaledWeight φ.leafSize r = 8 * 64 ^ (φ.leafSize - r) := by
            simp [scaledWeight, hr0]
          simpa [hsc] using hanti
      have hcomb : finCount isLow * (8 * 64 ^ (φ.leafSize - r)) ≤ 64 ^ φ.leafSize * D :=
        Nat.le_trans hlow (Nat.le_trans hpay (Nat.mul_le_mul_left _ hfreeD))
      have hsplitPow : 64 ^ φ.leafSize = 64 ^ r * 64 ^ (φ.leafSize - r) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' hrLeL]
      rw [hsplitPow] at hcomb
      have hcancel : finCount isLow * 8 ≤ 64 ^ r * D := by
        have hmulLe : finCount isLow * 8 * 64 ^ (φ.leafSize - r) ≤
            64 ^ r * D * 64 ^ (φ.leafSize - r) :=
          calc finCount isLow * 8 * 64 ^ (φ.leafSize - r)
              = finCount isLow * (8 * 64 ^ (φ.leafSize - r)) := Nat.mul_assoc _ _ _
            _ ≤ 64 ^ r * 64 ^ (φ.leafSize - r) * D := hcomb
            _ = 64 ^ r * D * 64 ^ (φ.leafSize - r) := by rw [Nat.mul_right_comm]
        exact Nat.le_of_mul_le_mul_right hmulLe (Nat.pow_pos (by decide))
      have h4n : 4 * n < 64 ^ r * D := by omega
      have h64eq : 64 ^ r = 2 ^ (6 * r) := by
        have h6 : (64 : Nat) = 2 ^ 6 := rfl
        rw [h6, ← Nat.pow_mul]
      rw [h64eq] at h4n
      -- Since `n / D ≥ 2`, `2 ^ Nat.log2 (n / D) ≤ n / D`, so `D * 2 ^ Nat.log2 (n / D) ≤ n`
      have hqPos : 1 ≤ n / D := by
        have h2le : 2 ≤ n / D := (Nat.le_div_iff_mul_le (by omega)).mpr hn2D
        omega
      have hlogPow : 2 ^ Nat.log2 (n / D) ≤ n / D :=
        Nat.log2_self_le (by omega)
      have hDpow : 2 ^ Nat.log2 (n / D) * D ≤ n := by
        have hmul := Nat.mul_le_mul_right D hlogPow
        exact Nat.le_trans hmul (Nat.div_mul_le_self n D)
      have hpowLt : 2 ^ Nat.log2 (n / D) < 2 ^ (6 * r) := by
        apply Nat.lt_of_mul_lt_mul_right (a := D)
        calc 2 ^ Nat.log2 (n / D) * D ≤ n := hDpow
          _ < 4 * n := by omega
          _ < 2 ^ (6 * r) * D := h4n
      have hlogLe : Nat.log2 (n / D) ≤ 6 * r := by
        by_cases hle : Nat.log2 (n / D) ≤ 6 * r
        · exact hle
        · exfalso
          have hge := Nat.pow_le_pow_right (n := 2) (by decide)
            (show 6 * r ≤ Nat.log2 (n / D) by omega)
          omega
      have hrn : r * n ≤ 2 * φ.leafSize := Nat.div_mul_le_self (2 * φ.leafSize) n
      calc n * Nat.log2 (n / D)
          ≤ n * (6 * r) := Nat.mul_le_mul_left n hlogLe
        _ = 6 * (r * n) := by rw [Nat.mul_comm n (6 * r), Nat.mul_assoc, Nat.mul_comm r n]
        _ ≤ 6 * (2 * φ.leafSize) := Nat.mul_le_mul_left 6 hrn
        _ = 12 * φ.leafSize := by omega

/-! ## Section 5: Affine Diameter Bounds and Symmetric Function `Ω(n log n)` Lower Bounds -/

private theorem nodup_getElem_inj {α : Type} {l : List α} (hnd : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact False.elim (hnd.1 (heq ▸ List.getElem_mem _))
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact False.elim (hnd.1 (heq.symm ▸ List.getElem_mem _))
      | succ j' => exact congrArg Nat.succ (ih hnd.2 _ _ heq)

/-- If a symmetric function `evalSym σ` is affine under a restriction `ρ`, then the contiguous
slice `σ(ones(ρ) + j)` for `0 ≤ j ≤ freeCount(ρ)` is 2-periodic. -/
theorem sym_affine_on_implies_slice_period2 {n : Nat} (σ : Fin (n + 1) → Bool)
    {ρ : Restriction n} (haff : IsAffineOn (evalSym σ) ρ) :
    ∀ (j : Nat) (hj : j + 2 ≤ ρ.freeCount),
      σ ⟨ρ.onesCount + j, by have := ρ.free_ones_zeros_sum; omega⟩ =
      σ ⟨ρ.onesCount + j + 2, by have := ρ.free_ones_zeros_sum; omega⟩ := by
  rcases haff with ⟨c, mask, hfree, heval⟩
  intro j hj
  -- Build an assignment matching `ρ` with `j` free variables set to `true` and two distinct
  -- remaining free variables `i1, i2` set to `false`.
  let freeList := (List.finRange n).filter ρ.isFree
  have hflLen : freeList.length = ρ.freeCount := by
    rw [Restriction.freeCount, finCount, finSum_eq_listSum]
    suffices ∀ (l : List (Fin n)),
        (l.filter ρ.isFree).length = listSum l (fun i => if ρ.isFree i then 1 else 0) from
      this (List.finRange n)
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.filter_cons, listSum_cons]
      cases ρ.isFree a <;> simp [ih, Nat.add_comm]
  have hflNodup : freeList.Nodup := (List.nodup_finRange n).filter _
  have hflMem : ∀ i ∈ freeList, ρ i = none := fun i hi =>
    Option.isNone_iff_eq_none.mp (List.mem_filter.mp hi).2
  let chosen := freeList.take j
  have hlt1 : j < freeList.length := by omega
  have hlt2 : j + 1 < freeList.length := by omega
  let i1 : Fin n := freeList[j]
  let i2 : Fin n := freeList[j + 1]
  have hi1Mem : i1 ∈ freeList := List.getElem_mem hlt1
  have hi2Mem : i2 ∈ freeList := List.getElem_mem hlt2
  have hi12 : i1 ≠ i2 := by
    intro heq
    have hidx := nodup_getElem_inj hflNodup hlt1 hlt2 heq
    omega
  have hi1NotChosen : i1 ∉ chosen := by
    intro hmem
    rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hget⟩
    have hkl : k < j := by
      have hlen : chosen.length = j := List.length_take_of_le (by omega)
      omega
    have heq : freeList[k]'(by omega) = freeList[j] := by
      have htk : chosen[k] = freeList[k]'(by omega) := List.getElem_take
      rw [← htk]; exact hget
    have hidx := nodup_getElem_inj hflNodup (by omega) hlt1 heq
    omega
  have hi2NotChosen : i2 ∉ chosen := by
    intro hmem
    rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hget⟩
    have hkl : k < j := by
      have hlen : chosen.length = j := List.length_take_of_le (by omega)
      omega
    have heq : freeList[k]'(by omega) = freeList[j + 1] := by
      have htk : chosen[k] = freeList[k]'(by omega) := List.getElem_take
      rw [← htk]; exact hget
    have hidx := nodup_getElem_inj hflNodup (by omega) hlt2 heq
    omega
  let x0 : Fin n → Bool := ρ.apply (fun k => decide (k ∈ chosen))
  let x1 : Fin n → Bool := fun k => if k = i1 then !x0 k else x0 k
  let x2 : Fin n → Bool := fun k => if k = i2 then !x0 k else x0 k
  let x12 : Fin n → Bool := fun k => if k = i2 then !x1 k else x1 k
  have hmx0 : ρ.Matches x0 := Restriction.matches_apply ρ _
  have hmx1 : ρ.Matches x1 := fun k b hk => by
    have hne : k ≠ i1 := fun h => by rw [h, hflMem i1 hi1Mem] at hk; cases hk
    simp [x1, hne, hmx0 k b hk]
  have hmx2 : ρ.Matches x2 := fun k b hk => by
    have hne : k ≠ i2 := fun h => by rw [h, hflMem i2 hi2Mem] at hk; cases hk
    simp [x2, hne, hmx0 k b hk]
  have hmx12 : ρ.Matches x12 := fun k b hk => by
    have hne : k ≠ i2 := fun h => by rw [h, hflMem i2 hi2Mem] at hk; cases hk
    simp [x12, hne, hmx1 k b hk]
  have hx0i1 : x0 i1 = false := by
    simp [x0, Restriction.apply, hflMem i1 hi1Mem, hi1NotChosen]
  have hx0i2 : x0 i2 = false := by
    simp [x0, Restriction.apply, hflMem i2 hi2Mem, hi2NotChosen]
  have hx1i2 : x1 i2 = false := by simp [x1, Ne.symm hi12, hx0i2]
  have hx0w : hammingWeight x0 = ρ.onesCount + j := by
    have hdisj : finSum (fun k => if x0 k then 1 else 0) =
        finSum (fun k => (if ρ.isFixedTo true k then 1 else 0) +
                         (if decide (k ∈ chosen) then 1 else 0)) := by
      apply finSum_congr; intro k
      cases hρk : ρ k with
      | none =>
        simp [x0, Restriction.apply, Restriction.isFixedTo, hρk]
      | some b =>
        have hnotFree : k ∉ freeList := fun h => by
          have := hflMem k h; rw [hρk] at this; cases this
        have hnotCh : k ∉ chosen := fun h => hnotFree (List.mem_of_mem_take h)
        cases b <;> simp [x0, Restriction.apply, Restriction.isFixedTo, hρk, hnotCh]
    have hchCount : finSum (fun k : Fin n => if decide (k ∈ chosen) then 1 else 0) = j := by
      have hlen : chosen.length = j := List.length_take_of_le (by omega)
      have hnd : chosen.Nodup := hflNodup.take
      rw [← hlen]
      suffices ∀ (c : List (Fin n)), c.Nodup →
          finSum (fun k : Fin n => if decide (k ∈ c) then 1 else 0) = c.length from
        this chosen hnd
      intro cs hcsnd
      induction cs with
      | nil => simp
      | cons a cs ih =>
        rw [List.nodup_cons] at hcsnd
        have hstep : finSum (fun k : Fin n => if decide (k ∈ a :: cs) then 1 else 0) =
            finSum (fun k : Fin n => (if k = a then 1 else 0) +
                                     (if decide (k ∈ cs) then 1 else 0)) := by
          apply finSum_congr; intro k
          by_cases hka : k = a
          · subst hka; simp [hcsnd.1]
          · simp [hka]
        rw [hstep, finSum_add, finSum_indicator, ih hcsnd.2, List.length_cons, Nat.add_comm]
    rw [hammingWeight, finCount, hdisj, finSum_add, hchCount]; rfl
  have hx1w : hammingWeight x1 = ρ.onesCount + j + 1 := by
    have heq : x1 = fun k => if k = i1 then true else x0 k := by
      funext k; by_cases h : k = i1
      · subst h; simp [x1, hx0i1]
      · simp [x1, h]
    rw [heq, hammingWeight_set_true x0 i1 hx0i1, hx0w]
  have hx2w : hammingWeight x2 = ρ.onesCount + j + 1 := by
    have heq : x2 = fun k => if k = i2 then true else x0 k := by
      funext k; by_cases h : k = i2
      · subst h; simp [x2, hx0i2]
      · simp [x2, h]
    rw [heq, hammingWeight_set_true x0 i2 hx0i2, hx0w]
  have hx12w : hammingWeight x12 = ρ.onesCount + j + 2 := by
    have heq : x12 = fun k => if k = i2 then true else x1 k := by
      funext k; by_cases h : k = i2
      · subst h; simp [x12, hx1i2]
      · simp [x12, h]
    rw [heq, hammingWeight_set_true x1 i2 hx1i2, hx1w]
  have e0 := heval x0 hmx0
  have e1 := heval x1 hmx1
  have e2 := heval x2 hmx2
  have e12 := heval x12 hmx12
  simp only [evalSym, hx0w, hx1w, hx2w, hx12w] at e0 e1 e2 e12
  have f1 := xorMask_flip_coord mask x0 i1
  have f2 := xorMask_flip_coord mask x0 i2
  have f12 := xorMask_flip_coord mask x1 i2
  rw [f1] at e1
  rw [f2] at e2
  rw [f12, f1] at e12
  have hmi : mask i1 = mask i2 := by
    have h12 : xor c (xor (xorMask mask x0) (mask i1)) =
        xor c (xor (xorMask mask x0) (mask i2)) := e1.symm.trans e2
    cases hc : c <;> cases hxm : xorMask mask x0 <;>
      cases hm1 : mask i1 <;> cases hm2 : mask i2 <;> simp_all
  rw [e0, e12, hmi]
  cases c <;> cases xorMask mask x0 <;> cases mask i2 <;> rfl

/-- Under a central restriction `ρ` (`ecc ∈ {0, 1}`), `onesCount` satisfies
`2 * onesCount ∈ {n - freeCount, n - freeCount + 1}`. -/
theorem central_onesCount_bounds {n : Nat} {ρ : Restriction n} (hcent : ρ.IsCentral true) :
    n - ρ.freeCount ≤ 2 * ρ.onesCount ∧ 2 * ρ.onesCount ≤ n - ρ.freeCount + 1 := by
  have hsum := ρ.free_ones_zeros_sum
  rcases hcent with h0 | h1
  · simp only [Restriction.ecc] at h0; omega
  · simp only [Restriction.ecc, ↓reduceIte] at h1; omega

/-- **Affine Diameter of `MAJ_n`:** Every central restriction making `MAJ_n` affine has at
most `1` free variable (`diam(MAJ_n) ≤ 1`) for all `n`. -/
theorem maj_affine_diameter_le_one {n : Nat} (ρ : Restriction n)
    (hcent : ρ.IsCentral true) (haff : IsAffineOn (majFn n) ρ) :
    ρ.freeCount ≤ 1 := by
  by_cases hle : ρ.freeCount ≤ 1
  · exact hle
  · exfalso
    have hgt : 1 < ρ.freeCount := by omega
    have hper := sym_affine_on_implies_slice_period2 (majSpectrum n) haff
    have ⟨hlo, hhi⟩ := central_onesCount_bounds hcent
    have hsum := ρ.free_ones_zeros_sum
    -- Let `t = (n + 1) / 2` be the exact majority threshold (`2 * w ≥ n ↔ t ≤ w`).
    let t := (n + 1) / 2
    have htLo : ρ.onesCount + 1 ≤ t := by omega
    have htHi : t ≤ ρ.onesCount + ρ.freeCount := by omega
    by_cases htop : t < ρ.onesCount + ρ.freeCount
    · -- `(t - 1, t, t + 1)` lies in the slice, with spectrum `(false, true, true)`!
      let j := t - 1 - ρ.onesCount
      have hj : j + 2 ≤ ρ.freeCount := by omega
      have heq := hper j hj
      simp only [majSpectrum] at heq
      have h1 : ¬ (n ≤ 2 * (ρ.onesCount + j)) := by omega
      have h2 : n ≤ 2 * (ρ.onesCount + j + 2) := by omega
      simp [h1, h2] at heq
    · -- `t = ρ.onesCount + ρ.freeCount`: `(t - 2, t - 1, t)` lies in the slice (`false, false, true`)!
      let j := ρ.freeCount - 2
      have hj : j + 2 ≤ ρ.freeCount := by omega
      have heq := hper j hj
      simp only [majSpectrum] at heq
      have h1 : ¬ (n ≤ 2 * (ρ.onesCount + j)) := by omega
      have h2 : n ≤ 2 * (ρ.onesCount + j + 2) := by omega
      simp [h1, h2] at heq

/-- **Fischer–Meyer–Paterson (1982) Majority Lower Bound:**
For every `n`, every full-basis `B_2` formula computing `MAJ_n` satisfies
`12 * φ.leafSize ≥ n * Nat.log2 n`. -/
theorem fmp82_maj_b2_formula_nlogn_lb {n : Nat} (φ : B2Form n)
    (hφ : φ.eval = majFn n) : n * Nat.log2 n ≤ 12 * φ.leafSize := by
  have h := fmp82_affine_diameter_lb (D := 1) (Nat.le_refl 1) maj_affine_diameter_le_one φ hφ
  simpa using h

/-- **Affine Diameter of `MOD_m^n` (`m ≥ 3`):** Every central restriction making `MOD_m^n`
affine has at most `m - 1` free variables (`diam(MOD_m^n) ≤ m - 1`). -/
theorem mod_affine_diameter_le {n m : Nat} (hm : 3 ≤ m) (ρ : Restriction n)
    (haff : IsAffineOn (modFn n m) ρ) : ρ.freeCount ≤ m - 1 := by
  by_cases hle : ρ.freeCount ≤ m - 1
  · exact hle
  · exfalso
    have hgt : m - 1 < ρ.freeCount := by omega
    have hper := sym_affine_on_implies_slice_period2 (modSpectrum n m) haff
    -- In `[ones, ones + m]`, there is a multiple of `m`: specifically
    -- `k := (m - ρ.onesCount % m) % m` satisfies `k < m` and `(ρ.onesCount + k) % m = 0`.
    let k := (m - ρ.onesCount % m) % m
    have hkLt : k < m := Nat.mod_lt _ (by omega)
    have hmult : (ρ.onesCount + k) % m = 0 := by
      have hrem : ρ.onesCount % m < m := Nat.mod_lt _ (by omega)
      by_cases hz : ρ.onesCount % m = 0
      · have hk0 : k = 0 := by simp [k, hz]
        rw [hk0, Nat.add_zero]; exact hz
      · have hkEq : k = m - ρ.onesCount % m := Nat.mod_eq_of_lt (by omega)
        rw [hkEq]
        have hdm : ρ.onesCount / m * m + ρ.onesCount % m = ρ.onesCount := by
          simpa [Nat.mul_comm] using Nat.div_add_mod ρ.onesCount m
        have heq : ρ.onesCount + (m - ρ.onesCount % m) = (ρ.onesCount / m + 1) * m := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [heq, Nat.mul_mod_left]
    by_cases hkRoom : k + 2 ≤ ρ.freeCount
    · have heq := hper k hkRoom
      simp only [modSpectrum] at heq
      have hne : (ρ.onesCount + k + 2) % m ≠ 0 := by
        rw [Nat.add_mod, hmult, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        omega
      simp [hmult, hne] at heq
    · -- Here `k ≥ ρ.freeCount - 1 ≥ m - 1`, so `k = m - 1 ≥ 2`, hence `k - 2` fits!
      have hkGe2 : 2 ≤ k := by omega
      have hj : (k - 2) + 2 ≤ ρ.freeCount := by omega
      have heq := hper (k - 2) hj
      simp only [modSpectrum] at heq
      have heq2 : ρ.onesCount + (k - 2) + 2 = ρ.onesCount + k := by omega
      have hne : (ρ.onesCount + (k - 2)) % m ≠ 0 := by
        intro h0
        have h2 : (ρ.onesCount + k) % m = 2 % m := by
          rw [← heq2, Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod]
        rw [hmult, Nat.mod_eq_of_lt (by omega)] at h2
        omega
      have hmod2 : (ρ.onesCount + (k - 2) + 2) % m = 0 := by rw [heq2]; exact hmult
      simp [hmod2, hne] at heq

/-- **Fischer–Meyer–Paterson (1982) `MOD_m^n` Lower Bound (`m ≥ 3`):**
Every full-basis `B_2` formula computing `MOD_m^n` satisfies
`12 * φ.leafSize ≥ n * Nat.log2 (n / (m - 1))`. -/
theorem fmp82_mod_m_b2_formula_nlogn_lb {n m : Nat} (hm : 3 ≤ m) (φ : B2Form n)
    (hφ : φ.eval = modFn n m) : n * Nat.log2 (n / (m - 1)) ≤ 12 * φ.leafSize :=
  fmp82_affine_diameter_lb (D := m - 1) (by omega) (fun ρ _ haff => mod_affine_diameter_le hm ρ haff) φ hφ

/-- **Fischer–Meyer–Paterson (1982) `MOD_3^n` Lower Bound:**
Every full-basis `B_2` formula computing `MOD_3^n` satisfies
`12 * φ.leafSize ≥ n * Nat.log2 (n / 2)`. -/
theorem fmp82_mod3_b2_formula_nlogn_lb {n : Nat} (φ : B2Form n)
    (hφ : φ.eval = modFn n 3) : n * Nat.log2 (n / 2) ≤ 12 * φ.leafSize :=
  fmp82_mod_m_b2_formula_nlogn_lb (m := 3) (Nat.le_refl 3) φ hφ

/-- Reindex a `B2Form n` onto `Fin k` by fixing indices `≥ k` to constants (`onesFix` ones
and the remaining indices to `false`), preserving `leafSize ≤ φ.leafSize`. -/
def shiftRestrictB2 {n : Nat} (k onesFix : Nat) (hkn : k ≤ n) : B2Form n → B2Form k
  | .const b => .const b
  | .var i =>
    if hi : i.val < k then .var ⟨i.val, hi⟩
    else .const (decide (i.val < k + onesFix))
  | .gate op l r => .gate op (shiftRestrictB2 k onesFix hkn l) (shiftRestrictB2 k onesFix hkn r)

/-- `shiftRestrictB2` never increases `leafSize`. -/
theorem leafSize_shiftRestrictB2_le {n : Nat} (k onesFix : Nat) (hkn : k ≤ n) (φ : B2Form n) :
    (shiftRestrictB2 k onesFix hkn φ).leafSize ≤ φ.leafSize := by
  induction φ with
  | const _ => exact Nat.le_refl 0
  | var i =>
    simp only [shiftRestrictB2]
    split <;> simp [B2Form.leafSize]
  | gate _ _ _ ihl ihr => exact Nat.add_le_add ihl ihr

/-- Embed an assignment `y : Fin k → Bool` into `Fin n → Bool` by setting indices in
`[k, k + onesFix)` to `true` and indices `≥ k + onesFix` to `false`. -/
def shiftEmbed {n : Nat} (k onesFix : Nat) (y : Fin k → Bool) : Fin n → Bool :=
  fun i => if hi : i.val < k then y ⟨i.val, hi⟩ else decide (i.val < k + onesFix)

/-- Semantics of `shiftRestrictB2`: `(shiftRestrictB2 k onesFix hkn φ).eval y = φ.eval (shiftEmbed k onesFix y)`. -/
theorem eval_shiftRestrictB2 {n : Nat} (k onesFix : Nat) (hkn : k ≤ n)
    (φ : B2Form n) (y : Fin k → Bool) :
    (shiftRestrictB2 k onesFix hkn φ).eval y = φ.eval (shiftEmbed k onesFix y) := by
  induction φ with
  | const _ => rfl
  | var i =>
    simp only [shiftRestrictB2, shiftEmbed, B2Form.eval]
    split <;> rfl
  | gate op l r ihl ihr =>
    simp only [shiftRestrictB2, B2Form.eval, ihl, ihr]

/-- Exact Hamming weight of `shiftEmbed k onesFix y`: `hammingWeight y + onesFix` whenever
`k + onesFix ≤ n`. -/
theorem hammingWeight_shiftEmbed {n : Nat} (k onesFix : Nat) (hsum : k + onesFix ≤ n)
    (y : Fin k → Bool) :
    hammingWeight (shiftEmbed (n := n) k onesFix y) = hammingWeight y + onesFix := by
  -- Split `finSum` over `Fin n` into `i.val < k` and `k ≤ i.val`.
  have h1 : finSum (fun i : Fin n => if shiftEmbed k onesFix y i then 1 else 0) =
      finSum (fun i : Fin n => if i.val < k then (if shiftEmbed k onesFix y i then 1 else 0) else 0) +
      finSum (fun i : Fin n => if i.val < k then 0 else (if shiftEmbed k onesFix y i then 1 else 0)) := by
    have hs := finSum_split_pred (fun i : Fin n => decide (i.val < k))
      (fun i => if shiftEmbed k onesFix y i then 1 else 0)
    simpa using hs
  have hleft :
      finSum (fun i : Fin n => if i.val < k then (if shiftEmbed k onesFix y i then 1 else 0) else 0) =
        hammingWeight y := by
    -- Prove by general induction on `n` via `List.finRange` prefix!
    suffices ∀ (m : Nat) (hm : m ≤ k) (hmn : m ≤ n),
        finSum (fun i : Fin n => if i.val < m then (if shiftEmbed k onesFix y i then 1 else 0) else 0) =
        finSum (fun i : Fin k => if i.val < m then (if y i then 1 else 0) else 0) by
      have h := this k (Nat.le_refl k) (by omega)
      rw [h]
      apply finSum_congr; intro i; simp [i.isLt]
    intro m
    induction m with
    | zero =>
      intro _ _
      simp only [Nat.not_lt_zero, ↓reduceIte, finSum_zero]
    | succ m ih =>
      intro hm hmn
      have hstepN :
          finSum (fun i : Fin n => if i.val < m + 1 then (if shiftEmbed k onesFix y i then 1 else 0) else 0) =
          finSum (fun i : Fin n => if i.val < m then (if shiftEmbed k onesFix y i then 1 else 0) else 0) +
          (if y ⟨m, by omega⟩ then 1 else 0) := by
        have hadd :
            finSum (fun i : Fin n => if i.val < m + 1 then (if shiftEmbed k onesFix y i then 1 else 0) else 0) =
            finSum (fun i : Fin n =>
              (if i.val < m then (if shiftEmbed k onesFix y i then 1 else 0) else 0) +
              (if i = ⟨m, by omega⟩ then (if y ⟨m, by omega⟩ then 1 else 0) else 0)) := by
          apply finSum_congr; intro i
          by_cases him : i = ⟨m, by omega⟩
          · subst him
            have hlt : m < k := by omega
            simp [shiftEmbed, hlt]
          · have hne : i.val ≠ m := fun h => him (Fin.ext h)
            have hiff : i.val < m + 1 ↔ i.val < m := by omega
            simp [him, hiff]
        have hind :
            finSum (fun i : Fin n => if i = ⟨m, by omega⟩ then (if y ⟨m, by omega⟩ then 1 else 0) else 0) =
              if y ⟨m, by omega⟩ then 1 else 0 := by
          have heq : (fun i : Fin n => if i = ⟨m, by omega⟩ then (if y ⟨m, by omega⟩ then 1 else 0) else 0) =
              (fun i : Fin n => (if y ⟨m, by omega⟩ then 1 else 0) * (if i = ⟨m, by omega⟩ then 1 else 0)) := by
            funext i; by_cases h : i = ⟨m, by omega⟩ <;> simp [h]
          rw [heq, finSum_mul_left, finSum_indicator, Nat.mul_one]
        rw [hadd, finSum_add, hind]
      have hstepK :
          finSum (fun i : Fin k => if i.val < m + 1 then (if y i then 1 else 0) else 0) =
          finSum (fun i : Fin k => if i.val < m then (if y i then 1 else 0) else 0) +
          (if y ⟨m, by omega⟩ then 1 else 0) := by
        have hadd :
            finSum (fun i : Fin k => if i.val < m + 1 then (if y i then 1 else 0) else 0) =
            finSum (fun i : Fin k =>
              (if i.val < m then (if y i then 1 else 0) else 0) +
              (if i = ⟨m, by omega⟩ then (if y ⟨m, by omega⟩ then 1 else 0) else 0)) := by
          apply finSum_congr; intro i
          by_cases him : i = ⟨m, by omega⟩
          · subst him; simp
          · have hne : i.val ≠ m := fun h => him (Fin.ext h)
            have hiff : i.val < m + 1 ↔ i.val < m := by omega
            simp [him, hiff]
        have hind :
            finSum (fun i : Fin k => if i = ⟨m, by omega⟩ then (if y ⟨m, by omega⟩ then 1 else 0) else 0) =
              if y ⟨m, by omega⟩ then 1 else 0 := by
          have heq : (fun i : Fin k => if i = ⟨m, by omega⟩ then (if y ⟨m, by omega⟩ then 1 else 0) else 0) =
              (fun i : Fin k => (if y ⟨m, by omega⟩ then 1 else 0) * (if i = ⟨m, by omega⟩ then 1 else 0)) := by
            funext i; by_cases h : i = ⟨m, by omega⟩ <;> simp [h]
          rw [heq, finSum_mul_left, finSum_indicator, Nat.mul_one]
        rw [hadd, finSum_add, hind]
      rw [hstepN, hstepK, ih (by omega) (by omega)]
  have hright :
      finSum (fun i : Fin n => if i.val < k then 0 else (if shiftEmbed k onesFix y i then 1 else 0)) =
        onesFix := by
    have hpre1 := hammingWeight_prefixOnes n (k + onesFix) hsum
    have hpre2 := hammingWeight_prefixOnes n k (by omega)
    have hadd :
        finSum (fun i : Fin n => if prefixOnes n (k + onesFix) i then 1 else 0) =
        finSum (fun i : Fin n =>
          (if prefixOnes n k i then 1 else 0) +
          (if i.val < k then 0 else (if shiftEmbed k onesFix y i then 1 else 0))) := by
      apply finSum_congr; intro i
      by_cases hik : i.val < k
      · have hlt : i.val < k + onesFix := by omega
        simp [prefixOnes, hik, hlt]
      · simp [prefixOnes, shiftEmbed, hik]
    rw [hammingWeight, finCount] at hpre1 hpre2
    rw [hadd, finSum_add, hpre2] at hpre1
    omega
  rw [hammingWeight, finCount, h1, hleft, hright]

/-- **General Non-Affine Symmetric Function Lower Bound (Fischer–Meyer–Paterson 1982):**
For any symmetric function `evalSym σ` on `n` variables whose spectrum has a non-period-2
witness `σ(w) ≠ σ(w + 2)` at boundary distance `r = min (w + 1) (n - w - 1) ≥ 1`, every
full-basis `B_2` formula `φ` computing `evalSym σ` satisfies
`12 * φ.leafSize ≥ (2 * r) * Nat.log2 (2 * r)`.
In particular, whenever `σ` is non-period-2 within the central window `[αn, (1 - α)n]`,
`L_{B2}(φ) = Ω(n log n)`. -/
theorem fmp82_symmetric_non_affine_nlogn_lb {n : Nat} (σ : Fin (n + 1) → Bool)
    (w : Nat) (hw : w + 2 ≤ n) (hneq : σ ⟨w, by omega⟩ ≠ σ ⟨w + 2, by omega⟩)
    (φ : B2Form n) (hφ : φ.eval = evalSym σ) :
    let r := min (w + 1) (n - w - 1)
    (2 * r) * Nat.log2 (2 * r) ≤ 12 * φ.leafSize := by
  intro r
  have hrPos : 1 ≤ r := by simp only [r]; omega
  have h2rLe : 2 * r ≤ n := by simp only [r]; omega
  let onesFix := w + 1 - r
  have hsum : 2 * r + onesFix ≤ n := by simp only [r, onesFix]; omega
  let τ : Fin (2 * r + 1) → Bool := fun j => σ ⟨onesFix + j.val, by omega⟩
  let φ' : B2Form (2 * r) := shiftRestrictB2 (2 * r) onesFix h2rLe φ
  have hφ'eval : φ'.eval = evalSym τ := by
    funext y
    rw [eval_shiftRestrictB2, hφ, evalSym, evalSym]
    have hwt := hammingWeight_shiftEmbed (n := n) (2 * r) onesFix hsum y
    simp only [τ]
    congr 1
    apply Fin.ext
    dsimp only
    omega
  have hdiam : ∀ ρ : Restriction (2 * r), ρ.IsCentral true → IsAffineOn (evalSym τ) ρ →
      ρ.freeCount ≤ 1 := by
    intro ρ hcent haff
    by_cases hle : ρ.freeCount ≤ 1
    · exact hle
    · exfalso
      have hgt : 1 < ρ.freeCount := by omega
      have hper := sym_affine_on_implies_slice_period2 τ haff
      have ⟨hlo, hhi⟩ := central_onesCount_bounds hcent
      have honesLe : ρ.onesCount ≤ r - 1 := by omega
      have htopGe : r + 1 ≤ ρ.onesCount + ρ.freeCount := by omega
      let j := r - 1 - ρ.onesCount
      have hj : j + 2 ≤ ρ.freeCount := by omega
      have heq := hper j hj
      simp only [τ] at heq
      have heqL : onesFix + (ρ.onesCount + j) = w := by simp only [onesFix, j]; omega
      have heqR : onesFix + (ρ.onesCount + j + 2) = w + 2 := by simp only [onesFix, j]; omega
      have h1 : σ ⟨onesFix + (ρ.onesCount + j), by omega⟩ = σ ⟨w, by omega⟩ := by
        congr 1; exact Fin.ext heqL
      have h2 : σ ⟨onesFix + (ρ.onesCount + j + 2), by omega⟩ = σ ⟨w + 2, by omega⟩ := by
        congr 1; exact Fin.ext heqR
      rw [h1, h2] at heq
      exact hneq heq
  have hlb := fmp82_affine_diameter_lb (D := 1) (Nat.le_refl 1) hdiam φ' hφ'eval
  simp only [Nat.div_one] at hlb
  have hsz := leafSize_shiftRestrictB2_le (2 * r) onesFix h2rLe φ
  exact Nat.le_trans hlb (Nat.mul_le_mul_left 12 hsz)

end PNP.FMP82RestrictionAndEliminationCore
