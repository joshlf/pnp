/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.COS15MonotoneMajorityCore
import Mathlib.Algebra.BigOperators.Fin

/-!
# Depth-`d` Monotone Majority Lower Bound Core for `N`-Bit Addition (`COS15` §§2.2–2.3)

This module formalizes the inductive hard distributions and single-round shrinkage machinery of
Xi Chen, Igor C. Oliveira, and Rocco A. Servedio, *"Addition is Harder than Counting for
Shallow Monotone Circuits"* (*STOC 2017*, `https://doi.org/10.1145/3055399.3055425`;
`https://arxiv.org/abs/1508.03061`), Sections 2.2–2.3:

1. **Width Schedule & Binary Representation Guard (`Fact 2.3`, `[COS15-E3]`):**
   - Defines `cos15Eps`, `cos15Delta`, `cos15N1`, `cos15NStar`, and `cos15N`.
   - Proves `fact2_3_width_bound` (`N_ℓ ≤ (2n)^ℓ 2^{12d} ≤ (2^{13} n)^d`) and
     `cos15NStar_binary_guard` (`ℓ - 1 < 2 ^ N*_ℓ` for all `1 ≤ n, d` and `2 ≤ ℓ`).
2. **Inductive Distributions & Sum Invariants (`Fact 2.4`):**
   - Defines block matrix concatenation `sectionsMat`, `(YES*_ℓ, NO*_ℓ)`, and
     `(YES_ℓ, NO_ℓ, YES'_ℓ, NO'_ℓ)` inductively in `cos15LevelDists`, verifying exact sums
     `(2^{N_ℓ}, 2^{N_ℓ} - 1, 2^{N_ℓ} - 1, 2^{N_ℓ} - (ℓ + 1))`.
3. **Hard-Wiring Reductions & Symmetric `Claim 2.8`:**
   - Proves `lemma2_5_prime_to_star` and `lemma2_6_unprimed_to_star`.
   - Proves `normalizeRootThr_spec` and `claim2_8_symmetric` symmetrically over both
     `2 * h < m` and `m ≤ 2 * h`.
-/

set_option autoImplicit false

namespace PNP.COS15AdditionDepthLowerBoundCore

open PNP.COS15MonotoneMajorityCore
open scoped BigOperators

/-! ## Section 1: Parameter Schedule & `Fact 2.3` Width Bounds -/

/-- Base advantage parameter `ε = 2 ^ (-12 * d)` in `ℚ`. -/
def cos15Eps (d : Nat) : ℚ :=
  1 / ((2 ^ (12 * d) : Nat) : ℚ)

/-- Level-`ℓ` advantage parameter `δ_ℓ = 7 ^ (ℓ - 2) * ε`. -/
def cos15Delta (d ℓ : Nat) : ℚ :=
  ((7 ^ (ℓ - 2) : Nat) : ℚ) * cos15Eps d

/-- Level-`1` block column count `N₁ = n / ε = n * 2 ^ (12 * d)`. -/
def cos15N1 (d n : Nat) : Nat :=
  n * 2 ^ (12 * d)

/-- Inductive column count `N_ℓ` (`N₁ = n * 2^{12d}`, `N_{ℓ+1} = n * N_ℓ + 1`). -/
def cos15N (d n : Nat) : Nat → Nat
  | 0 => 0
  | 1 => cos15N1 d n
  | ℓ + 2 => n * cos15N d n (ℓ + 1) + 1

/-- Intermediate star width `N*_ℓ = n * N_{ℓ-1}` (`ℓ ≥ 2`), with `N*_1 = N₁`. -/
def cos15NStar (d n : Nat) : Nat → Nat
  | 0 => 0
  | 1 => cos15N1 d n
  | ℓ + 2 => n * cos15N d n (ℓ + 1)

/-- Positivity of `cos15N d n ℓ` whenever `1 ≤ n` and `1 ≤ ℓ`. -/
theorem cos15N_pos {d n ℓ : Nat} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) : 0 < cos15N d n ℓ := by
  induction ℓ with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero =>
          dsimp only [cos15N, cos15N1]
          exact Nat.mul_pos hn Nat.one_le_two_pow
      | succ k' =>
          dsimp only [cos15N]
          omega

/-- Positivity of `cos15NStar d n ℓ` whenever `1 ≤ n` and `1 ≤ ℓ`. -/
theorem cos15NStar_pos {d n ℓ : Nat} (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) : 0 < cos15NStar d n ℓ := by
  cases ℓ with
  | zero => omega
  | succ k =>
      cases k with
      | zero =>
          dsimp only [cos15NStar, cos15N1]
          exact Nat.mul_pos hn Nat.one_le_two_pow
      | succ k' =>
          dsimp only [cos15NStar]
          exact Nat.mul_pos hn (cos15N_pos hn (by omega))

/-- For `ℓ ≥ 2`, `cos15N d n ℓ = cos15NStar d n ℓ + 1`. -/
theorem cos15N_eq_succ_star {d n ℓ : Nat} (hℓ : 2 ≤ ℓ) :
    cos15N d n ℓ = cos15NStar d n ℓ + 1 := by
  cases ℓ with
  | zero => omega
  | succ k =>
      cases k with
      | zero => omega
      | succ k' => rfl

/-- Monotonicity of `cos15N d n` in `ℓ` when `1 ≤ n`. -/
theorem cos15N_mono {d n : Nat} (hn : 1 ≤ n) :
    ∀ {a b : Nat}, a ≤ b → cos15N d n a ≤ cos15N d n b := by
  intro a b hab
  induction b with
  | zero =>
      have ha : a = 0 := by omega
      subst ha; exact le_rfl
  | succ m ih =>
      by_cases hle : a ≤ m
      · refine le_trans (ih hle) ?_
        cases m with
        | zero => exact Nat.zero_le _
        | succ m' =>
            have hmul : cos15N d n (m' + 1) ≤ n * cos15N d n (m' + 1) := by
              simpa using Nat.mul_le_mul_right (cos15N d n (m' + 1)) hn
            change cos15N d n (m' + 1) ≤ n * cos15N d n (m' + 1) + 1
            omega
      · have ha : a = m + 1 := by omega
        subst ha; exact le_rfl

/-- Strict binary representation guard (`[COS15-E3]`): `ℓ - 1 < 2 ^ (cos15NStar d n ℓ)`. -/
theorem cos15NStar_binary_guard {d n ℓ : Nat} (hn : 1 ≤ n) (hℓ : 2 ≤ ℓ) :
    ℓ - 1 < 2 ^ (cos15NStar d n ℓ) := by
  have hge : ℓ - 1 ≤ cos15NStar d n ℓ := by
    have hN : ∀ k, k ≤ cos15N d n k := by
      intro k
      induction k with
      | zero => simp [cos15N]
      | succ k' ih =>
          cases k' with
          | zero =>
              have h1 : 1 ≤ cos15N d n 1 := cos15N_pos hn (by decide : 1 ≤ 1)
              change 1 ≤ cos15N d n 1
              exact h1
          | succ k'' =>
              change k'' + 2 ≤ n * cos15N d n (k'' + 1) + 1
              have hmul : cos15N d n (k'' + 1) ≤ n * cos15N d n (k'' + 1) := by
                simpa using Nat.mul_le_mul_right (cos15N d n (k'' + 1)) hn
              omega
    cases ℓ with
    | zero => omega
    | succ k =>
        cases k with
        | zero => omega
        | succ k' =>
            dsimp only [cos15NStar]
            have hk := hN (k' + 1)
            have hmul : cos15N d n (k' + 1) ≤ n * cos15N d n (k' + 1) := by
              simpa using Nat.mul_le_mul_right (cos15N d n (k' + 1)) hn
            omega
  have hpow : ∀ m : Nat, m < 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Nat.pow_succ, Nat.mul_two]
        have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        omega
  exact lt_of_le_of_lt hge (hpow (cos15NStar d n ℓ))

/-- **COS15 Fact 2.3:** For `1 ≤ n` and `1 ≤ ℓ ≤ d`, `cos15N d n ℓ ≤ (2 ^ 13 * n) ^ d`. -/
theorem fact2_3_width_bound {d n ℓ : Nat} (hn : 1 ≤ n) (hℓ1 : 1 ≤ ℓ) (hℓd : ℓ ≤ d) :
    cos15N d n ℓ ≤ (2 * n) ^ ℓ * 2 ^ (12 * d) ∧
    cos15N d n ℓ ≤ (2 ^ 13 * n) ^ d := by
  have hrec : ∀ k, 1 ≤ k → cos15N d n k ≤ (2 * n) ^ k * 2 ^ (12 * d) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k' ih =>
        cases k' with
        | zero =>
            dsimp only [cos15N, cos15N1]
            rw [Nat.pow_one]
            exact Nat.mul_le_mul_right _ (by omega : n ≤ 2 * n)
        | succ k'' =>
            have hk' : 1 ≤ k'' + 1 := by omega
            have ih' := ih hk'
            dsimp only [cos15N]
            have hpos : 1 ≤ n * cos15N d n (k'' + 1) :=
              Nat.mul_pos hn (cos15N_pos hn hk')
            have hmul : 2 * n * cos15N d n (k'' + 1) =
                n * cos15N d n (k'' + 1) + n * cos15N d n (k'' + 1) := by ring
            have hstep : n * cos15N d n (k'' + 1) + 1 ≤ (2 * n) * cos15N d n (k'' + 1) := by
              rw [hmul]; omega
            calc n * cos15N d n (k'' + 1) + 1
                ≤ (2 * n) * cos15N d n (k'' + 1) := hstep
              _ ≤ (2 * n) * ((2 * n) ^ (k'' + 1) * 2 ^ (12 * d)) :=
                  Nat.mul_le_mul_left _ ih'
              _ = (2 * n) ^ (k'' + 2) * 2 ^ (12 * d) := by
                  rw [Nat.pow_succ (2 * n) (k'' + 1)]
                  ring
  have h1 := hrec ℓ hℓ1
  have hbase : 1 ≤ 2 * n := by omega
  have hpow_le : (2 * n) ^ ℓ ≤ (2 * n) ^ d := Nat.pow_le_pow_right hbase hℓd
  have h2 : (2 * n) ^ ℓ * 2 ^ (12 * d) ≤ (2 ^ 13 * n) ^ d := by
    calc (2 * n) ^ ℓ * 2 ^ (12 * d)
        ≤ (2 * n) ^ d * 2 ^ (12 * d) := Nat.mul_le_mul_right _ hpow_le
      _ = (2 * n) ^ d * (2 ^ 12) ^ d := by rw [← Nat.pow_mul, Nat.mul_comm 12 d]
      _ = ((2 * n) * 2 ^ 12) ^ d := by rw [← Nat.mul_pow]
      _ = (2 ^ 13 * n) ^ d := by
          congr 1
          rw [show 13 = 1 + 12 by decide, Nat.pow_add, Nat.pow_one]
          ring
  exact ⟨h1, le_trans h1 h2⟩

/-! ## Section 2: Section Concatenation, Inductive Distributions & `Fact 2.4` -/

/-- Concatenates `n` section matrices of dimension `r × w` left-to-right into `Mat r (n * w)`. -/
def sectionsMat {r n w : Nat} (sec : Fin n → Mat r w) : Mat r (n * w) :=
  fun i j =>
    if hw : 0 < w then
      sec ⟨j.val / w, (Nat.div_lt_iff_lt_mul hw).mpr j.isLt⟩ i ⟨j.val % w, Nat.mod_lt j.val hw⟩
    else false

/-- `additionSum` of `sectionsMat sec` equals the base-`2^w` weighted sum of section sums. -/
theorem additionSum_sectionsMat {r n w : Nat} (hw : 0 < w) (sec : Fin n → Mat r w) :
    additionSum (sectionsMat sec) =
      ∑ t : Fin n, 2 ^ ((n - 1 - t.val) * w) * additionSum (sec t) := by
  unfold additionSum
  have hcol : ∀ t : Fin n, ∀ c : Fin w,
      2 ^ (n * w - 1 - (t.val * w + c.val)) *
        (∑ i : Fin r, if sectionsMat sec i ⟨t.val * w + c.val, by
            have ht := t.isLt; have hc := c.isLt
            calc t.val * w + c.val < t.val * w + w := Nat.add_lt_add_left hc _
              _ = (t.val + 1) * w := by rw [Nat.succ_mul]
              _ ≤ n * w := Nat.mul_le_mul_right w ht⟩ then 1 else 0) =
      2 ^ ((n - 1 - t.val) * w) * (2 ^ (w - 1 - c.val) *
        (∑ i : Fin r, if sec t i c then 1 else 0)) := by
    intro t c
    have hlt : t.val * w + c.val < n * w := by
      have ht := t.isLt; have hc := c.isLt
      calc t.val * w + c.val < t.val * w + w := Nat.add_lt_add_left hc _
        _ = (t.val + 1) * w := by rw [Nat.succ_mul]
        _ ≤ n * w := Nat.mul_le_mul_right w ht
    have hdiv : (t.val * w + c.val) / w = t.val := by
      rw [Nat.mul_comm t.val w, Nat.mul_add_div hw, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
    have hmod : (t.val * w + c.val) % w = c.val := by
      rw [Nat.mul_comm t.val w, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
    have hsec : ∀ i : Fin r,
        sectionsMat sec i ⟨t.val * w + c.val, hlt⟩ = sec t i c := fun i => by
      dsimp only [sectionsMat]
      simp only [hw, ↓reduceDIte]
      have hf1 : (⟨(t.val * w + c.val) / w, (Nat.div_lt_iff_lt_mul hw).mpr hlt⟩ : Fin n) = t :=
        Fin.ext hdiv
      have hf2 : (⟨(t.val * w + c.val) % w, Nat.mod_lt _ hw⟩ : Fin w) = c := Fin.ext hmod
      rw [hf1, hf2]
    have hexp : n * w - 1 - (t.val * w + c.val) = (n - 1 - t.val) * w + (w - 1 - c.val) := by
      have ht : t.val + 1 ≤ n := t.isLt
      have hc : c.val + 1 ≤ w := c.isLt
      have hmul : (n - 1 - t.val) * w + w = (n - t.val) * w := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, show n - 1 - t.val + 1 = n - t.val by omega]
      have hnt : t.val * w + (n - t.val) * w = n * w := by
        rw [← Nat.add_mul, Nat.add_sub_cancel' (Nat.le_of_lt t.isLt)]
      omega
    simp_rw [hsec]
    rw [hexp, Nat.pow_add, Nat.mul_assoc]
  have hrange : (∑ j : Fin (n * w), 2 ^ (n * w - 1 - j.val) *
      (∑ i : Fin r, if sectionsMat sec i j then 1 else 0)) =
      ∑ j ∈ Finset.range (n * w),
        2 ^ (n * w - 1 - j) *
          (∑ i : Fin r, if h : j < n * w then if sectionsMat sec i ⟨j, h⟩ then 1 else 0 else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (n := n * w) (fun j => 2 ^ (n * w - 1 - j) *
        (∑ i : Fin r, if h : j < n * w then if sectionsMat sec i ⟨j, h⟩ then 1 else 0 else 0))]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [j.isLt]
  rw [hrange]
  clear hrange
  have hblocks : ∀ m : Nat, m ≤ n →
      (∑ j ∈ Finset.range (m * w),
        2 ^ (n * w - 1 - j) *
          (∑ i : Fin r, if h : j < n * w then if sectionsMat sec i ⟨j, h⟩ then 1 else 0 else 0)) =
      ∑ t ∈ Finset.range m, if ht : t < n then
        2 ^ ((n - 1 - t) * w) * ∑ c : Fin w, 2 ^ (w - 1 - c.val) *
          (∑ i : Fin r, if sec ⟨t, ht⟩ i c then 1 else 0) else 0 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
        intro hm
        rw [Nat.succ_mul, Finset.sum_range_add, ih (by omega), Finset.sum_range_succ]
        congr 1
        have hm_lt : m < n := by omega
        simp only [hm_lt, ↓reduceDIte]
        have hseg : (∑ c ∈ Finset.range w, 2 ^ (n * w - 1 - (m * w + c)) *
            (∑ i : Fin r, if h : m * w + c < n * w then
              if sectionsMat sec i ⟨m * w + c, h⟩ then 1 else 0 else 0)) =
            ∑ c : Fin w, 2 ^ ((n - 1 - m) * w) *
              (2 ^ (w - 1 - c.val) * ∑ i : Fin r, if sec ⟨m, hm_lt⟩ i c then 1 else 0) := by
          rw [← Fin.sum_univ_eq_sum_range (n := w) (fun c => 2 ^ (n * w - 1 - (m * w + c)) *
              (∑ i : Fin r, if h : m * w + c < n * w then
                if sectionsMat sec i ⟨m * w + c, h⟩ then 1 else 0 else 0))]
          refine Finset.sum_congr rfl fun c _ => ?_
          have hlt : m * w + c.val < n * w := by
            calc m * w + c.val < m * w + w := Nat.add_lt_add_left c.isLt _
              _ = (m + 1) * w := by rw [Nat.succ_mul]
              _ ≤ n * w := Nat.mul_le_mul_right w hm
          simp only [hlt, ↓reduceDIte]
          exact hcol ⟨m, hm_lt⟩ c
        rw [hseg, ← Finset.mul_sum]
  rw [hblocks n (le_refl n)]
  rw [← Fin.sum_univ_eq_sum_range (n := n) (fun t => if ht : t < n then
      2 ^ ((n - 1 - t) * w) * ∑ c : Fin w, 2 ^ (w - 1 - c.val) *
        (∑ i : Fin r, if sec ⟨t, ht⟩ i c then 1 else 0) else 0)]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [t.isLt]

/-- All-zero `r × w` matrix. -/
def zeroMat (r w : Nat) : Mat r w := fun _ _ => false

/-- All-one `r × w` matrix. -/
def oneMat (r w : Nat) : Mat r w := fun _ _ => true

/-- `SUM(zeroMat r w) = 0`. -/
theorem additionSum_zeroMat (r w : Nat) : additionSum (zeroMat r w) = 0 := by
  simp [additionSum, zeroMat]

/-- `SUM(oneMat r w) = r * (2 ^ w - 1)`. -/
theorem additionSum_oneMat (r w : Nat) : additionSum (oneMat r w) = r * (2 ^ w - 1) := by
  have hinv := additionSum_negMat (zeroMat r w)
  have hneg : negMat (zeroMat r w) = oneMat r w := rfl
  rw [hneg, additionSum_zeroMat, Nat.sub_zero] at hinv
  exact hinv

/-- Telescoping block identity `∑_{t=a}^{b-1} (2^w - 1) * 2^{(b - 1 - t) * w} = 2^{(b - a) * w} - 1`. -/
private theorem block_geom_sum (w a b : Nat) (hab : a ≤ b) :
    (∑ t ∈ Finset.Ico a b, (2 ^ w - 1) * 2 ^ ((b - 1 - t) * w)) = 2 ^ ((b - a) * w) - 1 := by
  have hgen : ∀ k, k ≤ b →
      (∑ t ∈ Finset.Ico (b - k) b, (2 ^ w - 1) * 2 ^ ((b - 1 - t) * w)) = 2 ^ (k * w) - 1 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro hk
        have hlt : b - (k + 1) < b := by omega
        have hsplit : Finset.Ico (b - (k + 1)) b = insert (b - (k + 1)) (Finset.Ico (b - k) b) := by
          ext t
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        have hnot : b - (k + 1) ∉ Finset.Ico (b - k) b := by
          simp only [Finset.mem_Ico]; omega
        rw [hsplit, Finset.sum_insert hnot, ih (by omega)]
        have hexp : b - 1 - (b - (k + 1)) = k := by omega
        rw [hexp, Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (k * w)) (2 ^ w)]
        have h1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
        have h2 : 1 ≤ 2 ^ (k * w) := Nat.one_le_two_pow
        have hmul_sub : (2 ^ w - 1) * 2 ^ (k * w) = 2 ^ w * 2 ^ (k * w) - 2 ^ (k * w) :=
          Nat.sub_mul (2 ^ w) 1 (2 ^ (k * w)) |>.trans (by simp)
        rw [hmul_sub]
        have hle : 2 ^ (k * w) ≤ 2 ^ w * 2 ^ (k * w) := Nat.le_mul_of_pos_left _ h1
        omega
  have h1 := hgen (b - a) (by omega)
  rwa [show b - (b - a) = a by omega] at h1

/-- Combines a prefix section assignment `< t` with a tail section assignment `≥ t`. -/
def combineTail {r n w : Nat} (t : Nat) (pref tail : Fin n → Mat r w) : Mat r (n * w) :=
  sectionsMat fun i => if i.val < t then pref i else tail i

/-- Matrix construction for `YES*_ℓ`: `pref` on `< T`, `mid` at `T`, `zeroMat` on `> T`. -/
def yesStarMat {r n w : Nat} (T : Fin n) (pref : Fin n → Mat r w) (mid : Mat r w) :
    Mat r (n * w) :=
  sectionsMat fun i => if i.val < T.val then pref i else if i.val = T.val then mid else zeroMat r w

/-- Matrix construction for `NO*_ℓ`: `pref` on `< T`, `mid` at `T`, `oneMat` on `> T`. -/
def noStarMat {r n w : Nat} (T : Fin n) (pref : Fin n → Mat r w) (mid : Mat r w) :
    Mat r (n * w) :=
  sectionsMat fun i => if i.val < T.val then pref i else if i.val = T.val then mid else oneMat r w

/-- `SUM(yesStarMat T pref mid) = 2^{n*w}` when all `< T` sections have sum `2^w - 1` and `SUM(mid) = 2^w`. -/
theorem additionSum_yesStarMat {r n w : Nat} (hw : 0 < w) (T : Fin n)
    (pref : Fin n → Mat r w) (mid : Mat r w)
    (hpref : ∀ i : Fin n, i.val < T.val → additionSum (pref i) = 2 ^ w - 1)
    (hmid : additionSum mid = 2 ^ w) :
    additionSum (yesStarMat T pref mid) = 2 ^ (n * w) := by
  dsimp only [yesStarMat]
  rw [additionSum_sectionsMat hw]
  have hsplit : (∑ t : Fin n, 2 ^ ((n - 1 - t.val) * w) *
      additionSum (if t.val < T.val then pref t else if t.val = T.val then mid else zeroMat r w)) =
      (∑ t ∈ Finset.Ico 0 T.val, (2 ^ w - 1) * 2 ^ ((n - 1 - t) * w)) +
      2 ^ ((n - 1 - T.val) * w) * 2 ^ w := by
    have hIco : (∑ t : Fin n, 2 ^ ((n - 1 - t.val) * w) *
        additionSum (if t.val < T.val then pref t else if t.val = T.val then mid else zeroMat r w)) =
        ∑ t ∈ Finset.Ico 0 n, if ht : t < n then 2 ^ ((n - 1 - t) * w) *
          additionSum (if t < T.val then pref ⟨t, ht⟩ else
            if t = T.val then mid else zeroMat r w) else 0 := by
      have h0n : Finset.Ico 0 n = Finset.range n := by ext a; simp
      rw [h0n, ← Fin.sum_univ_eq_sum_range (n := n) (fun t => if ht : t < n then
          2 ^ ((n - 1 - t) * w) * additionSum (if t < T.val then pref ⟨t, ht⟩ else
            if t = T.val then mid else zeroMat r w) else 0)]
      refine Finset.sum_congr rfl fun t _ => by simp [t.isLt]
    rw [hIco, ← Finset.sum_Ico_consecutive _ (Nat.zero_le T.val) (Nat.le_of_lt T.isLt)]
    have hhead : (∑ t ∈ Finset.Ico 0 T.val, if ht : t < n then 2 ^ ((n - 1 - t) * w) *
        additionSum (if t < T.val then pref ⟨t, ht⟩ else
          if t = T.val then mid else zeroMat r w) else 0) =
        ∑ t ∈ Finset.Ico 0 T.val, (2 ^ w - 1) * 2 ^ ((n - 1 - t) * w) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht1 : t < T.val := (Finset.mem_Ico.mp ht).2
      have htn : t < n := lt_trans ht1 T.isLt
      simp only [htn, ht1, ↓reduceDIte, ↓reduceIte, hpref ⟨t, htn⟩ ht1, Nat.mul_comm]
    have htail : (∑ t ∈ Finset.Ico T.val n, if ht : t < n then 2 ^ ((n - 1 - t) * w) *
        additionSum (if t < T.val then pref ⟨t, ht⟩ else
          if t = T.val then mid else zeroMat r w) else 0) =
        2 ^ ((n - 1 - T.val) * w) * 2 ^ w := by
      have hcon : Finset.Ico T.val n = insert T.val (Finset.Ico (T.val + 1) n) := by
        ext a; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : T.val ∉ Finset.Ico (T.val + 1) n := by simp
      rw [hcon, Finset.sum_insert hnot]
      have hz : (∑ t ∈ Finset.Ico (T.val + 1) n, if ht : t < n then 2 ^ ((n - 1 - t) * w) *
          additionSum (if t < T.val then pref ⟨t, ht⟩ else
            if t = T.val then mid else zeroMat r w) else 0) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have ht1 := (Finset.mem_Ico.mp ht).1
        have htn := (Finset.mem_Ico.mp ht).2
        simp [htn, show ¬(t < T.val) by omega, show t ≠ T.val by omega, additionSum_zeroMat]
      rw [hz, Nat.add_zero]
      simp [T.isLt, hmid]
    rw [hhead, htail]
  rw [hsplit]
  have hmul : (∑ t ∈ Finset.Ico 0 T.val, (2 ^ w - 1) * 2 ^ ((n - 1 - t) * w)) =
      2 ^ (n * w) - 2 ^ ((n - T.val) * w) := by
    have hshift : ∀ t ∈ Finset.Ico 0 T.val,
        (2 ^ w - 1) * 2 ^ ((n - 1 - t) * w) =
        2 ^ ((n - T.val) * w) * ((2 ^ w - 1) * 2 ^ ((T.val - 1 - t) * w)) := by
      intro t ht
      have ht1 : t < T.val := (Finset.mem_Ico.mp ht).2
      have hexp : (n - 1 - t) * w = (n - T.val) * w + (T.val - 1 - t) * w := by
        rw [← Nat.add_mul]
        congr 1
        have hT := T.isLt
        omega
      rw [hexp, Nat.pow_add]
      ring
    rw [Finset.sum_congr rfl hshift, ← Finset.mul_sum,
      block_geom_sum w 0 T.val (Nat.zero_le _), Nat.sub_zero,
      Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.pow_add, ← Nat.add_mul,
      Nat.sub_add_cancel (Nat.le_of_lt T.isLt)]
  rw [hmul, ← Nat.pow_add, show (n - 1 - T.val) * w + w = (n - T.val) * w by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one]; congr 1; have := T.isLt; omega]
  have hle : 2 ^ ((n - T.val) * w) ≤ 2 ^ (n * w) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right w (Nat.sub_le n T.val))
  omega

/-- `SUM(noStarMat T pref mid) = 2^{n*w} - r` when `< T` sections have sum `2^w - 1` and `SUM(mid) = 2^w - r`. -/
theorem additionSum_noStarMat {r n w : Nat} (hw : 0 < w) (hr : r ≤ 2 ^ w) (T : Fin n)
    (pref : Fin n → Mat r w) (mid : Mat r w)
    (hpref : ∀ i : Fin n, i.val < T.val → additionSum (pref i) = 2 ^ w - 1)
    (hmid : additionSum mid = 2 ^ w - r) :
    additionSum (noStarMat T pref mid) = 2 ^ (n * w) - r := by
  dsimp only [noStarMat]
  rw [additionSum_sectionsMat hw]
  have hIco : (∑ t : Fin n, 2 ^ ((n - 1 - t.val) * w) *
      additionSum (if t.val < T.val then pref t else if t.val = T.val then mid else oneMat r w)) =
      ∑ t ∈ Finset.Ico 0 n, if ht : t < n then 2 ^ ((n - 1 - t) * w) *
        additionSum (if t < T.val then pref ⟨t, ht⟩ else
          if t = T.val then mid else oneMat r w) else 0 := by
    have h0n : Finset.Ico 0 n = Finset.range n := by ext a; simp
    rw [h0n, ← Fin.sum_univ_eq_sum_range (n := n) (fun t => if ht : t < n then
        2 ^ ((n - 1 - t) * w) * additionSum (if t < T.val then pref ⟨t, ht⟩ else
          if t = T.val then mid else oneMat r w) else 0)]
    refine Finset.sum_congr rfl fun t _ => by simp [t.isLt]
  rw [hIco, ← Finset.sum_Ico_consecutive _ (Nat.zero_le T.val) (Nat.le_of_lt T.isLt)]
  have hhead : (∑ t ∈ Finset.Ico 0 T.val, if ht : t < n then 2 ^ ((n - 1 - t) * w) *
      additionSum (if t < T.val then pref ⟨t, ht⟩ else
        if t = T.val then mid else oneMat r w) else 0) =
      2 ^ (n * w) - 2 ^ ((n - T.val) * w) := by
    have hcon : (∑ t ∈ Finset.Ico 0 T.val, if ht : t < n then 2 ^ ((n - 1 - t) * w) *
        additionSum (if t < T.val then pref ⟨t, ht⟩ else
          if t = T.val then mid else oneMat r w) else 0) =
        ∑ t ∈ Finset.Ico 0 T.val,
          2 ^ ((n - T.val) * w) * ((2 ^ w - 1) * 2 ^ ((T.val - 1 - t) * w)) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht1 : t < T.val := (Finset.mem_Ico.mp ht).2
      have htn : t < n := lt_trans ht1 T.isLt
      have hexp : (n - 1 - t) * w = (n - T.val) * w + (T.val - 1 - t) * w := by
        rw [← Nat.add_mul]; congr 1; have := T.isLt; omega
      simp only [htn, ht1, ↓reduceDIte, ↓reduceIte, hpref ⟨t, htn⟩ ht1]
      rw [hexp, Nat.pow_add]
      ring
    rw [hcon, ← Finset.mul_sum, block_geom_sum w 0 T.val (Nat.zero_le _), Nat.sub_zero,
      Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.pow_add, ← Nat.add_mul,
      Nat.sub_add_cancel (Nat.le_of_lt T.isLt)]
  have hcon_tail : Finset.Ico T.val n = insert T.val (Finset.Ico (T.val + 1) n) := by
    ext a; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnot_tail : T.val ∉ Finset.Ico (T.val + 1) n := by simp
  rw [hhead, hcon_tail, Finset.sum_insert hnot_tail]
  have hmid_term : (if ht : T.val < n then 2 ^ ((n - 1 - T.val) * w) *
      additionSum (if T.val < T.val then pref ⟨T.val, ht⟩ else
        if T.val = T.val then mid else oneMat r w) else 0) =
      2 ^ ((n - T.val) * w) - r * 2 ^ ((n - 1 - T.val) * w) := by
    simp only [T.isLt, ↓reduceDIte, lt_self_iff_false, ↓reduceIte, hmid, Nat.mul_sub_left_distrib,
      ← Nat.pow_add]
    rw [show (n - 1 - T.val) * w + w = (n - T.val) * w by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one]; congr 1; have := T.isLt; omega, Nat.mul_comm r _]
  have hones_term : (∑ t ∈ Finset.Ico (T.val + 1) n, if ht : t < n then 2 ^ ((n - 1 - t) * w) *
      additionSum (if t < T.val then pref ⟨t, ht⟩ else
        if t = T.val then mid else oneMat r w) else 0) =
      r * 2 ^ ((n - 1 - T.val) * w) - r := by
    have hcon : (∑ t ∈ Finset.Ico (T.val + 1) n, if ht : t < n then 2 ^ ((n - 1 - t) * w) *
        additionSum (if t < T.val then pref ⟨t, ht⟩ else
          if t = T.val then mid else oneMat r w) else 0) =
        r * ∑ t ∈ Finset.Ico (T.val + 1) n, (2 ^ w - 1) * 2 ^ ((n - 1 - t) * w) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht1 := (Finset.mem_Ico.mp ht).1
      have htn := (Finset.mem_Ico.mp ht).2
      simp only [htn, ↓reduceDIte, show ¬(t < T.val) by omega, show t ≠ T.val by omega, ↓reduceIte,
        additionSum_oneMat]
      ring
    rw [hcon, block_geom_sum w (T.val + 1) n T.isLt, Nat.mul_sub_left_distrib, Nat.mul_one,
      show n - (T.val + 1) = n - 1 - T.val by omega]
  rw [hmid_term, hones_term]
  have hp1 : 2 ^ ((n - T.val) * w) ≤ 2 ^ (n * w) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right w (Nat.sub_le n T.val))
  have hp2 : r * 2 ^ ((n - 1 - T.val) * w) ≤ 2 ^ ((n - T.val) * w) := by
    calc r * 2 ^ ((n - 1 - T.val) * w)
        ≤ 2 ^ w * 2 ^ ((n - 1 - T.val) * w) := Nat.mul_le_mul_right _ hr
      _ = 2 ^ ((n - T.val) * w) := by
          rw [← Nat.pow_add, Nat.add_comm w, ← Nat.succ_mul]
          congr 2; have := T.isLt; omega
  have hp3 : r ≤ r * 2 ^ ((n - 1 - T.val) * w) := Nat.le_mul_of_pos_right r Nat.one_le_two_pow
  omega

/-- Extends `z : Mat ℓ Nstar` to `(ℓ + 1) × (Nstar + 1)` with col `0` all `0` and row `ℓ` `(0, 1⋯1)`. -/
def extendPrimeMat {ℓ Nstar : Nat} (z : Mat ℓ Nstar) : Mat (ℓ + 1) (Nstar + 1) :=
  fun i j =>
    if hi : i.val < ℓ then
      if hj : j.val = 0 then false else z ⟨i.val, hi⟩ ⟨j.val - 1, by omega⟩
    else j.val ≠ 0

/-- Extends `z : Mat ℓ Nstar` to `(ℓ + 1) × (Nstar + 1)` for `YES_ℓ` (bottom-left `1`, border `0`). -/
def extendYesMat {ℓ Nstar : Nat} (z : Mat ℓ Nstar) : Mat (ℓ + 1) (Nstar + 1) :=
  fun i j =>
    if hi : i.val < ℓ then
      if hj : j.val = 0 then false else z ⟨i.val, hi⟩ ⟨j.val - 1, by omega⟩
    else j.val = 0

/-- Extends `z : Mat ℓ Nstar` to `(ℓ + 1) × (Nstar + 1)` for `NO_ℓ` (bottom-left `1`, row `ℓ` = `bin(ℓ - 1)`). -/
def extendNoMat {ℓ Nstar : Nat} (z : Mat ℓ Nstar) : Mat (ℓ + 1) (Nstar + 1) :=
  fun i j =>
    if hi : i.val < ℓ then
      if hj : j.val = 0 then false else z ⟨i.val, hi⟩ ⟨j.val - 1, by omega⟩
    else if hj : j.val = 0 then true
    else Nat.testBit (ℓ - 1) (Nstar - 1 - (j.val - 1))

private theorem additionSum_extend_common {ℓ Nstar : Nat} (z : Mat ℓ Nstar)
    (bot : Fin (Nstar + 1) → Bool)
    (m : Mat (ℓ + 1) (Nstar + 1))
    (hm_top : ∀ (i : Fin (ℓ + 1)) (hi : i.val < ℓ) (j : Fin (Nstar + 1)),
      m i j = if hj : j.val = 0 then false else z ⟨i.val, hi⟩ ⟨j.val - 1, by have := j.isLt; omega⟩)
    (hm_bot : ∀ j : Fin (Nstar + 1), m ⟨ℓ, Nat.lt_succ_self ℓ⟩ j = bot j) :
    additionSum m =
      additionSum z + ∑ j : Fin (Nstar + 1), 2 ^ (Nstar - j.val) * (if bot j then 1 else 0) := by
  unfold additionSum
  have hcol : ∀ j : Fin (Nstar + 1),
      (∑ i : Fin (ℓ + 1), if m i j then 1 else 0) =
      (if h : j.val = 0 then 0 else
        ∑ i : Fin ℓ, if z i ⟨j.val - 1, by have := j.isLt; omega⟩ then 1 else 0) +
      (if bot j then 1 else 0) := by
    intro j
    rw [Fin.sum_univ_castSucc]
    have hbot : (if m (Fin.last ℓ) j then 1 else 0) = if bot j then 1 else 0 := by
      have hl : (Fin.last ℓ : Fin (ℓ + 1)) = ⟨ℓ, Nat.lt_succ_self ℓ⟩ := rfl
      rw [hl, hm_bot]
    have htop : (∑ i : Fin ℓ, if m i.castSucc j then 1 else 0) =
        if h : j.val = 0 then 0 else
          ∑ i : Fin ℓ, if z i ⟨j.val - 1, by have := j.isLt; omega⟩ then 1 else 0 := by
      by_cases hj : j.val = 0
      · simp only [hj, ↓reduceDIte]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hm_top i.castSucc i.isLt j]
        simp [hj]
      · simp only [hj, ↓reduceDIte]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hm_top i.castSucc i.isLt j]
        simp [hj]
    rw [htop, hbot]
  have hexp : ∀ j : Fin (Nstar + 1), Nstar + 1 - 1 - j.val = Nstar - j.val := fun j => by omega
  simp_rw [hexp, hcol, Nat.mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Fin.sum_univ_succ]
  have h0 : 2 ^ (Nstar - (0 : Fin (Nstar + 1)).val) *
      (if h : (0 : Fin (Nstar + 1)).val = 0 then 0 else
        ∑ i : Fin ℓ, if z i ⟨(0 : Fin (Nstar + 1)).val - 1, by omega⟩ then 1 else 0) = 0 := by
    simp
  rw [h0, Nat.zero_add]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hc0 : c.succ.val ≠ 0 := Nat.succ_ne_zero c.val
  simp only [Fin.val_succ, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceDIte,
    Nat.add_sub_cancel]
  rw [show Nstar - (c.val + 1) = Nstar - 1 - c.val by omega]

private theorem sum_pow_two_succ (N : Nat) :
    (∑ c : Fin N, 2 ^ (N - 1 - c.val)) = 2 ^ N - 1 := by
  have hrange : (∑ c : Fin N, 2 ^ (N - 1 - c.val)) = ∑ j ∈ Finset.range N, 2 ^ (N - 1 - j) :=
    Fin.sum_univ_eq_sum_range (n := N) (fun j => 2 ^ (N - 1 - j))
  rw [hrange]
  have hgen : ∀ a, a ≤ N → (∑ j ∈ Finset.range a, 2 ^ (N - 1 - j)) = 2 ^ N - 2 ^ (N - a) := by
    intro a
    induction a with
    | zero => intro _; simp
    | succ a ih =>
        intro ha
        rw [Finset.sum_range_succ, ih (by omega)]
        rw [show N - 1 - a = N - (a + 1) by omega]
        have hp1 : 2 ^ (N - a) ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) (by omega)
        have hpow : 2 ^ (N - a) = 2 * 2 ^ (N - (a + 1)) := by
          rw [show N - a = (N - (a + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        omega
  rw [hgen N (le_refl N), Nat.sub_self, Nat.pow_zero]

private theorem binary_rep_sum (m Nstar : Nat) (hm : m < 2 ^ Nstar) :
    (∑ c : Fin Nstar, 2 ^ (Nstar - 1 - c.val) *
      (if Nat.testBit m (Nstar - 1 - c.val) then 1 else 0)) = m := by
  have hrev : (∑ c : Fin Nstar, 2 ^ (Nstar - 1 - c.val) *
      (if Nat.testBit m (Nstar - 1 - c.val) then 1 else 0)) =
      ∑ k ∈ Finset.range Nstar, 2 ^ k * (if Nat.testBit m k then 1 else 0) := by
    let revEquiv : Fin Nstar ≃ Fin Nstar :=
      { toFun := fun c => ⟨Nstar - 1 - c.val, by omega⟩
        invFun := fun c => ⟨Nstar - 1 - c.val, by omega⟩
        left_inv := fun c => by ext; dsimp only; omega
        right_inv := fun c => by ext; dsimp only; omega }
    have hrev_eq : (∑ c : Fin Nstar, 2 ^ (Nstar - 1 - c.val) *
        (if Nat.testBit m (Nstar - 1 - c.val) then 1 else 0)) =
        ∑ c : Fin Nstar, 2 ^ (revEquiv c).val *
          (if Nat.testBit m (revEquiv c).val then 1 else 0) := rfl
    rw [hrev_eq, Equiv.sum_comp revEquiv (fun c => 2 ^ c.val * (if Nat.testBit m c.val then 1 else 0))]
    rw [← Fin.sum_univ_eq_sum_range (n := Nstar) (fun k => 2 ^ k * (if Nat.testBit m k then 1 else 0))]
  rw [hrev]
  have hgen : ∀ K r, r < 2 ^ K →
      (∑ k ∈ Finset.range K, 2 ^ k * (if Nat.testBit r k then 1 else 0)) = r := by
    intro K
    induction K with
    | zero => intro r hr; simp at hr; subst hr; simp
    | succ K ih =>
        intro r hr
        rw [Finset.sum_range_succ']
        have hhalf : r / 2 < 2 ^ K := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by
          rw [← Nat.pow_succ]; exact hr)
        have hrec := ih (r / 2) hhalf
        have heq : (∑ k ∈ Finset.range K, 2 ^ (k + 1) * (if Nat.testBit r (k + 1) then 1 else 0)) =
            2 * ∑ k ∈ Finset.range K, 2 ^ k * (if Nat.testBit (r / 2) k then 1 else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Nat.testBit_succ, Nat.pow_succ]
          ring
        rw [heq, hrec]
        have hbit0 : (if Nat.testBit r 0 then 1 else 0) = r % 2 := by
          simp only [Nat.testBit_zero]
          cases Nat.mod_two_eq_zero_or_one r with
          | inl h => simp [h]
          | inr h => simp [h]
        rw [Nat.pow_zero, Nat.one_mul, hbit0]
        omega
  exact hgen Nstar m hm

/-- `SUM(extendPrimeMat z) = SUM(z) + (2 ^ Nstar - 1)`. -/
theorem additionSum_extendPrimeMat {ℓ Nstar : Nat} (z : Mat ℓ Nstar) :
    additionSum (extendPrimeMat z) = additionSum z + (2 ^ Nstar - 1) := by
  have hcol : (∑ j : Fin (Nstar + 1), 2 ^ (Nstar - j.val) *
      (if decide (j.val ≠ 0) then (1 : Nat) else 0)) = 2 ^ Nstar - 1 := by
    rw [Fin.sum_univ_succ]
    have h0 : 2 ^ (Nstar - (0 : Fin (Nstar + 1)).val) *
        (if decide ((0 : Fin (Nstar + 1)).val ≠ 0) = true then 1 else 0) = 0 := by simp
    rw [h0, Nat.zero_add]
    have hrest : (∑ c : Fin Nstar, 2 ^ (Nstar - c.succ.val) *
        (if decide (c.succ.val ≠ 0) = true then 1 else 0)) =
        ∑ c : Fin Nstar, 2 ^ (Nstar - 1 - c.val) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Fin.val_succ]
      have hne : c.val + 1 ≠ 0 := Nat.succ_ne_zero c.val
      simp only [hne, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, Nat.mul_one]
      congr 1; have := c.isLt; omega
    rw [hrest, sum_pow_two_succ]
  rw [additionSum_extend_common z (fun j => decide (j.val ≠ 0)) (extendPrimeMat z)
    (fun i hi j => by dsimp only [extendPrimeMat]; simp only [hi, ↓reduceDIte])
    (fun j => by dsimp only [extendPrimeMat]; simp)]
  exact congrArg (additionSum z + ·) hcol

/-- `SUM(extendYesMat z) = SUM(z) + 2 ^ Nstar`. -/
theorem additionSum_extendYesMat {ℓ Nstar : Nat} (z : Mat ℓ Nstar) :
    additionSum (extendYesMat z) = additionSum z + 2 ^ Nstar := by
  have hcol : (∑ j : Fin (Nstar + 1), 2 ^ (Nstar - j.val) *
      (if decide (j.val = 0) then (1 : Nat) else 0)) = 2 ^ Nstar := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, Nat.sub_zero, Nat.mul_one, decide_true]
    have hz : (∑ c : Fin Nstar, 2 ^ (Nstar - c.succ.val) *
        (if decide (c.succ.val = 0) = true then 1 else 0)) = 0 :=
      Finset.sum_eq_zero fun c _ => by simp [Fin.val_succ]
    rw [hz, Nat.add_zero]
  rw [additionSum_extend_common z (fun j => decide (j.val = 0)) (extendYesMat z)
    (fun i hi j => by dsimp only [extendYesMat]; simp only [hi, ↓reduceDIte])
    (fun j => by dsimp only [extendYesMat]; simp)]
  exact congrArg (additionSum z + ·) hcol

/-- `SUM(extendNoMat z) = SUM(z) + 2 ^ Nstar + (ℓ - 1)` when `ℓ - 1 < 2 ^ Nstar`. -/
theorem additionSum_extendNoMat {ℓ Nstar : Nat} (hl : ℓ - 1 < 2 ^ Nstar) (z : Mat ℓ Nstar) :
    additionSum (extendNoMat z) = additionSum z + 2 ^ Nstar + (ℓ - 1) := by
  let bot : Fin (Nstar + 1) → Bool := fun j =>
    if j.val = 0 then true else Nat.testBit (ℓ - 1) (Nstar - 1 - (j.val - 1))
  have hcol : (∑ j : Fin (Nstar + 1), 2 ^ (Nstar - j.val) * (if bot j then (1 : Nat) else 0)) =
      2 ^ Nstar + (ℓ - 1) := by
    rw [Fin.sum_univ_succ]
    have h0 : 2 ^ (Nstar - (0 : Fin (Nstar + 1)).val) * (if bot 0 then 1 else 0) = 2 ^ Nstar := by
      simp [bot]
    rw [h0]
    congr 1
    have hrest : (∑ c : Fin Nstar, 2 ^ (Nstar - c.succ.val) * (if bot c.succ then 1 else 0)) =
        ∑ c : Fin Nstar, 2 ^ (Nstar - 1 - c.val) *
          (if Nat.testBit (ℓ - 1) (Nstar - 1 - c.val) then 1 else 0) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      dsimp only [bot]
      simp only [Fin.val_succ, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      have he : Nstar - (c.val + 1) = Nstar - 1 - c.val := by omega
      rw [he]
    rw [hrest, binary_rep_sum (ℓ - 1) Nstar hl]
  rw [additionSum_extend_common z bot (extendNoMat z)
    (fun i hi j => by dsimp only [extendNoMat]; simp only [hi, ↓reduceDIte])
    (fun j => by dsimp only [extendNoMat, bot]; simp)]
  rw [hcol, Nat.add_assoc]

/-- Bundle of the four level-`ℓ` hard distributions `(YES_ℓ, NO_ℓ, YES'_ℓ, NO'_ℓ)` and their
exact `Fact 2.4` sum invariants. -/
structure COS15LevelDists (d n ℓ : Nat) where
  yes : FinDist (Mat (ℓ + 1) (cos15N d n ℓ))
  no : FinDist (Mat (ℓ + 1) (cos15N d n ℓ))
  yesPrime : FinDist (Mat (ℓ + 1) (cos15N d n ℓ))
  noPrime : FinDist (Mat (ℓ + 1) (cos15N d n ℓ))
  yes_sum : ∀ x, yes.supp x → additionSum x = 2 ^ cos15N d n ℓ
  no_sum : ∀ y, no.supp y → additionSum y = 2 ^ cos15N d n ℓ - 1
  yesPrime_sum : ∀ x, yesPrime.supp x → additionSum x = 2 ^ cos15N d n ℓ - 1
  noPrime_sum : ∀ y, noPrime.supp y → additionSum y = 2 ^ cos15N d n ℓ - (ℓ + 1)

/-- Section distribution `D_{ℓ-1} = (1/2) NO_{ℓ-1} + (1/2) YES'_{ℓ-1}` used in level `ℓ`. -/
def cos15SectionDist {d n k : Nat} (prev : COS15LevelDists d n k) :
    FinDist (Mat (k + 1) (cos15N d n k)) :=
  prev.no.coin prev.yesPrime

/-- Intermediate distribution `YES*_ℓ` over `(k + 1) × (n * cos15N d n k)`. -/
def cos15YesStarDist {d n k : Nat} (hn : 1 ≤ n) (prev : COS15LevelDists d n k) :
    FinDist (Mat (k + 1) (n * cos15N d n k)) :=
  (FinDist.unifFin n hn).bind fun T =>
    ((cos15SectionDist prev).iidVec n).bind fun pref =>
      prev.yes.map fun mid => yesStarMat T pref mid

/-- Intermediate distribution `NO*_ℓ` over `(k + 1) × (n * cos15N d n k)`. -/
def cos15NoStarDist {d n k : Nat} (hn : 1 ≤ n) (prev : COS15LevelDists d n k) :
    FinDist (Mat (k + 1) (n * cos15N d n k)) :=
  (FinDist.unifFin n hn).bind fun T =>
    ((cos15SectionDist prev).iidVec n).bind fun pref =>
      prev.noPrime.map fun mid => noStarMat T pref mid

private theorem iidVec_supp_pointwise {α : Type*} (d : FinDist α) :
    ∀ {n : Nat} (pref : Fin n → α), (d.iidVec n).supp pref → ∀ i : Fin n, d.supp (pref i)
  | 0, _, _, i => Fin.elim0 i
  | m + 1, _, ⟨p, hp, a, ha, hsn⟩, i => by
      subst hsn
      refine Fin.lastCases ?_ ?_ i
      · simpa using ha
      · intro j; simpa using iidVec_supp_pointwise d p hp j

/-- Inductive sum invariant for `YES*_ℓ` and `NO*_ℓ` (`SUM = 2^{N*_ℓ}` and `2^{N*_ℓ} - ℓ`). -/
theorem fact2_4_star_sums {d n k : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k) (prev : COS15LevelDists d n k) :
    (∀ x, (cos15YesStarDist hn prev).supp x → additionSum x = 2 ^ (n * cos15N d n k)) ∧
    (∀ y, (cos15NoStarDist hn prev).supp y →
      additionSum y = 2 ^ (n * cos15N d n k) - (k + 1)) := by
  have hw : 0 < cos15N d n k := cos15N_pos hn hk
  have hk_le : k + 1 ≤ 2 ^ cos15N d n k := by
    have hkN : k ≤ cos15N d n k := by
      clear prev
      induction k with
      | zero => omega
      | succ j ih =>
          cases j with
          | zero => exact hw
          | succ j' =>
              have hpos : 1 ≤ cos15N d n (j' + 1) := cos15N_pos hn (by omega)
              have ih' := ih (by omega)
              have hmul : cos15N d n (j' + 1) ≤ n * cos15N d n (j' + 1) := by
                simpa using Nat.mul_le_mul_right _ hn
              dsimp only [cos15N]; omega
    have hpow : ∀ m : Nat, 1 ≤ m → m + 1 ≤ 2 ^ m := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
          cases m with
          | zero => decide
          | succ m' =>
              have ih' := ih (by omega)
              rw [Nat.pow_succ, Nat.mul_two]
              omega
    exact le_trans (by omega) (hpow _ hw)
  have hsec_sum : ∀ s, (cos15SectionDist prev).supp s → additionSum s = 2 ^ cos15N d n k - 1 := by
    rintro s (hs | hs)
    · exact prev.no_sum s hs
    · exact prev.yesPrime_sum s hs
  refine ⟨?_, ?_⟩
  · rintro x ⟨T, _, pref, hpref, mid, hmid, rfl⟩
    have hp := fun i (_hi : i.val < T.val) => hsec_sum (pref i) (iidVec_supp_pointwise _ pref hpref i)
    exact additionSum_yesStarMat hw T pref mid hp (prev.yes_sum mid hmid)
  · rintro y ⟨T, _, pref, hpref, mid, hmid, rfl⟩
    have hp := fun i (_hi : i.val < T.val) => hsec_sum (pref i) (iidVec_supp_pointwise _ pref hpref i)
    exact additionSum_noStarMat hw hk_le T pref mid hp (prev.noPrime_sum mid hmid)

/-- Inductive construction of `(YES_ℓ, NO_ℓ, YES'_ℓ, NO'_ℓ)` and proof of **COS15 Fact 2.4**
for every level `ℓ ≥ 1`. -/
def cos15LevelDists {d n : Nat} (hn : 1 ≤ n) : ∀ ℓ, 1 ≤ ℓ → COS15LevelDists d n ℓ
  | 0, h => absurd h (by decide)
  | 1, _ =>
      have hN1 : 0 < cos15N d n 1 := cos15N_pos hn (le_refl 1)
      have hf := fact2_4_base_sums hN1
      { yes := yes1Dist (cos15N d n 1) hN1
        no := no1Dist (cos15N d n 1)
        yesPrime := yes1PrimeDist (cos15N d n 1)
        noPrime := no1PrimeDist (cos15N d n 1) hN1
        yes_sum := hf.1
        no_sum := hf.2.1
        yesPrime_sum := hf.2.2.1
        noPrime_sum := hf.2.2.2 }
  | k + 2, _ =>
      let prev := cos15LevelDists hn (k + 1) (by omega)
      have hstar := fact2_4_star_sums hn (by omega : 1 ≤ k + 1) prev
      have hguard : (k + 2) - 1 < 2 ^ (cos15NStar d n (k + 2)) :=
        cos15NStar_binary_guard hn (by omega : 2 ≤ k + 2)
      have hpow_ge : k + 2 ≤ 2 ^ (n * cos15N d n (k + 1)) := by
        have hg : k + 1 < 2 ^ (n * cos15N d n (k + 1)) := hguard
        omega
      { yes := (cos15YesStarDist hn prev).map extendYesMat
        no := (cos15NoStarDist hn prev).map extendNoMat
        yesPrime := (cos15YesStarDist hn prev).map extendPrimeMat
        noPrime := (cos15NoStarDist hn prev).map extendPrimeMat
        yes_sum := by
          rintro x ⟨z, hz, rfl⟩
          have hsum : additionSum (N := cos15N d n (k + 2)) (extendYesMat z) =
              additionSum z + 2 ^ cos15NStar d n (k + 2) := additionSum_extendYesMat z
          rw [hsum, hstar.1 z hz]
          change 2 ^ cos15NStar d n (k + 2) + 2 ^ cos15NStar d n (k + 2) =
            2 ^ (cos15NStar d n (k + 2) + 1)
          rw [Nat.pow_succ, Nat.mul_two]
        no_sum := by
          rintro y ⟨z, hz, rfl⟩
          have hsum : additionSum (N := cos15N d n (k + 2)) (extendNoMat z) =
              additionSum z + 2 ^ cos15NStar d n (k + 2) + (k + 1) :=
            additionSum_extendNoMat hguard z
          rw [hsum, hstar.2 z hz]
          change (2 ^ cos15NStar d n (k + 2) - (k + 2)) + 2 ^ cos15NStar d n (k + 2) + (k + 1) =
            2 ^ (cos15NStar d n (k + 2) + 1) - 1
          rw [Nat.pow_succ, Nat.mul_two]
          have hle : k + 2 ≤ 2 ^ cos15NStar d n (k + 2) := hpow_ge
          omega
        yesPrime_sum := by
          rintro x ⟨z, hz, rfl⟩
          have hsum : additionSum (N := cos15N d n (k + 2)) (extendPrimeMat z) =
              additionSum z + (2 ^ cos15NStar d n (k + 2) - 1) :=
            additionSum_extendPrimeMat z
          rw [hsum, hstar.1 z hz]
          change 2 ^ cos15NStar d n (k + 2) + (2 ^ cos15NStar d n (k + 2) - 1) =
            2 ^ (cos15NStar d n (k + 2) + 1) - 1
          rw [Nat.pow_succ, Nat.mul_two]
          have h1 : 1 ≤ 2 ^ cos15NStar d n (k + 2) := Nat.one_le_two_pow
          omega
        noPrime_sum := by
          rintro y ⟨z, hz, rfl⟩
          have hsum : additionSum (N := cos15N d n (k + 2)) (extendPrimeMat z) =
              additionSum z + (2 ^ cos15NStar d n (k + 2) - 1) :=
            additionSum_extendPrimeMat z
          rw [hsum, hstar.2 z hz]
          change (2 ^ cos15NStar d n (k + 2) - (k + 2)) + (2 ^ cos15NStar d n (k + 2) - 1) =
            2 ^ (cos15NStar d n (k + 2) + 1) - (k + 3)
          rw [Nat.pow_succ, Nat.mul_two]
          have hle : k + 2 ≤ 2 ^ cos15NStar d n (k + 2) := hpow_ge
          have h1 : 1 ≤ 2 ^ cos15NStar d n (k + 2) := Nat.one_le_two_pow
          omega }

/-! ## Section 3: Hard-Wiring Reductions (`Lemma 2.5` & `Lemma 2.6`) -/

private def hardwirePrimeFn (r Nstar : Nat) (idx : Nat) : Sum Bool Nat :=
  let row := idx / (Nstar + 1)
  let col := idx % (Nstar + 1)
  if col = 0 then .inl false
  else if row < r then .inr (row * Nstar + (col - 1))
  else .inl true

private def hardwireYesNoFn (r Nstar : Nat) (idx : Nat) : Sum Bool Nat :=
  let row := idx / (Nstar + 1)
  let col := idx % (Nstar + 1)
  if col = 0 then .inl (decide (row = r))
  else if row < r then .inr (row * Nstar + (col - 1))
  else .inl false

private theorem hardwire_pullback_agree (r Nstar : Nat) (_hN : 0 < Nstar) (F : MonMajCircuit)
    (hF : F.varCount = (r + 1) * (Nstar + 1)) (fn : Nat → Sum Bool Nat) (m : Mat (r + 1) (Nstar + 1))
    (z : Mat r Nstar)
    (hmatch : ∀ (row : Fin (r + 1)) (col : Fin (Nstar + 1)),
      (match fn (row.val * (Nstar + 1) + col.val) with
       | .inl b => b
       | .inr j => OracleCircuit.lookup (encodeMat z) j) = m row col) :
    ∀ idx < F.varCount,
      OracleCircuit.lookup (pullbackWord F.varCount fn (encodeMat z)) idx =
        OracleCircuit.lookup (encodeMat m) idx := by
  intro idx hidx
  rw [lookup_pullbackWord hidx]
  rw [hF] at hidx
  have hN1 : 0 < Nstar + 1 := Nat.succ_pos Nstar
  have hrow : idx / (Nstar + 1) < r + 1 := (Nat.div_lt_iff_lt_mul hN1).mpr hidx
  have hcol : idx % (Nstar + 1) < Nstar + 1 := Nat.mod_lt idx hN1
  have heq : (⟨idx / (Nstar + 1), hrow⟩ : Fin (r + 1)).val * (Nstar + 1) +
      (⟨idx % (Nstar + 1), hcol⟩ : Fin (Nstar + 1)).val = idx := by
    dsimp only; rw [Nat.mul_comm (idx / (Nstar + 1)) _]; exact Nat.div_add_mod idx (Nstar + 1)
  have hlu := lookup_encodeMat m ⟨idx / (Nstar + 1), hrow⟩ ⟨idx % (Nstar + 1), hcol⟩
  rw [heq] at hlu
  rw [hlu]
  have hm := hmatch ⟨idx / (Nstar + 1), hrow⟩ ⟨idx % (Nstar + 1), hcol⟩
  dsimp only at hm
  rwa [heq] at hm

private theorem hardwire_pullback_mono (r Nstar : Nat) (F : MonMajCircuit)
    (hF : F.varCount = (r + 1) * (Nstar + 1)) (fn : Nat → Sum Bool Nat) (m : Mat (r + 1) (Nstar + 1))
    (z : Mat r Nstar)
    (hmono : ∀ (row : Fin (r + 1)) (col : Fin (Nstar + 1)),
      (match fn (row.val * (Nstar + 1) + col.val) with
       | .inl b => b
       | .inr j => OracleCircuit.lookup (encodeMat z) j) = true → m row col = true) :
    ∀ idx < F.varCount,
      OracleCircuit.lookup (pullbackWord F.varCount fn (encodeMat z)) idx = true →
        OracleCircuit.lookup (encodeMat m) idx = true := by
  intro idx hidx hpb
  rw [lookup_pullbackWord hidx] at hpb
  rw [hF] at hidx
  have hN1 : 0 < Nstar + 1 := Nat.succ_pos Nstar
  have hrow : idx / (Nstar + 1) < r + 1 := (Nat.div_lt_iff_lt_mul hN1).mpr hidx
  have hcol : idx % (Nstar + 1) < Nstar + 1 := Nat.mod_lt idx hN1
  have heq : (⟨idx / (Nstar + 1), hrow⟩ : Fin (r + 1)).val * (Nstar + 1) +
      (⟨idx % (Nstar + 1), hcol⟩ : Fin (Nstar + 1)).val = idx := by
    dsimp only; rw [Nat.mul_comm (idx / (Nstar + 1)) _]; exact Nat.div_add_mod idx (Nstar + 1)
  have hlu := lookup_encodeMat m ⟨idx / (Nstar + 1), hrow⟩ ⟨idx % (Nstar + 1), hcol⟩
  rw [heq] at hlu
  rw [hlu]
  have hm := hmono ⟨idx / (Nstar + 1), hrow⟩ ⟨idx % (Nstar + 1), hcol⟩
  dsimp only at hm
  rw [heq] at hm
  exact hm hpb

/-- **COS15 Lemma 2.5:** Hard-wiring `(YES'_ℓ, NO'_ℓ)` variables yields a circuit `F*` of the
same size and depth over `(YES*_ℓ, NO*_ℓ)` achieving the exact same advantage sum. -/
theorem lemma2_5_prime_to_star {d n k : Nat} (hn : 1 ≤ n)
    (F : MonMajCircuit) (hF_wf : F.WellFormed)
    (hF_vc : F.varCount = ((k + 2) + 1) * cos15N d n (k + 2)) :
    let prev := cos15LevelDists (d := d) hn (k + 1) (by omega)
    let cur := cos15LevelDists (d := d) hn (k + 2) (by omega)
    ∃ Fstar : MonMajCircuit,
      Fstar.WellFormed ∧ Fstar.varCount = (k + 2) * (n * cos15N d n (k + 1)) ∧
      Fstar.size = F.size ∧ Fstar.depth = F.depth ∧
      cur.yesPrime.prob (fun x => F.eval (encodeMat x)) +
        cur.noPrime.prob (fun y => !(F.eval (encodeMat y))) =
      (cos15YesStarDist hn prev).prob (fun x => Fstar.eval (encodeMat x)) +
        (cos15NoStarDist hn prev).prob (fun y => !(Fstar.eval (encodeMat y))) := by
  intro prev cur
  let r := k + 2
  let Nstar := n * cos15N d n (k + 1)
  have hN : 0 < Nstar := Nat.mul_pos hn (cos15N_pos hn (by omega))
  have hf_bound : ∀ idx < F.varCount,
      match hardwirePrimeFn r Nstar idx with | .inl _ => True | .inr j => j < r * Nstar := by
    intro idx hidx
    rw [hF_vc] at hidx
    change idx < (r + 1) * (Nstar + 1) at hidx
    dsimp only [hardwirePrimeFn]
    split_ifs with hc hr
    · trivial
    · have hcol : idx % (Nstar + 1) < Nstar + 1 := Nat.mod_lt idx (Nat.succ_pos Nstar)
      have hcol1 : idx % (Nstar + 1) - 1 < Nstar := by omega
      calc (idx / (Nstar + 1)) * Nstar + (idx % (Nstar + 1) - 1)
          < (idx / (Nstar + 1)) * Nstar + Nstar := Nat.add_lt_add_left hcol1 _
        _ = (idx / (Nstar + 1) + 1) * Nstar := by rw [Nat.succ_mul]
        _ ≤ r * Nstar := Nat.mul_le_mul_right Nstar hr
    · trivial
  let Fstar := F.mapInputs (r * Nstar) (hardwirePrimeFn r Nstar)
  have hspec := F.mapInputs_spec hF_wf (r * Nstar) (hardwirePrimeFn r Nstar) hf_bound
  have heval_ext : ∀ z : Mat r Nstar,
      Fstar.eval (encodeMat z) = F.eval (encodeMat (extendPrimeMat z)) := by
    intro z
    rw [hspec.2.2.2.2 (encodeMat z)]
    have hpb := hardwire_pullback_agree r Nstar hN F hF_vc (hardwirePrimeFn r Nstar)
      (extendPrimeMat z) z fun row col => by
        have hcol_lt : col.val < Nstar + 1 := col.isLt
        have hdiv : (row.val * (Nstar + 1) + col.val) / (Nstar + 1) = row.val := by
          rw [Nat.mul_comm row.val _, Nat.mul_add_div (Nat.succ_pos Nstar),
            Nat.div_eq_of_lt hcol_lt, Nat.add_zero]
        have hmod : (row.val * (Nstar + 1) + col.val) % (Nstar + 1) = col.val := by
          rw [Nat.mul_comm row.val _, Nat.mul_add_mod, Nat.mod_eq_of_lt hcol_lt]
        dsimp only [hardwirePrimeFn, extendPrimeMat]
        rw [hdiv, hmod]
        by_cases hc : col.val = 0
        · by_cases hr : row.val < r <;> simp [hc, hr]
        · by_cases hr : row.val < r
          · simp only [hc, hr, ↓reduceIte, ↓reduceDIte]
            exact lookup_encodeMat z ⟨row.val, hr⟩ ⟨col.val - 1, by omega⟩
          · simp [hc, hr]
    apply Bool.eq_iff_iff.mpr
    constructor
    · exact F.eval_monotone hF_wf fun i hi h => (hpb i hi).symm.trans h
    · exact F.eval_monotone hF_wf fun i hi h => (hpb i hi).trans h
  refine ⟨Fstar, hspec.1, hspec.2.1, hspec.2.2.2.1, hspec.2.2.1, ?_⟩
  have hyes : cur.yesPrime.prob (fun x => F.eval (encodeMat x)) =
      (cos15YesStarDist hn prev).prob (fun x => Fstar.eval (encodeMat x)) := by
    dsimp only [cur, cos15LevelDists, FinDist.prob_map]
    exact (cos15YesStarDist hn prev).prob_congr fun z _ => (heval_ext z).symm
  have hno : cur.noPrime.prob (fun y => !(F.eval (encodeMat y))) =
      (cos15NoStarDist hn prev).prob (fun y => !(Fstar.eval (encodeMat y))) := by
    dsimp only [cur, cos15LevelDists, FinDist.prob_map]
    exact (cos15NoStarDist hn prev).prob_congr fun z _ => congrArg Bool.not (heval_ext z).symm
  rw [hyes, hno]

/-- **COS15 Lemma 2.6:** Hard-wiring `(YES_ℓ, NO_ℓ)` variables yields a circuit `F*` of the same
size and depth over `(YES*_ℓ, NO*_ℓ)` with `Pr[YES_ℓ] + Pr[NO_ℓ] ≤ Pr[YES*_ℓ] + Pr[NO*_ℓ]`. -/
theorem lemma2_6_unprimed_to_star {d n k : Nat} (hn : 1 ≤ n)
    (F : MonMajCircuit) (hF_wf : F.WellFormed)
    (hF_vc : F.varCount = ((k + 2) + 1) * cos15N d n (k + 2)) :
    let prev := cos15LevelDists (d := d) hn (k + 1) (by omega)
    let cur := cos15LevelDists (d := d) hn (k + 2) (by omega)
    ∃ Fstar : MonMajCircuit,
      Fstar.WellFormed ∧ Fstar.varCount = (k + 2) * (n * cos15N d n (k + 1)) ∧
      Fstar.size = F.size ∧ Fstar.depth = F.depth ∧
      cur.yes.prob (fun x => F.eval (encodeMat x)) +
        cur.no.prob (fun y => !(F.eval (encodeMat y))) ≤
      (cos15YesStarDist hn prev).prob (fun x => Fstar.eval (encodeMat x)) +
        (cos15NoStarDist hn prev).prob (fun y => !(Fstar.eval (encodeMat y))) := by
  intro prev cur
  let r := k + 2
  let Nstar := n * cos15N d n (k + 1)
  have hN : 0 < Nstar := Nat.mul_pos hn (cos15N_pos hn (by omega))
  have hf_bound : ∀ idx < F.varCount,
      match hardwireYesNoFn r Nstar idx with | .inl _ => True | .inr j => j < r * Nstar := by
    intro idx hidx
    rw [hF_vc] at hidx
    change idx < (r + 1) * (Nstar + 1) at hidx
    dsimp only [hardwireYesNoFn]
    split_ifs with hc hr
    · trivial
    · have hcol : idx % (Nstar + 1) < Nstar + 1 := Nat.mod_lt idx (Nat.succ_pos Nstar)
      have hcol1 : idx % (Nstar + 1) - 1 < Nstar := by omega
      calc (idx / (Nstar + 1)) * Nstar + (idx % (Nstar + 1) - 1)
          < (idx / (Nstar + 1)) * Nstar + Nstar := Nat.add_lt_add_left hcol1 _
        _ = (idx / (Nstar + 1) + 1) * Nstar := by rw [Nat.succ_mul]
        _ ≤ r * Nstar := Nat.mul_le_mul_right Nstar hr
    · trivial
  let Fstar := F.mapInputs (r * Nstar) (hardwireYesNoFn r Nstar)
  have hspec := F.mapInputs_spec hF_wf (r * Nstar) (hardwireYesNoFn r Nstar) hf_bound
  have heval_yes : ∀ z : Mat r Nstar,
      Fstar.eval (encodeMat z) = F.eval (encodeMat (extendYesMat z)) := by
    intro z
    rw [hspec.2.2.2.2 (encodeMat z)]
    have hpb := hardwire_pullback_agree r Nstar hN F hF_vc (hardwireYesNoFn r Nstar)
      (extendYesMat z) z fun row col => by
        have hcol_lt : col.val < Nstar + 1 := col.isLt
        have hdiv : (row.val * (Nstar + 1) + col.val) / (Nstar + 1) = row.val := by
          rw [Nat.mul_comm row.val _, Nat.mul_add_div (Nat.succ_pos Nstar),
            Nat.div_eq_of_lt hcol_lt, Nat.add_zero]
        have hmod : (row.val * (Nstar + 1) + col.val) % (Nstar + 1) = col.val := by
          rw [Nat.mul_comm row.val _, Nat.mul_add_mod, Nat.mod_eq_of_lt hcol_lt]
        dsimp only [hardwireYesNoFn, extendYesMat]
        rw [hdiv, hmod]
        by_cases hc : col.val = 0
        · by_cases hr : row.val < r
          · simp [hc, hr, show row.val ≠ r by omega]
          · have hreq : row.val = r := by have := row.isLt; omega
            simp [hc, hreq]
        · by_cases hr : row.val < r
          · simp only [hc, hr, ↓reduceIte, ↓reduceDIte]
            exact lookup_encodeMat z ⟨row.val, hr⟩ ⟨col.val - 1, by omega⟩
          · simp [hc, hr]
    apply Bool.eq_iff_iff.mpr
    constructor
    · exact F.eval_monotone hF_wf fun i hi h => (hpb i hi).symm.trans h
    · exact F.eval_monotone hF_wf fun i hi h => (hpb i hi).trans h
  have heval_no : ∀ z : Mat r Nstar,
      Fstar.eval (encodeMat z) = true → F.eval (encodeMat (extendNoMat z)) = true := by
    intro z hz
    rw [hspec.2.2.2.2 (encodeMat z)] at hz
    have hpb := hardwire_pullback_mono r Nstar F hF_vc (hardwireYesNoFn r Nstar)
      (extendNoMat z) z fun row col => by
        have hcol_lt : col.val < Nstar + 1 := col.isLt
        have hdiv : (row.val * (Nstar + 1) + col.val) / (Nstar + 1) = row.val := by
          rw [Nat.mul_comm row.val _, Nat.mul_add_div (Nat.succ_pos Nstar),
            Nat.div_eq_of_lt hcol_lt, Nat.add_zero]
        have hmod : (row.val * (Nstar + 1) + col.val) % (Nstar + 1) = col.val := by
          rw [Nat.mul_comm row.val _, Nat.mul_add_mod, Nat.mod_eq_of_lt hcol_lt]
        dsimp only [hardwireYesNoFn, extendNoMat]
        rw [hdiv, hmod]
        by_cases hc : col.val = 0
        · by_cases hr : row.val < r
          · simp [hc, hr, show row.val ≠ r by omega]
          · simp [hc, hr]
        · by_cases hr : row.val < r
          · simp only [hc, hr, ↓reduceIte, ↓reduceDIte]
            rw [lookup_encodeMat z ⟨row.val, hr⟩ ⟨col.val - 1, by omega⟩]
            exact id
          · simp [hc, hr]
    exact F.eval_monotone hF_wf hpb hz
  refine ⟨Fstar, hspec.1, hspec.2.1, hspec.2.2.2.1, hspec.2.2.1, ?_⟩
  have hyes : cur.yes.prob (fun x => F.eval (encodeMat x)) =
      (cos15YesStarDist hn prev).prob (fun x => Fstar.eval (encodeMat x)) := by
    dsimp only [cur, cos15LevelDists, FinDist.prob_map]
    exact (cos15YesStarDist hn prev).prob_congr fun z _ => (heval_yes z).symm
  have hno : cur.no.prob (fun y => !(F.eval (encodeMat y))) ≤
      (cos15NoStarDist hn prev).prob (fun y => !(Fstar.eval (encodeMat y))) := by
    dsimp only [cur, cos15LevelDists, FinDist.prob_map]
    refine (cos15NoStarDist hn prev).prob_mono fun z _ hz => ?_
    cases hfz : Fstar.eval (encodeMat z) with
    | false => rfl
    | true =>
        exfalso
        have hno_t := heval_no z hfz
        have hno_eq : (fun y : Mat (k + 2 + 1) (cos15N d n (k + 2)) =>
            !(F.eval (encodeMat y))) (extendNoMat z) =
            Bool.not (F.eval (@encodeMat (r + 1) (Nstar + 1) (extendNoMat z))) := rfl
        rw [hno_eq, hno_t] at hz
        cases hz
  rw [hyes]
  exact add_le_add (le_refl _) hno

/-! ## Section 4: Prefix Restrictions, Live Subcircuits & Symmetric `Claim 2.8` -/

/-- Updates section `t` of a prefix sequence `pref : Fin n → Mat r w` to `c`. -/
def setSection {r n w : Nat} (pref : Fin n → Mat r w) (t : Nat) (c : Mat r w) :
    Fin n → Mat r w :=
  fun i => if i.val = t then c else pref i

/-- Section assignment placing `pref` on `< t`, `mid` at `t`, and `fill` (`0` or `1`) on `> t`. -/
def holeSections {r n w : Nat} (t : Nat) (pref : Fin n → Mat r w) (mid : Mat r w)
    (fill : Bool) : Fin n → Mat r w :=
  fun i =>
    if i.val < t then pref i
    else if i.val = t then mid
    else if fill then oneMat r w else zeroMat r w

/-- `sectionsMat (holeSections T pref mid false) = yesStarMat T pref mid`. -/
theorem sectionsMat_holeSections_false {r n w : Nat} (T : Fin n)
    (pref : Fin n → Mat r w) (mid : Mat r w) :
    sectionsMat (holeSections T.val pref mid false) = yesStarMat T pref mid := by
  funext i j
  dsimp only [sectionsMat, holeSections, yesStarMat]
  rfl

/-- `sectionsMat (holeSections T pref mid true) = noStarMat T pref mid`. -/
theorem sectionsMat_holeSections_true {r n w : Nat} (T : Fin n)
    (pref : Fin n → Mat r w) (mid : Mat r w) :
    sectionsMat (holeSections T.val pref mid true) = noStarMat T pref mid := by
  funext i j
  dsimp only [sectionsMat, holeSections, noStarMat]
  rfl

private theorem combineTail_setSection {r n w : Nat} (t : Nat) (pref tail : Fin n → Mat r w)
    (c : Mat r w) :
    combineTail (t + 1) (setSection pref t c) tail = combineTail t pref (setSection tail t c) := by
  funext i j
  dsimp only [combineTail, sectionsMat, setSection]
  split_ifs <;> first | rfl | omega

private def holeMapFn {r n w : Nat} (t : Nat) (pref : Fin n → Mat r w) (fill : Bool)
    (idx : Nat) : Sum Bool Nat :=
  let row := idx / (n * w)
  let col := idx % (n * w)
  let sec := col / w
  let c := col % w
  if hsec : sec < n ∧ row < r ∧ c < w then
    if sec < t then .inl (pref ⟨sec, hsec.1⟩ ⟨row, hsec.2.1⟩ ⟨c, hsec.2.2⟩)
    else if sec = t then .inr (row * w + c)
    else .inl fill
  else .inl false

/-- Restricts a circuit `H` over `r × (n * w)` to section `t` (`r × w` inputs), hard-wiring `< t`
to `pref` and `> t` to `fill`. -/
def evalOnSection {r n w : Nat} (H : MonMajCircuit) (t : Nat) (pref : Fin n → Mat r w)
    (fill : Bool) : MonMajCircuit :=
  H.mapInputs (r * w) (holeMapFn t pref fill)

/-- Specification of `evalOnSection`: preserves `WellFormed`, `size`, and `depth`, and agrees with
`H` on `sectionsMat (holeSections t pref mid fill)`. -/
theorem evalOnSection_spec {r n w : Nat} (hn : 0 < n) (hw : 0 < w)
    (H : MonMajCircuit) (hH_wf : H.WellFormed) (hH_vc : H.varCount = r * (n * w))
    (t : Nat) (pref : Fin n → Mat r w) (fill : Bool) :
    let H' := evalOnSection H t pref fill
    H'.WellFormed ∧ H'.varCount = r * w ∧ H'.size = H.size ∧ H'.depth = H.depth ∧
    ∀ mid : Mat r w,
      H'.eval (encodeMat mid) = H.eval (encodeMat (sectionsMat (holeSections t pref mid fill))) := by
  have hnw : 0 < n * w := Nat.mul_pos hn hw
  have hbound : ∀ idx < H.varCount,
      match holeMapFn t pref fill idx with | .inl _ => True | .inr j => j < r * w := by
    intro idx hidx
    rw [hH_vc] at hidx
    dsimp only [holeMapFn]
    split_ifs with h1 h2 h3
    · trivial
    · have hrow : idx / (n * w) < r := h1.2.1
      have hc : (idx % (n * w)) % w < w := h1.2.2
      calc (idx / (n * w)) * w + (idx % (n * w)) % w
          < (idx / (n * w)) * w + w := Nat.add_lt_add_left hc _
        _ = (idx / (n * w) + 1) * w := by rw [Nat.succ_mul]
        _ ≤ r * w := Nat.mul_le_mul_right w hrow
    · trivial
    · trivial
  have hspec := H.mapInputs_spec hH_wf (r * w) (holeMapFn t pref fill) hbound
  refine ⟨hspec.1, hspec.2.1, hspec.2.2.2.1, hspec.2.2.1, fun mid => ?_⟩
  dsimp only [evalOnSection] at *
  rw [hspec.2.2.2.2 (encodeMat mid)]
  have hpb : ∀ idx < H.varCount,
      OracleCircuit.lookup (pullbackWord H.varCount (holeMapFn t pref fill) (encodeMat mid)) idx =
        OracleCircuit.lookup (encodeMat (sectionsMat (holeSections t pref mid fill))) idx := by
    intro idx hidx
    rw [lookup_pullbackWord hidx]
    rw [hH_vc] at hidx
    have hrow : idx / (n * w) < r := (Nat.div_lt_iff_lt_mul hnw).mpr hidx
    have hcol : idx % (n * w) < n * w := Nat.mod_lt idx hnw
    have hsec : (idx % (n * w)) / w < n := (Nat.div_lt_iff_lt_mul hw).mpr hcol
    have hc : (idx % (n * w)) % w < w := Nat.mod_lt _ hw
    have heq : (⟨idx / (n * w), hrow⟩ : Fin r).val * (n * w) +
        (⟨idx % (n * w), hcol⟩ : Fin (n * w)).val = idx := by
      dsimp only; rw [Nat.mul_comm (idx / (n * w)) _]; exact Nat.div_add_mod idx (n * w)
    have hlu := lookup_encodeMat (sectionsMat (holeSections t pref mid fill))
      ⟨idx / (n * w), hrow⟩ ⟨idx % (n * w), hcol⟩
    rw [heq] at hlu
    rw [hlu]
    dsimp only [holeMapFn, sectionsMat, holeSections]
    have hcond : (idx % (n * w)) / w < n ∧ idx / (n * w) < r ∧ (idx % (n * w)) % w < w :=
      ⟨hsec, hrow, hc⟩
    simp only [hcond, hw, ↓reduceDIte, and_self]
    by_cases ht1 : (idx % (n * w)) / w < t
    · simp [ht1]
    · by_cases ht2 : (idx % (n * w)) / w = t
      · split_ifs
        all_goals first | omega | exact lookup_encodeMat mid ⟨idx / (n * w), hrow⟩ ⟨(idx % (n * w)) % w, hc⟩
      · simp only [ht1, ht2, ↓reduceIte]
        cases fill <;> rfl
  apply Bool.eq_iff_iff.mpr
  constructor
  · exact H.eval_monotone hH_wf fun i hi h => (hpb i hi).symm.trans h
  · exact H.eval_monotone hH_wf fun i hi h => (hpb i hi).trans h

/-- Predicate testing whether prefix `pref` (`< t`) is `good` with respect to `Fstar` at
advantage `δ` (`Pr_{YES}[F*(z∘x∘0)=1] + Pr_{NO'}[F*(z∘y∘1)=0] ≥ 1 + 6 * δ`). -/
noncomputable def isGoodPrefix {d n k : Nat} (prev : COS15LevelDists d n (k + 1))
    (Fstar : MonMajCircuit) (t : Nat) (pref : Fin n → Mat (k + 2) (cos15N d n (k + 1))) : Bool :=
  let δ : ℚ := cos15Delta d (k + 2)
  @decide (t < n ∧
    1 + 6 * δ ≤
      prev.yes.prob (fun x => Fstar.eval (encodeMat (sectionsMat (holeSections t pref x false)))) +
      prev.noPrime.prob (fun y => !(Fstar.eval (encodeMat (sectionsMat (holeSections t pref y true))))))
    (Classical.propDecidable _)

/-- Depth-`≤ (k + 1)` pruned subcircuit rooted at child gate `s` of `Fstar`. -/
def childSubcircuit (Fstar : MonMajCircuit) (k s : Nat) : MonMajCircuit :=
  Fstar.pruneAboveDepth (k + 1) s

/-- Classical indicator: child wire `s` evaluates to `true` for all suffixes `tail` after `pref`. -/
noncomputable def childConstTrue {r n w : Nat} (Fstar : MonMajCircuit) (k t : Nat)
    (pref : Fin n → Mat r w) (s : Nat) : Bool :=
  @decide (∀ tail : Fin n → Mat r w,
    (childSubcircuit Fstar k s).eval (encodeMat (combineTail t pref tail)) = true)
    (Classical.propDecidable _)

/-- Classical indicator: child wire `s` evaluates to `false` for all suffixes `tail` after `pref`. -/
noncomputable def childConstFalse {r n w : Nat} (Fstar : MonMajCircuit) (k t : Nat)
    (pref : Fin n → Mat r w) (s : Nat) : Bool :=
  @decide (∀ tail : Fin n → Mat r w,
    (childSubcircuit Fstar k s).eval (encodeMat (combineTail t pref tail)) = false)
    (Classical.propDecidable _)

/-- Classical indicator: child wire `s` is non-constant (`not trivialized`) after prefix `pref`. -/
noncomputable def childIsLive {r n w : Nat} (Fstar : MonMajCircuit) (k t : Nat)
    (pref : Fin n → Mat r w) (s : Nat) : Bool :=
  !(childConstTrue Fstar k t pref s) && !(childConstFalse Fstar k t pref s)

/-- Number of live (with multiplicities) child wires of `Fstar`'s output gate under prefix `pref`. -/
noncomputable def liveChildCount {r n w : Nat} (Fstar : MonMajCircuit) (k t : Nat)
    (pref : Fin n → Mat r w) : Nat :=
  match Fstar.gates[Fstar.output]? with
  | some (.thr _ srcs) => (srcs.filter (childIsLive Fstar k t pref)).length
  | _ => 0

/-- Number of constant-`true` child wires of `Fstar`'s output gate under prefix `pref`. -/
noncomputable def constTrueChildCount {r n w : Nat} (Fstar : MonMajCircuit) (k t : Nat)
    (pref : Fin n → Mat r w) : Nat :=
  match Fstar.gates[Fstar.output]? with
  | some (.thr _ srcs) => (srcs.filter (childConstTrue Fstar k t pref)).length
  | _ => 0

private theorem childConstTrue_mono {r n w : Nat} (Fstar : MonMajCircuit) (k t : Nat)
    (pref : Fin n → Mat r w) (c : Mat r w) (s : Nat) :
    childConstTrue Fstar k t pref s = true →
      childConstTrue Fstar k (t + 1) (setSection pref t c) s = true := by
  intro h
  simp only [childConstTrue, decide_eq_true_eq] at h ⊢
  intro tail
  rw [combineTail_setSection]
  exact h (setSection tail t c)

private theorem childConstFalse_mono {r n w : Nat} (Fstar : MonMajCircuit) (k t : Nat)
    (pref : Fin n → Mat r w) (c : Mat r w) (s : Nat) :
    childConstFalse Fstar k t pref s = true →
      childConstFalse Fstar k (t + 1) (setSection pref t c) s = true := by
  intro h
  simp only [childConstFalse, decide_eq_true_eq] at h ⊢
  intro tail
  rw [combineTail_setSection]
  exact h (setSection tail t c)

private theorem childIsLive_anti {r n w : Nat} (Fstar : MonMajCircuit) (k t : Nat)
    (pref : Fin n → Mat r w) (c : Mat r w) (s : Nat) :
    childIsLive Fstar k (t + 1) (setSection pref t c) s = true →
      childIsLive Fstar k t pref s = true := by
  intro h
  simp only [childIsLive, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
  rcases h with ⟨h1, h2⟩
  constructor
  · by_contra hc
    have hct : childConstTrue Fstar k t pref s = true := Bool.eq_true_of_not_eq_false hc
    have := childConstTrue_mono Fstar k t pref c s hct
    rw [this] at h1; cases h1
  · by_contra hc
    have hcf : childConstFalse Fstar k t pref s = true := Bool.eq_true_of_not_eq_false hc
    have := childConstFalse_mono Fstar k t pref c s hcf
    rw [this] at h2; cases h2

/-- Extending `pref` by any section `c` never increases `liveChildCount`. -/
theorem liveChildCount_antitone {r n w : Nat} (Fstar : MonMajCircuit) (k t : Nat)
    (pref : Fin n → Mat r w) (c : Mat r w) :
    liveChildCount Fstar k (t + 1) (setSection pref t c) ≤ liveChildCount Fstar k t pref := by
  dsimp only [liveChildCount]
  cases hgt : Fstar.gates[Fstar.output]? with
  | none => exact le_refl 0
  | some g =>
      clear hgt
      cases g with
      | const _ | input _ => exact le_refl 0
      | thr _ srcs =>
          dsimp only
          induction srcs with
          | nil => simp
          | cons a as ih =>
              simp only [List.filter_cons]
              by_cases h1 : childIsLive Fstar k (t + 1) (setSection pref t c) a = true
              · have h2 := childIsLive_anti Fstar k t pref c a h1
                simp only [h1, h2, ↓reduceIte, List.length_cons]
                exact Nat.succ_le_succ ih
              · have h1f : childIsLive Fstar k (t + 1) (setSection pref t c) a = false :=
                  Bool.eq_false_iff.mpr h1
                by_cases h2 : childIsLive Fstar k t pref a = true
                · simp only [h1f, h2, Bool.false_eq_true, ↓reduceIte, List.length_cons]
                  exact Nat.le_trans ih (Nat.le_succ _)
                · have h2f : childIsLive Fstar k t pref a = false := Bool.eq_false_iff.mpr h2
                  simp only [h1f, h2f, Bool.false_eq_true, ↓reduceIte]
                  exact ih

private theorem childIsLive_trivialized_by_one {k r n w : Nat} (Fstar : MonMajCircuit)
    (hF_wf : Fstar.WellFormed) (hF_dep : Fstar.depth ≤ k + 2)
    {thr : Nat} {srcs : List Nat} (hgo : Fstar.gates[Fstar.output]'hF_wf.1 = .thr thr srcs)
    {s : Nat} (hs : s ∈ srcs) (t : Nat) (pref : Fin n → Mat r w) (mid : Mat r w)
    (hfalse : (childSubcircuit Fstar k s).eval (encodeMat (sectionsMat (holeSections t pref mid true))) = false) :
    childIsLive Fstar k (t + 1) (setSection pref t mid) s = false := by
  have hval := hF_wf.2 ⟨Fstar.output, hF_wf.1⟩
  have hval' := hval; rw [hgo] at hval'
  simp only [MonMajGateOp.valid, List.all_eq_true, decide_eq_true_eq] at hval'
  have hslt := hval' s hs
  have hwd := Fstar.wireDepth_thr_child_lt hF_wf.1 hgo hval hs
  have hwd_out := Fstar.wireDepth_le_depth hF_wf.1
  have hdep_s : Fstar.wireDepth s ≤ k + 1 := by omega
  have hs_spec := (Fstar.pruneAboveDepth_spec hF_wf (k + 1) s (lt_trans hslt hF_wf.1) hdep_s).1
  have hcf : childConstFalse Fstar k (t + 1) (setSection pref t mid) s = true := by
    simp only [childConstFalse, decide_eq_true_eq]
    intro tail
    by_contra htrue
    have ht : (childSubcircuit Fstar k s).eval (encodeMat (combineTail (t + 1) (setSection pref t mid) tail)) = true :=
      Bool.eq_true_of_not_eq_false htrue
    have hle : ∀ i < (childSubcircuit Fstar k s).varCount,
        OracleCircuit.lookup (encodeMat (combineTail (t + 1) (setSection pref t mid) tail)) i = true →
        OracleCircuit.lookup (encodeMat (sectionsMat (holeSections t pref mid true))) i = true := by
      intro i hi hl
      by_cases hbound : i < r * (n * w)
      · have hnw : 0 < n * w := by
          by_contra h0
          have h0' : n * w = 0 := by omega
          rw [h0', Nat.mul_zero] at hbound; exact Nat.not_lt_zero _ hbound
        have hr0 : 0 < r := by
          by_contra h0
          have h0' : r = 0 := by omega
          rw [h0', Nat.zero_mul] at hbound; exact Nat.not_lt_zero _ hbound
        have hrow : i / (n * w) < r := (Nat.div_lt_iff_lt_mul hnw).mpr hbound
        have hcol : i % (n * w) < n * w := Nat.mod_lt i hnw
        have heq : (⟨i / (n * w), hrow⟩ : Fin r).val * (n * w) + (⟨i % (n * w), hcol⟩ : Fin (n * w)).val = i := by
          dsimp only; rw [Nat.mul_comm (i / (n * w)) _]; exact Nat.div_add_mod i (n * w)
        rw [← heq, lookup_encodeMat] at hl ⊢
        dsimp only [combineTail, sectionsMat, holeSections, setSection, oneMat, zeroMat] at hl ⊢
        split_ifs at hl ⊢ <;> first | omega | contradiction | exact hl | rfl
      · rw [OracleCircuit.lookup, List.getElem?_eq_none (by rw [encodeMat_length]; omega)] at hl
        exact absurd hl Bool.false_ne_true
    have htr := (childSubcircuit Fstar k s).eval_monotone hs_spec hle ht
    rw [htr] at hfalse; cases hfalse
  simp [childIsLive, hcf]

private theorem childIsLive_trivialized_by_zero {k r n w : Nat} (Fstar : MonMajCircuit)
    (hF_wf : Fstar.WellFormed) (hF_dep : Fstar.depth ≤ k + 2)
    {thr : Nat} {srcs : List Nat} (hgo : Fstar.gates[Fstar.output]'hF_wf.1 = .thr thr srcs)
    {s : Nat} (hs : s ∈ srcs) (t : Nat) (pref : Fin n → Mat r w) (mid : Mat r w)
    (htrue : (childSubcircuit Fstar k s).eval (encodeMat (sectionsMat (holeSections t pref mid false))) = true) :
    childIsLive Fstar k (t + 1) (setSection pref t mid) s = false := by
  have hval := hF_wf.2 ⟨Fstar.output, hF_wf.1⟩
  have hval' := hval; rw [hgo] at hval'
  simp only [MonMajGateOp.valid, List.all_eq_true, decide_eq_true_eq] at hval'
  have hslt := hval' s hs
  have hwd := Fstar.wireDepth_thr_child_lt hF_wf.1 hgo hval hs
  have hwd_out := Fstar.wireDepth_le_depth hF_wf.1
  have hdep_s : Fstar.wireDepth s ≤ k + 1 := by omega
  have hs_spec := (Fstar.pruneAboveDepth_spec hF_wf (k + 1) s (lt_trans hslt hF_wf.1) hdep_s).1
  have hct : childConstTrue Fstar k (t + 1) (setSection pref t mid) s = true := by
    simp only [childConstTrue, decide_eq_true_eq]
    intro tail
    refine (childSubcircuit Fstar k s).eval_monotone hs_spec ?_ htrue
    intro i hi hl
    by_cases hbound : i < r * (n * w)
    · have hnw : 0 < n * w := by
        by_contra h0
        have h0' : n * w = 0 := by omega
        rw [h0', Nat.mul_zero] at hbound; exact Nat.not_lt_zero _ hbound
      have hrow : i / (n * w) < r := (Nat.div_lt_iff_lt_mul hnw).mpr hbound
      have hcol : i % (n * w) < n * w := Nat.mod_lt i hnw
      have heq : (⟨i / (n * w), hrow⟩ : Fin r).val * (n * w) + (⟨i % (n * w), hcol⟩ : Fin (n * w)).val = i := by
        dsimp only; rw [Nat.mul_comm (i / (n * w)) _]; exact Nat.div_add_mod i (n * w)
      rw [← heq, lookup_encodeMat] at hl ⊢
      dsimp only [combineTail, sectionsMat, holeSections, setSection, oneMat, zeroMat] at hl ⊢
      split_ifs at hl ⊢ <;> first | omega | contradiction
    · rw [OracleCircuit.lookup, List.getElem?_eq_none (by rw [encodeMat_length]; omega)] at hl
      exact absurd hl Bool.false_ne_true
  simp [childIsLive, hct]

private theorem mmEval_append (x : OracleCircuit.Word) (gs₁ gs₂ : List MonMajGateOp)
    (prev : List Bool) :
    monMajEvalGates x (gs₁ ++ gs₂) prev = monMajEvalGates x gs₂ (monMajEvalGates x gs₁ prev) :=
  List.foldl_append

private theorem mmEval_length (x : OracleCircuit.Word) (gs : List MonMajGateOp) (prev : List Bool) :
    (monMajEvalGates x gs prev).length = prev.length + gs.length := by
  induction gs generalizing prev with
  | nil => simp [monMajEvalGates]
  | cons g gs ih =>
      simp only [monMajEvalGates, List.foldl_cons] at ih ⊢
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem mmEval_prefix (x : OracleCircuit.Word) (gs : List MonMajGateOp) (prev : List Bool)
    {k : Nat} (hk : k < prev.length) :
    OracleCircuit.lookup (monMajEvalGates x gs prev) k = OracleCircuit.lookup prev k := by
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      simp only [monMajEvalGates, List.foldl_cons] at ih ⊢
      rw [ih _ (by rw [List.length_append, List.length_singleton]; omega)]
      simp only [OracleCircuit.lookup, List.getElem?_append_left hk]

private theorem mmEval_take_lookup (x : OracleCircuit.Word) (gs : List MonMajGateOp)
    (m s : Nat) (hs : s < m) (hm : m ≤ gs.length) :
    OracleCircuit.lookup (monMajEvalGates x gs []) s =
      OracleCircuit.lookup (monMajEvalGates x (gs.take m) []) s := by
  have hsplit : gs = gs.take m ++ gs.drop m := (List.take_append_drop m gs).symm
  conv_lhs => rw [hsplit, mmEval_append]
  have hlen : s < (monMajEvalGates x (gs.take m) []).length := by
    rw [mmEval_length, List.length_nil, Nat.zero_add, List.length_take, Nat.min_eq_left hm]
    exact hs
  exact mmEval_prefix x (gs.drop m) _ hlen

private theorem mmEval_getElem (x : OracleCircuit.Word) (C : MonMajCircuit)
    (i : Nat) (hi : i < C.gates.length) :
    OracleCircuit.lookup (monMajEvalGates x C.gates []) i =
      (C.gates[i]'hi).eval x (monMajEvalGates x (C.gates.take i) []) := by
  have hdrop : C.gates.drop i = (C.gates[i]'hi) :: C.gates.drop (i + 1) :=
    List.drop_eq_getElem_cons hi
  have hsplit : C.gates = C.gates.take i ++ ((C.gates[i]'hi) :: C.gates.drop (i + 1)) := by
    rw [← hdrop, List.take_append_drop]
  conv_lhs => rw [hsplit, mmEval_append]
  change OracleCircuit.lookup (monMajEvalGates x (C.gates.drop (i + 1))
    (monMajEvalGates x [C.gates[i]'hi] (monMajEvalGates x (C.gates.take i) []))) i = _
  have hlen : (monMajEvalGates x (C.gates.take i) []).length = i := by
    rw [mmEval_length, List.length_nil, Nat.zero_add, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hi)]
  have hlt : i < (monMajEvalGates x [C.gates[i]'hi] (monMajEvalGates x (C.gates.take i) [])).length := by
    rw [mmEval_length, hlen, List.length_singleton]; omega
  rw [mmEval_prefix x (C.gates.drop (i + 1)) _ hlt]
  change OracleCircuit.lookup (monMajEvalGates x (C.gates.take i) [] ++
    [(C.gates[i]'hi).eval x (monMajEvalGates x (C.gates.take i) [])]) i = _
  rw [OracleCircuit.lookup, List.getElem?_append_right (le_of_eq hlen), hlen, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

private theorem Fstar_eval_on_combineTail {k r n w : Nat} (Fstar : MonMajCircuit) (hF_wf : Fstar.WellFormed)
    (hF_dep : Fstar.depth ≤ k + 2) {thr : Nat} {srcs : List Nat}
    (hgo : Fstar.gates[Fstar.output]'hF_wf.1 = .thr thr srcs) (t : Nat) (pref tail : Fin n → Mat r w) :
    Fstar.eval (encodeMat (combineTail t pref tail)) =
      decide (thr ≤ constTrueChildCount Fstar k t pref +
        ((srcs.filter (childIsLive Fstar k t pref)).filter fun s =>
          (childSubcircuit Fstar k s).eval (encodeMat (combineTail t pref tail))).length) := by
  dsimp only [MonMajCircuit.eval]
  rw [mmEval_getElem _ Fstar Fstar.output hF_wf.1, hgo, MonMajGateOp.eval]
  have hgt : Fstar.gates[Fstar.output]? = some (.thr thr srcs) := by
    rw [List.getElem?_eq_getElem hF_wf.1, hgo]
  have hchild : ∀ s ∈ srcs,
      OracleCircuit.lookup (monMajEvalGates (encodeMat (combineTail t pref tail))
        (Fstar.gates.take Fstar.output) []) s =
      (childSubcircuit Fstar k s).eval (encodeMat (combineTail t pref tail)) := by
    intro s hs
    have hval := hF_wf.2 ⟨Fstar.output, hF_wf.1⟩
    have hval' := hval; rw [hgo] at hval'
    simp only [MonMajGateOp.valid, List.all_eq_true, decide_eq_true_eq] at hval'
    have hslt := hval' s hs
    have hwd := Fstar.wireDepth_thr_child_lt hF_wf.1 hgo hval hs
    have hwd_out := Fstar.wireDepth_le_depth hF_wf.1
    have hdep_s : Fstar.wireDepth s ≤ k + 1 := by omega
    have hspec := Fstar.pruneAboveDepth_spec hF_wf (k + 1) s (lt_trans hslt hF_wf.1) hdep_s
    rw [← mmEval_take_lookup _ Fstar.gates Fstar.output s hslt (Nat.le_of_lt hF_wf.1)]
    exact (hspec.2.2.2.2 (encodeMat (combineTail t pref tail))).symm
  have hfil : (srcs.filter (OracleCircuit.lookup (monMajEvalGates (encodeMat (combineTail t pref tail))
      (Fstar.gates.take Fstar.output) []))).length =
      constTrueChildCount Fstar k t pref +
      ((srcs.filter (childIsLive Fstar k t pref)).filter fun s =>
        (childSubcircuit Fstar k s).eval (encodeMat (combineTail t pref tail))).length := by
    dsimp only [constTrueChildCount]
    rw [hgt]
    dsimp only
    have hgen : ∀ l : List Nat, (∀ s ∈ l, s ∈ srcs) →
        (l.filter (OracleCircuit.lookup (monMajEvalGates (encodeMat (combineTail t pref tail))
          (Fstar.gates.take Fstar.output) []))).length =
        (l.filter (childConstTrue Fstar k t pref)).length +
        ((l.filter (childIsLive Fstar k t pref)).filter fun s =>
          (childSubcircuit Fstar k s).eval (encodeMat (combineTail t pref tail))).length := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a as ih =>
          intro hl
          have hmem : a ∈ srcs := hl a (by simp)
          have ih' := ih fun u hu => hl u (by simp [hu])
          have hca := hchild a hmem
          simp only [List.filter_cons]
          by_cases hct : childConstTrue Fstar k t pref a = true
          · have hev : (childSubcircuit Fstar k a).eval (encodeMat (combineTail t pref tail)) = true := by
              simp only [childConstTrue, decide_eq_true_eq] at hct
              exact hct tail
            have hnl : childIsLive Fstar k t pref a = false := by simp [childIsLive, hct]
            simp [hca, hev, hct, hnl, List.length_cons, ih']
            omega
          · have hctf : childConstTrue Fstar k t pref a = false := Bool.eq_false_iff.mpr hct
            by_cases hcf : childConstFalse Fstar k t pref a = true
            · have hev : (childSubcircuit Fstar k a).eval (encodeMat (combineTail t pref tail)) = false := by
                simp only [childConstFalse, decide_eq_true_eq] at hcf
                exact hcf tail
              have hnl : childIsLive Fstar k t pref a = false := by simp [childIsLive, hcf]
              simp [hca, hev, hctf, hnl, ih']
            · have hcff : childConstFalse Fstar k t pref a = false := Bool.eq_false_iff.mpr hcf
              have hlv : childIsLive Fstar k t pref a = true := by simp [childIsLive, hctf, hcff]
              simp only [hca, hctf, hlv, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
              cases (childSubcircuit Fstar k a).eval (encodeMat (combineTail t pref tail)) with
              | false => simp [ih']
              | true => simp [List.length_cons, ih']; omega
    exact hgen srcs fun s hs => hs
  exact congrArg (fun m => decide (thr ≤ m)) hfil

/-- Normalizes any bare `.input idx` root gate into `[.input idx, .thr 1 [0]]` (`size = 1`, `depth = 1`),
leaving `.const` and `.thr` root gates unchanged. -/
def normalizeRootThr (C : MonMajCircuit) : MonMajCircuit :=
  match C.gates[C.output]? with
  | some (.input idx) => { varCount := C.varCount, gates := [.input idx, .thr 1 [0]], output := 1 }
  | _ => C

/-- Specification of `normalizeRootThr`: preserves `WellFormed`, `varCount`, evaluation,
bounds `size ≤ max C.size 1` and `depth ≤ max C.depth 1`, and excludes `.input` root gates. -/
theorem normalizeRootThr_spec (C : MonMajCircuit) (hC : C.WellFormed) :
    let C' := normalizeRootThr C
    C'.WellFormed ∧ C'.varCount = C.varCount ∧ C'.size ≤ max C.size 1 ∧ C'.depth ≤ max C.depth 1 ∧
    (∀ x, C'.eval x = C.eval x) ∧ (∀ idx, C'.gates[C'.output]? ≠ some (.input idx)) := by
  have hout := hC.1
  have hgt : C.gates[C.output]? = some (C.gates[C.output]'hout) := List.getElem?_eq_getElem hout
  cases hgo : C.gates[C.output]'hout with
  | const b =>
      have hC' : normalizeRootThr C = C := by simp [normalizeRootThr, hgt, hgo]
      refine ⟨hC'.symm ▸ hC, by simp [hC'], by simp [hC'], by simp [hC'],
        fun x => by simp [hC'], fun idx => by simp [hC', hgt, hgo]⟩
  | thr thr srcs =>
      have hC' : normalizeRootThr C = C := by simp [normalizeRootThr, hgt, hgo]
      refine ⟨hC'.symm ▸ hC, by simp [hC'], by simp [hC'], by simp [hC'],
        fun x => by simp [hC'], fun idx => by simp [hC', hgt, hgo]⟩
  | input idx =>
      have hC' : normalizeRootThr C =
          { varCount := C.varCount, gates := [.input idx, .thr 1 [0]], output := 1 } := by
        simp [normalizeRootThr, hgt, hgo]
      have hval := hC.2 ⟨C.output, hout⟩
      rw [hgo] at hval
      have hwf' : (normalizeRootThr C).WellFormed := by
        rw [hC']
        refine ⟨by simp, fun ⟨i, hi⟩ => ?_⟩
        cases i with
        | zero => exact hval
        | succ i' =>
            cases i' with
            | zero => simp [MonMajGateOp.valid]
            | succ _ => simp at hi
      have hsz' : (normalizeRootThr C).size ≤ max C.size 1 := by
        rw [hC']
        exact le_trans (by decide : 1 ≤ 1) (le_max_right _ _)
      have hdep' : (normalizeRootThr C).depth ≤ max C.depth 1 := by
        rw [hC']
        have hd : ({ varCount := C.varCount, gates := [.input idx, .thr 1 [0]], output := 1 } :
            MonMajCircuit).depth = 1 := by
          simp [MonMajCircuit.depth, monMajDepths, monMajGateDepth]
        rw [hd]
        exact le_max_right _ _
      have hev' : ∀ x, (normalizeRootThr C).eval x = C.eval x := by
        intro x
        rw [hC']
        trans (C.gates[C.output]'hout).eval x (monMajEvalGates x (C.gates.take C.output) [])
        · rw [hgo]
          simp only [MonMajCircuit.eval, monMajEvalGates, List.foldl_cons, List.foldl_nil,
            List.nil_append, MonMajGateOp.eval]
          cases hx : OracleCircuit.lookup x idx <;>
            simp [OracleCircuit.lookup]
        · rw [MonMajCircuit.eval]
          exact (mmEval_getElem x C C.output hout).symm
      refine ⟨hwf', by simp [hC'], hsz', hdep', hev', fun idx' => by simp [hC']⟩

/-- If `Fstar` (normalized, non-`.input` root) has zero live children under `pref`, then `pref` is
not good (`isGoodPrefix prev Fstar t pref = false`). -/
theorem eval_const_of_no_live {d n k : Nat}
    (prev : COS15LevelDists d n (k + 1)) (Fstar : MonMajCircuit)
    (hF_wf : Fstar.WellFormed) (hF_dep : Fstar.depth ≤ k + 2)
    (hF_ninput : ∀ idx, Fstar.gates[Fstar.output]? ≠ some (.input idx))
    (t : Nat) (pref : Fin n → Mat (k + 2) (cos15N d n (k + 1)))
    (hlive0 : liveChildCount Fstar k t pref = 0) :
    isGoodPrefix prev Fstar t pref = false := by
  have hdelta_pos : 0 < cos15Delta d (k + 2) := by
    dsimp only [cos15Delta, cos15Eps]; positivity
  have hconst : ∃ b : Bool, ∀ mid fill,
      Fstar.eval (encodeMat (sectionsMat (holeSections t pref mid fill))) = b := by
    cases hgo : Fstar.gates[Fstar.output]'hF_wf.1 with
    | const b =>
        refine ⟨b, fun mid fill => ?_⟩
        dsimp only [MonMajCircuit.eval]
        rw [mmEval_getElem _ Fstar Fstar.output hF_wf.1, hgo]
        rfl
    | input idx =>
        have hgt : Fstar.gates[Fstar.output]? = some (.input idx) := by
          rw [List.getElem?_eq_getElem hF_wf.1, hgo]
        exact absurd hgt (hF_ninput idx)
    | thr thr srcs =>
        refine ⟨decide (thr ≤ constTrueChildCount Fstar k t pref), fun mid fill => ?_⟩
        have hhole : sectionsMat (holeSections t pref mid fill) =
            combineTail t pref (fun i => if i.val = t then mid else
              if fill then oneMat _ _ else zeroMat _ _) := rfl
        rw [hhole, Fstar_eval_on_combineTail Fstar hF_wf hF_dep hgo]
        have hempty : srcs.filter (childIsLive Fstar k t pref) = [] := by
          dsimp only [liveChildCount] at hlive0
          have hgt : Fstar.gates[Fstar.output]? = some (.thr thr srcs) := by
            rw [List.getElem?_eq_getElem hF_wf.1, hgo]
          rw [hgt] at hlive0
          exact List.eq_nil_of_length_eq_zero hlive0
        simp [hempty]
  rcases hconst with ⟨b, hb⟩
  have hsum_eq : prev.yes.prob (fun x => Fstar.eval (encodeMat (sectionsMat (holeSections t pref x false)))) +
      prev.noPrime.prob (fun y => !(Fstar.eval (encodeMat (sectionsMat (holeSections t pref y true))))) = 1 := by
    have h1 : prev.yes.prob (fun x => Fstar.eval (encodeMat (sectionsMat (holeSections t pref x false)))) =
        if b then 1 else 0 := by
      rw [prev.yes.prob_congr (fun x _ => hb x false)]
      unfold FinDist.prob
      cases b <;> exact prev.yes.expect_const _
    have h2 : prev.noPrime.prob (fun y => !(Fstar.eval (encodeMat (sectionsMat (holeSections t pref y true))))) =
        if b then 0 else 1 := by
      rw [prev.noPrime.prob_congr (fun y _ => congrArg (fun z => !z) (hb y true))]
      unfold FinDist.prob
      cases b <;> exact prev.noPrime.expect_const _
    rw [h1, h2]
    cases b <;> simp
  have hnot : ¬(1 + 6 * cos15Delta d (k + 2) ≤
      prev.yes.prob (fun x => Fstar.eval (encodeMat (sectionsMat (holeSections t pref x false)))) +
      prev.noPrime.prob (fun y => !(Fstar.eval (encodeMat (sectionsMat (holeSections t pref y true)))))) := by
    rw [hsum_eq]; linarith
  simp only [isGoodPrefix]
  exact @decide_eq_false _ (Classical.propDecidable _) (fun h => hnot h.2)

private theorem isGoodPrefix_thr_bounds {d n k : Nat}
    (prev : COS15LevelDists d n (k + 1)) (Fstar : MonMajCircuit)
    (hF_wf : Fstar.WellFormed) (hF_dep : Fstar.depth ≤ k + 2)
    (hF_ninput : ∀ idx, Fstar.gates[Fstar.output]? ≠ some (.input idx))
    (t : Nat) (pref : Fin n → Mat (k + 2) (cos15N d n (k + 1)))
    (hgood : isGoodPrefix prev Fstar t pref = true) :
    t < n ∧ ∃ thr srcs, Fstar.gates[Fstar.output]'hF_wf.1 = .thr thr srcs ∧
      1 ≤ liveChildCount Fstar k t pref ∧
      1 ≤ thr - constTrueChildCount Fstar k t pref ∧
      thr - constTrueChildCount Fstar k t pref ≤ liveChildCount Fstar k t pref := by
  have hdelta_pos : 0 < cos15Delta d (k + 2) := by
    dsimp only [cos15Delta, cos15Eps]; positivity
  simp only [isGoodPrefix, decide_eq_true_eq] at hgood
  have hlt : t < n := hgood.1
  have hne0 : liveChildCount Fstar k t pref ≠ 0 := by
    intro h0
    have hf := eval_const_of_no_live prev Fstar hF_wf hF_dep hF_ninput t pref h0
    simp only [isGoodPrefix, decide_eq_false_iff_not, not_and] at hf
    exact hf hlt hgood.2
  cases hgo : Fstar.gates[Fstar.output]'hF_wf.1 with
  | const b =>
      exfalso
      have hm0 : liveChildCount Fstar k t pref = 0 := by
        dsimp only [liveChildCount]
        rw [List.getElem?_eq_getElem hF_wf.1, hgo]
      exact hne0 hm0
  | input idx =>
      have hgt : Fstar.gates[Fstar.output]? = some (.input idx) := by
        rw [List.getElem?_eq_getElem hF_wf.1, hgo]
      exact absurd hgt (hF_ninput idx)
  | thr thr srcs =>
      refine ⟨hlt, thr, srcs, rfl, Nat.pos_of_ne_zero hne0, ?_, ?_⟩
      · by_contra hc
        have hc0 : thr ≤ constTrueChildCount Fstar k t pref := by omega
        have hconst : ∀ mid fill,
            Fstar.eval (encodeMat (sectionsMat (holeSections t pref mid fill))) = true := by
          intro mid fill
          have hhole : sectionsMat (holeSections t pref mid fill) =
              combineTail t pref (fun i => if i.val = t then mid else
                if fill then oneMat _ _ else zeroMat _ _) := rfl
          rw [hhole, Fstar_eval_on_combineTail Fstar hF_wf hF_dep hgo]
          exact decide_eq_true (le_trans hc0 (Nat.le_add_right _ _))
        have h1 : prev.yes.prob (fun x => Fstar.eval (encodeMat (sectionsMat (holeSections t pref x false)))) = 1 := by
          rw [prev.yes.prob_congr (fun x _ => hconst x false)]
          unfold FinDist.prob
          exact prev.yes.expect_const 1
        have h2 : prev.noPrime.prob
            (fun y => !(Fstar.eval (encodeMat (sectionsMat (holeSections t pref y true))))) = 0 := by
          rw [prev.noPrime.prob_congr (fun y _ => congrArg (fun z => !z) (hconst y true))]
          unfold FinDist.prob
          exact prev.noPrime.expect_const 0
        linarith [hgood.2]
      · by_contra hc
        have hgt : constTrueChildCount Fstar k t pref + liveChildCount Fstar k t pref < thr := by
          dsimp only [liveChildCount] at *; omega
        have hconst : ∀ mid fill,
            Fstar.eval (encodeMat (sectionsMat (holeSections t pref mid fill))) = false := by
          intro mid fill
          let tailMid : Fin n → Mat (k + 2) (cos15N d n (k + 1)) := fun i =>
            if i.val = t then mid else if fill then oneMat _ _ else zeroMat _ _
          have hhole : sectionsMat (holeSections t pref mid fill) = combineTail t pref tailMid := rfl
          rw [hhole, Fstar_eval_on_combineTail Fstar hF_wf hF_dep hgo]
          have hlen_le : ((srcs.filter (childIsLive Fstar k t pref)).filter fun s =>
              (childSubcircuit Fstar k s).eval
                (encodeMat (combineTail t pref tailMid))).length ≤
              liveChildCount Fstar k t pref := by
            dsimp only [liveChildCount]
            rw [List.getElem?_eq_getElem hF_wf.1, hgo]
            exact List.length_filter_le _ _
          exact decide_eq_false (by omega)
        have h1 : prev.yes.prob (fun x => Fstar.eval (encodeMat (sectionsMat (holeSections t pref x false)))) = 0 := by
          rw [prev.yes.prob_congr (fun x _ => hconst x false)]
          unfold FinDist.prob
          exact prev.yes.expect_const 0
        have h2 : prev.noPrime.prob
            (fun y => !(Fstar.eval (encodeMat (sectionsMat (holeSections t pref y true))))) = 1 := by
          rw [prev.noPrime.prob_congr (fun y _ => congrArg (fun z => !z) (hconst y true))]
          unfold FinDist.prob
          exact prev.noPrime.expect_const 1
        linarith [hgood.2]

private theorem claim2_8_counting_core {α : Type*} (m : Nat) (hm : 1 ≤ m)
    {δ : ℚ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (d_probe d_drop : FinDist α)
    (ind_probe ind_drop : Fin m → α → Bool)
    (hsum_probe : 3 * δ * (m : ℚ) ≤
      ∑ i : Fin m, d_probe.prob (fun z => ind_probe i z))
    (hIH : ∀ i : Fin m,
      d_probe.prob (fun z => ind_probe i z) + d_drop.prob (fun z => !(ind_drop i z)) ≤ 1 + δ)
    (dropped : Fin m → α → Bool)
    (hdrop_imp : ∀ i z, ind_drop i z = true → dropped i z = true) :
    δ / 2 ≤ d_drop.prob (fun z =>
      decide ((δ ^ 2 * (m : ℚ)) / 2 ≤
        ((Finset.univ.filter fun i : Fin m => dropped i z = true).card : ℚ))) := by
  let I : Finset (Fin m) :=
    Finset.univ.filter fun i => 2 * δ ≤ d_probe.prob (fun z => ind_probe i z)
  have hI_bound : δ * (m : ℚ) ≤ (I.card : ℚ) := by
    have hsplit : ∑ i : Fin m, d_probe.prob (fun z => ind_probe i z) ≤
        (I.card : ℚ) + ((m : ℚ) - (I.card : ℚ)) * (2 * δ) := by
      have h1 : ∀ i : Fin m, d_probe.prob (fun z => ind_probe i z) ≤
          if i ∈ I then (1 : ℚ) else 2 * δ := by
        intro i
        by_cases hi : i ∈ I
        · simp [hi, d_probe.prob_le_one]
        · have hlt : d_probe.prob (fun z => ind_probe i z) < 2 * δ := by
            by_contra hge
            exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩)
          simp [hi, hlt.le]
      have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
      have hsum_ite : (∑ i : Fin m, if i ∈ I then (1 : ℚ) else 2 * δ) =
          (I.card : ℚ) + ((m : ℚ) - (I.card : ℚ)) * (2 * δ) := by
        have hsum_split : (∑ i : Fin m, if i ∈ I then (1 : ℚ) else 2 * δ) =
            ∑ i ∈ (Finset.univ : Finset (Fin m)), (2 * δ + if i ∈ I then (1 - 2 * δ) else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : i ∈ I <;> simp [hi]
        rw [hsum_split, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul]
        ring
      exact le_trans h2 hsum_ite.le
    have hlin : 3 * δ * (m : ℚ) ≤ (I.card : ℚ) + ((m : ℚ) - (I.card : ℚ)) * (2 * δ) :=
      le_trans hsum_probe hsplit
    have hnn : 0 ≤ (I.card : ℚ) := Nat.cast_nonneg _
    nlinarith
  have hI_pos : 0 < (I.card : ℚ) := by
    have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
    nlinarith
  let XI : α → Nat := fun z =>
    (I.filter fun i => dropped i z = true).card
  have hXI_exp : δ * (I.card : ℚ) ≤ d_drop.expect (fun z => (XI z : ℚ)) := by
    have hcard_eq : (fun z => (XI z : ℚ)) =
        (fun z => ∑ i ∈ I, if dropped i z = true then (1 : ℚ) else 0) := by
      funext z; dsimp only [XI]; rw [Finset.card_filter, Nat.cast_sum]
      simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [hcard_eq, d_drop.expect_finset_sum]
    have hpt : ∀ i ∈ I, δ ≤ d_drop.prob (fun z => dropped i z) := by
      intro i hi
      have hpr := (Finset.mem_filter.mp hi).2
      have hih := hIH i
      have hnot := d_drop.prob_not (fun z => dropped i z)
      have hmono : d_drop.prob (fun z => ind_drop i z) ≤ d_drop.prob (fun z => dropped i z) :=
        d_drop.prob_mono fun z _ hz => hdrop_imp i z hz
      have hdrop_le : d_drop.prob (fun z => !(ind_drop i z)) ≥ d_drop.prob (fun z => !(dropped i z)) := by
        rw [d_drop.prob_not, d_drop.prob_not]
        linarith
      linarith
    calc δ * (I.card : ℚ)
        = ∑ _i ∈ I, δ := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ I, d_drop.prob (fun z => dropped i z) := Finset.sum_le_sum hpt
  have hXI_ub : ∀ z, d_drop.supp z → (XI z : ℚ) ≤ (I.card : ℚ) := fun z _ => by
    exact_mod_cast Finset.card_filter_le I _
  have ha_lt : (δ * (I.card : ℚ)) / 2 < (I.card : ℚ) := by nlinarith
  have hmarkov := d_drop.markov_ge (fun z => (XI z : ℚ)) hXI_exp hXI_ub ha_lt
  have hq_ge : δ / 2 ≤ ((δ * (I.card : ℚ) - (δ * (I.card : ℚ)) / 2) /
      ((I.card : ℚ) - (δ * (I.card : ℚ)) / 2)) := by
    have hden_pos : 0 < (I.card : ℚ) - (δ * (I.card : ℚ)) / 2 := sub_pos.mpr ha_lt
    rw [le_div_iff₀ hden_pos]
    have hsq : 0 ≤ δ ^ 2 * (I.card : ℚ) := by positivity
    nlinarith
  refine le_trans (le_trans hq_ge hmarkov) (d_drop.prob_mono fun z _ hz => ?_)
  rw [decide_eq_true_eq] at hz ⊢
  have hcard_le : XI z ≤ (Finset.univ.filter fun i : Fin m => dropped i z = true).card :=
    Finset.card_le_card (fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.2)
  have hXI_le : (XI z : ℚ) ≤
      ((Finset.univ.filter fun i : Fin m => dropped i z = true).card : ℚ) := by
    exact_mod_cast hcard_le
  have hmul_le : (δ ^ 2 * (m : ℚ)) / 2 ≤ (δ * (I.card : ℚ)) / 2 := by
    nlinarith
  exact le_trans hmul_le (le_trans hz hXI_le)

private theorem card_filter_fin_eq_list_filter {α : Type*} (l : List α) (p : α → Bool) :
    (Finset.univ.filter fun i : Fin l.length => p l[i] = true).card = (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
      dsimp only [List.length_cons]
      rw [Finset.card_filter, Fin.sum_univ_succ, List.filter_cons]
      change (if p a = true then 1 else 0) +
          (∑ i : Fin as.length, if p as[i] = true then 1 else 0) = _
      rw [← Finset.card_filter, ih]
      cases p a with
      | false => simp
      | true => simp; omega

private theorem claim2_8_body {d n k M : Nat} (hn : 1 ≤ n)
    (prev : COS15LevelDists d n (k + 1)) (Fstar : MonMajCircuit)
    (hF_wf : Fstar.WellFormed) (hF_vc : Fstar.varCount = (k + 2) * (n * cos15N d n (k + 1)))
    (hF_dep : Fstar.depth ≤ k + 2) (hF_sz : Fstar.size ≤ M)
    (hδ0 : 0 < cos15Delta d (k + 2)) (hδ4 : cos15Delta d (k + 2) ≤ 1 / 4)
    (hIH : (∀ H : MonMajCircuit, H.WellFormed → H.varCount = (k + 2) * cos15N d n (k + 1) →
      H.depth ≤ k + 1 → H.size ≤ M →
      prev.yes.prob (fun x => H.eval (encodeMat x)) +
        prev.no.prob (fun y => !(H.eval (encodeMat y))) ≤ 1 + cos15Delta d (k + 2)) ∧
      (∀ H : MonMajCircuit, H.WellFormed → H.varCount = (k + 2) * cos15N d n (k + 1) →
      H.depth ≤ k + 1 → H.size ≤ M →
      prev.yesPrime.prob (fun x => H.eval (encodeMat x)) +
        prev.noPrime.prob (fun y => !(H.eval (encodeMat y))) ≤ 1 + cos15Delta d (k + 2)))
    (t : Nat) (pref : Fin n → Mat (k + 2) (cos15N d n (k + 1)))
    (thr : Nat) (srcs : List Nat)
    (hgo : Fstar.gates[Fstar.output]'hF_wf.1 = .thr thr srcs)
    (hgood_num : 1 + 6 * cos15Delta d (k + 2) ≤
      prev.yes.prob (fun x => Fstar.eval (encodeMat (sectionsMat (holeSections t pref x false)))) +
      prev.noPrime.prob (fun y => !(Fstar.eval (encodeMat (sectionsMat (holeSections t pref y true))))))
    (L : List Nat) (hL_eq : L = srcs.filter (childIsLive Fstar k t pref))
    (hm_pos : 1 ≤ L.length) :
    cos15Delta d (k + 2) / 4 ≤ (cos15SectionDist prev).prob (fun c =>
      decide ((liveChildCount Fstar k (t + 1) (setSection pref t c) : ℚ) ≤
        (1 - (cos15Delta d (k + 2)) ^ 2 / 2) * (liveChildCount Fstar k t pref : ℚ))) := by
  let δ : ℚ := cos15Delta d (k + 2)
  have hm_eq : L.length = liveChildCount Fstar k t pref := by
    dsimp only [liveChildCount]
    rw [List.getElem?_eq_getElem hF_wf.1, hgo, hL_eq]
  have hw : 0 < cos15N d n (k + 1) := cos15N_pos hn (by omega)
  have hchild_spec : ∀ i : Fin L.length,
      (childSubcircuit Fstar k L[i]).WellFormed ∧
      (childSubcircuit Fstar k L[i]).varCount = (k + 2) * (n * cos15N d n (k + 1)) ∧
      (childSubcircuit Fstar k L[i]).depth ≤ k + 1 ∧
      (childSubcircuit Fstar k L[i]).size ≤ M ∧
      L[i] ∈ srcs := by
    intro i
    have hmem_L : L[i] ∈ srcs.filter (childIsLive Fstar k t pref) := by
      rw [← hL_eq]
      exact List.getElem_mem (l := L) i.isLt
    have hmem : L[i] ∈ srcs := (List.mem_filter.mp hmem_L).1
    have hval := hF_wf.2 ⟨Fstar.output, hF_wf.1⟩
    have hval' := hval; rw [hgo] at hval'
    simp only [MonMajGateOp.valid, List.all_eq_true, decide_eq_true_eq] at hval'
    have hslt := hval' L[i] hmem
    have hwd := Fstar.wireDepth_thr_child_lt hF_wf.1 hgo hval hmem
    have hwd_out := Fstar.wireDepth_le_depth hF_wf.1
    have hdep_s : Fstar.wireDepth L[i] ≤ k + 1 := by omega
    have hs := Fstar.pruneAboveDepth_spec hF_wf (k + 1) L[i] (lt_trans hslt hF_wf.1) hdep_s
    exact ⟨hs.1, hs.2.1.trans hF_vc, hs.2.2.2.1, le_trans hs.2.2.1 hF_sz, hmem⟩
  let dropped : Fin L.length → Mat (k + 2) (cos15N d n (k + 1)) → Bool :=
    fun i c => !(childIsLive Fstar k (t + 1) (setSection pref t c) L[i])
  have hdrop_eq : ∀ (c : Mat (k + 2) (cos15N d n (k + 1))),
      (liveChildCount Fstar k (t + 1) (setSection pref t c) : ℚ) ≤
        (liveChildCount Fstar k t pref : ℚ) -
        ((Finset.univ.filter fun i : Fin L.length => dropped i c = true).card : ℚ) := by
    intro c
    have hanti_list : (srcs.filter (childIsLive Fstar k (t + 1) (setSection pref t c))).length =
        (L.filter (childIsLive Fstar k (t + 1) (setSection pref t c))).length := by
      rw [hL_eq, List.filter_filter]
      refine congrArg List.length (List.filter_congr fun s _ => ?_)
      cases h1 : childIsLive Fstar k (t + 1) (setSection pref t c) s with
      | false => simp
      | true => simp [childIsLive_anti Fstar k t pref c s h1]
    have hpart : (L.filter (childIsLive Fstar k (t + 1) (setSection pref t c))).length +
        (L.filter (fun s => !(childIsLive Fstar k (t + 1) (setSection pref t c) s))).length =
        L.length := by
      clear * -
      induction L with
      | nil => simp
      | cons a as ih =>
          simp only [List.filter_cons]
          cases childIsLive Fstar k (t + 1) (setSection pref t c) a <;>
            simp [List.length_cons] <;> omega
    have hlive_eq : liveChildCount Fstar k (t + 1) (setSection pref t c) =
        (L.filter (childIsLive Fstar k (t + 1) (setSection pref t c))).length := by
      dsimp only [liveChildCount]
      rw [List.getElem?_eq_getElem hF_wf.1, hgo]
      exact hanti_list
    have hcard_eq := card_filter_fin_eq_list_filter L
      (fun s => !(childIsLive Fstar k (t + 1) (setSection pref t c) s))
    have hnat : liveChildCount Fstar k (t + 1) (setSection pref t c) +
        (Finset.univ.filter fun i : Fin L.length => dropped i c = true).card =
        liveChildCount Fstar k t pref := by
      have hcard_eq' : (Finset.univ.filter fun i : Fin L.length => dropped i c = true).card =
          (L.filter fun s => !(childIsLive Fstar k (t + 1) (setSection pref t c) s)).length := by
        simpa [dropped] using hcard_eq
      rw [hlive_eq, hcard_eq', hpart, hm_eq]
    have hcast : (liveChildCount Fstar k (t + 1) (setSection pref t c) : ℚ) +
        ((Finset.univ.filter fun i : Fin L.length => dropped i c = true).card : ℚ) =
        (liveChildCount Fstar k t pref : ℚ) := by
      exact_mod_cast hnat
    linarith
  have hhole_eq : ∀ (mid : Mat (k + 2) (cos15N d n (k + 1))) (fill : Bool),
      Fstar.eval (encodeMat (sectionsMat (holeSections t pref mid fill))) =
      decide (thr - constTrueChildCount Fstar k t pref ≤
        ((Finset.univ.filter fun i : Fin L.length =>
          (childSubcircuit Fstar k L[i]).eval
            (encodeMat (sectionsMat (holeSections t pref mid fill))) = true).card)) := by
    intro mid fill
    have hcomb : sectionsMat (holeSections t pref mid fill) =
        combineTail t pref (fun i => if i.val = t then mid else
          if fill then oneMat _ _ else zeroMat _ _) := rfl
    have hev := Fstar_eval_on_combineTail Fstar hF_wf hF_dep hgo t pref
      (fun i => if i.val = t then mid else if fill then oneMat _ _ else zeroMat _ _)
    rw [← hcomb] at hev
    have hcard : ((srcs.filter (childIsLive Fstar k t pref)).filter fun s =>
        (childSubcircuit Fstar k s).eval
          (encodeMat (sectionsMat (holeSections t pref mid fill)))).length =
        (Finset.univ.filter fun i : Fin L.length =>
          (childSubcircuit Fstar k L[i]).eval
            (encodeMat (sectionsMat (holeSections t pref mid fill))) = true).card := by
      rw [← hL_eq]
      exact (card_filter_fin_eq_list_filter L (fun s => (childSubcircuit Fstar k s).eval
        (encodeMat (sectionsMat (holeSections t pref mid fill))))).symm
    rw [hev, hcard]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; omega)
  let h := thr - constTrueChildCount Fstar k t pref
  have hcore_to_sec : ∀ (d_drop : FinDist (Mat (k + 2) (cos15N d n (k + 1)))),
      (d_drop = prev.no ∨ d_drop = prev.yesPrime) →
      δ / 2 ≤ d_drop.prob (fun c => decide ((δ ^ 2 * (L.length : ℚ)) / 2 ≤
        ((Finset.univ.filter fun i : Fin L.length => dropped i c = true).card : ℚ))) →
      δ / 4 ≤ (cos15SectionDist prev).prob (fun c =>
        decide ((liveChildCount Fstar k (t + 1) (setSection pref t c) : ℚ) ≤
          (1 - δ ^ 2 / 2) * (liveChildCount Fstar k t pref : ℚ))) := by
    intro d_drop hwhich hd
    have hmono_ev : d_drop.prob (fun c => decide ((δ ^ 2 * (L.length : ℚ)) / 2 ≤
        ((Finset.univ.filter fun i : Fin L.length => dropped i c = true).card : ℚ))) ≤
        d_drop.prob (fun c => decide ((liveChildCount Fstar k (t + 1) (setSection pref t c) : ℚ) ≤
          (1 - δ ^ 2 / 2) * (liveChildCount Fstar k t pref : ℚ))) := by
      refine d_drop.prob_mono fun c _ hc => ?_
      rw [decide_eq_true_eq] at hc ⊢
      have hd_c := hdrop_eq c
      have hm_q : (L.length : ℚ) = (liveChildCount Fstar k t pref : ℚ) := by exact_mod_cast hm_eq
      rw [hm_q] at hc
      linarith
    have hle := le_trans hd hmono_ev
    dsimp only [cos15SectionDist, FinDist.prob, FinDist.coin] at hle ⊢
    rcases hwhich with rfl | rfl
    · have hnn := prev.yesPrime.prob_nonneg (fun c =>
        decide ((liveChildCount Fstar k (t + 1) (setSection pref t c) : ℚ) ≤
          (1 - δ ^ 2 / 2) * (liveChildCount Fstar k t pref : ℚ)))
      unfold FinDist.prob at hnn
      linarith
    · have hnn := prev.no.prob_nonneg (fun c =>
        decide ((liveChildCount Fstar k (t + 1) (setSection pref t c) : ℚ) ≤
          (1 - δ ^ 2 / 2) * (liveChildCount Fstar k t pref : ℚ)))
      unfold FinDist.prob at hnn
      linarith
  by_cases hhalf : 2 * h < L.length
  · -- Case 1: `h < m / 2` (using `NO'_{k+1}` and `YES'_{k+1}`)
    have hprob_probe : 6 * δ ≤ prev.noPrime.prob
        (fun y => !(Fstar.eval (encodeMat (sectionsMat (holeSections t pref y true))))) := by
      have hle1 := prev.yes.prob_le_one
        (fun x => Fstar.eval (encodeMat (sectionsMat (holeSections t pref x false))))
      linarith
    let ind_probe : Fin L.length → Mat (k + 2) (cos15N d n (k + 1)) → Bool :=
      fun i y => !((evalOnSection (childSubcircuit Fstar k L[i]) t pref true).eval (encodeMat y))
    have hsum_probe : 3 * δ * (L.length : ℚ) ≤
        ∑ i : Fin L.length, prev.noPrime.prob (fun y => ind_probe i y) := by
      have hpt : ∀ y : Mat (k + 2) (cos15N d n (k + 1)),
          (if !(Fstar.eval (encodeMat (sectionsMat (holeSections t pref y true)))) then
            (L.length : ℚ) / 2 else 0) ≤
          ∑ i : Fin L.length, if ind_probe i y = true then (1 : ℚ) else 0 := by
        intro y
        cases hf : Fstar.eval (encodeMat (sectionsMat (holeSections t pref y true))) with
        | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            refine Finset.sum_nonneg fun i _ => ?_
            cases ind_probe i y <;> norm_num
        | false =>
            simp only [Bool.not_false, ↓reduceIte]
            rw [hhole_eq y true, decide_eq_false_iff_not, Nat.not_le] at hf
            have hcnt_true : (Finset.univ.filter fun i : Fin L.length =>
                (childSubcircuit Fstar k L[i]).eval
                  (encodeMat (sectionsMat (holeSections t pref y true))) = true).card < h := hf
            let S_true := Finset.univ.filter fun i : Fin L.length =>
              (childSubcircuit Fstar k L[i]).eval
                (encodeMat (sectionsMat (holeSections t pref y true))) = true
            let S_false := Finset.univ.filter fun i : Fin L.length => ind_probe i y = true
            have hdisj : Disjoint S_true S_false := by
              rw [Finset.disjoint_left]
              intro i hi1 hi2
              have h1 := (Finset.mem_filter.mp hi1).2
              have h2 := (Finset.mem_filter.mp hi2).2
              dsimp only [ind_probe] at h2
              have hsp := hchild_spec i
              have hes := (evalOnSection_spec hn hw _ hsp.1 hsp.2.1 t pref true).2.2.2.2 y
              rw [hes, h1] at h2
              simp at h2
            have hun : S_true ∪ S_false = Finset.univ := by
              ext i
              simp only [Finset.mem_union, Finset.mem_univ, iff_true, S_true, S_false, ind_probe,
                Finset.mem_filter, true_and]
              have hsp := hchild_spec i
              have hes := (evalOnSection_spec hn hw _ hsp.1 hsp.2.1 t pref true).2.2.2.2 y
              rw [hes]
              cases (childSubcircuit Fstar k L[i]).eval
                  (encodeMat (sectionsMat (holeSections t pref y true))) <;> simp
            have hcard_sum : S_true.card + S_false.card = L.length := by
              rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
            have hS_lt : S_true.card < h := hcnt_true
            have hge_half : (L.length : ℚ) / 2 ≤ (S_false.card : ℚ) := by
              have hnat : L.length ≤ 2 * S_false.card := by omega
              have : (L.length : ℚ) ≤ 2 * (S_false.card : ℚ) := by exact_mod_cast hnat
              linarith
            have hsum_sf : (∑ i : Fin L.length, if ind_probe i y = true then (1 : ℚ) else 0) =
                (S_false.card : ℚ) := by
              dsimp only [S_false]
              rw [Finset.card_filter, Nat.cast_sum]
              simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
            rw [hsum_sf]
            exact hge_half
      have hexp_le := prev.noPrime.expect_mono fun y _ => hpt y
      rw [prev.noPrime.expect_finset_sum] at hexp_le
      have hlhs : prev.noPrime.expect (fun y =>
          if !(Fstar.eval (encodeMat (sectionsMat (holeSections t pref y true)))) then
            (L.length : ℚ) / 2 else 0) =
          ((L.length : ℚ) / 2) * prev.noPrime.prob
            (fun y => !(Fstar.eval (encodeMat (sectionsMat (holeSections t pref y true))))) := by
        unfold FinDist.prob
        rw [← prev.noPrime.expect_smul]
        refine prev.noPrime.expect_congr fun y _ => ?_
        cases hfe : Fstar.eval (encodeMat (sectionsMat (holeSections t pref y true))) <;> simp [hfe]
      rw [hlhs] at hexp_le
      have hmul : 3 * δ * (L.length : ℚ) ≤ ((L.length : ℚ) / 2) *
          prev.noPrime.prob (fun y => !(Fstar.eval (encodeMat (sectionsMat (holeSections t pref y true))))) := by
        have hm_nn : (0 : ℚ) ≤ (L.length : ℚ) := Nat.cast_nonneg _
        nlinarith
      exact le_trans hmul hexp_le
    have hIH_1 : ∀ i : Fin L.length,
        prev.noPrime.prob (fun z => ind_probe i z) +
          prev.yesPrime.prob (fun z => !(ind_probe i z)) ≤ 1 + δ := by
      intro i
      have hsp := hchild_spec i
      let Ci := evalOnSection (childSubcircuit Fstar k L[i]) t pref true
      have hes := evalOnSection_spec hn hw (childSubcircuit Fstar k L[i]) hsp.1 hsp.2.1 t pref true
      have hih := hIH.2 Ci hes.1 hes.2.1
        (le_trans (le_of_eq hes.2.2.2.1) hsp.2.2.1) (le_trans (le_of_eq hes.2.2.1) hsp.2.2.2.1)
      have hcomp : prev.noPrime.prob (fun z => ind_probe i z) +
          prev.yesPrime.prob (fun z => !(ind_probe i z)) =
          prev.yesPrime.prob (fun x => Ci.eval (encodeMat x)) +
          prev.noPrime.prob (fun y => !(Ci.eval (encodeMat y))) := by
        rw [add_comm]
        congr 1
        exact prev.yesPrime.prob_congr fun x _ => by simp [ind_probe, Ci]
      rw [hcomp]
      exact hih
    have hdrop_1 : ∀ i z, ind_probe i z = true → dropped i z = true := by
      intro i x hix
      have hsp := hchild_spec i
      have hes := (evalOnSection_spec hn hw _ hsp.1 hsp.2.1 t pref true).2.2.2.2 x
      dsimp only [ind_probe] at hix
      rw [hes] at hix
      have hf : (childSubcircuit Fstar k L[i]).eval
          (encodeMat (sectionsMat (holeSections t pref x true))) = false := by
        cases hv : (childSubcircuit Fstar k L[i]).eval
            (encodeMat (sectionsMat (holeSections t pref x true))) with
        | false => rfl
        | true => rw [hv] at hix; cases hix
      have hnl := childIsLive_trivialized_by_one Fstar hF_wf hF_dep hgo hsp.2.2.2.2 t pref x hf
      dsimp only [dropped]
      rw [hnl]
      rfl
    have hcore := @claim2_8_counting_core (Mat (k + 2) (cos15N d n (k + 1))) L.length hm_pos
      δ hδ0 hδ4 prev.noPrime prev.yesPrime ind_probe ind_probe hsum_probe hIH_1 dropped hdrop_1
    exact hcore_to_sec prev.yesPrime (Or.inr rfl) hcore
  · -- Case 2: `m ≤ 2 * h` (symmetric, using `YES_{k+1}` and `NO_{k+1}`)
    have hm_le_2h : L.length ≤ 2 * h := Nat.le_of_not_lt hhalf
    have hprob_probe : 6 * δ ≤ prev.yes.prob
        (fun x => Fstar.eval (encodeMat (sectionsMat (holeSections t pref x false)))) := by
      have hle1 := prev.noPrime.prob_le_one
        (fun y => !(Fstar.eval (encodeMat (sectionsMat (holeSections t pref y true)))))
      linarith
    let ind_probe : Fin L.length → Mat (k + 2) (cos15N d n (k + 1)) → Bool :=
      fun i x => (evalOnSection (childSubcircuit Fstar k L[i]) t pref false).eval (encodeMat x)
    have hsum_probe : 3 * δ * (L.length : ℚ) ≤
        ∑ i : Fin L.length, prev.yes.prob (fun x => ind_probe i x) := by
      have hpt : ∀ x : Mat (k + 2) (cos15N d n (k + 1)),
          (if Fstar.eval (encodeMat (sectionsMat (holeSections t pref x false))) then
            (L.length : ℚ) / 2 else 0) ≤
          ∑ i : Fin L.length, if ind_probe i x = true then (1 : ℚ) else 0 := by
        intro x
        cases hf : Fstar.eval (encodeMat (sectionsMat (holeSections t pref x false))) with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine Finset.sum_nonneg fun i _ => ?_
            cases ind_probe i x <;> norm_num
        | true =>
            simp only [↓reduceIte]
            rw [hhole_eq x false, decide_eq_true_eq] at hf
            have hsum_sf : (∑ i : Fin L.length, if ind_probe i x = true then (1 : ℚ) else 0) =
                ((Finset.univ.filter fun i : Fin L.length =>
                  (childSubcircuit Fstar k L[i]).eval
                    (encodeMat (sectionsMat (holeSections t pref x false))) = true).card : ℚ) := by
              rw [Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              have hsp := hchild_spec i
              have hes := (evalOnSection_spec hn hw _ hsp.1 hsp.2.1 t pref false).2.2.2.2 x
              simp only [ind_probe, hes]
              cases (childSubcircuit Fstar k L[i]).eval
                  (encodeMat (sectionsMat (holeSections t pref x false))) <;> norm_num
            rw [hsum_sf]
            have hnat : L.length ≤ 2 * (Finset.univ.filter fun i : Fin L.length =>
                (childSubcircuit Fstar k L[i]).eval
                  (encodeMat (sectionsMat (holeSections t pref x false))) = true).card := by
              omega
            have hq : (L.length : ℚ) ≤ 2 * ((Finset.univ.filter fun i : Fin L.length =>
                (childSubcircuit Fstar k L[i]).eval
                  (encodeMat (sectionsMat (holeSections t pref x false))) = true).card : ℚ) := by
              exact_mod_cast hnat
            linarith
      have hexp_le := prev.yes.expect_mono fun x _ => hpt x
      rw [prev.yes.expect_finset_sum] at hexp_le
      have hlhs : prev.yes.expect (fun x =>
          if Fstar.eval (encodeMat (sectionsMat (holeSections t pref x false))) then
            (L.length : ℚ) / 2 else 0) =
          ((L.length : ℚ) / 2) * prev.yes.prob
            (fun x => Fstar.eval (encodeMat (sectionsMat (holeSections t pref x false)))) := by
        unfold FinDist.prob
        rw [← prev.yes.expect_smul]
        refine prev.yes.expect_congr fun x _ => ?_
        cases hfe : Fstar.eval (encodeMat (sectionsMat (holeSections t pref x false))) <;> simp [hfe]
      rw [hlhs] at hexp_le
      have hmul : 3 * δ * (L.length : ℚ) ≤ ((L.length : ℚ) / 2) *
          prev.yes.prob (fun x => Fstar.eval (encodeMat (sectionsMat (holeSections t pref x false)))) := by
        have hm_nn : (0 : ℚ) ≤ (L.length : ℚ) := Nat.cast_nonneg _
        nlinarith
      exact le_trans hmul hexp_le
    have hIH_2 : ∀ i : Fin L.length,
        prev.yes.prob (fun z => ind_probe i z) +
          prev.no.prob (fun z => !(ind_probe i z)) ≤ 1 + δ := by
      intro i
      have hsp := hchild_spec i
      let Ci := evalOnSection (childSubcircuit Fstar k L[i]) t pref false
      have hes := evalOnSection_spec hn hw (childSubcircuit Fstar k L[i]) hsp.1 hsp.2.1 t pref false
      exact hIH.1 Ci hes.1 hes.2.1
        (le_trans (le_of_eq hes.2.2.2.1) hsp.2.2.1) (le_trans (le_of_eq hes.2.2.1) hsp.2.2.2.1)
    have hdrop_2 : ∀ i z, ind_probe i z = true → dropped i z = true := by
      intro i y hiy
      have hsp := hchild_spec i
      have hes := (evalOnSection_spec hn hw _ hsp.1 hsp.2.1 t pref false).2.2.2.2 y
      dsimp only [ind_probe] at hiy
      rw [hes] at hiy
      have hnl := childIsLive_trivialized_by_zero Fstar hF_wf hF_dep hgo hsp.2.2.2.2 t pref y hiy
      dsimp only [dropped]
      rw [hnl]
      rfl
    have hcore := @claim2_8_counting_core (Mat (k + 2) (cos15N d n (k + 1))) L.length hm_pos
      δ hδ0 hδ4 prev.yes prev.no ind_probe ind_probe hsum_probe hIH_2 dropped hdrop_2
    exact hcore_to_sec prev.no (Or.inl rfl) hcore

/-- **COS15 Claim 2.8 (Symmetric):** If `pref` is good for `Fstar` (normalized non-input root),
then with probability `≥ δ / 4` under `x ∼ D_{k+1}`, the live subcircuit count drops by a factor
of `(1 - δ^2 / 2)`. Covers both `2 * h < m` and `m ≤ 2 * h` symmetrically. -/
theorem claim2_8_symmetric {d n k M : Nat} (hn : 1 ≤ n)
    (prev : COS15LevelDists d n (k + 1)) (Fstar : MonMajCircuit)
    (hF_wf : Fstar.WellFormed) (hF_vc : Fstar.varCount = (k + 2) * (n * cos15N d n (k + 1)))
    (hF_dep : Fstar.depth ≤ k + 2) (hF_sz : Fstar.size ≤ M)
    (hF_ninput : ∀ idx, Fstar.gates[Fstar.output]? ≠ some (.input idx))
    (hδ4 : cos15Delta d (k + 2) ≤ 1 / 4)
    (hIH : (∀ H : MonMajCircuit, H.WellFormed → H.varCount = (k + 2) * cos15N d n (k + 1) →
      H.depth ≤ k + 1 → H.size ≤ M →
      prev.yes.prob (fun x => H.eval (encodeMat x)) +
        prev.no.prob (fun y => !(H.eval (encodeMat y))) ≤ 1 + cos15Delta d (k + 2)) ∧
      (∀ H : MonMajCircuit, H.WellFormed → H.varCount = (k + 2) * cos15N d n (k + 1) →
      H.depth ≤ k + 1 → H.size ≤ M →
      prev.yesPrime.prob (fun x => H.eval (encodeMat x)) +
        prev.noPrime.prob (fun y => !(H.eval (encodeMat y))) ≤ 1 + cos15Delta d (k + 2)))
    (t : Nat) (pref : Fin n → Mat (k + 2) (cos15N d n (k + 1)))
    (hgood : isGoodPrefix prev Fstar t pref = true) :
    let δ : ℚ := cos15Delta d (k + 2)
    δ / 4 ≤ (cos15SectionDist prev).prob (fun c =>
      decide ((liveChildCount Fstar k (t + 1) (setSection pref t c) : ℚ) ≤
        (1 - δ ^ 2 / 2) * (liveChildCount Fstar k t pref : ℚ))) := by
  have hδ0 : 0 < cos15Delta d (k + 2) := by dsimp only [cos15Delta, cos15Eps]; positivity
  obtain ⟨_, thr, srcs, hgo, hm_pos, _, _⟩ :=
    isGoodPrefix_thr_bounds prev Fstar hF_wf hF_dep hF_ninput t pref hgood
  have hgood_num : 1 + 6 * cos15Delta d (k + 2) ≤
      prev.yes.prob (fun x => Fstar.eval (encodeMat (sectionsMat (holeSections t pref x false)))) +
      prev.noPrime.prob (fun y => !(Fstar.eval (encodeMat (sectionsMat (holeSections t pref y true))))) := by
    simp only [isGoodPrefix, decide_eq_true_eq] at hgood
    exact hgood.2
  have hm_pos' : 1 ≤ (srcs.filter (childIsLive Fstar k t pref)).length := by
    dsimp only [liveChildCount] at hm_pos
    rw [List.getElem?_eq_getElem hF_wf.1, hgo] at hm_pos
    exact hm_pos
  exact claim2_8_body hn prev Fstar hF_wf hF_vc hF_dep hF_sz hδ0 hδ4 hIH t pref thr srcs hgo
    hgood_num (srcs.filter (childIsLive Fstar k t pref)) rfl hm_pos'


end PNP.COS15AdditionDepthLowerBoundCore
