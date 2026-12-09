/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DKP23KComparatorNetAndAccessCore
import PNP.BassilySmithShuffleSeparationCore

/-!
# Depth-4 3D-Cube Upper Bound, Second Cubes Hoeffding Lemma, & Tight `Θ(n^{2/3})` Arity (`DKP '23` & `DKP '24`)

This module formalizes the tight `Θ(n^{2/3})` arity characterization for depth-`4` `k`-comparator
sorting networks from Dobrokhotova-Maikova, Kozachinskiy, and Podolskii (*Constant-Depth Sorting
Networks*, *ITCS '23*, `https://doi.org/10.4230/LIPIcs.ITCS.2023.43`) together with the
self-contained 3D-cube depth-`4` construction of Dobrokhotova-Maikova, Kozachinskiy, and
Podolskii (*APPROX/RANDOM '24*, `https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2024.50`, Lemma 15):

1. **Self-Contained `DKP '24 Lemma 15` 3D-Cube Depth-`4` Upper Bound (`Section 1`):**
   - On `t^3` wires indexed as `(x, y, z) ∈ [0, t)^3`, Layer 0 sorts each `x`-slab (`t^2` wires),
     Layer 1 sorts each `z`-plane (`t^2` wires), Layer 2 sorts paired slabs `{2q, 2q + 1}` (`≤ 2t^2`),
     and Layer 3 sorts shifted paired slabs `{2q + 1, 2q + 2}` (`≤ 2t^2`).
   - Restricting from `⌈n^{1/3}⌉^3` to `n` wires proves `dkp24_lemma15_depth4_upper_bound`:
     `arity ≤ min n (2 * ⌈n^{1/3}⌉^2) ≤ 8 * n^{2/3}` for all `n ≥ 1`, plus an explicit `decide`
     witness (`cubeDepth3Trunc_27_not_sorting`) that dropping Layer 3 fails on `n = 27`.
2. **Comparator Merging `[t, 3t)` & Layer-`0` Reversed Wire Stacks (`Section 2`):**
   - `mergeBlocksByWeight` merges consecutive comparators of size `< t` into `m` left stacks of
     sizes in `[t, 3t)` whenever `1 ≤ t ≤ n`, keeping `L₀.eval (xOfPos pos) = xOfPos pos`.
3. **Second Cubes Hoeffding Substack Lemma & Deterministic Greedy Removal (`Section 3`):**
   - Instantiates `BassilySmithShuffleSeparationCore.hoeffding_prodSeq_le` over independent uniform
     substack offsets (`substackProdDist`) with the explicit `[DKP23-E3]` `r ≥ 5600` (`exp(28) > 2n`)
     union bound (alongside `naive_threshold_8e6_union_bound_fails` for `n = 8 * 10^6`), obtaining
     substacks with `< m / 10` hits per label (`dkp23_lemma12_hoeffding_substacks`).
   - Runs deterministic greedy removal (`SecondCubesState`) preserving `≥ 2` accessible colors
     after at most `t` initial steps for `Ω(n^{2/3})` consecutive steps.
4. **Depth-`4` Lower Bound Reduction & Tight `Θ(n^{2/3})` Theorem (`Section 4`):**
   - Bridges `SecondCubes` to any `N = [L₀, L₁, L₂, L₃]` via `accessCells N 3` and
     `dkp23_lemma6_growing_branch`, establishing `dkp23_theorem11_depth4_tight`.
-/

set_option autoImplicit false

namespace PNP.DKP23Depth4CubeUpperAndSecondCubesCore

open scoped BigOperators
open PNP.DKP23KComparatorNetAndAccessCore
open PNP.IK10MomentMethodChernoffCore
open PNP.BassilySmithShuffleSeparationCore

/-! ## Section 1: Integer Cube Roots and Self-Contained `DKP '24 Lemma 15` 3D-Cube Upper Bound -/

section CubeRootsAndDepth4Upper

-- Largest `k ≤ m` such that `k ^ 3 ≤ n`.
private def cubeFloorAux (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => if (m + 1) ^ 3 ≤ n then m + 1 else cubeFloorAux n m

private theorem cubeFloorAux_cube_le (n m : ℕ) : (cubeFloorAux n m) ^ 3 ≤ n := by
  induction m with
  | zero => simp [cubeFloorAux]
  | succ m ih =>
    unfold cubeFloorAux
    split_ifs with h
    · exact h
    · exact ih

private theorem cubeFloorAux_le_self (n m : ℕ) : cubeFloorAux n m ≤ m := by
  induction m with
  | zero => simp [cubeFloorAux]
  | succ m ih =>
    unfold cubeFloorAux
    split_ifs
    · exact le_rfl
    · exact Nat.le_succ_of_le ih

private theorem le_cubeFloorAux_of_cube_le (n m k : ℕ) (hkm : k ≤ m) (hk : k ^ 3 ≤ n) :
    k ≤ cubeFloorAux n m := by
  induction m with
  | zero => simp [cubeFloorAux]; omega
  | succ m ih =>
    unfold cubeFloorAux
    split_ifs with h
    · exact hkm
    · have hk_lt : k ≤ m := by
        rcases eq_or_lt_of_le hkm with rfl | hlt
        · exact absurd hk h
        · exact Nat.lt_succ_iff.mp hlt
      exact ih hk_lt

/-- Integer floor cube root `⌊n^{1/3}⌋` (`intCubeRootFloor n ^ 3 ≤ n < (intCubeRootFloor n + 1) ^ 3`). -/
def intCubeRootFloor (n : ℕ) : ℕ := cubeFloorAux n n

/-- `(intCubeRootFloor n) ^ 3 ≤ n`. -/
theorem intCubeRootFloor_cube_le (n : ℕ) : (intCubeRootFloor n) ^ 3 ≤ n :=
  cubeFloorAux_cube_le n n

/-- `n < (intCubeRootFloor n + 1) ^ 3`. -/
theorem lt_succ_intCubeRootFloor_cube (n : ℕ) : n < (intCubeRootFloor n + 1) ^ 3 := by
  by_contra h
  have hle : (intCubeRootFloor n + 1) ^ 3 ≤ n := Nat.le_of_not_lt h
  have hr_le_n : intCubeRootFloor n + 1 ≤ n := by
    rcases Nat.eq_zero_or_pos (intCubeRootFloor n) with hr0 | hrpos
    · rw [hr0] at hle ⊢; exact hle
    · have h1 : intCubeRootFloor n + 1 ≤ (intCubeRootFloor n + 1) ^ 3 :=
        Nat.le_self_pow (by decide : 3 ≠ 0) _
      exact le_trans h1 hle
  have hbad := le_cubeFloorAux_of_cube_le n n (intCubeRootFloor n + 1) hr_le_n hle
  change intCubeRootFloor n + 1 ≤ intCubeRootFloor n at hbad
  omega

/-- If `r ^ 3 ≤ n`, then `r ≤ intCubeRootFloor n`. -/
theorem le_intCubeRootFloor {n r : ℕ} (hr : r ^ 3 ≤ n) : r ≤ intCubeRootFloor n := by
  have hrn : r ≤ n := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · exact Nat.zero_le _
    · have : r ≤ r ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) _
      exact le_trans this hr
  exact le_cubeFloorAux_of_cube_le n n r hrn hr

/-- Integer ceiling cube root `⌈n^{1/3}⌉`. -/
def intCubeRootCeil (n : ℕ) : ℕ :=
  let r := intCubeRootFloor n
  if r ^ 3 = n then r else r + 1

/-- `n ≤ (intCubeRootCeil n) ^ 3`. -/
theorem le_intCubeRootCeil_cube (n : ℕ) : n ≤ (intCubeRootCeil n) ^ 3 := by
  unfold intCubeRootCeil
  dsimp only
  split_ifs with h
  · exact le_of_eq h.symm
  · exact le_of_lt (lt_succ_intCubeRootFloor_cube n)

/-- For `n ≥ 1`, `1 ≤ intCubeRootCeil n` and `(intCubeRootCeil n - 1) ^ 3 < n`. -/
theorem pred_intCubeRootCeil_cube_lt {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ intCubeRootCeil n ∧ (intCubeRootCeil n - 1) ^ 3 < n := by
  unfold intCubeRootCeil
  dsimp only
  have h1 : 1 ≤ intCubeRootFloor n := le_intCubeRootFloor (by simpa using hn)
  split_ifs with h
  · refine ⟨h1, ?_⟩
    have hlt_cubed : (intCubeRootFloor n - 1) ^ 3 < (intCubeRootFloor n) ^ 3 :=
      Nat.pow_lt_pow_left (by omega) (by norm_num)
    simpa [h] using hlt_cubed
  · refine ⟨by omega, ?_⟩
    rw [Nat.add_sub_cancel]
    exact lt_of_le_of_ne (intCubeRootFloor_cube_le n) h

/-- Real bound `⌈n^{1/3}⌉ ≤ 2 * n^{1/3}` for all `n ≥ 1`. -/
theorem intCubeRootCeil_le_two_rpow {n : ℕ} (hn : 1 ≤ n) :
    (intCubeRootCeil n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
  have ⟨ht1, hpred⟩ := pred_intCubeRootCeil_cube_lt hn
  set t := intCubeRootCeil n
  by_cases ht_eq : t = 1
  · rw [ht_eq, Nat.cast_one]
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hrpow : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.one_le_rpow h1n (by norm_num)
    linarith
  · have ht2 : 2 ≤ t := by omega
    have hlt_r : ((t - 1 : ℕ) : ℝ) ^ 3 < (n : ℝ) := by exact_mod_cast hpred
    have hnn_pred : (0 : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hrpow_le : (((t - 1 : ℕ) : ℝ) ^ 3) ^ ((1 : ℝ) / 3) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) hlt_r.le (by norm_num)
    have hrpow_eq : (((t - 1 : ℕ) : ℝ) ^ 3) ^ ((1 : ℝ) / 3) = ((t - 1 : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast ((t - 1 : ℕ) : ℝ) 3, ← Real.rpow_mul hnn_pred]
      norm_num
    rw [hrpow_eq] at hrpow_le
    have ht_le_two_pred : (t : ℝ) ≤ 2 * ((t - 1 : ℕ) : ℝ) := by
      have : t ≤ 2 * (t - 1) := by omega
      exact_mod_cast this
    linarith

/-- Layer 0 of `DKP '24 Lemma 15` on `t ^ 3` wires: sorts each `x`-slab (`block i = i / t^2`). -/
def cubeL0 (t : ℕ) : KCompLayer (t * t * t) where
  block i := i.val / (t * t)

/-- Layer 1 of `DKP '24 Lemma 15` on `t ^ 3` wires: sorts each `z`-plane (`block i = i % t`). -/
def cubeL1 (t : ℕ) : KCompLayer (t * t * t) where
  block i := i.val % t

/-- Layer 2 of `DKP '24 Lemma 15` on `t ^ 3` wires: sorts even-paired `x`-slabs `{2q, 2q + 1}`. -/
def cubeL2 (t : ℕ) : KCompLayer (t * t * t) where
  block i := (i.val / (t * t)) / 2

/-- Layer 3 of `DKP '24 Lemma 15` on `t ^ 3` wires: sorts odd-paired `x`-slabs `{2q + 1, 2q + 2}`. -/
def cubeL3 (t : ℕ) : KCompLayer (t * t * t) where
  block i := (i.val / (t * t) + 1) / 2

/-- Self-contained depth-`4` `DKP '24 Lemma 15` 3D-cube sorting network on `t^3` wires. -/
def cubeDepth4Net (t : ℕ) : KCompNet (t * t * t) :=
  [cubeL0 t, cubeL1 t, cubeL2 t, cubeL3 t]

private theorem cubeL0_blockSize_le {t : ℕ} (ht : 1 ≤ t) (b : ℕ) :
    (cubeL0 t).blockSize b ≤ t * t := by
  have ht2 : 0 < t * t := by positivity
  rw [KCompLayer.blockSize]
  calc
    ((cubeL0 t).blockWires b).card
        ≤ Fintype.card (Fin (t * t)) :=
          Finset.card_le_card_of_injOn
            (fun i => ⟨i.val % (t * t), Nat.mod_lt i.val ht2⟩)
            (fun _ _ => by simp)
            (fun i₁ hi₁ i₂ hi₂ heq => by
              simp only [Finset.mem_coe, KCompLayer.mem_blockWires, cubeL0] at hi₁ hi₂
              have hv := congrArg Fin.val heq
              dsimp only at hv
              apply Fin.ext
              have h1 := Nat.div_add_mod i₁.val (t * t)
              have h2 := Nat.div_add_mod i₂.val (t * t)
              rw [hi₁, hv, ← hi₂, h2] at h1
              exact h1.symm)
    _ = t * t := Fintype.card_fin _

private theorem cubeL1_blockSize_le {t : ℕ} (ht : 1 ≤ t) (b : ℕ) :
    (cubeL1 t).blockSize b ≤ t * t := by
  have ht_pos : 0 < t := ht
  rw [KCompLayer.blockSize]
  calc
    ((cubeL1 t).blockWires b).card
        ≤ Fintype.card (Fin (t * t)) :=
          Finset.card_le_card_of_injOn
            (fun i => ⟨i.val / t, Nat.div_lt_of_lt_mul (by
              have hi := i.isLt
              nlinarith)⟩)
            (fun _ _ => by simp)
            (fun i₁ hi₁ i₂ hi₂ heq => by
              simp only [Finset.mem_coe, KCompLayer.mem_blockWires, cubeL1] at hi₁ hi₂
              have hv := congrArg Fin.val heq
              dsimp only at hv
              apply Fin.ext
              have h1 := Nat.div_add_mod i₁.val t
              have h2 := Nat.div_add_mod i₂.val t
              rw [hv, hi₁, ← hi₂, h2] at h1
              exact h1.symm)
    _ = t * t := Fintype.card_fin _

private theorem cubeL2_blockSize_le {t : ℕ} (ht : 1 ≤ t) (b : ℕ) :
    (cubeL2 t).blockSize b ≤ 2 * (t * t) := by
  have ht2 : 0 < t * t := by positivity
  rw [KCompLayer.blockSize]
  calc
    ((cubeL2 t).blockWires b).card
        ≤ Fintype.card (Fin (2 * (t * t))) :=
          Finset.card_le_card_of_injOn
            (fun i => ⟨(i.val / (t * t) % 2) * (t * t) + i.val % (t * t), by
              have hm1 : i.val / (t * t) % 2 ≤ 1 := by omega
              have hm2 : i.val % (t * t) < t * t := Nat.mod_lt _ ht2
              nlinarith⟩)
            (fun _ _ => by simp)
            (fun i₁ hi₁ i₂ hi₂ heq => by
              simp only [Finset.mem_coe, KCompLayer.mem_blockWires, cubeL2] at hi₁ hi₂
              have hv := congrArg Fin.val heq
              dsimp only at hv
              have hm1 : i₁.val % (t * t) < t * t := Nat.mod_lt _ ht2
              have hm2 : i₂.val % (t * t) < t * t := Nat.mod_lt _ ht2
              have hq : i₁.val / (t * t) % 2 = i₂.val / (t * t) % 2 ∧
                  i₁.val % (t * t) = i₂.val % (t * t) := by
                have hdiv : ((i₁.val / (t * t) % 2) * (t * t) + i₁.val % (t * t)) / (t * t) =
                    i₁.val / (t * t) % 2 := by
                  rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht2, Nat.div_eq_of_lt hm1, zero_add]
                have hdiv2 : ((i₂.val / (t * t) % 2) * (t * t) + i₂.val % (t * t)) / (t * t) =
                    i₂.val / (t * t) % 2 := by
                  rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht2, Nat.div_eq_of_lt hm2, zero_add]
                have hq' : i₁.val / (t * t) % 2 = i₂.val / (t * t) % 2 := by
                  rw [← hdiv, ← hdiv2, hv]
                refine ⟨hq', ?_⟩
                rw [hq'] at hv
                omega
              apply Fin.ext
              have hx1 : i₁.val / (t * t) = 2 * ((i₁.val / (t * t)) / 2) + i₁.val / (t * t) % 2 :=
                (Nat.div_add_mod _ 2).symm
              have hx2 : i₂.val / (t * t) = 2 * ((i₂.val / (t * t)) / 2) + i₂.val / (t * t) % 2 :=
                (Nat.div_add_mod _ 2).symm
              have hx_eq : i₁.val / (t * t) = i₂.val / (t * t) := by
                rw [hx1, hx2, hi₁, hi₂, hq.1]
              have hd1 := Nat.div_add_mod i₁.val (t * t)
              have hd2 := Nat.div_add_mod i₂.val (t * t)
              rw [hx_eq, hq.2, hd2] at hd1
              exact hd1.symm)
    _ = 2 * (t * t) := Fintype.card_fin _

private theorem cubeL3_blockSize_le {t : ℕ} (ht : 1 ≤ t) (b : ℕ) :
    (cubeL3 t).blockSize b ≤ 2 * (t * t) := by
  have ht2 : 0 < t * t := by positivity
  rw [KCompLayer.blockSize]
  calc
    ((cubeL3 t).blockWires b).card
        ≤ Fintype.card (Fin (2 * (t * t))) :=
          Finset.card_le_card_of_injOn
            (fun i => ⟨((i.val / (t * t) + 1) % 2) * (t * t) + i.val % (t * t), by
              have hm1 : (i.val / (t * t) + 1) % 2 ≤ 1 := by omega
              have hm2 : i.val % (t * t) < t * t := Nat.mod_lt _ ht2
              nlinarith⟩)
            (fun _ _ => by simp)
            (fun i₁ hi₁ i₂ hi₂ heq => by
              simp only [Finset.mem_coe, KCompLayer.mem_blockWires, cubeL3] at hi₁ hi₂
              have hv := congrArg Fin.val heq
              dsimp only at hv
              have hm1 : i₁.val % (t * t) < t * t := Nat.mod_lt _ ht2
              have hm2 : i₂.val % (t * t) < t * t := Nat.mod_lt _ ht2
              have hq : (i₁.val / (t * t) + 1) % 2 = (i₂.val / (t * t) + 1) % 2 ∧
                  i₁.val % (t * t) = i₂.val % (t * t) := by
                have hdiv :
                    (((i₁.val / (t * t) + 1) % 2) * (t * t) + i₁.val % (t * t)) / (t * t) =
                    (i₁.val / (t * t) + 1) % 2 := by
                  rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht2, Nat.div_eq_of_lt hm1, zero_add]
                have hdiv2 :
                    (((i₂.val / (t * t) + 1) % 2) * (t * t) + i₂.val % (t * t)) / (t * t) =
                    (i₂.val / (t * t) + 1) % 2 := by
                  rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht2, Nat.div_eq_of_lt hm2, zero_add]
                have hq' : (i₁.val / (t * t) + 1) % 2 = (i₂.val / (t * t) + 1) % 2 := by
                  rw [← hdiv, ← hdiv2, hv]
                refine ⟨hq', ?_⟩
                rw [hq'] at hv
                omega
              apply Fin.ext
              have hx1 : i₁.val / (t * t) + 1 =
                  2 * ((i₁.val / (t * t) + 1) / 2) + (i₁.val / (t * t) + 1) % 2 :=
                (Nat.div_add_mod _ 2).symm
              have hx2 : i₂.val / (t * t) + 1 =
                  2 * ((i₂.val / (t * t) + 1) / 2) + (i₂.val / (t * t) + 1) % 2 :=
                (Nat.div_add_mod _ 2).symm
              have hx_eq : i₁.val / (t * t) = i₂.val / (t * t) := by
                have : i₁.val / (t * t) + 1 = i₂.val / (t * t) + 1 := by
                  rw [hx1, hx2, hi₁, hi₂, hq.1]
                omega
              have hd1 := Nat.div_add_mod i₁.val (t * t)
              have hd2 := Nat.div_add_mod i₂.val (t * t)
              rw [hx_eq, hq.2, hd2] at hd1
              exact hd1.symm)
    _ = 2 * (t * t) := Fintype.card_fin _

/-- Arity upper bound for `cubeDepth4Net t`: every comparator has size at most `2 * t ^ 2`. -/
theorem cubeDepth4Net_arity_le {t : ℕ} (ht : 1 ≤ t) :
    (cubeDepth4Net t).arity ≤ 2 * t ^ 2 := by
  have h2t : 2 * (t * t) = 2 * t ^ 2 := by ring
  rw [← h2t]
  refine KCompNet.arity_le_of_layers (le_trans (Nat.min_le_right _ _) (by nlinarith)) fun L hL => ?_
  simp only [cubeDepth4Net, List.mem_cons, List.not_mem_nil, or_false] at hL
  rw [KCompLayer.arity_le_iff]
  rcases hL with rfl | rfl | rfl | rfl
  · exact fun b => le_trans (cubeL0_blockSize_le ht b) (by omega)
  · exact fun b => le_trans (cubeL1_blockSize_le ht b) (by omega)
  · exact fun b => cubeL2_blockSize_le ht b
  · exact fun b => cubeL3_blockSize_le ht b

private theorem cubeL0_rankInBlock {t : ℕ} (ht : 1 ≤ t) (i : Fin (t * t * t)) :
    (cubeL0 t).rankInBlock i = i.val % (t * t) := by
  rw [KCompLayer.rankInBlock_eq_card]
  have ht2 : 0 < t * t := by positivity
  set b := i.val / (t * t)
  set r := i.val % (t * t)
  have hr_lt : r < t * t := Nat.mod_lt _ ht2
  have hi_eq : b * (t * t) + r = i.val := by
    have := Nat.div_add_mod i.val (t * t)
    dsimp only [b, r]; linarith
  have hbij : ((cubeL0 t).blockWires ((cubeL0 t).block i) |>.filter (fun j => j < i)).card =
      (Finset.univ : Finset (Fin r)).card := by
    refine Finset.card_bij
      (fun j hj => by
        have hmem := Finset.mem_filter.mp hj
        have hbj : j.val / (t * t) = b := (KCompLayer.mem_blockWires _ _ _).mp hmem.1
        have hj_eq : b * (t * t) + j.val % (t * t) = j.val := by
          have := Nat.div_add_mod j.val (t * t); rw [hbj] at this; linarith
        have hj_lt : j.val < i.val := hmem.2
        exact ⟨j.val % (t * t), by omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ heq => by
        have h1 := (KCompLayer.mem_blockWires _ _ _).mp (Finset.mem_filter.mp hj₁).1
        have h2 := (KCompLayer.mem_blockWires _ _ _).mp (Finset.mem_filter.mp hj₂).1
        have hv := congrArg Fin.val heq
        dsimp only [cubeL0] at h1 h2 hv
        apply Fin.ext
        have hd1 := Nat.div_add_mod j₁.val (t * t)
        have hd2 := Nat.div_add_mod j₂.val (t * t)
        rw [h1, ← h2, hv, hd2] at hd1
        exact hd1.symm)
      (fun k _ => by
        have hk_lt : k.val < t * t := lt_trans k.isLt hr_lt
        have hidx_lt : b * (t * t) + k.val < t * t * t := by omega
        let j : Fin (t * t * t) := ⟨b * (t * t) + k.val, hidx_lt⟩
        have hbj : (cubeL0 t).block j = b := by
          change (b * (t * t) + k.val) / (t * t) = b
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht2, Nat.div_eq_of_lt hk_lt, zero_add]
        refine ⟨j, Finset.mem_filter.mpr ⟨(KCompLayer.mem_blockWires _ _ _).mpr hbj, ?_⟩, ?_⟩
        · change b * (t * t) + k.val < i.val; omega
        · ext
          change (b * (t * t) + k.val) % (t * t) = k.val
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk_lt])
  exact hbij.trans (by simp)

private theorem cubeL1_rankInBlock {t : ℕ} (ht : 1 ≤ t) (i : Fin (t * t * t)) :
    (cubeL1 t).rankInBlock i = i.val / t := by
  rw [KCompLayer.rankInBlock_eq_card]
  have ht_pos : 0 < t := ht
  set z := i.val % t
  set q := i.val / t
  have hbij : ((cubeL1 t).blockWires ((cubeL1 t).block i) |>.filter (fun j => j < i)).card =
      (Finset.univ : Finset (Fin q)).card := by
    refine Finset.card_bij
      (fun j hj => by
        have hmem := Finset.mem_filter.mp hj
        have hbj : j.val % t = z := (KCompLayer.mem_blockWires _ _ _).mp hmem.1
        have hj_eq : (j.val / t) * t + z = j.val := by
          have := Nat.div_add_mod j.val t; rw [hbj] at this; linarith
        have hi_eq : q * t + z = i.val := by
          have := Nat.div_add_mod i.val t; dsimp only [q, z]; linarith
        have hj_lt : j.val < i.val := hmem.2
        have hdiv_lt : j.val / t < q := by nlinarith
        exact ⟨j.val / t, hdiv_lt⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ heq => by
        have h1 := (KCompLayer.mem_blockWires _ _ _).mp (Finset.mem_filter.mp hj₁).1
        have h2 := (KCompLayer.mem_blockWires _ _ _).mp (Finset.mem_filter.mp hj₂).1
        have hv := congrArg Fin.val heq
        dsimp only [cubeL1] at h1 h2 hv
        apply Fin.ext
        have hd1 := Nat.div_add_mod j₁.val t
        have hd2 := Nat.div_add_mod j₂.val t
        rw [hv, h1, ← h2, hd2] at hd1
        exact hd1.symm)
      (fun k _ => by
        have hmul : t * (t * t) = t * t * t := by ring
        have hq_lt : q * t + z < t * t * t := by
          have := Nat.div_add_mod i.val t
          have hi := i.isLt
          dsimp only [q, z]; linarith
        have hk_lt : k.val < q := k.isLt
        have hz_lt : z < t := Nat.mod_lt _ ht_pos
        have hidx_lt : k.val * t + z < t * t * t := by
          have hk1 : k.val + 1 ≤ q := hk_lt
          have hkt : (k.val + 1) * t ≤ q * t := Nat.mul_le_mul_right t hk1
          have hmul : (k.val + 1) * t = k.val * t + t := by ring
          omega
        let j : Fin (t * t * t) := ⟨k.val * t + z, hidx_lt⟩
        have hbj : (cubeL1 t).block j = z := by
          change (k.val * t + z) % t = z
          rw [Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hz_lt]
        refine ⟨j, Finset.mem_filter.mpr ⟨(KCompLayer.mem_blockWires _ _ _).mpr hbj, ?_⟩, ?_⟩
        · change k.val * t + z < i.val
          have hi_eq : q * t + z = i.val := by
            have := Nat.div_add_mod i.val t; dsimp only [q, z]; linarith
          nlinarith
        · ext
          change (k.val * t + z) / t = k.val
          rw [Nat.mul_comm, Nat.mul_add_div ht_pos, Nat.div_eq_of_lt hz_lt, add_zero])
  exact hbij.trans (by simp)

-- Helper: if `L : KCompLayer (t*t*t)` isolates `< x₀` into blocks `< b*`, `{x₀, x₀ + 1}` into `b*`,
-- and `x₀ + 2 ≤` into blocks `> b*`, and `w` is `false` on `< x₀` and `true` on `≥ x₀ + 2`, then
-- `L.eval w` is globally `Monotone`.
private theorem layer_sorts_adjacent_slabs {t : ℕ} (L : KCompLayer (t * t * t))
    (x₀ bStar : ℕ) (w : Fin (t * t * t) → Bool)
    (hw_lo : ∀ i : Fin (t * t * t), i.val / (t * t) < x₀ → w i = false)
    (hw_hi : ∀ i : Fin (t * t * t), x₀ + 2 ≤ i.val / (t * t) → w i = true)
    (hb_lo : ∀ i : Fin (t * t * t), i.val / (t * t) < x₀ → L.block i < bStar)
    (hb_mid0 : ∀ i : Fin (t * t * t), i.val / (t * t) = x₀ → L.block i = bStar)
    (hb_mid1 : ∀ i : Fin (t * t * t), i.val / (t * t) = x₀ + 1 → L.block i = bStar)
    (hb_hi : ∀ i : Fin (t * t * t), x₀ + 2 ≤ i.val / (t * t) → bStar < L.block i) :
    Monotone (L.eval w) := by
  have heval_lo : ∀ i : Fin (t * t * t), i.val / (t * t) < x₀ → L.eval w i = false := by
    intro i hi
    rw [KCompLayer.eval_bool_eq_decide, decide_eq_false_iff_not]
    have hsub : (L.blockWires (L.block i)).filter (fun j => w j = false) =
        L.blockWires (L.block i) := by
      ext j
      simp only [Finset.mem_filter, KCompLayer.mem_blockWires, and_iff_left_iff_imp]
      intro hbj
      apply hw_lo j
      by_contra hge
      have hge' : x₀ ≤ j.val / (t * t) := Nat.le_of_not_lt hge
      have hblk_i := hb_lo i hi
      rcases eq_or_lt_of_le hge' with h0 | hgt
      · have hm0 := hb_mid0 j h0.symm; rw [hbj] at hm0; omega
      · have hge1 : x₀ + 1 = j.val / (t * t) ∨ x₀ + 2 ≤ j.val / (t * t) := by omega
        rcases hge1 with h1 | h2
        · have hm1 := hb_mid1 j h1.symm; rw [hbj] at hm1; omega
        · have hhi := hb_hi j h2; rw [hbj] at hhi; omega
    rw [hsub]
    change ¬ L.blockSize (L.block i) ≤ L.rankInBlock i
    exact not_le.mpr (L.rankInBlock_lt_blockSize i)
  have heval_hi : ∀ i : Fin (t * t * t), x₀ + 2 ≤ i.val / (t * t) → L.eval w i = true := by
    intro i hi
    rw [KCompLayer.eval_bool_eq_decide, decide_eq_true_eq]
    have hzero : (L.blockWires (L.block i)).filter (fun j => w j = false) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j hj
      rw [KCompLayer.mem_blockWires] at hj
      have hj_true : w j = true := by
        apply hw_hi j
        by_contra hlt
        have hlt' : j.val / (t * t) < x₀ + 2 := Nat.lt_of_not_le hlt
        have hbi := hb_hi i hi
        have hcase : j.val / (t * t) < x₀ ∨ j.val / (t * t) = x₀ ∨ j.val / (t * t) = x₀ + 1 := by
          omega
        rcases hcase with h0 | h1 | h2
        · have := hb_lo j h0; rw [hj] at this; omega
        · have := hb_mid0 j h1; rw [hj] at this; omega
        · have := hb_mid1 j h2; rw [hj] at this; omega
      simp [hj_true]
    rw [hzero, Finset.card_empty]
    exact Nat.zero_le _
  intro i j hij
  have hdiv_le : i.val / (t * t) ≤ j.val / (t * t) := Nat.div_le_div_right hij
  by_cases hi_lo : i.val / (t * t) < x₀
  · rw [heval_lo i hi_lo]; exact Bool.false_le _
  · by_cases hj_hi : x₀ + 2 ≤ j.val / (t * t)
    · rw [heval_hi j hj_hi]; exact Bool.le_true _
    · have hi_mid : i.val / (t * t) = x₀ ∨ i.val / (t * t) = x₀ + 1 := by omega
      have hj_mid : j.val / (t * t) = x₀ ∨ j.val / (t * t) = x₀ + 1 := by omega
      have hbi : L.block i = bStar := by
        rcases hi_mid with h | h <;> [exact hb_mid0 i h; exact hb_mid1 i h]
      have hbj : L.block j = bStar := by
        rcases hj_mid with h | h <;> [exact hb_mid0 j h; exact hb_mid1 j h]
      exact KCompLayer.eval_monotone_in_block L w (hbi.trans hbj.symm) hij

/-- The 3D-cube depth-`4` network `cubeDepth4Net t` sorts all `t^3` inputs (`DKP '24 Lemma 15`). -/
theorem cubeDepth4Net_sorts {t : ℕ} (ht : 1 ≤ t) : IsKSortingNet (cubeDepth4Net t) := by
  rw [k_zero_one_principle]
  intro v
  have ht2_pos : 0 < t * t := by positivity
  let v1 := (cubeL0 t).eval v
  let v2 := (cubeL1 t).eval v1
  let v3 := (cubeL2 t).eval v2
  let v4 := (cubeL3 t).eval v3
  have heval_eq : (cubeDepth4Net t).eval v = v4 := by
    simp [cubeDepth4Net, KCompNet.eval, v1, v2, v3, v4]
  rw [heval_eq]
  let zeros0 : ℕ → ℕ := fun x =>
    ((cubeL0 t).blockWires x).filter (fun j => v j = false) |>.card
  have hv1_eq : ∀ i : Fin (t * t * t),
      v1 i = decide (zeros0 (i.val / (t * t)) ≤ i.val % (t * t)) := fun i => by
    dsimp only [v1]
    rw [KCompLayer.eval_bool_eq_decide, cubeL0_rankInBlock ht i]
    rfl
  let idx : Fin t → Fin t → Fin t → Fin (t * t * t) := fun x y z =>
    ⟨x.val * (t * t) + y.val * t + z.val, by
      have hx := x.isLt; have hy := y.isLt; have hz := z.isLt; nlinarith⟩
  let slabQuot : ℕ → ℕ := fun x => zeros0 x / t
  let slabRem : ℕ → ℕ := fun x => zeros0 x % t
  let Q : ℕ := ∑ x : Fin t, slabQuot x.val
  have hidx_div_mod : ∀ x y z : Fin t,
      (idx x y z).val / (t * t) = x.val ∧
      (idx x y z).val % (t * t) = y.val * t + z.val ∧
      (idx x y z).val % t = z.val := fun x y z => by
    have hyz : y.val * t + z.val < t * t := by
      have hy := y.isLt; have hz := z.isLt; nlinarith
    refine ⟨?_, ?_, ?_⟩
    · change (x.val * (t * t) + y.val * t + z.val) / (t * t) = x.val
      rw [Nat.add_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ ht2_pos,
        Nat.div_eq_of_lt hyz, zero_add]
    · change (x.val * (t * t) + y.val * t + z.val) % (t * t) = y.val * t + z.val
      rw [Nat.add_assoc, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hyz]
    · change (x.val * (t * t) + y.val * t + z.val) % t = z.val
      have hadd : (x.val * t + y.val) * t + z.val = x.val * (t * t) + y.val * t + z.val := by ring
      rw [← hadd, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt z.isLt]
  have hz1_slab : ∀ z x : Fin t,
      ((Finset.univ : Finset (Fin t)).filter (fun y => v1 (idx x y z) = false)).card =
        slabQuot x.val + (if z.val < slabRem x.val then 1 else 0) := by
    intro z x
    have hq_le : slabQuot x.val ≤ t := by
      have hz_le : zeros0 x.val ≤ t * t :=
        le_trans (Finset.card_filter_le _ _) (cubeL0_blockSize_le ht x.val)
      dsimp only [slabQuot]
      exact Nat.div_le_of_le_mul (by nlinarith)
    have hda : slabQuot x.val * t + slabRem x.val = zeros0 x.val := by
      have := Nat.div_add_mod (zeros0 x.val) t
      dsimp only [slabQuot, slabRem]; linarith
    have heq_f : ((Finset.univ : Finset (Fin t)).filter (fun y => v1 (idx x y z) = false)).card =
        (Finset.range (if z.val < slabRem x.val then slabQuot x.val + 1 else slabQuot x.val)).card := by
      refine Finset.card_bij (fun y _ => y.val) (fun y hy => ?_) (fun _ _ _ _ h => Fin.ext h)
        (fun y hy => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        rw [hv1_eq, (hidx_div_mod x y z).1, (hidx_div_mod x y z).2.1,
          decide_eq_false_iff_not, not_le] at hy
        rw [Finset.mem_range]
        split_ifs with hzr
        · by_contra hge
          have hge' : slabQuot x.val + 1 ≤ y.val := Nat.le_of_not_lt hge
          have hbad : zeros0 x.val < (slabQuot x.val + 1) * t := by
            have := Nat.mod_lt (zeros0 x.val) ht
            dsimp only [slabQuot, slabRem] at hda ⊢; nlinarith
          have : zeros0 x.val < y.val * t + z.val := by nlinarith
          omega
        · by_contra hge
          have hge' : slabQuot x.val ≤ y.val := Nat.le_of_not_lt hge
          have : slabRem x.val ≤ z.val := Nat.le_of_not_lt hzr
          have : zeros0 x.val ≤ y.val * t + z.val := by nlinarith
          omega
      · rw [Finset.mem_range] at hy
        have hy_t : y < t := by
          split_ifs at hy with hzr
          · by_contra hge
            have hge' : t ≤ y := Nat.le_of_not_lt hge
            have hz_le : zeros0 x.val ≤ t * t :=
              le_trans (Finset.card_filter_le _ _) (cubeL0_blockSize_le ht x.val)
            have hlt_q : slabQuot x.val < t := by
              have hqt : slabQuot x.val * t < t * t := by omega
              exact Nat.lt_of_mul_lt_mul_right hqt
            omega
          · exact lt_of_lt_of_le hy hq_le
        refine ⟨⟨y, hy_t⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        rw [hv1_eq, (hidx_div_mod x ⟨y, hy_t⟩ z).1, (hidx_div_mod x ⟨y, hy_t⟩ z).2.1,
          decide_eq_false_iff_not, not_le]
        change y * t + z.val < zeros0 x.val
        split_ifs at hy with hzr
        · have hy' : y ≤ slabQuot x.val := by omega
          have hmul : y * t ≤ slabQuot x.val * t := Nat.mul_le_mul_right t hy'
          omega
        · have hy1 : y + 1 ≤ slabQuot x.val := hy
          have hmul : (y + 1) * t ≤ slabQuot x.val * t := Nat.mul_le_mul_right t hy1
          have hyt : y * t + z.val < (y + 1) * t := by nlinarith [z.isLt]
          omega
    rw [heq_f, Finset.card_range]
    split_ifs <;> omega
  let zeros1 : ℕ → ℕ := fun z =>
    ((cubeL1 t).blockWires z).filter (fun j => v1 j = false) |>.card
  have hzeros1_eq : ∀ z : Fin t,
      zeros1 z.val = ∑ x : Fin t, (slabQuot x.val + if z.val < slabRem x.val then 1 else 0) := by
    intro z
    dsimp only [zeros1]
    let S := (Finset.univ : Finset (Fin t)).sigma (fun x =>
      (Finset.univ : Finset (Fin t)).filter (fun y => v1 (idx x y z) = false))
    have hbij : ((cubeL1 t).blockWires z.val |>.filter (fun j => v1 j = false)).card = S.card := by
      refine Finset.card_bij
        (fun j _ => ⟨⟨j.val / (t * t), Nat.div_lt_of_lt_mul (by have := j.isLt; nlinarith)⟩,
          ⟨(j.val / t) % t, Nat.mod_lt _ ht⟩⟩)
        (fun j hj => by
          have hj_m := Finset.mem_filter.mp hj
          have hbz : j.val % t = z.val := (KCompLayer.mem_blockWires _ _ _).mp hj_m.1
          have hrec : (j.val / (t * t)) * (t * t) + ((j.val / t) % t) * t + z.val = j.val := by
            have hd1 : (j.val / t) / t = j.val / (t * t) := Nat.div_div_eq_div_mul j.val t t
            have h1 := Nat.div_add_mod (j.val / t) t
            have h2 := Nat.div_add_mod j.val t
            rw [hd1] at h1; rw [hbz] at h2; nlinarith
          simp only [S, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
          convert hj_m.2 using 2
          exact Fin.ext hrec)
        (fun j₁ hj₁ j₂ hj₂ heq => by
          have h1 : j₁.val % t = z.val := (KCompLayer.mem_blockWires _ _ _).mp (Finset.mem_filter.mp hj₁).1
          have h2 : j₂.val % t = z.val := (KCompLayer.mem_blockWires _ _ _).mp (Finset.mem_filter.mp hj₂).1
          have hfst : j₁.val / (t * t) = j₂.val / (t * t) := congrArg (fun p => p.1.val) heq
          have hsnd : (j₁.val / t) % t = (j₂.val / t) % t := congrArg (fun p => p.2.val) heq
          apply Fin.ext
          have hd1a : (j₁.val / t) / t = j₁.val / (t * t) := Nat.div_div_eq_div_mul j₁.val t t
          have hd2a : (j₂.val / t) / t = j₂.val / (t * t) := Nat.div_div_eq_div_mul j₂.val t t
          have hq1 := Nat.div_add_mod (j₁.val / t) t
          have hq2 := Nat.div_add_mod (j₂.val / t) t
          have hm1 := Nat.div_add_mod j₁.val t
          have hm2 := Nat.div_add_mod j₂.val t
          rw [hd1a] at hq1; rw [hd2a] at hq2
          rw [h1] at hm1; rw [h2] at hm2
          nlinarith)
        (fun ⟨x, y⟩ hp => by
          simp only [S, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
          refine ⟨idx x y z, Finset.mem_filter.mpr ⟨(KCompLayer.mem_blockWires _ _ _).mpr
            (hidx_div_mod x y z).2.2, hp⟩, ?_⟩
          refine Sigma.ext (Fin.ext (hidx_div_mod x y z).1) (heq_of_eq (Fin.ext ?_))
          change ((x.val * (t * t) + y.val * t + z.val) / t) % t = y.val
          have hadd : (x.val * t + y.val) * t + z.val = x.val * (t * t) + y.val * t + z.val := by ring
          have hdiv : (x.val * (t * t) + y.val * t + z.val) / t = x.val * t + y.val := by
            rw [← hadd, Nat.add_comm, Nat.add_mul_div_right _ _ ht,
              Nat.div_eq_of_lt z.isLt, zero_add]
          rw [hdiv, mul_comm x.val t, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt y.isLt])
    rw [hbij]
    calc
      S.card = ∑ x : Fin t,
          ((Finset.univ : Finset (Fin t)).filter (fun y => v1 (idx x y z) = false)).card := by
            simp only [S, Finset.card_sigma]
      _ = ∑ x : Fin t, (slabQuot x.val + if z.val < slabRem x.val then 1 else 0) :=
        Finset.sum_congr rfl fun x _ => hz1_slab z x
  have hz1_bounds : ∀ z : Fin t, Q ≤ zeros1 z.val ∧ zeros1 z.val ≤ Q + t := by
    intro z
    rw [hzeros1_eq z]
    have hlo : Q ≤ ∑ x : Fin t, (slabQuot x.val + if z.val < slabRem x.val then 1 else 0) :=
      Finset.sum_le_sum fun x _ => Nat.le_add_right _ _
    have hhi : ∑ x : Fin t, (slabQuot x.val + if z.val < slabRem x.val then 1 else 0) ≤
        ∑ x : Fin t, (slabQuot x.val + 1) :=
      Finset.sum_le_sum fun x _ => by split_ifs <;> omega
    have hsum1 : ∑ x : Fin t, (slabQuot x.val + 1) = Q + t := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp [Q]
    exact ⟨hlo, hsum1 ▸ hhi⟩
  let x₀ : ℕ := Q / t
  have hx0_lo : x₀ * t ≤ Q := Nat.div_mul_le_self Q t
  have hx0_hi : Q < (x₀ + 1) * t := by
    have h1 := Nat.div_add_mod Q t
    have h2 := Nat.mod_lt Q ht
    have hmul1 : (x₀ + 1) * t = x₀ * t + t := by ring
    have hq_eq : t * (Q / t) = x₀ * t := Nat.mul_comm t (Q / t)
    omega
  have hv2_lo : ∀ i : Fin (t * t * t), i.val / (t * t) < x₀ → v2 i = false := by
    intro i hi
    dsimp only [v2]
    rw [KCompLayer.eval_bool_eq_decide, cubeL1_rankInBlock ht i, decide_eq_false_iff_not, not_le]
    let z : Fin t := ⟨i.val % t, Nat.mod_lt _ ht⟩
    have hz_lo := (hz1_bounds z).1
    have hdiv_div : (i.val / t) / t = i.val / (t * t) := Nat.div_div_eq_div_mul i.val t t
    have hda : (i.val / (t * t)) * t + (i.val / t) % t = i.val / t := by
      have := Nat.div_add_mod (i.val / t) t
      rw [hdiv_div] at this
      have hmc : t * (i.val / (t * t)) = (i.val / (t * t)) * t := Nat.mul_comm _ _
      omega
    have hmod_lt : (i.val / t) % t < t := Nat.mod_lt _ ht
    have hmul_le : (i.val / (t * t) + 1) * t ≤ x₀ * t := Nat.mul_le_mul_right t hi
    have hadd_le : (i.val / (t * t)) * t + t ≤ x₀ * t := by
      simpa [Nat.add_mul, Nat.one_mul] using hmul_le
    have hilt : i.val / t < x₀ * t := by omega
    change i.val / t < zeros1 ((cubeL1 t).block i)
    have hzz : zeros1 ((cubeL1 t).block i) = zeros1 z.val := rfl
    rw [hzz]
    exact lt_of_lt_of_le (lt_of_lt_of_le hilt hx0_lo) hz_lo
  have hv2_hi : ∀ i : Fin (t * t * t), x₀ + 2 ≤ i.val / (t * t) → v2 i = true := by
    intro i hi
    dsimp only [v2]
    rw [KCompLayer.eval_bool_eq_decide, cubeL1_rankInBlock ht i, decide_eq_true_eq]
    let z : Fin t := ⟨i.val % t, Nat.mod_lt _ ht⟩
    have hz_hi := (hz1_bounds z).2
    have hdiv_div : (i.val / t) / t = i.val / (t * t) := Nat.div_div_eq_div_mul i.val t t
    have hda : (i.val / (t * t)) * t + (i.val / t) % t = i.val / t := by
      have := Nat.div_add_mod (i.val / t) t
      rw [hdiv_div] at this
      have hmc : t * (i.val / (t * t)) = (i.val / (t * t)) * t := Nat.mul_comm _ _
      omega
    have hxt : (x₀ + 2) * t = (x₀ + 1) * t + t := by ring
    have hzt : zeros1 z.val ≤ (x₀ + 2) * t := by omega
    have hit : (x₀ + 2) * t ≤ i.val / t := by
      have hm := Nat.mul_le_mul_right t hi
      omega
    change zeros1 ((cubeL1 t).block i) ≤ i.val / t
    have hzz : zeros1 ((cubeL1 t).block i) = zeros1 z.val := rfl
    rw [hzz]
    exact le_trans hzt hit
  by_cases heven : x₀ % 2 = 0
  · have hv3_mono : Monotone v3 := by
      let q := x₀ / 2
      have hxq : x₀ = 2 * q := by omega
      refine layer_sorts_adjacent_slabs (cubeL2 t) x₀ q v2 hv2_lo hv2_hi ?_ ?_ ?_ ?_
      · intro i hi; change (i.val / (t * t)) / 2 < q; omega
      · intro i hi; change (i.val / (t * t)) / 2 = q; omega
      · intro i hi; change (i.val / (t * t)) / 2 = q; omega
      · intro i hi; change q < (i.val / (t * t)) / 2; omega
    have hv4_eq : v4 = v3 := KCompLayer.eval_of_monotone (cubeL3 t) hv3_mono
    rw [hv4_eq]
    exact hv3_mono
  · let q := x₀ / 2
    have hxq : x₀ = 2 * q + 1 := by omega
    have hv3_lo : ∀ i : Fin (t * t * t), i.val / (t * t) < x₀ → v3 i = false := by
      intro i hi
      dsimp only [v3]
      rw [KCompLayer.eval_bool_eq_decide, decide_eq_false_iff_not, not_le]
      by_cases hi_top : i.val / (t * t) = 2 * q
      · have hblk_i : (cubeL2 t).block i = q := by change (i.val / (t * t)) / 2 = q; omega
        rw [hblk_i]
        have hlt_t2 : (cubeL2 t).rankInBlock i < t * t := by
          rw [KCompLayer.rankInBlock_eq_card, hblk_i]
          have hsub : ((cubeL2 t).blockWires q).filter (fun j => j < i) ⊆
              Finset.univ.filter (fun j : Fin (t * t * t) =>
                2 * q * (t * t) ≤ j.val ∧ j.val < (2 * q + 1) * (t * t)) := by
            intro j hj
            have hmem := Finset.mem_filter.mp hj
            have hbq : (j.val / (t * t)) / 2 = q := (KCompLayer.mem_blockWires _ _ _).mp hmem.1
            have hj_ge : 2 * q * (t * t) ≤ j.val := by
              have hdm := Nat.div_add_mod j.val (t * t)
              have hq_ge : 2 * q ≤ j.val / (t * t) := by omega
              have hm : (2 * q) * (t * t) ≤ (j.val / (t * t)) * (t * t) :=
                Nat.mul_le_mul_right _ hq_ge
              have hmc : (t * t) * (j.val / (t * t)) = (j.val / (t * t)) * (t * t) := Nat.mul_comm _ _
              omega
            have hi_lt : i.val < (2 * q + 1) * (t * t) := by
              have h1 := Nat.div_add_mod i.val (t * t)
              have h2 := Nat.mod_lt i.val ht2_pos
              rw [hi_top] at h1
              have hmc : (t * t) * (2 * q) = 2 * q * (t * t) := Nat.mul_comm _ _
              have hmul : (2 * q + 1) * (t * t) = 2 * q * (t * t) + t * t := by ring
              omega
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_ge, lt_trans hmem.2 hi_lt⟩
          have hcard_slab : (Finset.univ.filter (fun j : Fin (t * t * t) =>
              2 * q * (t * t) ≤ j.val ∧ j.val < (2 * q + 1) * (t * t))).card ≤ t * t := by
            calc
              (Finset.univ.filter (fun j : Fin (t * t * t) =>
                  2 * q * (t * t) ≤ j.val ∧ j.val < (2 * q + 1) * (t * t))).card
                  ≤ Fintype.card (Fin (t * t)) :=
                    Finset.card_le_card_of_injOn
                      (fun j => ⟨j.val % (t * t), Nat.mod_lt _ ht2_pos⟩)
                      (fun _ _ => by simp)
                      (fun j₁ hj₁ j₂ hj₂ heq => by
                        have h1 := (Finset.mem_filter.mp hj₁).2
                        have h2 := (Finset.mem_filter.mp hj₂).2
                        have hq1 : j₁.val / (t * t) = 2 * q := by
                          have ha := (Nat.le_div_iff_mul_le ht2_pos).mpr h1.1
                          have hb := (Nat.div_lt_iff_lt_mul ht2_pos).mpr h1.2
                          omega
                        have hq2 : j₂.val / (t * t) = 2 * q := by
                          have ha := (Nat.le_div_iff_mul_le ht2_pos).mpr h2.1
                          have hb := (Nat.div_lt_iff_lt_mul ht2_pos).mpr h2.2
                          omega
                        have hd1 := Nat.div_add_mod j₁.val (t * t)
                        have hd2 := Nat.div_add_mod j₂.val (t * t)
                        have hv := congrArg Fin.val heq; dsimp only at hv
                        exact Fin.ext (by rw [← hd1, ← hd2, hq1, hq2, hv]))
              _ = t * t := Fintype.card_fin _
          have hlt_strict :
              ((cubeL2 t).blockWires q).filter (fun j => j < i) ⊂
              Finset.univ.filter (fun j : Fin (t * t * t) =>
                2 * q * (t * t) ≤ j.val ∧ j.val < (2 * q + 1) * (t * t)) := by
            rw [Finset.ssubset_iff_of_subset hsub]
            refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, fun hm =>
              lt_irrefl i (Finset.mem_filter.mp hm).2⟩
            · have h1 := Nat.div_add_mod i.val (t * t); rw [hi_top] at h1
              have hmc : (t * t) * (2 * q) = 2 * q * (t * t) := Nat.mul_comm _ _
              omega
            · have h1 := Nat.div_add_mod i.val (t * t); have h2 := Nat.mod_lt i.val ht2_pos
              rw [hi_top] at h1
              have hmc : (t * t) * (2 * q) = 2 * q * (t * t) := Nat.mul_comm _ _
              have : (2 * q + 1) * (t * t) = 2 * q * (t * t) + t * t := by ring
              omega
          exact lt_of_lt_of_le (Finset.card_lt_card hlt_strict) hcard_slab
        have hzs_ge : t * t ≤ (((cubeL2 t).blockWires q).filter (fun j => v2 j = false)).card := by
          have h2q1_le_t : 2 * q + 1 ≤ t := by
            have hlt_t : i.val / (t * t) < t := Nat.div_lt_of_lt_mul i.isLt
            omega
          calc
            t * t = (Finset.univ : Finset (Fin (t * t))).card := (Fintype.card_fin _).symm
            _ ≤ (((cubeL2 t).blockWires q).filter (fun j => v2 j = false)).card :=
              Finset.card_le_card_of_injOn
                (fun r => ⟨2 * q * (t * t) + r.val, by
                  have hlt : 2 * q * (t * t) + r.val < (2 * q + 1) * (t * t) := by
                    have := r.isLt; nlinarith
                  have hle : (2 * q + 1) * (t * t) ≤ t * (t * t) :=
                    Nat.mul_le_mul_right (t * t) h2q1_le_t
                  nlinarith⟩)
                (fun r _ => by
                  simp only [Finset.mem_coe, Finset.mem_filter, KCompLayer.mem_blockWires]
                  have hdiv : (2 * q * (t * t) + r.val) / (t * t) = 2 * q := by
                    rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht2_pos,
                      Nat.div_eq_of_lt r.isLt, zero_add]
                  refine ⟨by change (2 * q * (t * t) + r.val) / (t * t) / 2 = q; rw [hdiv]; omega,
                    hv2_lo _ (by rw [hdiv]; omega)⟩)
                (fun r₁ _ r₂ _ heq => Fin.ext (by
                  have hv := congrArg Fin.val heq; dsimp only at hv; omega))
        exact lt_of_lt_of_le hlt_t2 hzs_ge
      · have hbi_lt : (cubeL2 t).block i < q := by change (i.val / (t * t)) / 2 < q; omega
        have hfull : ((cubeL2 t).blockWires ((cubeL2 t).block i)).filter (fun j => v2 j = false) =
            (cubeL2 t).blockWires ((cubeL2 t).block i) := by
          ext j
          simp only [Finset.mem_filter, KCompLayer.mem_blockWires, and_iff_left_iff_imp]
          intro hbj
          apply hv2_lo j
          have hj_q : (j.val / (t * t)) / 2 < q := by
            change (cubeL2 t).block j < q
            rw [hbj]
            exact hbi_lt
          omega
        rw [hfull]
        exact (cubeL2 t).rankInBlock_lt_blockSize i
    have hv3_hi : ∀ i : Fin (t * t * t), x₀ + 2 ≤ i.val / (t * t) → v3 i = true := by
      intro i hi
      dsimp only [v3]
      rw [KCompLayer.eval_bool_eq_decide, decide_eq_true_eq]
      by_cases hi_eq : i.val / (t * t) = x₀ + 2
      · have hblk_i : (cubeL2 t).block i = q + 1 := by
          change (i.val / (t * t)) / 2 = q + 1; omega
        rw [hblk_i]
        have hx1_lt_t : x₀ + 1 < t := by
          have hlt_t : i.val / (t * t) < t := Nat.div_lt_of_lt_mul i.isLt
          omega
        have hzs_le : ((cubeL2 t).blockWires (q + 1) |>.filter (fun j => v2 j = false)).card ≤
            t * t := by
          calc
            ((cubeL2 t).blockWires (q + 1) |>.filter (fun j => v2 j = false)).card
                ≤ Fintype.card (Fin (t * t)) :=
                  Finset.card_le_card_of_injOn
                    (fun j => ⟨j.val % (t * t), Nat.mod_lt _ ht2_pos⟩)
                    (fun _ _ => by simp)
                    (fun j₁ hj₁ j₂ hj₂ heq => by
                      have hm1 := Finset.mem_filter.mp hj₁
                      have hm2 := Finset.mem_filter.mp hj₂
                      have hb1 : (j₁.val / (t * t)) / 2 = q + 1 :=
                        (KCompLayer.mem_blockWires _ _ _).mp hm1.1
                      have hb2 : (j₂.val / (t * t)) / 2 = q + 1 :=
                        (KCompLayer.mem_blockWires _ _ _).mp hm2.1
                      have hj1_lt : j₁.val / (t * t) < x₀ + 2 := by
                        by_contra hge
                        have := hv2_hi j₁ (Nat.le_of_not_lt hge)
                        rw [hm1.2] at this; cases this
                      have hj2_lt : j₂.val / (t * t) < x₀ + 2 := by
                        by_contra hge
                        have := hv2_hi j₂ (Nat.le_of_not_lt hge)
                        rw [hm2.2] at this; cases this
                      have hj1_eq : j₁.val / (t * t) = 2 * q + 2 := by omega
                      have hj2_eq : j₂.val / (t * t) = 2 * q + 2 := by omega
                      have hv := congrArg Fin.val heq; dsimp only at hv
                      apply Fin.ext
                      have hd1 := Nat.div_add_mod j₁.val (t * t)
                      have hd2 := Nat.div_add_mod j₂.val (t * t)
                      rw [hj1_eq] at hd1; rw [hj2_eq] at hd2
                      have hmc1 : (t * t) * (2 * q + 2) = (2 * q + 2) * (t * t) := Nat.mul_comm _ _
                      omega)
            _ = t * t := Fintype.card_fin _
        have hrank_ge : t * t ≤ (cubeL2 t).rankInBlock i := by
          rw [KCompLayer.rankInBlock_eq_card, hblk_i]
          have hi_ge : (2 * q + 3) * (t * t) ≤ i.val := by
            have h1 := Nat.div_add_mod i.val (t * t)
            have hi_div : 2 * q + 3 ≤ i.val / (t * t) := by omega
            have hm := Nat.mul_le_mul_right (t * t) hi_div
            have hmc : t * t * (i.val / (t * t)) = (i.val / (t * t)) * (t * t) := Nat.mul_comm _ _
            omega
          have h2q3_lt : (2 * q + 3) * (t * t) ≤ t * t * t := by
            have := i.isLt; omega
          calc
            t * t = (Finset.univ : Finset (Fin (t * t))).card := (Fintype.card_fin _).symm
            _ ≤ (((cubeL2 t).blockWires (q + 1)).filter (fun j => j < i)).card :=
              Finset.card_le_card_of_injOn
                (fun r => ⟨(2 * q + 2) * (t * t) + r.val, by
                  have hr := r.isLt
                  have hmul : (2 * q + 3) * (t * t) = (2 * q + 2) * (t * t) + t * t := by ring
                  omega⟩)
                (fun r _ => by
                  simp only [Finset.mem_coe, Finset.mem_filter, KCompLayer.mem_blockWires]
                  have hdiv : ((2 * q + 2) * (t * t) + r.val) / (t * t) = 2 * q + 2 := by
                    rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht2_pos,
                      Nat.div_eq_of_lt r.isLt, zero_add]
                  have hlt : (2 * q + 2) * (t * t) + r.val < i.val := by
                    have hr := r.isLt
                    have hmul : (2 * q + 3) * (t * t) = (2 * q + 2) * (t * t) + t * t := by ring
                    omega
                  refine ⟨?_, hlt⟩
                  change (((2 * q + 2) * (t * t) + r.val) / (t * t)) / 2 = q + 1
                  rw [hdiv]; omega)
                (fun r₁ _ r₂ _ heq => Fin.ext (by
                  have hv := congrArg Fin.val heq; dsimp only at hv; omega))
        exact le_trans hzs_le hrank_ge
      · have hbi_gt : q + 1 < (cubeL2 t).block i := by change q + 1 < (i.val / (t * t)) / 2; omega
        have hzero : ((cubeL2 t).blockWires ((cubeL2 t).block i)).filter (fun j => v2 j = false) =
            ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro j hj
          rw [KCompLayer.mem_blockWires] at hj
          have hj_gt : q + 1 < (j.val / (t * t)) / 2 := by
            change q + 1 < (cubeL2 t).block j
            rw [hj]
            exact hbi_gt
          have hj_true : v2 j = true := hv2_hi j (by omega)
          simp [hj_true]
        rw [hzero, Finset.card_empty]
        exact Nat.zero_le _
    exact layer_sorts_adjacent_slabs (cubeL3 t) x₀ (q + 1) v3 hv3_lo hv3_hi
      (fun i hi => by change (i.val / (t * t) + 1) / 2 < q + 1; omega)
      (fun i hi => by change (i.val / (t * t) + 1) / 2 = q + 1; omega)
      (fun i hi => by change (i.val / (t * t) + 1) / 2 = q + 1; omega)
      (fun i hi => by change q + 1 < (i.val / (t * t) + 1) / 2; omega)

/-- **`DKP '24 Lemma 15` (`dkp24_lemma15_depth4_upper_bound`):**
Every `n ≥ 1` admits a self-contained depth-`4` `k`-sorting network restricted from the 3D-cube
construction on `⌈n^{1/3}⌉ ^ 3` wires with arity at most
`min n (2 * (intCubeRootCeil n) ^ 2)` and hence at most `8 * (n : ℝ) ^ (2 / 3 : ℝ)`. -/
theorem dkp24_lemma15_depth4_upper_bound {n : ℕ} (hn : 1 ≤ n) :
    ∃ N : KCompNet n,
      IsKSortingNet N ∧
      N.depth = 4 ∧
      N.arity ≤ min n (2 * (intCubeRootCeil n) ^ 2) ∧
      (N.arity : ℝ) ≤ 8 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
  set t := intCubeRootCeil n
  have ⟨ht1, _⟩ := pred_intCubeRootCeil_cube_lt hn
  have hn_le_cube : n ≤ t * t * t := by
    have hpow : t ^ 3 = t * t * t := by ring
    exact hpow ▸ le_intCubeRootCeil_cube n
  let N := (cubeDepth4Net t).restrict n hn_le_cube
  have hN_sorts : IsKSortingNet N := IsKSortingNet.restrict (cubeDepth4Net_sorts ht1) hn_le_cube
  have hN_depth : N.depth = 4 := by
    rw [KCompNet.depth_restrict]; rfl
  have hN_arity_n : N.arity ≤ n := KCompNet.arity_le_n N
  have hN_arity_cube : N.arity ≤ 2 * t ^ 2 :=
    le_trans (KCompNet.arity_restrict_le (cubeDepth4Net t) n hn_le_cube) (cubeDepth4Net_arity_le ht1)
  have hN_real : (N.arity : ℝ) ≤ 8 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have ht_real : (t : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 3) := intCubeRootCeil_le_two_rpow hn
    have hsq : (t : ℝ) ^ 2 ≤ (2 * (n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by
      have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hrpow_sq : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 3) := by
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
      rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 3)) 2, ← Real.rpow_mul hn_nn]
      norm_num
    have hna : (N.arity : ℝ) ≤ 2 * (t : ℝ) ^ 2 := by exact_mod_cast hN_arity_cube
    nlinarith [hrpow_sq]
  exact ⟨N, hN_sorts, hN_depth, le_min hN_arity_n hN_arity_cube, hN_real⟩

-- Pure list-reducible Boolean layer evaluation (avoids `List.mergeSort` in kernel `decide`).
private def layerBoolList {n : ℕ} (L : KCompLayer n) (v : Fin n → Bool) (i : Fin n) : Bool :=
  decide
    (((L.blockList (L.block i)).filter (fun j => decide (v j = false))).length ≤ L.rankInBlock i)

private theorem kCompLayer_eval_eq_layerBoolList {n : ℕ} (L : KCompLayer n)
    (v : Fin n → Bool) : L.eval v = layerBoolList L v := by
  funext i
  rw [KCompLayer.eval_bool_eq_decide, layerBoolList]
  have hnd : ((L.blockList (L.block i)).filter (fun j => decide (v j = false))).Nodup :=
    (L.blockList_nodup _).filter _
  have hto : ((L.blockList (L.block i)).filter (fun j => decide (v j = false))).toFinset =
      (L.blockWires (L.block i)).filter (fun j => v j = false) := by
    ext j; simp
  rw [← hto, List.toFinset_card_of_nodup hnd]

/-- Explicit `n = 27` kernel witness (`decide`) showing that dropping Layer 3 of the 3D-cube
network (`[cubeL0 3, cubeL1 3, cubeL2 3]`) fails to sort all `27`-wire Boolean inputs. -/
theorem cubeDepth3Trunc_27_not_sorting :
    ¬ IsKSortingNet ([cubeL0 3, cubeL1 3, cubeL2 3] : KCompNet 27) := by
  intro hsort
  let v : Fin 27 → Bool := fun i => decide ((if i.val / 9 = 0 then 1 else 7) ≤ i.val % 9)
  have hmono := (k_zero_one_principle ([cubeL0 3, cubeL1 3, cubeL2 3] : KCompNet 27)).mp hsort v
    (show (⟨17, by decide⟩ : Fin 27) ≤ ⟨18, by decide⟩ by decide)
  simp only [KCompNet.eval_cons, KCompNet.eval_nil,
    kCompLayer_eval_eq_layerBoolList] at hmono
  have hbad : ¬ (layerBoolList (cubeL2 3)
        (layerBoolList (cubeL1 3) (layerBoolList (cubeL0 3) v)) ⟨17, by decide⟩ ≤
      layerBoolList (cubeL2 3)
        (layerBoolList (cubeL1 3) (layerBoolList (cubeL0 3) v)) ⟨18, by decide⟩) := by
    decide
  exact hbad hmono

end CubeRootsAndDepth4Upper

/-! ## Section 2: `[DKP23-E6]` Comparator Merging `[t, 3t)` and Layer-`0` Wire Stacks -/

section ComparatorMergingAndLeftStacks

-- Accumulate consecutive items into chunks of weight `[t, 2*t)` plus a final remainder `< t`.
private def chunkByWeightAux {α : Type*} (w : α → ℕ) (t : ℕ) :
    List (List α) → List α → List α → List (List α) × List α
  | acc, cur, [] => (acc.reverse, cur.reverse)
  | acc, cur, x :: xs =>
      let cur' := x :: cur
      if t ≤ (cur'.map w).sum then chunkByWeightAux w t (cur'.reverse :: acc) [] xs
      else chunkByWeightAux w t acc cur' xs

private theorem chunkByWeightAux_spec {α : Type*} (w : α → ℕ) (t : ℕ) (ht : 1 ≤ t) :
    ∀ (xs : List α) (acc : List (List α)) (cur : List α),
      (∀ g ∈ acc, t ≤ (g.map w).sum ∧ (g.map w).sum < 2 * t) →
      (cur.map w).sum < t →
      (∀ x ∈ xs, w x < t) →
      let (chunks, rem) := chunkByWeightAux w t acc cur xs
      chunks.flatten ++ rem = acc.reverse.flatten ++ cur.reverse ++ xs ∧
      (∀ g ∈ chunks, t ≤ (g.map w).sum ∧ (g.map w).sum < 2 * t) ∧
      (rem.map w).sum < t := by
  intro xs
  induction xs with
  | nil =>
      intro acc cur hacc hcur _
      simp only [chunkByWeightAux, List.append_nil, true_and]
      refine ⟨fun g hg => hacc g (List.mem_reverse.mp hg), ?_⟩
      simpa using hcur
  | cons x rest ih =>
      intro acc cur hacc hcur hxs
      have hx : w x < t := hxs x List.mem_cons_self
      have hrest : ∀ y ∈ rest, w y < t := fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      simp only [chunkByWeightAux]
      split_ifs with hfull
      · have hsum_rev : ((x :: cur).reverse.map w).sum = ((x :: cur).map w).sum := by
          simp [add_comm]
        have hlt2 : ((x :: cur).reverse.map w).sum < 2 * t := by
          rw [hsum_rev, List.map_cons, List.sum_cons]
          omega
        have hge : t ≤ ((x :: cur).reverse.map w).sum := hsum_rev ▸ hfull
        have hacc' : ∀ g ∈ ((x :: cur).reverse :: acc),
            t ≤ (g.map w).sum ∧ (g.map w).sum < 2 * t := by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact ⟨hge, hlt2⟩
          · exact hacc g hg'
        rcases ih ((x :: cur).reverse :: acc) [] hacc' (by simp; omega) hrest with
          ⟨hflat, hchunks, hrem⟩
        refine ⟨?_, hchunks, hrem⟩
        rw [hflat]
        simp only [List.reverse_cons, List.reverse_nil, List.flatten_append, List.flatten_cons,
          List.flatten_nil, List.nil_append, List.append_nil, List.append_assoc, List.cons_append]
      · have hlt_cur : ((x :: cur).map w).sum < t := Nat.lt_of_not_le hfull
        rcases ih acc (x :: cur) hacc hlt_cur hrest with ⟨hflat, hchunks, hrem⟩
        refine ⟨?_, hchunks, hrem⟩
        rw [hflat]
        simp only [List.reverse_cons, List.nil_append, List.append_assoc, List.cons_append]

/-- **`[DKP23-E6]` Comparator Merging `[t, 3t)` (`mergeBlocksByWeight`):**
Merges consecutive items `xs` with individual weights `< t` into groups each of total weight
in `[t, 3t)` whenever `1 ≤ t ≤ (xs.map w).sum`. -/
def mergeBlocksByWeight {α : Type*} (w : α → ℕ) (t : ℕ) (xs : List α) : List (List α) :=
  let (chunks, rem) := chunkByWeightAux w t [] [] xs
  if rem.isEmpty then chunks
  else
    match chunks.reverse with
    | [] => [rem]
    | last :: revInit => revInit.reverse ++ [last ++ rem]

/-- Every merged group produced by `mergeBlocksByWeight` has weight in `[t, 3t)` and flattening
recovers `xs` in exact order (`[DKP23-E6]`). -/
theorem mergeBlocksByWeight_spec {α : Type*} (w : α → ℕ) {t : ℕ} (ht : 1 ≤ t)
    {xs : List α} (hxs_small : ∀ x ∈ xs, w x < t) (hxs_tot : t ≤ (xs.map w).sum) :
    (mergeBlocksByWeight w t xs).flatten = xs ∧
    (∀ g ∈ mergeBlocksByWeight w t xs, t ≤ (g.map w).sum ∧ (g.map w).sum < 3 * t) := by
  have hspec := chunkByWeightAux_spec w t ht xs [] [] (fun _ h => by cases h) (by simp; omega)
    hxs_small
  simp only [List.reverse_nil, List.flatten_nil, List.nil_append] at hspec
  rcases hspec with ⟨hflat, hchunks, hrem⟩
  unfold mergeBlocksByWeight
  dsimp only
  split_ifs with hemp
  · have hrem_nil : (chunkByWeightAux w t [] [] xs).2 = [] := List.isEmpty_iff.mp hemp
    rw [hrem_nil, List.append_nil] at hflat
    refine ⟨hflat, fun g hg => ?_⟩
    rcases hchunks g hg with ⟨h1, h2⟩
    exact ⟨h1, by omega⟩
  · cases hrev : (chunkByWeightAux w t [] [] xs).1.reverse with
    | nil =>
      exfalso
      have hchunks_nil : (chunkByWeightAux w t [] [] xs).1 = [] :=
        List.reverse_eq_nil_iff.mp hrev
      rw [hchunks_nil, List.flatten_nil, List.nil_append] at hflat
      rw [hflat] at hrem
      omega
    | cons last revInit =>
      have hchunks_eq : (chunkByWeightAux w t [] [] xs).1 = revInit.reverse ++ [last] := by
        have := congrArg List.reverse hrev
        simpa [List.reverse_reverse, List.reverse_cons] using this
      have hlast_mem : last ∈ (chunkByWeightAux w t [] [] xs).1 := by
        rw [hchunks_eq]; simp
      have hlast_bds := hchunks last hlast_mem
      constructor
      · simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
          ← List.append_assoc]
        have hch_flat : revInit.reverse.flatten ++ last =
            (chunkByWeightAux w t [] [] xs).1.flatten := by
          rw [hchunks_eq, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
        rw [hch_flat, hflat]
      · intro g hg
        rw [List.mem_append, List.mem_singleton] at hg
        rcases hg with hg_init | rfl
        · have hg_mem : g ∈ (chunkByWeightAux w t [] [] xs).1 := by
            rw [hchunks_eq]; exact List.mem_append_left _ hg_init
          rcases hchunks g hg_mem with ⟨h1, h2⟩
          exact ⟨h1, by omega⟩
        · simp only [List.map_append, List.sum_append]
          omega

private theorem sum_map_eq_sum_finset {α : Type*} [DecidableEq α] (f : α → ℕ) :
    ∀ l : List α, l.Nodup → (l.map f).sum = ∑ a ∈ l.toFinset, f a
  | [], _ => by simp
  | a :: as, hnd => by
      have ha : a ∉ as := (List.nodup_cons.mp hnd).1
      have hnd' : as.Nodup := (List.nodup_cons.mp hnd).2
      have ha' : a ∉ as.toFinset := by simpa using ha
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert ha']
      rw [sum_map_eq_sum_finset f as hnd']

private theorem list_nodup_of_flatten_eq {α : Type*} {ll : List (List α)} {xs : List α}
    (hflat : ll.flatten = xs) (hnd : xs.Nodup) :
    (∀ l ∈ ll, l.Nodup) ∧ ll.Pairwise List.Disjoint := by
  have hfn : ll.flatten.Nodup := hflat ▸ hnd
  rw [List.nodup_flatten] at hfn
  exact ⟨hfn.1, hfn.2⟩

private theorem list_flatten_flatMap_length {α β : Type*} (f : α → List β) (xs : List α) :
    (xs.flatMap f).length = (xs.map (fun a => (f a).length)).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih => simp [List.flatMap_cons, List.length_append, ih]

private theorem sum_fin_getElem {α : Type*} (f : α → ℕ) (l : List α) :
    ∑ i : Fin l.length, f (l.get i) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
      refine (Fin.sum_univ_succ (fun i : Fin (as.length + 1) => f ((a :: as).get i))).trans ?_
      simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
        List.getElem_cons_succ, List.map_cons, List.sum_cons]
      refine congrArg (f a + ·) ?_
      simp only [List.get_eq_getElem] at ih ⊢
      exact ih

private theorem sum_map_flatten {α : Type*} (f : α → ℕ) (ll : List (List α)) :
    (ll.map (fun g => (g.map f).sum)).sum = (ll.flatten.map f).sum := by
  induction ll with
  | nil => simp
  | cons g gs ih => simp [List.flatten_cons, List.map_append, List.sum_append, ih]

private theorem list_idxOf_append_right {α : Type*} [DecidableEq α]
    {l₁ l₂ : List α} {x : α} (hx : x ∉ l₁) :
    (l₁ ++ l₂).idxOf x = l₁.length + l₂.idxOf x := by
  induction l₁ with
  | nil => simp
  | cons a as ih =>
      simp only [List.cons_append, List.length_cons]
      have hne : a ≠ x := fun h => hx (h ▸ List.mem_cons_self)
      have hx' : x ∉ as := fun h => hx (List.mem_cons_of_mem _ h)
      simp only [List.idxOf_cons, beq_iff_eq, hne, ↓reduceIte, ih hx']
      omega

private theorem list_idxOf_append_left {α : Type*} [DecidableEq α]
    {l₁ l₂ : List α} {x : α} (hx : x ∈ l₁) :
    (l₁ ++ l₂).idxOf x = l₁.idxOf x := by
  induction l₁ with
  | nil => cases hx
  | cons a as ih =>
      by_cases hxa : a = x
      · subst hxa; simp
      · simp only [List.cons_append, List.idxOf_cons, beq_iff_eq, hxa, ↓reduceIte]
        exact congrArg (· + 1) (ih (by
          rcases List.mem_cons.mp hx with rfl | h
          · exact absurd rfl hxa
          · exact h))

private theorem list_idxOf_lt_of_pairwise_gt {n : ℕ} :
    ∀ {l : List (Fin n)} {u v : Fin n},
      l.Pairwise (· > ·) → u ∈ l → v ∈ l → u < v → l.idxOf v < l.idxOf u
  | [], _, _, _, hu, _, _ => absurd hu (by simp)
  | a :: as, u, v, hpw, hu, hv, huv => by
      have hrel := (List.pairwise_cons.mp hpw).1
      have hpw' := (List.pairwise_cons.mp hpw).2
      by_cases hva : a = v
      · subst hva
        have hua : u ≠ a := ne_of_lt huv
        simp only [List.idxOf_cons, beq_self_eq_true, ↓reduceIte, beq_iff_eq, hua.symm]
        exact Nat.zero_lt_succ _
      · have hv_mem : v ∈ as := by
          rcases List.mem_cons.mp hv with rfl | h
          · exact absurd rfl hva
          · exact h
        have hua : a ≠ u := by
          intro h; subst h
          exact lt_asymm (hrel v hv_mem) huv
        simp only [List.idxOf_cons, beq_iff_eq, hua, hva, ↓reduceIte]
        have hu_mem : u ∈ as := by
          rcases List.mem_cons.mp hu with rfl | h
          · exact absurd rfl hua
          · exact h
        exact Nat.succ_lt_succ (list_idxOf_lt_of_pairwise_gt hpw' hu_mem hv_mem huv)

private theorem flatMap_idxOf_lt_same_block {n : ℕ} (L₀ : KCompLayer n) :
    ∀ (gs : List ℕ) {u v : Fin n},
      L₀.block u = L₀.block v → u < v →
      u ∈ gs.flatMap (fun b => (L₀.blockList b).reverse) →
      (gs.flatMap (fun b => (L₀.blockList b).reverse)).idxOf v <
        (gs.flatMap (fun b => (L₀.blockList b).reverse)).idxOf u
  | [], _, _, _, _, hu => absurd hu (by simp)
  | b :: rest, u, v, hblk, huv, hu => by
      simp only [List.flatMap_cons] at hu ⊢
      by_cases hbu : L₀.block u = b
      · have hbv : L₀.block v = b := hblk.symm.trans hbu
        have hu_in : u ∈ (L₀.blockList b).reverse := by
          rw [List.mem_reverse, L₀.mem_blockList]; exact hbu
        have hv_in : v ∈ (L₀.blockList b).reverse := by
          rw [List.mem_reverse, L₀.mem_blockList]; exact hbv
        rw [list_idxOf_append_left hu_in, list_idxOf_append_left hv_in]
        have hpw_gt : (L₀.blockList b).reverse.Pairwise (· > ·) :=
          List.pairwise_reverse.mpr (L₀.blockList_pairwise_lt b)
        exact list_idxOf_lt_of_pairwise_gt hpw_gt hu_in hv_in huv
      · have hu_not : u ∉ (L₀.blockList b).reverse := by
          rw [List.mem_reverse, L₀.mem_blockList]; exact hbu
        have hv_not : v ∉ (L₀.blockList b).reverse := by
          rw [List.mem_reverse, L₀.mem_blockList, ← hblk]; exact hbu
        have hu_rest : u ∈ rest.flatMap (fun b => (L₀.blockList b).reverse) := by
          rcases List.mem_append.mp hu with h | h
          · exact absurd h hu_not
          · exact h
        rw [list_idxOf_append_right hu_not, list_idxOf_append_right hv_not]
        exact Nat.add_lt_add_left (flatMap_idxOf_lt_same_block L₀ rest hblk huv hu_rest) _

/-- Concrete partition of all `n` wires into `m` merged Layer-`0` stacks (`[DKP23-E6]`), each of
height in `[t, 3t)`, keeping wires within each `L₀`-block in descending order so every per-stack
prefix `xOfPos` satisfies `L₀.eval (xOfPos pos) = xOfPos pos`. -/
structure LeftStackPartition {n : ℕ} (L₀ : KCompLayer n) (t : ℕ) where
  -- Number of merged stacks `m`.
  m : ℕ
  -- Positive stack count when `t ≤ n`.
  hm_pos : 1 ≤ m
  -- Block IDs assigned to each stack `j : Fin m`.
  stackBlocks : Fin m → List ℕ
  -- Each stack's wires (`(L₀.blockList b).reverse` concatenated over `b ∈ stackBlocks j`).
  stackWires : Fin m → List (Fin n)
  -- Wire-list definition matching `stackBlocks`.
  stackWires_eq : ∀ j : Fin m, stackWires j = (stackBlocks j).flatMap (fun b => (L₀.blockList b).reverse)
  -- Each stack has height in `[t, 3t)`.
  stack_len_bounds : ∀ j : Fin m, t ≤ (stackWires j).length ∧ (stackWires j).length < 3 * t
  -- Every stack list is duplicate-free.
  stack_nodup : ∀ j : Fin m, (stackWires j).Nodup
  -- Distinct stacks are disjoint.
  stacks_disjoint : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → Disjoint (stackWires j₁).toFinset (stackWires j₂).toFinset
  -- Total length sums to `n`.
  sum_stack_len : ∑ j : Fin m, (stackWires j).length = n
  -- Each wire lies in a unique stack.
  block_owner : Fin n → Fin m
  -- Index inside its owning stack where each wire appears.
  wirePos : Fin n → ℕ
  -- `wirePos w` is in bounds and retrieves `w`.
  wirePos_lt : ∀ w : Fin n, wirePos w < (stackWires (block_owner w)).length
  stackWires_getElem_wirePos : ∀ w : Fin n,
    (stackWires (block_owner w)).get ⟨wirePos w, wirePos_lt w⟩ = w
  -- Uniqueness: `(j, p)` determines wire `w` when `p < (stackWires j).length`.
  owner_pos_eq_of_getElem : ∀ (j : Fin m) (p : ℕ) (hp : p < (stackWires j).length),
    let w := (stackWires j).get ⟨p, hp⟩
    block_owner w = j ∧ wirePos w = p
  -- Monotonicity inside each `L₀`-block: `w₁ < w₂` in the same `L₀`-block implies `w₁` appears later.
  same_L0_block_reverse_order : ∀ w₁ w₂ : Fin n, L₀.block w₁ = L₀.block w₂ → w₁ < w₂ →
    block_owner w₁ = block_owner w₂ ∧ wirePos w₂ < wirePos w₁

/-- Construct a `LeftStackPartition L₀ t` for any `1 ≤ t ≤ n` and `L₀.arity < t`. -/
noncomputable def mkLeftStackPartition {n : ℕ} (L₀ : KCompLayer n) {t : ℕ} (ht : 1 ≤ t)
    (htn : t ≤ n) (hL₀ : L₀.arity < t) : LeftStackPartition L₀ t := by
  classical
  let usedBlocks : List ℕ := ((List.finRange n).map L₀.block).dedup
  have hused_nd : usedBlocks.Nodup := List.nodup_dedup _
  have hused_mem : ∀ w : Fin n, L₀.block w ∈ usedBlocks := fun w =>
    List.mem_dedup.mpr (List.mem_map.mpr ⟨w, List.mem_finRange w, rfl⟩)
  have hused_small : ∀ b ∈ usedBlocks, L₀.blockSize b < t := fun b _ =>
    lt_of_le_of_lt (L₀.blockSize_all_le_arity b) hL₀
  have hpart_univ : (usedBlocks.toFinset.biUnion (fun b => L₀.blockWires b)) = Finset.univ := by
    ext w
    simp only [Finset.mem_biUnion, List.mem_toFinset, KCompLayer.mem_blockWires, Finset.mem_univ,
      iff_true]
    exact ⟨L₀.block w, hused_mem w, rfl⟩
  have hdisj_blk : (usedBlocks.toFinset : Set ℕ).PairwiseDisjoint (fun b => L₀.blockWires b) := by
    intro b₁ _ b₂ _ hne
    refine Finset.disjoint_left.mpr fun w h1 h2 => ?_
    rw [KCompLayer.mem_blockWires] at h1 h2
    exact hne (h1.symm.trans h2)
  have hused_sum : (usedBlocks.map L₀.blockSize).sum = n := by
    rw [sum_map_eq_sum_finset _ usedBlocks hused_nd]
    change ∑ b ∈ usedBlocks.toFinset, (L₀.blockWires b).card = n
    rw [← Finset.card_biUnion hdisj_blk, hpart_univ, Finset.card_univ, Fintype.card_fin]
  have htn_sum : t ≤ (usedBlocks.map L₀.blockSize).sum := hused_sum.symm ▸ htn
  let blkGroups := mergeBlocksByWeight L₀.blockSize t usedBlocks
  have hspec := mergeBlocksByWeight_spec L₀.blockSize ht hused_small htn_sum
  have hm_pos : 1 ≤ blkGroups.length := by
    by_contra hm0
    have hnil : blkGroups = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hflat_nil : blkGroups.flatten = [] := by rw [hnil]; rfl
    rw [hspec.1] at hflat_nil
    rw [hflat_nil] at hused_sum
    simp at hused_sum
    omega
  let m := blkGroups.length
  let stackBlocks : Fin m → List ℕ := fun j => blkGroups[j.val]'j.isLt
  let stackWires : Fin m → List (Fin n) := fun j =>
    (stackBlocks j).flatMap (fun b => (L₀.blockList b).reverse)
  have hstack_len_sum : ∀ j : Fin m, (stackWires j).length = ((stackBlocks j).map L₀.blockSize).sum := by
    intro j
    dsimp only [stackWires]
    rw [list_flatten_flatMap_length]
    congr 1
    exact List.map_congr_left fun b _ => by simp [L₀.blockList_length]
  have hstack_bds : ∀ j : Fin m, t ≤ (stackWires j).length ∧ (stackWires j).length < 3 * t := by
    intro j
    rw [hstack_len_sum j]
    exact hspec.2 (stackBlocks j) (List.getElem_mem j.isLt)
  have hgroups_nd : (∀ g ∈ blkGroups, g.Nodup) ∧ blkGroups.Pairwise List.Disjoint :=
    list_nodup_of_flatten_eq hspec.1 hused_nd
  have hall_wires_nd : ∀ j : Fin m, (stackWires j).Nodup := by
    intro j
    dsimp only [stackWires]
    rw [List.nodup_flatMap]
    refine ⟨fun b _ => List.nodup_reverse.mpr (L₀.blockList_nodup b), ?_⟩
    have hnd_g := hgroups_nd.1 (stackBlocks j) (List.getElem_mem j.isLt)
    exact hnd_g.imp_of_mem fun {b₁ b₂} _ _ hne w hw₁ hw₂ => by
      rw [List.mem_reverse, L₀.mem_blockList] at hw₁ hw₂
      exact hne (hw₁.symm.trans hw₂)
  have hdisj_stacks : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
      Disjoint (stackWires j₁).toFinset (stackWires j₂).toFinset := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [List.mem_toFinset, stackWires, List.mem_flatMap, List.mem_reverse,
      L₀.mem_blockList] at h1 h2
    rcases h1 with ⟨b₁, hb₁, hbw₁⟩
    rcases h2 with ⟨b₂, hb₂, hbw₂⟩
    have hbeq : b₁ = b₂ := hbw₁.symm.trans hbw₂
    subst hbeq
    have hne_val : j₁.val ≠ j₂.val := fun hv => hne (Fin.ext hv)
    have hpw : blkGroups.Pairwise List.Disjoint := hgroups_nd.2
    rw [List.pairwise_iff_getElem] at hpw
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · exact (hpw j₁.val j₂.val j₁.isLt j₂.isLt hlt) hb₁ hb₂
    · exact (hpw j₂.val j₁.val j₂.isLt j₁.isLt hgt) hb₂ hb₁
  have hsum_len : ∑ j : Fin m, (stackWires j).length = n := by
    calc
      ∑ j : Fin m, (stackWires j).length
          = ∑ j : Fin m, ((blkGroups[j.val]'j.isLt).map L₀.blockSize).sum :=
            Finset.sum_congr rfl fun j _ => hstack_len_sum j
      _ = (blkGroups.map (fun g => (g.map L₀.blockSize).sum)).sum := by
            simpa [List.get_eq_getElem] using
              sum_fin_getElem (fun g => (g.map L₀.blockSize).sum) blkGroups
      _ = (blkGroups.flatten.map L₀.blockSize).sum := sum_map_flatten L₀.blockSize blkGroups
      _ = (usedBlocks.map L₀.blockSize).sum := by rw [hspec.1]
      _ = n := hused_sum
  have hex_owner : ∀ w : Fin n, ∃ j : Fin m, w ∈ stackWires j := by
    intro w
    have hbw : L₀.block w ∈ blkGroups.flatten := hspec.1.symm ▸ hused_mem w
    rcases List.mem_flatten.mp hbw with ⟨g, hg, hbg⟩
    rcases List.mem_iff_getElem.mp hg with ⟨idx, hidx, rfl⟩
    refine ⟨⟨idx, hidx⟩, List.mem_flatMap.mpr ⟨L₀.block w, hbg, ?_⟩⟩
    rw [List.mem_reverse, L₀.mem_blockList]
  let block_owner : Fin n → Fin m := fun w => Classical.choose (hex_owner w)
  have howner_mem : ∀ w : Fin n, w ∈ stackWires (block_owner w) := fun w =>
    Classical.choose_spec (hex_owner w)
  let wirePos : Fin n → ℕ := fun w => (stackWires (block_owner w)).idxOf w
  have hpos_lt : ∀ w : Fin n, wirePos w < (stackWires (block_owner w)).length := fun w =>
    List.idxOf_lt_length_of_mem (howner_mem w)
  have hget_pos : ∀ w : Fin n, (stackWires (block_owner w)).get ⟨wirePos w, hpos_lt w⟩ = w :=
    fun w => List.getElem_idxOf (hpos_lt w)
  have howner_pos_eq : ∀ (j : Fin m) (p : ℕ) (hp : p < (stackWires j).length),
      let w := (stackWires j).get ⟨p, hp⟩
      block_owner w = j ∧ wirePos w = p := by
    intro j p hp w
    have hw_mem_j : w ∈ stackWires j := List.getElem_mem hp
    have howner_eq : block_owner w = j := by
      by_contra hne
      have hd := hdisj_stacks (block_owner w) j hne
      exact Finset.disjoint_left.mp hd (List.mem_toFinset.mpr (howner_mem w))
        (List.mem_toFinset.mpr hw_mem_j)
    refine ⟨howner_eq, ?_⟩
    dsimp only [wirePos]
    let wp : Fin n := (stackWires j).get ⟨p, hp⟩
    have hwp : block_owner wp = j := howner_eq
    rw [hwp]
    exact (hall_wires_nd j).idxOf_getElem (i := p) hp
  have hsame_rev : ∀ w₁ w₂ : Fin n, L₀.block w₁ = L₀.block w₂ → w₁ < w₂ →
      block_owner w₁ = block_owner w₂ ∧ wirePos w₂ < wirePos w₁ := by
    intro w₁ w₂ hblk hlt
    have hw₁_mem := howner_mem w₁
    have hw₂_mem := howner_mem w₂
    have hw₂_in_owner1 : w₂ ∈ stackWires (block_owner w₁) := by
      rcases List.mem_flatMap.mp hw₁_mem with ⟨b, hb_stk, hb_w1⟩
      rw [List.mem_reverse, L₀.mem_blockList] at hb_w1
      refine List.mem_flatMap.mpr ⟨b, hb_stk, ?_⟩
      rw [List.mem_reverse, L₀.mem_blockList]
      exact hblk.symm.trans hb_w1
    have howner_eq : block_owner w₁ = block_owner w₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj_stacks (block_owner w₁) (block_owner w₂) hne)
        (List.mem_toFinset.mpr hw₂_in_owner1) (List.mem_toFinset.mpr hw₂_mem)
    refine ⟨howner_eq, ?_⟩
    dsimp only [wirePos]
    rw [← howner_eq]
    exact flatMap_idxOf_lt_same_block L₀ (stackBlocks (block_owner w₁)) hblk hlt hw₁_mem
  exact
    { m := m
      hm_pos := hm_pos
      stackBlocks := stackBlocks
      stackWires := stackWires
      stackWires_eq := fun _ => rfl
      stack_len_bounds := hstack_bds
      stack_nodup := hall_wires_nd
      stacks_disjoint := hdisj_stacks
      sum_stack_len := hsum_len
      block_owner := block_owner
      wirePos := wirePos
      wirePos_lt := hpos_lt
      stackWires_getElem_wirePos := hget_pos
      owner_pos_eq_of_getElem := howner_pos_eq
      same_L0_block_reverse_order := hsame_rev }

/-- Boolean input vector induced by per-stack popped counts `pos : Fin P.m → ℕ` on a
`LeftStackPartition`: a wire `w` is `true` iff `P.wirePos w < pos (P.block_owner w)`. -/
def xOfPos {n t : ℕ} {L₀ : KCompLayer n} (P : LeftStackPartition L₀ t) (pos : Fin P.m → ℕ) :
    Fin n → Bool :=
  fun w => decide (P.wirePos w < pos (P.block_owner w))

/-- Every prefix vector `xOfPos P pos` is monotone on every `L₀`-block, so `L₀.eval` fixes it. -/
theorem eval_L0_xOfPos_eq_self {n t : ℕ} {L₀ : KCompLayer n} (P : LeftStackPartition L₀ t)
    (pos : Fin P.m → ℕ) : L₀.eval (xOfPos P pos) = xOfPos P pos := by
  refine L₀.eval_of_block_monotone (xOfPos P pos) fun w₁ w₂ hblk hle => ?_
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · obtain ⟨hown, hpos_lt⟩ := P.same_L0_block_reverse_order w₁ w₂ hblk hlt
    dsimp only [xOfPos]
    rw [← hown]
    by_cases hw1 : P.wirePos w₁ < pos (P.block_owner w₁)
    · have hw2 : P.wirePos w₂ < pos (P.block_owner w₁) := lt_trans hpos_lt hw1
      simp [hw1, hw2]
    · simp [hw1]

/-- Incrementing stack `j`'s position from `pos j < (P.stackWires j).length` flips the single wire
`(P.stackWires j)[pos j]` from `false` to `true`. -/
theorem xOfPos_succ_update {n t : ℕ} {L₀ : KCompLayer n} (P : LeftStackPartition L₀ t)
    (pos : Fin P.m → ℕ) (j : Fin P.m) (hj : pos j < (P.stackWires j).length) :
    let w := (P.stackWires j).get ⟨pos j, hj⟩
    xOfPos P pos w = false ∧
    xOfPos P (Function.update pos j (pos j + 1)) = Function.update (xOfPos P pos) w true := by
  intro w
  obtain ⟨hown_w, hpos_w⟩ := P.owner_pos_eq_of_getElem j (pos j) hj
  change P.block_owner w = j at hown_w
  change P.wirePos w = pos j at hpos_w
  refine ⟨by simp [xOfPos, hown_w, hpos_w], ?_⟩
  funext v
  by_cases hvw : v = w
  · subst hvw
    simp only [xOfPos, hown_w, Function.update_self]
    rw [hpos_w]
    simp
  · rw [Function.update_of_ne hvw]
    by_cases hvj : P.block_owner v = j
    · have hv_ne : P.wirePos v ≠ pos j := by
        intro heq
        have hwv : (P.stackWires (P.block_owner v)).get ⟨P.wirePos v, P.wirePos_lt v⟩ = v :=
          P.stackWires_getElem_wirePos v
        have hidx : (P.stackWires j).get ⟨pos j, hj⟩ = v := by
          simpa [hvj, heq] using hwv
        exact hvw hidx.symm
      dsimp only [xOfPos]
      rw [hvj, Function.update_self]
      have hiff : P.wirePos v < pos j + 1 ↔ P.wirePos v < pos j := by omega
      simp [hiff]
    · simp [xOfPos, Function.update_of_ne hvj]

/-- Any layer-`1` prefix `L₀ :: rest` grants `HasAccess` on `xOfPos P pos` to the next unpopped
wire `(P.stackWires j)[pos j]` of every unexhausted stack `j`. -/
theorem hasAccess_layer1_of_stackHead {n t : ℕ} {L₀ : KCompLayer n}
    (P : LeftStackPartition L₀ t) (rest : KCompNet n) (pos : Fin P.m → ℕ) (j : Fin P.m)
    (hj : pos j < (P.stackWires j).length) :
    HasAccess (L₀ :: rest) 1 ((P.stackWires j).get ⟨pos j, hj⟩) (xOfPos P pos) := by
  let w := (P.stackWires j).get ⟨pos j, hj⟩
  obtain ⟨hw0, hupd⟩ := xOfPos_succ_update P pos j hj
  have hpre : ∀ (p : Fin P.m → ℕ), KCompNet.evalPrefix (L₀ :: rest) 1 (xOfPos P p) = xOfPos P p :=
    fun p => by
      rw [KCompNet.evalPrefix_succ (a := 0) (ha := by simp [KCompNet.depth])]
      simp [eval_L0_xOfPos_eq_self]
  refine ⟨by rw [hpre pos]; exact hw0, w, hw0, ?_⟩
  rw [← hupd, hpre (Function.update pos j (pos j + 1))]
  have h1 := congrFun hupd w
  change xOfPos P (Function.update pos j (pos j + 1)) w =
      Function.update (xOfPos P pos) w true w at h1
  rw [h1, Function.update_self]

end ComparatorMergingAndLeftStacks

/-! ## Section 3: `[DKP23-E3]` Union Bound, Hoeffding Substacks (`Lemma 12`), & Greedy Removal -/

section SecondCubesHoeffdingAndGreedy

/-- **`[DKP23-E3]` Naive-Threshold Counterexample (`n = 8 * 10^6`, `r = 200`):**
shows that the naive `DKP '23` threshold `n = 8 * 10^6` (`exp(4) ≈ 54.6`) violates the Hoeffding
union bound (`2 * n * exp(-4) > 1`), explaining why `r ≥ 5600` (`exp(28) > 2 * n`) is required. -/
theorem naive_threshold_8e6_union_bound_fails :
    (1 : ℝ) < 2 * (8000000 : ℝ) * Real.exp (-4) := by
  have hexp1 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hexp4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hlt55 : Real.exp 4 < (55 : ℝ) := by
    rw [hexp4]
    have hnn : (0 : ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
    have hp4 : (Real.exp 1) ^ 4 < (2.7182818286 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ hexp1 hnn (by norm_num)
    linarith [show (2.7182818286 : ℝ) ^ 4 < 55 by norm_num]
  have hpos : (0 : ℝ) < Real.exp 4 := Real.exp_pos 4
  rw [Real.exp_neg]
  rw [show 2 * (8000000 : ℝ) * (Real.exp 4)⁻¹ = (16000000 : ℝ) / Real.exp 4 by ring]
  rw [one_lt_div hpos]
  linarith

/-- **`[DKP23-E3]` Corrected Union-Bound Margin (`r ≥ 5600`):**
for every `r ≥ 5600`, `2 * (r + 1) ^ 3 < Real.exp (r / 200)`.
At `r = 5600`, `r / 200 = 28` and `2 * 5601^3 ≈ 3.514e11 < exp(28) ≈ 1.446e12`; for `r > 5600`,
`(1 + d / 5600)^3 ≤ exp(3d / 5600) ≤ exp(d / 200)` via `Real.add_one_le_exp`. -/
theorem exp_r_div_200_gt_two_cube {r : ℕ} (hr : 5600 ≤ r) :
    2 * ((r : ℝ) + 1) ^ 3 < Real.exp ((r : ℝ) / 200) := by
  set d : ℕ := r - 5600
  have hr_eq : (r : ℝ) = 5600 + (d : ℝ) := by
    have : r = 5600 + d := by omega
    exact_mod_cast this
  have hbase : 2 * (5601 : ℝ) ^ 3 < Real.exp 28 := by
    have hexp1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hexp28 : Real.exp 28 = (Real.exp 1) ^ 28 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hexp28]
    have hp28 : (2.7182818283 : ℝ) ^ 28 < (Real.exp 1) ^ 28 :=
      pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    have hnum : 2 * (5601 : ℝ) ^ 3 < (2.7182818283 : ℝ) ^ 28 := by norm_num
    linarith
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
  have hlin : ((r : ℝ) + 1) / 5601 ≤ Real.exp ((d : ℝ) / 5600) := by
    have hfrac : ((r : ℝ) + 1) / 5601 = 1 + (d : ℝ) / 5601 := by rw [hr_eq]; ring
    have hle1 : 1 + (d : ℝ) / 5601 ≤ 1 + (d : ℝ) / 5600 := by
      have hdiv : (d : ℝ) / 5601 ≤ (d : ℝ) / 5600 :=
        div_le_div_of_nonneg_left hd_nn (by norm_num) (by norm_num)
      linarith
    have hle2 : (d : ℝ) / 5600 + 1 ≤ Real.exp ((d : ℝ) / 5600) :=
      Real.add_one_le_exp ((d : ℝ) / 5600)
    linarith
  have hcubed : (((r : ℝ) + 1) / 5601) ^ 3 ≤ Real.exp ((d : ℝ) / 200) := by
    have hrnn : 0 ≤ ((r : ℝ) + 1) / 5601 := by positivity
    have hpow3 : (((r : ℝ) + 1) / 5601) ^ 3 ≤ (Real.exp ((d : ℝ) / 5600)) ^ 3 :=
      pow_le_pow_left₀ hrnn hlin 3
    have hexp_mul3 : (Real.exp ((d : ℝ) / 5600)) ^ 3 = Real.exp (3 * ((d : ℝ) / 5600)) := by
      rw [← Real.exp_nat_mul]; ring_nf
    have hexp_le : Real.exp (3 * ((d : ℝ) / 5600)) ≤ Real.exp ((d : ℝ) / 200) := by
      apply Real.exp_le_exp.mpr
      linarith
    linarith
  have h5601_pos : (0 : ℝ) < (5601 : ℝ) ^ 3 := by norm_num
  have hprod : (2 * (5601 : ℝ) ^ 3) * (((r : ℝ) + 1) / 5601) ^ 3 <
      Real.exp 28 * Real.exp ((d : ℝ) / 200) := by
    have hfac : 0 < (((r : ℝ) + 1) / 5601) ^ 3 := by positivity
    have hc1 : (2 * (5601 : ℝ) ^ 3) * (((r : ℝ) + 1) / 5601) ^ 3 <
        Real.exp 28 * (((r : ℝ) + 1) / 5601) ^ 3 :=
      mul_lt_mul_of_pos_right hbase hfac
    have hc2 : Real.exp 28 * (((r : ℝ) + 1) / 5601) ^ 3 ≤ Real.exp 28 * Real.exp ((d : ℝ) / 200) :=
      mul_le_mul_of_nonneg_left hcubed (Real.exp_pos 28).le
    exact lt_of_lt_of_le hc1 hc2
  have hlhs : (2 * (5601 : ℝ) ^ 3) * (((r : ℝ) + 1) / 5601) ^ 3 = 2 * ((r : ℝ) + 1) ^ 3 := by
    field_simp
  have hrhs : Real.exp 28 * Real.exp ((d : ℝ) / 200) = Real.exp ((r : ℝ) / 200) := by
    rw [← Real.exp_add, hr_eq]; ring_nf
  linarith

/-- Uniform distribution on the valid offsets `{0, ..., w - 1}` embedded inside `Fin W`
(`1 ≤ w ≤ W`). -/
noncomputable def unifPrefixDist (w W : ℕ) (hw1 : 1 ≤ w) (hwW : w ≤ W) : ProbDist (Fin W) where
  p u := if u.val < w then (w : ℝ)⁻¹ else 0
  nonneg u := by
    split_ifs
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact le_rfl
  sum_one := by
    have hsplit : ∑ u : Fin W, (if u.val < w then (w : ℝ)⁻¹ else 0) =
        ∑ u ∈ Finset.univ.filter (fun u : Fin W => u.val < w), (w : ℝ)⁻¹ := by
      rw [Finset.sum_filter]
    have hcard : (Finset.univ.filter (fun u : Fin W => u.val < w)).card = w := by
      have hbij : (Finset.univ.filter (fun u : Fin W => u.val < w)).card =
          (Finset.univ : Finset (Fin w)).card := by
        refine Finset.card_bij (fun u hu => ⟨u.val, (Finset.mem_filter.mp hu).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (congrArg (@Fin.val w) h))
          (fun k _ => ⟨⟨k.val, lt_of_lt_of_le k.isLt hwW⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
      exact hbij.trans (Fintype.card_fin w)
    rw [hsplit, Finset.sum_const, hcard, nsmul_eq_mul]
    have hw_ne : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_inv_cancel₀ hw_ne

/-- Points of positive mass in `unifPrefixDist w W` lie strictly below `w`. -/
theorem unifPrefixDist_lt {w W : ℕ} (hw1 : 1 ≤ w) (hwW : w ≤ W) {u : Fin W}
    (hu : 0 < (unifPrefixDist w W hw1 hwW).p u) : u.val < w := by
  dsimp only [unifPrefixDist] at hu
  split_ifs at hu with h
  · exact h
  · linarith

/-- Expectation of a `{0, 1}` Boolean indicator under `unifPrefixDist w W`. -/
theorem expect_unifPrefixDist_bool {w W : ℕ} (hw1 : 1 ≤ w) (hwW : w ≤ W) (P : ℕ → Bool) :
    expect (unifPrefixDist w W hw1 hwW) (fun u => if P u.val = true then (1 : ℝ) else 0) =
      (((Finset.range w).filter (fun u => P u = true)).card : ℝ) / (w : ℝ) := by
  unfold expect unifPrefixDist
  dsimp only
  have hsum : ∑ u : Fin W, (if u.val < w then (w : ℝ)⁻¹ else 0) * (if P u.val = true then 1 else 0) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin W => u.val < w ∧ P u.val = true), (w : ℝ)⁻¹ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases h1 : u.val < w <;> by_cases h2 : P u.val = true <;> simp [h1, h2]
  have hcard : (Finset.univ.filter (fun u : Fin W => u.val < w ∧ P u.val = true)).card =
      ((Finset.range w).filter (fun u => P u = true)).card := by
    refine Finset.card_bij (fun u _ => u.val)
      (fun u hu => by
        have hm := (Finset.mem_filter.mp hu).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm.1, hm.2⟩)
      (fun _ _ _ _ h => Fin.ext h)
      (fun k hk => by
        have hm := Finset.mem_filter.mp hk
        have hkw : k < w := Finset.mem_range.mp hm.1
        exact ⟨⟨k, lt_of_lt_of_le hkw hwW⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkw, hm.2⟩, rfl⟩)
  rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul, div_eq_mul_inv, mul_comm]

/-- Independent product distribution over uniform substack offsets `(u_0, ..., u_{m-1})`
embedded in `Fin m → Fin W` (`substackProdDist`). -/
noncomputable def substackProdDist (m W : ℕ) (choices : Fin m → ℕ)
    (h1 : ∀ j, 1 ≤ choices j) (hW : ∀ j, choices j ≤ W) : ProbDist (Fin m → Fin W) :=
  prodSeqProbDist (Fin W) m (fun j => unifPrefixDist (choices j) W (h1 j) (hW j))

private theorem prodSeqProbDist_pos_coord {α : Type*} [Fintype α] :
    ∀ (m : ℕ) (Ds : Fin m → ProbDist α) {f : Fin m → α},
      0 < (prodSeqProbDist α m Ds).p f → ∀ j : Fin m, 0 < (Ds j).p (f j)
  | 0, _, _, _, j => Fin.elim0 j
  | m + 1, Ds, f, hf, j => by
      dsimp only [prodSeqProbDist] at hf
      have h0 : 0 ≤ (Ds 0).p (f 0) := (Ds 0).nonneg _
      have hr : 0 ≤ (prodSeqProbDist α m (fun i => Ds i.succ)).p (fun i => f i.succ) :=
        (prodSeqProbDist α m _).nonneg _
      have hpos0 : 0 < (Ds 0).p (f 0) := by
        by_contra hle
        have h0eq : (Ds 0).p (f 0) = 0 := le_antisymm (not_lt.mp hle) h0
        rw [h0eq, zero_mul] at hf
        exact lt_irrefl _ hf
      have hposR : 0 < (prodSeqProbDist α m (fun i => Ds i.succ)).p (fun i => f i.succ) := by
        by_contra hle
        have hreq : (prodSeqProbDist α m (fun i => Ds i.succ)).p (fun i => f i.succ) = 0 :=
          le_antisymm (not_lt.mp hle) hr
        rw [hreq, mul_zero] at hf
        exact lt_irrefl _ hf
      cases j using Fin.cases with
      | zero => exact hpos0
      | succ k => exact prodSeqProbDist_pos_coord m (fun i => Ds i.succ) hposR k

private theorem probEvent_exists_not_of_lt_one {Ω : Type*} [Fintype Ω]
    (D : ProbDist Ω) (E : Ω → Prop) [DecidablePred E] (hlt : probEvent D E < 1) :
    ∃ ω : Ω, 0 < D.p ω ∧ ¬ E ω := by
  by_contra hall
  push Not at hall
  have heq1 : probEvent D E = 1 := by
    unfold probEvent
    calc
      ∑ ω : Ω, (if E ω then D.p ω else 0)
          = ∑ ω : Ω, D.p ω := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            by_cases hE : E ω
            · simp [hE]
            · have h0 : D.p ω = 0 := le_antisymm (not_lt.mp (fun hp => hE (hall ω hp))) (D.nonneg ω)
              simp [hE, h0]
      _ = 1 := D.sum_one
  linarith

private theorem probEvent_exists_mem_le_sum {Ω ι : Type*} [Fintype Ω] [DecidableEq ι]
    (D : ProbDist Ω) (s : Finset ι) (E : ι → Ω → Prop) [∀ i, DecidablePred (E i)] :
    probEvent D (fun ω => ∃ i ∈ s, E i ω) ≤ ∑ i ∈ s, probEvent D (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h0 : probEvent D (fun ω => ∃ i ∈ (∅ : Finset ι), E i ω) = 0 := by
        unfold probEvent; simp
      simpa using h0.le
  | @insert a s' ha ih =>
      have hsub : probEvent D (fun ω => ∃ i ∈ insert a s', E i ω) ≤
          probEvent D (fun ω => E a ω ∨ ∃ i ∈ s', E i ω) :=
        probEvent_mono D fun ω ⟨i, hi, hEi⟩ => by
          rcases Finset.mem_insert.mp hi with rfl | his
          · exact Or.inl hEi
          · exact Or.inr ⟨i, his, hEi⟩
      have hor := probEvent_or_le D (E a) (fun ω => ∃ i ∈ s', E i ω)
      rw [Finset.sum_insert ha]
      linarith

/-- **`DKP '23 Lemma 12` (`dkp23_lemma12_hoeffding_substacks`):**
Instantiates `BassilySmithShuffleSeparationCore.hoeffding_prodSeq_le` on `substackProdDist` with
the `[DKP23-E3]` `r ≥ 5600` union bound: given `m` stacks of heights in `[t, 3t)` (`t = r^2 / 100`,
`n < (r + 1)^3`, `m * t ≤ n`, `100 * r < 3 * m`) and label occurrences summing to `< t` per label
across at most `n` labels, there exists a choice of substacks `u j` of length `l = r` such that
every label occurs in strictly fewer than `m / 10` substacks (`10 * count < m`). -/
theorem dkp23_lemma12_hoeffding_substacks
    {m n t r : ℕ} (hm_pos : 1 ≤ m) (hr : 5600 ≤ r) (ht_def : t = r ^ 2 / 100)
    (hn_lt : n < (r + 1) ^ 3) (hmt : m * t ≤ n) (hm_lb : 100 * r < 3 * m)
    (stackLen : Fin m → ℕ) (hLen : ∀ j : Fin m, t ≤ stackLen j ∧ stackLen j < 3 * t)
    (lbl : (j : Fin m) → Fin (stackLen j) → ℕ) (labels : Finset ℕ) (hcard : labels.card ≤ n)
    (hlbl_cap : ∀ a ∈ labels,
      (∑ j : Fin m, ((Finset.univ : Finset (Fin (stackLen j))).filter (fun p => lbl j p = a)).card) < t) :
    ∃ u : Fin m → ℕ,
      (∀ j : Fin m, u j + r ≤ stackLen j) ∧
      (∀ a ∈ labels,
        10 * (Finset.univ.filter (fun j : Fin m =>
          ∃ q : Fin r, ∃ hq : u j + q.val < stackLen j, lbl j ⟨u j + q.val, hq⟩ = a)).card < m) := by
  classical
  have ht_ge : 313600 ≤ t := by
    rw [ht_def]
    have hr2 : 5600 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hr 2
    omega
  have hr_lt_t : r < t := by
    rw [ht_def]
    have h1 : 100 * (r + 1) ≤ r ^ 2 := by nlinarith
    omega
  have hl_pos : 1 ≤ r := by omega
  let W : ℕ := 3 * t
  let choices : Fin m → ℕ := fun j => stackLen j - r + 1
  have hch_ge : ∀ j : Fin m, t - r + 1 ≤ choices j := fun j => by
    have := (hLen j).1; dsimp only [choices]; omega
  have hch1 : ∀ j : Fin m, 1 ≤ choices j := fun j => by
    have := hch_ge j; omega
  have hchW : ∀ j : Fin m, choices j ≤ W := fun j => by
    have := (hLen j).2; dsimp only [choices, W]; omega
  let P := substackProdDist m W choices hch1 hchW
  let Ds : Fin m → ProbDist (Fin W) := fun j => unifPrefixDist (choices j) W (hch1 j) (hchW j)
  let subHas : ℕ → Fin m → ℕ → Bool := fun a j u =>
    decide (∃ q : Fin r, ∃ hq : u + q.val < stackLen j, lbl j ⟨u + q.val, hq⟩ = a)
  let X : ℕ → Fin m → Fin W → ℝ := fun a j u =>
    if subHas a j u.val = true then 1 else 0
  have hX_bds : ∀ a j u, |X a j u - expect (Ds j) (X a j)| ≤ (1 : ℝ) := by
    intro a j u
    have hX01 : 0 ≤ X a j u ∧ X a j u ≤ 1 := by
      dsimp only [X]; split_ifs <;> norm_num
    have hE_nn : 0 ≤ expect (Ds j) (X a j) := by
      unfold expect
      refine Finset.sum_nonneg fun ω _ => mul_nonneg ((Ds j).nonneg ω) ?_
      dsimp only [X]; split_ifs <;> norm_num
    have hE_le1 : expect (Ds j) (X a j) ≤ 1 := by
      calc expect (Ds j) (X a j) ≤ expect (Ds j) (fun _ => (1 : ℝ)) :=
            expect_le_expect (Ds j) fun ω => by dsimp only [X]; split_ifs <;> norm_num
        _ = 1 := expect_const (Ds j) 1
    rw [abs_le]
    constructor <;> linarith
  have hbad_single : ∀ a ∈ labels,
      probEvent P (fun f : Fin m → Fin W =>
        m ≤ 10 * (Finset.univ.filter (fun j : Fin m => subHas a j (f j).val = true)).card) ≤
        2 * Real.exp (-((r : ℝ) / 200)) := by
    intro a ha
    let η : ℝ := 11 * (r : ℝ) / 10
    have hη_nn : 0 ≤ η := by positivity
    have hmu_le : ∑ j : Fin m, expect (Ds j) (X a j) ≤ η := by
      have hcoord : ∀ j : Fin m,
          ((Finset.range (choices j)).filter (fun u => subHas a j u = true)).card ≤
            r * ((Finset.univ : Finset (Fin (stackLen j))).filter (fun p => lbl j p = a)).card := by
        intro j
        let posSet := (Finset.univ : Finset (Fin (stackLen j))).filter (fun p => lbl j p = a)
        let cover := posSet.biUnion fun p => (Finset.range r).image fun q => p.val - q
        have hsub : (Finset.range (choices j)).filter (fun u => subHas a j u = true) ⊆ cover := by
          intro u hu
          have hmem := Finset.mem_filter.mp hu
          have hsub_u : ∃ q : Fin r, ∃ hq : u + q.val < stackLen j, lbl j ⟨u + q.val, hq⟩ = a := by
            simpa [subHas] using hmem.2
          rcases hsub_u with ⟨q, hq, hlbl⟩
          rw [Finset.mem_biUnion]
          refine ⟨⟨u + q.val, hq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlbl⟩, ?_⟩
          rw [Finset.mem_image]
          refine ⟨q.val, Finset.mem_range.mpr q.isLt, ?_⟩
          change u + q.val - q.val = u
          omega
        calc
          ((Finset.range (choices j)).filter (fun u => subHas a j u = true)).card
              ≤ cover.card := Finset.card_le_card hsub
          _ ≤ ∑ _p ∈ posSet, ((Finset.range r).image (fun q => _p.val - q)).card :=
                Finset.card_biUnion_le
          _ ≤ ∑ _p ∈ posSet, r :=
                Finset.sum_le_sum fun _ _ => le_trans Finset.card_image_le (by simp)
          _ = r * posSet.card := by simp [Finset.sum_const, mul_comm]
      have hden_pos : (0 : ℝ) < ((t - r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t - r + 1)
      have hsum_nat : (∑ j : Fin m,
          ((Finset.range (choices j)).filter (fun u => subHas a j u = true)).card) ≤ r * t := by
        calc
          ∑ j : Fin m, ((Finset.range (choices j)).filter (fun u => subHas a j u = true)).card
              ≤ ∑ j : Fin m, r * ((Finset.univ : Finset (Fin (stackLen j))).filter
                  (fun p => lbl j p = a)).card := Finset.sum_le_sum fun j _ => hcoord j
          _ = r * ∑ j : Fin m, ((Finset.univ : Finset (Fin (stackLen j))).filter
                  (fun p => lbl j p = a)).card := (Finset.mul_sum _ _ _).symm
          _ ≤ r * t := Nat.mul_le_mul_left r (hlbl_cap a ha).le
      have hratio : ((r * t : ℕ) : ℝ) / ((t - r + 1 : ℕ) : ℝ) ≤ η := by
        rw [div_le_iff₀ hden_pos]
        dsimp only [η]
        have hr_le_t : r ≤ t := hr_lt_t.le
        have hnat_ineq : 10 * r * t ≤ 11 * r * (t - r + 1) := by
          have hr56 : 11 * (r - 1) ≤ t := by
            rw [ht_def]
            have h11 : 100 * (11 * (r - 1)) ≤ 1100 * r := by omega
            have hr2 : 1100 * r ≤ r * r := Nat.mul_le_mul_right r (by omega)
            have hsq : r * r = r ^ 2 := (sq r).symm
            omega
          have h1 : 10 * t ≤ 11 * (t - r + 1) := by omega
          nlinarith
        have hreal : (10 : ℝ) * (r : ℝ) * (t : ℝ) ≤ 11 * (r : ℝ) * ((t - r + 1 : ℕ) : ℝ) := by
          exact_mod_cast hnat_ineq
        have hr_eq_nat : ((r * t : ℕ) : ℝ) = (r : ℝ) * (t : ℝ) := by push_cast; rfl
        rw [hr_eq_nat]
        linarith
      calc
        ∑ j : Fin m, expect (Ds j) (X a j)
            = ∑ j : Fin m,
                (((Finset.range (choices j)).filter (fun u => subHas a j u = true)).card : ℝ) /
                  (choices j : ℝ) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              exact expect_unifPrefixDist_bool (hch1 j) (hchW j) (subHas a j)
        _ ≤ ∑ j : Fin m,
              (((Finset.range (choices j)).filter (fun u => subHas a j u = true)).card : ℝ) /
                ((t - r + 1 : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun j _ => ?_
              refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos ?_
              exact_mod_cast hch_ge j
        _ = ((∑ j : Fin m,
              ((Finset.range (choices j)).filter (fun u => subHas a j u = true)).card : ℕ) : ℝ) /
                ((t - r + 1 : ℕ) : ℝ) := by
              rw [← Finset.sum_div]; push_cast; rfl
        _ ≤ ((r * t : ℕ) : ℝ) / ((t - r + 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hsum_nat) hden_pos.le
        _ ≤ η := hratio
    have hhoeff := hoeffding_prodSeq_le hm_pos Ds (X a) (B := 1) (η := η) zero_lt_one hη_nn
      (hX_bds a)
    have hmono : probEvent P (fun f : Fin m → Fin W =>
        m ≤ 10 * (Finset.univ.filter (fun j : Fin m => subHas a j (f j).val = true)).card) ≤
        probEvent P (fun f : Fin m → Fin W =>
          η ≤ |∑ j : Fin m, (X a j (f j) - expect (Ds j) (X a j))|) := by
      refine probEvent_mono P fun f hf => ?_
      have hf_r : (m : ℝ) / 10 ≤
          ((Finset.univ.filter (fun j : Fin m => subHas a j (f j).val = true)).card : ℝ) := by
        have h10 : (m : ℝ) ≤ 10 * ((Finset.univ.filter (fun j : Fin m =>
            subHas a j (f j).val = true)).card : ℝ) := by exact_mod_cast hf
        linarith
      have hsum_X : (∑ j : Fin m, X a j (f j)) =
          ((Finset.univ.filter (fun j : Fin m => subHas a j (f j).val = true)).card : ℝ) := by
        dsimp only [X]
        simp only [Finset.sum_boole]
      have hm_lb_r : (100 : ℝ) * (r : ℝ) < 3 * (m : ℝ) := by exact_mod_cast hm_lb
      have hdiff : η ≤ (m : ℝ) / 10 - η := by
        dsimp only [η]; linarith
      have hge_diff : η ≤ ∑ j : Fin m, (X a j (f j) - expect (Ds j) (X a j)) := by
        rw [Finset.sum_sub_distrib, hsum_X]
        linarith
      exact le_trans hge_diff (le_abs_self _)
    have hm_ub_nat : m ≤ 101 * r := by
      have h100t : r ^ 2 - 99 ≤ 100 * t := by rw [ht_def]; omega
      have hlt_pow : (r + 1) ^ 3 < 101 * r * t := by
        have h100t_ge : r ^ 2 ≤ 100 * t + 99 := by omega
        have hc : 100 * (r + 1) ^ 3 < 101 * r * (100 * t) := by
          have hr2_ge : 100 * (r + 1) ^ 3 + 9999 * r < 101 * r * r ^ 2 := by nlinarith
          nlinarith
        nlinarith
      have hmt_lt : m * t < 101 * r * t := lt_of_le_of_lt (le_trans hmt hn_lt.le) hlt_pow
      exact (Nat.lt_of_mul_lt_mul_right hmt_lt).le
    have hexp_mon : Real.exp (-η ^ 2 / (2 * (m : ℝ) * (1 : ℝ) ^ 2)) ≤ Real.exp (-((r : ℝ) / 200)) := by
      apply Real.exp_le_exp.mpr
      have hm_ub_r : (m : ℝ) ≤ 101 * (r : ℝ) := by exact_mod_cast hm_ub_nat
      have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hr_pos_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hl_pos
      rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (by norm_num) (by positivity)]
      dsimp only [η]
      nlinarith
    have hmul_exp : 2 * Real.exp (-η ^ 2 / (2 * (m : ℝ) * (1 : ℝ) ^ 2)) ≤
        2 * Real.exp (-((r : ℝ) / 200)) :=
      mul_le_mul_of_nonneg_left hexp_mon (by norm_num)
    exact le_trans hmono (le_trans hhoeff hmul_exp)
  have hprob_lt : probEvent P (fun f : Fin m → Fin W =>
      ∃ a ∈ labels, m ≤ 10 * (Finset.univ.filter (fun j : Fin m => subHas a j (f j).val = true)).card) <
      1 := by
    have hunion := probEvent_exists_mem_le_sum P labels (fun a f =>
      m ≤ 10 * (Finset.univ.filter (fun j : Fin m => subHas a j (f j).val = true)).card)
    have hsum_bd : ∑ a ∈ labels, probEvent P (fun f : Fin m → Fin W =>
        m ≤ 10 * (Finset.univ.filter (fun j : Fin m => subHas a j (f j).val = true)).card) ≤
        (labels.card : ℝ) * (2 * Real.exp (-((r : ℝ) / 200))) := by
      calc
        ∑ a ∈ labels, probEvent P _
            ≤ ∑ _a ∈ labels, (2 * Real.exp (-((r : ℝ) / 200))) := Finset.sum_le_sum hbad_single
        _ = (labels.card : ℝ) * (2 * Real.exp (-((r : ℝ) / 200))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_lt : ((labels.card : ℝ) * (2 * Real.exp (-((r : ℝ) / 200)))) < 1 := by
      have hexp := exp_r_div_200_gt_two_cube hr
      have hcard_r : (labels.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard
      have hn_r : (n : ℝ) < ((r : ℝ) + 1) ^ 3 := by exact_mod_cast hn_lt
      have hlt_pow : (labels.card : ℝ) < ((r : ℝ) + 1) ^ 3 := lt_of_le_of_lt hcard_r hn_r
      have hexp_pos : 0 < Real.exp ((r : ℝ) / 200) := Real.exp_pos _
      rw [Real.exp_neg]
      have hle_prod : (labels.card : ℝ) * (2 * (Real.exp ((r : ℝ) / 200))⁻¹) <
          (2 * ((r : ℝ) + 1) ^ 3) * (Real.exp ((r : ℝ) / 200))⁻¹ := by
        have hpos_inv : 0 < 2 * (Real.exp ((r : ℝ) / 200))⁻¹ := by positivity
        calc
          (labels.card : ℝ) * (2 * (Real.exp ((r : ℝ) / 200))⁻¹)
              < ((r : ℝ) + 1) ^ 3 * (2 * (Real.exp ((r : ℝ) / 200))⁻¹) :=
                mul_lt_mul_of_pos_right hlt_pow hpos_inv
          _ = (2 * ((r : ℝ) + 1) ^ 3) * (Real.exp ((r : ℝ) / 200))⁻¹ := by ring
      have hlt1 : (2 * ((r : ℝ) + 1) ^ 3) * (Real.exp ((r : ℝ) / 200))⁻¹ < 1 := by
        rw [← div_eq_mul_inv, div_lt_one hexp_pos]
        exact hexp
      exact lt_trans hle_prod hlt1
    exact lt_of_le_of_lt (le_trans hunion hsum_bd) hcard_lt
  rcases probEvent_exists_not_of_lt_one P _ hprob_lt with ⟨f, hf_pos, hgood⟩
  have hsupp : ∀ j : Fin m, (f j).val < choices j := fun j =>
    unifPrefixDist_lt (hch1 j) (hchW j) (prodSeqProbDist_pos_coord m Ds hf_pos j)
  refine ⟨fun j => (f j).val, ?_, ?_⟩
  · intro j
    have hlt := hsupp j
    dsimp only [choices] at hlt
    have htl := (hLen j).1
    change (f j).val + r ≤ stackLen j
    omega
  · intro a ha
    push Not at hgood
    have hlt := hgood a ha
    simpa [subHas] using hlt

/-- State of the deterministic greedy removal game on `m` substacks of height `l`:
`popped j` cubes have already been taken from substack `j`, leaving `l - popped j ≥ 1` cubes
(`popped j < l`, since taking the last cube is prohibited). -/
structure SecondCubesState (m l : ℕ) where
  -- Number of cubes popped so far inside substack `j`.
  popped : Fin m → ℕ
  -- Every substack retains at least one cube (`popped j < l`).
  popped_lt : ∀ j : Fin m, popped j < l

/-- Initial state with `0` cubes popped from every substack (`1 ≤ l`). -/
def SecondCubesState.init (m l : ℕ) (hl : 1 ≤ l) : SecondCubesState m l where
  popped _ := 0
  popped_lt _ := hl

/-- Total popped count of label `i` (`baseCnt i` above-substack removals plus in-substack pops). -/
def scTotalPopped {m l : ℕ} (subLbl : Fin m → Fin l → ℕ) (baseCnt : ℕ → ℕ)
    (st : SecondCubesState m l) (i : ℕ) : ℕ :=
  baseCnt i + ∑ j : Fin m,
    ((Finset.univ : Finset (Fin l)).filter (fun q => q.val < st.popped j ∧ subLbl j q = i)).card

/-- Top label exposed on substack `j` in state `st`. -/
def scTopLabel {m l : ℕ} (subLbl : Fin m → Fin l → ℕ) (st : SecondCubesState m l) (j : Fin m) : ℕ :=
  subLbl j ⟨st.popped j, st.popped_lt j⟩

/-- Top color exposed by substack `j` in state `st` under color oracle `colAt`. -/
def scTopColor {m l : ℕ} (subLbl : Fin m → Fin l → ℕ) (baseCnt : ℕ → ℕ)
    (colAt : ℕ → ℕ → ℕ) (st : SecondCubesState m l) (j : Fin m) : ℕ :=
  let i := scTopLabel subLbl st j
  colAt i (scTotalPopped subLbl baseCnt st i)

/-- Set of accessible colors `S` across all `m` substacks in state `st`. -/
def scAccessibleColors {m l : ℕ} (subLbl : Fin m → Fin l → ℕ) (baseCnt : ℕ → ℕ)
    (colAt : ℕ → ℕ → ℕ) (st : SecondCubesState m l) : Finset ℕ :=
  Finset.univ.image (scTopColor subLbl baseCnt colAt st)

/-- Set of exhausted substacks (only `1` cube remaining: `st.popped j + 1 = l`). -/
def scExhaustedSubstacks {m l : ℕ} (st : SecondCubesState m l) : Finset (Fin m) :=
  Finset.univ.filter (fun j => l ≤ st.popped j + 1)

/-- Popping the top cube of substack `jStar` (`st.popped jStar + 1 < l`). -/
def scPopAt {m l : ℕ} (st : SecondCubesState m l) (jStar : Fin m)
    (hj : st.popped jStar + 1 < l) : SecondCubesState m l where
  popped := Function.update st.popped jStar (st.popped jStar + 1)
  popped_lt j := by
    by_cases h : j = jStar
    · subst h; simpa using hj
    · rw [Function.update_of_ne h]; exact st.popped_lt j

/-- Updating `st` by popping `jStar` increments `scTotalPopped` strictly at `scTopLabel st jStar`
and leaves all other labels unchanged. -/
theorem scTotalPopped_popAt {m l : ℕ} (subLbl : Fin m → Fin l → ℕ) (baseCnt : ℕ → ℕ)
    (st : SecondCubesState m l) (jStar : Fin m) (hj : st.popped jStar + 1 < l) (i : ℕ) :
    scTotalPopped subLbl baseCnt (scPopAt st jStar hj) i =
      scTotalPopped subLbl baseCnt st i +
        (if i = scTopLabel subLbl st jStar then 1 else 0) := by
  classical
  dsimp only [scTotalPopped, scPopAt, scTopLabel]
  have hterm : ∀ j : Fin m, j ≠ jStar →
      ((Finset.univ : Finset (Fin l)).filter (fun q =>
        q.val < Function.update st.popped jStar (st.popped jStar + 1) j ∧
        subLbl j q = i)).card =
      ((Finset.univ : Finset (Fin l)).filter (fun q => q.val < st.popped j ∧ subLbl j q = i)).card :=
    fun j hne => by rw [Function.update_of_ne hne]
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin m))
    (fun j => ((Finset.univ : Finset (Fin l)).filter (fun q =>
      q.val < Function.update st.popped jStar (st.popped jStar + 1) j ∧ subLbl j q = i)).card)
    (Finset.mem_univ jStar)
  have hsplit0 := Finset.add_sum_erase (Finset.univ : Finset (Fin m))
    (fun j => ((Finset.univ : Finset (Fin l)).filter (fun q =>
      q.val < st.popped j ∧ subLbl j q = i)).card)
    (Finset.mem_univ jStar)
  have hrest_eq : ∑ j ∈ Finset.univ.erase jStar,
      ((Finset.univ : Finset (Fin l)).filter (fun q =>
        q.val < Function.update st.popped jStar (st.popped jStar + 1) j ∧ subLbl j q = i)).card =
      ∑ j ∈ Finset.univ.erase jStar,
        ((Finset.univ : Finset (Fin l)).filter (fun q =>
          q.val < st.popped j ∧ subLbl j q = i)).card :=
    Finset.sum_congr rfl fun j hj_mem => hterm j (Finset.mem_erase.mp hj_mem).1
  have hstar_card :
      ((Finset.univ : Finset (Fin l)).filter (fun q =>
        q.val < Function.update st.popped jStar (st.popped jStar + 1) jStar ∧
        subLbl jStar q = i)).card =
      ((Finset.univ : Finset (Fin l)).filter (fun q =>
        q.val < st.popped jStar ∧ subLbl jStar q = i)).card +
        (if i = subLbl jStar ⟨st.popped jStar, st.popped_lt jStar⟩ then 1 else 0) := by
    rw [Function.update_self]
    let qStar : Fin l := ⟨st.popped jStar, st.popped_lt jStar⟩
    let S0 := (Finset.univ : Finset (Fin l)).filter
      (fun q => q.val < st.popped jStar ∧ subLbl jStar q = i)
    let S1 := (Finset.univ : Finset (Fin l)).filter
      (fun q => q.val < st.popped jStar + 1 ∧ subLbl jStar q = i)
    change S1.card = S0.card + (if i = subLbl jStar qStar then 1 else 0)
    by_cases hi : i = subLbl jStar qStar
    · simp only [hi, ↓reduceIte]
      have hins : S1 = insert qStar S0 := by
        ext q
        simp only [S1, S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hq, hsub⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hlt | heq
          · exact Or.inr ⟨hlt, hsub⟩
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | ⟨hlt, hsub⟩)
          · exact ⟨Nat.lt_succ_self _, hi.symm⟩
          · exact ⟨Nat.lt_succ_of_lt hlt, hsub⟩
      have hnot : qStar ∉ S0 := by
        simp [S0, qStar]
      rw [hins, Finset.card_insert_of_notMem hnot]
    · simp only [hi, ↓reduceIte, add_zero]
      have heqS : S1 = S0 := by
        ext q
        simp only [S1, S0, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hq, hsub⟩
          refine ⟨?_, hsub⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hlt | heq
          · exact hlt
          · have hqeq : q = qStar := Fin.ext heq
            subst hqeq
            exact absurd hsub.symm hi
        · rintro ⟨hlt, hsub⟩
          exact ⟨Nat.lt_succ_of_lt hlt, hsub⟩
      rw [heqS]
  calc
    baseCnt i + ∑ j : Fin m,
        ((Finset.univ : Finset (Fin l)).filter (fun q =>
          q.val < Function.update st.popped jStar (st.popped jStar + 1) j ∧
          subLbl j q = i)).card
        = baseCnt i + (((Finset.univ : Finset (Fin l)).filter (fun q =>
            q.val < Function.update st.popped jStar (st.popped jStar + 1) jStar ∧
            subLbl jStar q = i)).card +
            ∑ j ∈ Finset.univ.erase jStar, ((Finset.univ : Finset (Fin l)).filter (fun q =>
              q.val < Function.update st.popped jStar (st.popped jStar + 1) j ∧
              subLbl j q = i)).card) := by rw [← hsplit]
    _ = baseCnt i + (((Finset.univ : Finset (Fin l)).filter (fun q =>
            q.val < st.popped jStar ∧ subLbl jStar q = i)).card +
            (if i = subLbl jStar ⟨st.popped jStar, st.popped_lt jStar⟩ then 1 else 0) +
            ∑ j ∈ Finset.univ.erase jStar, ((Finset.univ : Finset (Fin l)).filter (fun q =>
              q.val < st.popped j ∧ subLbl j q = i)).card) := by rw [hstar_card, hrest_eq]
    _ = baseCnt i + ∑ j : Fin m,
            ((Finset.univ : Finset (Fin l)).filter (fun q => q.val < st.popped j ∧ subLbl j q = i)).card +
          (if i = subLbl jStar ⟨st.popped jStar, st.popped_lt jStar⟩ then 1 else 0) := by
          have hs' : ((Finset.univ : Finset (Fin l)).filter (fun q =>
              q.val < st.popped jStar ∧ subLbl jStar q = i)).card +
              ∑ j ∈ Finset.univ.erase jStar, ((Finset.univ : Finset (Fin l)).filter (fun q =>
                q.val < st.popped j ∧ subLbl j q = i)).card =
              ∑ j : Fin m, ((Finset.univ : Finset (Fin l)).filter (fun q =>
                q.val < st.popped j ∧ subLbl j q = i)).card := hsplit0
          linarith

/-- Single greedy step invariant on `SecondCubesState`:
assuming every label appears in `< m / 10` substacks, whenever `5 * exhausted.card ≤ 4 * m`,
there exists a non-exhausted substack `jStar` whose pop gives:
- if `3 ≤ S.card`: `(S.card - 1) ≤ S'.card` (in fact `S.erase (scTopColor st jStar) ⊆ S'`),
- if `S.card ≤ 2`: `S ⊆ S'` (strictly preserving all accessible colors). -/
theorem sc_greedy_step_exists {m l : ℕ} (_hl : 2 ≤ l)
    (subLbl : Fin m → Fin l → ℕ) (baseCnt : ℕ → ℕ) (colAt : ℕ → ℕ → ℕ)
    (hsparse : ∀ a : ℕ,
      10 * (Finset.univ.filter (fun j : Fin m => ∃ q : Fin l, subLbl j q = a)).card < m)
    (st : SecondCubesState m l) (hcap : 5 * (scExhaustedSubstacks st).card ≤ 4 * m) :
    ∃ (jStar : Fin m) (hj : st.popped jStar + 1 < l),
      let st' := scPopAt st jStar hj
      (3 ≤ (scAccessibleColors subLbl baseCnt colAt st).card →
        (scAccessibleColors subLbl baseCnt colAt st).erase (scTopColor subLbl baseCnt colAt st jStar) ⊆
          scAccessibleColors subLbl baseCnt colAt st') ∧
      ((scAccessibleColors subLbl baseCnt colAt st).card ≤ 2 →
        scAccessibleColors subLbl baseCnt colAt st ⊆
          scAccessibleColors subLbl baseCnt colAt st') := by
  classical
  have hm_pos : 1 ≤ m := by
    have h0 := hsparse 0
    omega
  have hexh_lt : (scExhaustedSubstacks st).card < m := by
    omega
  have hkeep_color : ∀ (jStar : Fin m) (hj : st.popped jStar + 1 < l) (k : Fin m),
      scTopLabel subLbl st k ≠ scTopLabel subLbl st jStar →
      scTopColor subLbl baseCnt colAt (scPopAt st jStar hj) k =
        scTopColor subLbl baseCnt colAt st k := by
    intro jStar hj k hne
    have hkj : k ≠ jStar := fun heq => hne (by subst heq; rfl)
    have htop_eq : scTopLabel subLbl (scPopAt st jStar hj) k = scTopLabel subLbl st k := by
      simp only [scTopLabel, scPopAt, Function.update_of_ne hkj]
    dsimp only [scTopColor]
    rw [htop_eq, scTotalPopped_popAt subLbl baseCnt st jStar hj]
    split_ifs with heq
    · exact absurd heq hne
    · rw [add_zero]
  by_cases h3 : 3 ≤ (scAccessibleColors subLbl baseCnt colAt st).card
  · have hex_j : ∃ jStar : Fin m, jStar ∉ scExhaustedSubstacks st := by
      by_contra hnone
      push Not at hnone
      have huniv : scExhaustedSubstacks st = Finset.univ :=
        Finset.eq_univ_iff_forall.mpr hnone
      rw [huniv, Finset.card_univ, Fintype.card_fin] at hexh_lt
      exact lt_irrefl m hexh_lt
    rcases hex_j with ⟨jStar, hj_not⟩
    have hj_lt : st.popped jStar + 1 < l := by
      simp only [scExhaustedSubstacks, Finset.mem_filter, Finset.mem_univ, true_and,
        not_le] at hj_not
      exact hj_not
    refine ⟨jStar, hj_lt, fun _ c hc => ?_, fun hle2 => by omega⟩
    rcases Finset.mem_erase.mp hc with ⟨hc_ne, hc_acc⟩
    rcases Finset.mem_image.mp hc_acc with ⟨k, _, rfl⟩
    have hlbl_ne : scTopLabel subLbl st k ≠ scTopLabel subLbl st jStar := by
      intro heq
      apply hc_ne
      dsimp only [scTopColor]
      rw [heq]
    dsimp only [scAccessibleColors]
    rw [Finset.mem_image]
    refine ⟨k, Finset.mem_univ _, hkeep_color jStar hj_lt k hlbl_ne⟩
  · have hle2 : (scAccessibleColors subLbl baseCnt colAt st).card ≤ 2 := by omega
    let S := scAccessibleColors subLbl baseCnt colAt st
    let pickStack : ℕ → Fin m := fun c =>
      if hc : c ∈ S then Classical.choose (Finset.mem_image.mp hc) else ⟨0, hm_pos⟩
    have hpick_spec : ∀ c ∈ S, scTopColor subLbl baseCnt colAt st (pickStack c) = c := fun c hc => by
      dsimp only [pickStack]; simp only [hc, ↓reduceDIte]
      exact (Classical.choose_spec (Finset.mem_image.mp hc)).2
    let witnesses : Finset (Fin m) := S.image pickStack
    have hwit_card : witnesses.card ≤ 2 := le_trans Finset.card_image_le hle2
    let bannedLabels : Finset ℕ := witnesses.image (scTopLabel subLbl st)
    have hban_lbl_card : bannedLabels.card ≤ 2 := le_trans Finset.card_image_le hwit_card
    let hitSet : ℕ → Finset (Fin m) := fun a =>
      Finset.univ.filter (fun j : Fin m => ∃ q : Fin l, subLbl j q = a)
    let bannedStacks : Finset (Fin m) := bannedLabels.biUnion hitSet
    have hban_lt : 5 * bannedStacks.card < m := by
      have hsum_ban : bannedStacks.card ≤ ∑ a ∈ bannedLabels, (hitSet a).card :=
        Finset.card_biUnion_le
      have h10 : 10 * bannedStacks.card ≤ ∑ a ∈ bannedLabels, 10 * (hitSet a).card := by
        rw [← Finset.mul_sum]
        exact Nat.mul_le_mul_left 10 hsum_ban
      have hbound : ∑ a ∈ bannedLabels, 10 * (hitSet a).card ≤ bannedLabels.card * (m - 1) := by
        calc
          ∑ a ∈ bannedLabels, 10 * (hitSet a).card
              ≤ ∑ _a ∈ bannedLabels, (m - 1) := by
                refine Finset.sum_le_sum fun a _ => ?_
                exact Nat.le_sub_one_of_lt (hsparse a)
          _ = bannedLabels.card * (m - 1) := by rw [Finset.sum_const, smul_eq_mul]
      have h2m : bannedLabels.card * (m - 1) ≤ 2 * (m - 1) :=
        Nat.mul_le_mul_right _ hban_lbl_card
      omega
    have hunion_lt : (scExhaustedSubstacks st ∪ bannedStacks).card < m := by
      have hcu := Finset.card_union_le (scExhaustedSubstacks st) bannedStacks
      omega
    have hex_j : ∃ jStar : Fin m, jStar ∉ scExhaustedSubstacks st ∪ bannedStacks := by
      by_contra hnone
      push Not at hnone
      have huniv : scExhaustedSubstacks st ∪ bannedStacks = Finset.univ :=
        Finset.eq_univ_iff_forall.mpr hnone
      rw [huniv, Finset.card_univ, Fintype.card_fin] at hunion_lt
      exact lt_irrefl m hunion_lt
    rcases hex_j with ⟨jStar, hj_not⟩
    rw [Finset.mem_union, not_or] at hj_not
    have hj_lt : st.popped jStar + 1 < l := by
      simp only [scExhaustedSubstacks, Finset.mem_filter, Finset.mem_univ, true_and,
        not_le] at hj_not
      exact hj_not.1
    refine ⟨jStar, hj_lt, fun h3' => by omega, fun _ c hc => ?_⟩
    let k := pickStack c
    have hk_wit : k ∈ witnesses := Finset.mem_image.mpr ⟨c, hc, rfl⟩
    have hk_lbl_ban : scTopLabel subLbl st k ∈ bannedLabels :=
      Finset.mem_image.mpr ⟨k, hk_wit, rfl⟩
    have hj_not_ban : jStar ∉ bannedStacks := hj_not.2
    have hlbl_ne : scTopLabel subLbl st k ≠ scTopLabel subLbl st jStar := by
      intro heq
      apply hj_not_ban
      rw [Finset.mem_biUnion]
      refine ⟨scTopLabel subLbl st k, hk_lbl_ban, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      exact ⟨⟨st.popped jStar, st.popped_lt jStar⟩, heq.symm⟩
    dsimp only [scAccessibleColors]
    rw [Finset.mem_image]
    refine ⟨k, Finset.mem_univ _, ?_⟩
    rw [hkeep_color jStar hj_lt k hlbl_ne, hpick_spec c hc]

/-- Deterministic greedy removal run of length `T := ((4 * m) / 5 + 1) * (l - 1)` on `SecondCubes`:
produces trajectories `traj : ℕ → SecondCubesState m l` and `chosen : ℕ → Fin m` where every
step `a < T` pops `(chosen a)`, maintaining `|S| ≥ 2` permanently after at most `colCap` steps
whenever no single color can serve more than `colCap` consecutive `{c₀}` pops. -/
theorem secondCubes_greedy_run {m l : ℕ} (hm : 1 ≤ m) (hl : 2 ≤ l)
    (subLbl : Fin m → Fin l → ℕ) (baseCnt : ℕ → ℕ) (colAt : ℕ → ℕ → ℕ)
    (hsparse : ∀ a : ℕ,
      10 * (Finset.univ.filter (fun j : Fin m => ∃ q : Fin l, subLbl j q = a)).card < m) :
    ∃ (traj : ℕ → SecondCubesState m l) (chosen : ℕ → Fin m),
      traj 0 = SecondCubesState.init m l (by omega) ∧
      (∀ a : ℕ, a < ((4 * m) / 5 + 1) * (l - 1) →
        ∃ hj : (traj a).popped (chosen a) + 1 < l,
          traj (a + 1) = scPopAt (traj a) (chosen a) hj ∧
          (3 ≤ (scAccessibleColors subLbl baseCnt colAt (traj a)).card →
            (scAccessibleColors subLbl baseCnt colAt (traj a)).erase
              (scTopColor subLbl baseCnt colAt (traj a) (chosen a)) ⊆
              scAccessibleColors subLbl baseCnt colAt (traj (a + 1))) ∧
          ((scAccessibleColors subLbl baseCnt colAt (traj a)).card ≤ 2 →
            scAccessibleColors subLbl baseCnt colAt (traj a) ⊆
              scAccessibleColors subLbl baseCnt colAt (traj (a + 1)))) := by
  classical
  let T : ℕ := ((4 * m) / 5 + 1) * (l - 1)
  let stepFn : (st : SecondCubesState m l) → (SecondCubesState m l × Fin m) := fun st =>
    if h : 5 * (scExhaustedSubstacks st).card ≤ 4 * m then
      let jStar := Classical.choose (sc_greedy_step_exists hl subLbl baseCnt colAt hsparse st h)
      let hj := Classical.choose (Classical.choose_spec
        (sc_greedy_step_exists hl subLbl baseCnt colAt hsparse st h))
      (scPopAt st jStar hj, jStar)
    else
      (st, ⟨0, hm⟩)
  let traj : ℕ → SecondCubesState m l := fun a =>
    Nat.rec (SecondCubesState.init m l (by omega)) (fun _ st => (stepFn st).1) a
  let chosen : ℕ → Fin m := fun a => (stepFn (traj a)).2
  have htraj_succ : ∀ a : ℕ, traj (a + 1) = (stepFn (traj a)).1 := fun _ => rfl
  have hsum_step : ∀ st : SecondCubesState m l,
      (h : 5 * (scExhaustedSubstacks st).card ≤ 4 * m) →
      ∑ j : Fin m, (stepFn st).1.popped j = (∑ j : Fin m, st.popped j) + 1 := by
    intro st h
    dsimp only [stepFn]
    simp only [h, ↓reduceDIte]
    let jStar := Classical.choose (sc_greedy_step_exists hl subLbl baseCnt colAt hsparse st h)
    let hj := Classical.choose (Classical.choose_spec
      (sc_greedy_step_exists hl subLbl baseCnt colAt hsparse st h))
    have hs1 := Finset.add_sum_erase (Finset.univ : Finset (Fin m))
      (fun j => (scPopAt st jStar hj).popped j) (Finset.mem_univ jStar)
    have hs0 := Finset.add_sum_erase (Finset.univ : Finset (Fin m)) st.popped (Finset.mem_univ jStar)
    have hrest : ∑ j ∈ Finset.univ.erase jStar, (scPopAt st jStar hj).popped j =
        ∑ j ∈ Finset.univ.erase jStar, st.popped j :=
      Finset.sum_congr rfl fun j hj_mem => by
        simp only [scPopAt, Function.update_of_ne (Finset.mem_erase.mp hj_mem).1]
    have hhead : (scPopAt st jStar hj).popped jStar = st.popped jStar + 1 := by
      simp [scPopAt]
    calc
      ∑ j : Fin m, (scPopAt st jStar hj).popped j
          = (scPopAt st jStar hj).popped jStar +
              ∑ j ∈ Finset.univ.erase jStar, (scPopAt st jStar hj).popped j := hs1.symm
      _ = st.popped jStar + 1 + ∑ j ∈ Finset.univ.erase jStar, st.popped j := by
            rw [hhead, hrest]
      _ = (st.popped jStar + ∑ j ∈ Finset.univ.erase jStar, st.popped j) + 1 := by omega
      _ = (∑ j : Fin m, st.popped j) + 1 := by rw [hs0]
  have hinv : ∀ a : ℕ, a ≤ T →
      (∑ j : Fin m, (traj a).popped j) = a ∧
      (a < T → 5 * (scExhaustedSubstacks (traj a)).card ≤ 4 * m) := by
    intro a ha
    induction a with
    | zero =>
        refine ⟨by simp [traj, SecondCubesState.init], fun _ => ?_⟩
        have hemp : scExhaustedSubstacks (traj 0) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro j hj
          simp only [scExhaustedSubstacks, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hp0 : (traj 0).popped j = 0 := rfl
          rw [hp0] at hj
          omega
        rw [hemp, Finset.card_empty]
        simp
    | succ k ih =>
        have hk_lt : k < T := Nat.lt_of_succ_le ha
        rcases ih (Nat.le_of_lt hk_lt) with ⟨hsum_k, hcap_k⟩
        have hcap_k' := hcap_k hk_lt
        have hsum_next : ∑ j : Fin m, (traj (k + 1)).popped j = k + 1 := by
          rw [htraj_succ, hsum_step (traj k) hcap_k', hsum_k]
        refine ⟨hsum_next, fun hk1_lt => ?_⟩
        have hle_sum : (scExhaustedSubstacks (traj (k + 1))).card * (l - 1) ≤
            ∑ j : Fin m, (traj (k + 1)).popped j := by
          calc
            (scExhaustedSubstacks (traj (k + 1))).card * (l - 1)
                = ∑ _j ∈ scExhaustedSubstacks (traj (k + 1)), (l - 1) := by
                    rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ j ∈ scExhaustedSubstacks (traj (k + 1)), (traj (k + 1)).popped j := by
                  refine Finset.sum_le_sum fun j hj_exh => ?_
                  simp only [scExhaustedSubstacks, Finset.mem_filter, Finset.mem_univ, true_and] at hj_exh
                  omega
            _ ≤ ∑ j : Fin m, (traj (k + 1)).popped j :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        have hl1_pos : 0 < l - 1 := by omega
        have hlt_prod : (scExhaustedSubstacks (traj (k + 1))).card * (l - 1) <
            ((4 * m) / 5 + 1) * (l - 1) :=
          lt_of_le_of_lt hle_sum (hsum_next.symm ▸ hk1_lt)
        have hlt_card : (scExhaustedSubstacks (traj (k + 1))).card < (4 * m) / 5 + 1 :=
          Nat.lt_of_mul_lt_mul_right hlt_prod
        omega
  refine ⟨traj, chosen, rfl, fun a ha => ?_⟩
  have hcap_a : 5 * (scExhaustedSubstacks (traj a)).card ≤ 4 * m :=
    (hinv a (Nat.le_of_lt ha)).2 ha
  let ex := sc_greedy_step_exists hl subLbl baseCnt colAt hsparse (traj a) hcap_a
  let j₀ : Fin m := Classical.choose ex
  let hj₀ : (traj a).popped j₀ + 1 < l := Classical.choose (Classical.choose_spec ex)
  have hspec := Classical.choose_spec (Classical.choose_spec ex)
  have hch_eq : chosen a = j₀ := by
    change (stepFn (traj a)).2 = j₀
    dsimp only [stepFn, j₀, ex]; simp only [hcap_a, ↓reduceDIte]
  have hj' : (traj a).popped (chosen a) + 1 < l := hch_eq ▸ hj₀
  have hpop_congr : ∀ {j₁ j₂ : Fin m} {h₁ : (traj a).popped j₁ + 1 < l}
      {h₂ : (traj a).popped j₂ + 1 < l}, j₁ = j₂ →
      scPopAt (traj a) j₁ h₁ = scPopAt (traj a) j₂ h₂ := by
    rintro j₁ j₂ h₁ h₂ rfl; rfl
  have hpop_eq : scPopAt (traj a) j₀ hj₀ = scPopAt (traj a) (chosen a) hj' :=
    hpop_congr hch_eq.symm
  have hstep_eq : traj (a + 1) = scPopAt (traj a) (chosen a) hj' := by
    rw [htraj_succ]
    dsimp only [stepFn, j₀, ex]
    simp only [hcap_a, ↓reduceDIte]
    exact hpop_eq
  refine ⟨hj', hstep_eq, ?_, ?_⟩
  · intro h3
    rw [hstep_eq]
    have hsub := hspec.1 h3
    intro c hc
    have hc' : c ∈ (scAccessibleColors subLbl baseCnt colAt (traj a)).erase
        (scTopColor subLbl baseCnt colAt (traj a) j₀) := by
      simpa [← hch_eq] using hc
    have hmem' := hsub hc'
    dsimp only [scAccessibleColors] at hmem' ⊢
    rwa [← hpop_eq]
  · intro hle2
    rw [hstep_eq]
    have hsub := hspec.2 hle2
    intro c hc
    have hmem' := hsub hc
    rwa [← hpop_eq]

end SecondCubesHoeffdingAndGreedy

/-! ## Section 4: Depth-`4` Lower Bound Reduction and Tight `Θ(n^{2/3})` Theorem -/

section Depth4TightTheorem

/-- Identity comparator layer (`block i = i`): every comparator has size `≤ 1` and acts as
the identity on every input vector. -/
def idLayer (n : ℕ) : KCompLayer n where
  block i := i.val

/-- Every comparator in `idLayer n` has size `≤ 1`, so `(idLayer n).arity ≤ 1`. -/
theorem idLayer_arity_le (n : ℕ) : (idLayer n).arity ≤ 1 := by
  rw [KCompLayer.arity_le_iff]
  intro b
  rw [KCompLayer.blockSize, Finset.card_le_one]
  intro i hi j hj
  rw [KCompLayer.mem_blockWires] at hi hj
  exact Fin.ext (hi.trans hj.symm)

/-- Evaluating `idLayer n` leaves every linear-order vector unchanged. -/
theorem idLayer_eval_eq {n : ℕ} {α : Type*} [LinearOrder α] (v : Fin n → α) :
    (idLayer n).eval v = v :=
  (idLayer n).eval_of_block_monotone v fun i j h _ => by
    have : i = j := Fin.ext h
    subst this; exact le_rfl

/-- Pad any network `N` of depth `≤ 4` on `n ≥ 1` wires to exact depth `4` without changing
sorting correctness or arity. -/
def padToDepth4 {n : ℕ} (N : KCompNet n) : KCompNet n :=
  N ++ List.replicate (4 - N.depth) (idLayer n)

/-- Properties of `padToDepth4` when `n ≥ 1` and `N.depth ≤ 4`. -/
theorem padToDepth4_spec {n : ℕ} (hn : 1 ≤ n) {N : KCompNet n}
    (hN : IsKSortingNet N) (hdep : N.depth ≤ 4) :
    IsKSortingNet (padToDepth4 N) ∧
    (padToDepth4 N).depth = 4 ∧
    (padToDepth4 N).arity = N.arity := by
  have hrep_eval : ∀ (k : ℕ) (v : Fin n → Bool),
      KCompNet.eval (List.replicate k (idLayer n)) v = v := by
    intro k v
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [List.replicate_succ, KCompNet.eval_cons, idLayer_eval_eq, ih]
  have hsorts : IsKSortingNet (padToDepth4 N) := by
    rw [k_zero_one_principle]
    intro v
    rw [padToDepth4, KCompNet.eval_append, hrep_eval]
    exact (k_zero_one_principle N).mp hN v
  have hdep4 : (padToDepth4 N).depth = 4 := by
    change N.length ≤ 4 at hdep
    simp [padToDepth4, KCompNet.depth]
    omega
  have har_le : (padToDepth4 N).arity ≤ N.arity := by
    refine KCompNet.arity_le_of_layers (le_trans (Nat.min_le_right _ _)
      (KCompNet.one_le_arity hn N)) fun L hL => ?_
    rw [padToDepth4, List.mem_append, List.mem_replicate] at hL
    rcases hL with hmem | ⟨_, rfl⟩
    · exact KCompNet.layer_arity_le hmem
    · exact le_trans (idLayer_arity_le n) (KCompNet.one_le_arity hn N)
  have har_ge : N.arity ≤ (padToDepth4 N).arity := by
    refine KCompNet.arity_le_of_layers (le_trans (Nat.min_le_right _ _)
      (KCompNet.one_le_arity hn (padToDepth4 N))) fun L hL => ?_
    exact KCompNet.layer_arity_le (by rw [padToDepth4]; exact List.mem_append_left _ hL)
  exact ⟨hsorts, hdep4, le_antisymm har_le har_ge⟩

-- Rank of `(L.blockList b).get ⟨p, hp⟩` inside `L.blockList b` equals `p`.
private theorem rankInBlock_blockList_get {n : ℕ} (L : KCompLayer n) (b p : ℕ)
    (hp : p < (L.blockList b).length) :
    L.rankInBlock ((L.blockList b).get ⟨p, hp⟩) = p := by
  let w := (L.blockList b).get ⟨p, hp⟩
  have hbw : L.block w = b := (L.mem_blockList b w).mp (List.getElem_mem hp)
  have hget := L.blockList_getElem_rankInBlock w
  have hrank_lt : L.rankInBlock w < (L.blockList b).length := by
    rw [L.blockList_length, ← hbw]; exact L.rankInBlock_lt_blockSize w
  have hget_b : (L.blockList b).get ⟨L.rankInBlock w, hrank_lt⟩ = w := by
    rw [List.get_eq_getElem]
    simpa [hbw] using hget
  have hpw : (L.blockList b).get ⟨p, hp⟩ = w := rfl
  have hcongr : (L.blockList b).get ⟨L.rankInBlock w, hrank_lt⟩ = (L.blockList b).get ⟨p, hp⟩ :=
    hget_b.trans hpw.symm
  rw [List.get_eq_getElem, List.get_eq_getElem] at hcongr
  exact (List.Nodup.getElem_inj_iff (L.blockList_nodup b)).mp hcongr

-- Access propagation across one layer (`M1` helper via `evalPrefix_singleFlip_unique` & `fwdCone`).
private theorem access_propagates_one_layer {n : ℕ} (N : KCompNet n)
    {a : ℕ} (ha : a < N.depth) {c : Fin n} {x : Fin n → Bool} (hacc : HasAccess N a c x) :
    ∃ w : Fin n, (N[a]'ha).block w = (N[a]'ha).block c ∧ HasAccess N (a + 1) w x := by
  rcases hacc with ⟨hc0, j, hj0, hc1⟩
  rcases (evalPrefix_singleFlip_unique N (a + 1) hj0).exists with ⟨w, hw0, hw1⟩
  have hmem := evalPrefix_flip_mem_fwdCone N a 1 hj0 hc0 hc1 hw0 hw1
  simp only [fwdCone, Nat.add_zero, ha, ↓reduceDIte, backLayerCone, Finset.mem_biUnion,
    Finset.mem_singleton, exists_eq_left, KCompLayer.mem_blockWires] at hmem
  exact ⟨w, hmem, hw0, j, hj0, hw1⟩

-- Helper 1 for `dkp23_depth4_lower_bound`: `scTotalPopped` equals `L₁`-block `true`-wire count.
private theorem scTotalPopped_eq_card_true {n t r : ℕ} {L₀ L₁ : KCompLayer n}
    (P : LeftStackPartition L₀ t) (u : Fin P.m → ℕ)
    (hu_bd : ∀ j : Fin P.m, u j + r ≤ (P.stackWires j).length)
    (subLbl : Fin P.m → Fin r → ℕ)
    (hsubLbl : ∀ (j : Fin P.m) (q : Fin r), subLbl j q =
      L₁.block ((P.stackWires j).get ⟨u j + q.val, lt_of_lt_of_le (by omega) (hu_bd j)⟩))
    (baseCnt : ℕ → ℕ)
    (hbaseCnt : ∀ i, baseCnt i = ((Finset.univ : Finset (Fin n)).filter (fun w =>
      L₁.block w = i ∧ P.wirePos w < u (P.block_owner w))).card)
    (st : SecondCubesState P.m r) (i : ℕ) :
    scTotalPopped subLbl baseCnt st i =
      ((L₁.blockWires i).filter
        (fun w => xOfPos P (fun j => u j + st.popped j) w = true)).card := by
  classical
  let A := (L₁.blockWires i).filter
    (fun w => xOfPos P (fun j => u j + st.popped j) w = true)
  let A0 := (Finset.univ : Finset (Fin n)).filter
    (fun w => L₁.block w = i ∧ P.wirePos w < u (P.block_owner w))
  let A1 := (L₁.blockWires i).filter (fun w =>
    u (P.block_owner w) ≤ P.wirePos w ∧
      P.wirePos w < u (P.block_owner w) + st.popped (P.block_owner w))
  have hA_eq : A = A0 ∪ A1 := by
    ext w
    simp only [A, A0, A1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      KCompLayer.mem_blockWires, xOfPos, decide_eq_true_eq]
    constructor
    · rintro ⟨hblk, hlt⟩
      by_cases hlt0 : P.wirePos w < u (P.block_owner w)
      · exact Or.inl ⟨hblk, hlt0⟩
      · exact Or.inr ⟨hblk, Nat.le_of_not_lt hlt0, hlt⟩
    · rintro (⟨hblk, hlt0⟩ | ⟨hblk, _, hlt⟩)
      · exact ⟨hblk, lt_of_lt_of_le hlt0 (Nat.le_add_right _ _)⟩
      · exact ⟨hblk, hlt⟩
  have hA_disj : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]
    intro w h0 h1
    have hlt0 := (Finset.mem_filter.mp h0).2.2
    have hge0 := (Finset.mem_filter.mp h1).2.1
    omega
  have hA1_eq : A1.card = ∑ j : Fin P.m,
      ((Finset.univ : Finset (Fin r)).filter
        (fun q => q.val < st.popped j ∧ subLbl j q = i)).card := by
    let S := (Finset.univ : Finset (Fin P.m)).sigma fun j =>
      (Finset.univ : Finset (Fin r)).filter (fun q => q.val < st.popped j ∧ subLbl j q = i)
    have hbij : A1.card = S.card := by
      refine Finset.card_bij
        (fun w hw =>
          let q : Fin r := ⟨P.wirePos w - u (P.block_owner w), by
            have hlt := (Finset.mem_filter.mp hw).2.2
            have hpop := st.popped_lt (P.block_owner w)
            omega⟩
          ⟨P.block_owner w, q⟩)
        (fun w hw => by
          have hm := Finset.mem_filter.mp hw
          have hblk : L₁.block w = i := (KCompLayer.mem_blockWires _ _ _).mp hm.1
          have hge := hm.2.1
          have hlt := hm.2.2
          have hq_lt_r : P.wirePos w - u (P.block_owner w) < r := by
            have := st.popped_lt (P.block_owner w); omega
          simp only [S, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
          refine ⟨by omega, ?_⟩
          let q : Fin r := ⟨P.wirePos w - u (P.block_owner w), hq_lt_r⟩
          rw [hsubLbl (P.block_owner w) q]
          have hget : (P.stackWires (P.block_owner w)).get
              ⟨u (P.block_owner w) + q.val, lt_of_lt_of_le (by omega) (hu_bd _)⟩ = w := by
            have hidx_eq : u (P.block_owner w) + q.val = P.wirePos w := by
              change u (P.block_owner w) + (P.wirePos w - u (P.block_owner w)) = P.wirePos w
              omega
            calc
              (P.stackWires (P.block_owner w)).get
                  ⟨u (P.block_owner w) + q.val, lt_of_lt_of_le (by omega) (hu_bd _)⟩
                  = (P.stackWires (P.block_owner w)).get ⟨P.wirePos w, P.wirePos_lt w⟩ := by
                    congr 1; exact Fin.ext hidx_eq
              _ = w := P.stackWires_getElem_wirePos w
          rw [hget, hblk])
        (fun w₁ hw₁ w₂ hw₂ heq => by
          have h1 := (Finset.mem_filter.mp hw₁).2.1
          have h2 := (Finset.mem_filter.mp hw₂).2.1
          have hj : P.block_owner w₁ = P.block_owner w₂ := congrArg Sigma.fst heq
          have hq : P.wirePos w₁ - u (P.block_owner w₁) = P.wirePos w₂ - u (P.block_owner w₂) :=
            congrArg (fun p => p.2.val) heq
          have hp : P.wirePos w₁ = P.wirePos w₂ := by rw [hj] at h1 hq; omega
          have hget_congr : ∀ {j₁ j₂ : Fin P.m} {p₁ p₂ : ℕ}
              (hp₁ : p₁ < (P.stackWires j₁).length) (hp₂ : p₂ < (P.stackWires j₂).length),
              j₁ = j₂ → p₁ = p₂ →
              (P.stackWires j₁).get ⟨p₁, hp₁⟩ = (P.stackWires j₂).get ⟨p₂, hp₂⟩ := by
            rintro j₁ j₂ p₁ p₂ hp₁ hp₂ rfl rfl; rfl
          exact (P.stackWires_getElem_wirePos w₁).symm.trans
            ((hget_congr _ _ hj hp).trans (P.stackWires_getElem_wirePos w₂)))
        (fun ⟨j, q⟩ hp => by
          have hm := Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2
          have hlt_stk : u j + q.val < (P.stackWires j).length :=
            lt_of_lt_of_le (by omega) (hu_bd j)
          let w := (P.stackWires j).get ⟨u j + q.val, hlt_stk⟩
          obtain ⟨hown_w, hpos_w⟩ := P.owner_pos_eq_of_getElem j (u j + q.val) hlt_stk
          have hblk : L₁.block w = i := by
            have hs := hsubLbl j q
            dsimp only [w]
            rw [← hs]
            exact hm.2.2
          refine ⟨w, Finset.mem_filter.mpr ⟨(KCompLayer.mem_blockWires _ _ _).mpr hblk,
            by rw [hown_w, hpos_w]; omega, by rw [hown_w, hpos_w]; exact Nat.add_lt_add_left hm.2.1 _⟩, ?_⟩
          refine Sigma.ext hown_w (heq_of_eq (Fin.ext ?_))
          change P.wirePos w - u (P.block_owner w) = q.val
          rw [hown_w, hpos_w]; omega)
    rw [hbij]
    exact Finset.card_sigma (s := (Finset.univ : Finset (Fin P.m)))
      (t := fun j => (Finset.univ : Finset (Fin r)).filter
        (fun q => q.val < st.popped j ∧ subLbl j q = i))
  have hcard_union : A.card = A0.card + A1.card := by
    rw [hA_eq, Finset.card_union_of_disjoint hA_disj]
  rw [scTotalPopped, hbaseCnt i]
  change A0.card + ∑ j : Fin P.m,
      ((Finset.univ : Finset (Fin r)).filter (fun q => q.val < st.popped j ∧ subLbl j q = i)).card =
    A.card
  rw [← hA1_eq, hcard_union]

-- Helper 2 for `dkp23_depth4_lower_bound`: accessible colors lower-bound `accessCells N4 3`.
private theorem scAccessibleColors_card_le_accessCells {n t r : ℕ} (hn_pos : 1 ≤ n)
    {L₀ L₁ L₂ L₃ : KCompLayer n} {N4 : KCompNet n} (hN4_eq : N4 = [L₀, L₁, L₂, L₃])
    (hN4_dep : N4.depth = 4) (P : LeftStackPartition L₀ t) (u : Fin P.m → ℕ)
    (hu_bd : ∀ j : Fin P.m, u j + r ≤ (P.stackWires j).length)
    (subLbl : Fin P.m → Fin r → ℕ)
    (hsubLbl : ∀ (j : Fin P.m) (q : Fin r), subLbl j q =
      L₁.block ((P.stackWires j).get ⟨u j + q.val, lt_of_lt_of_le (by omega) (hu_bd j)⟩))
    (baseCnt : ℕ → ℕ) (colAt : ℕ → ℕ → ℕ)
    (hcolAt : ∀ i cnt (h : cnt < (L₁.blockList i).reverse.length),
      colAt i cnt = L₂.block ((L₁.blockList i).reverse.get ⟨cnt, h⟩))
    (htot : ∀ (st : SecondCubesState P.m r) (i : ℕ),
      scTotalPopped subLbl baseCnt st i =
        ((L₁.blockWires i).filter
          (fun w => xOfPos P (fun j => u j + st.popped j) w = true)).card)
    (st : SecondCubesState P.m r) :
    (scAccessibleColors subLbl baseCnt colAt st).card ≤
      (accessCells N4 3 (xOfPos P (fun j => u j + st.popped j))).card := by
  classical
  let posOf : Fin P.m → ℕ := fun j => u j + st.popped j
  have hpos_lt : ∀ j : Fin P.m, posOf j < (P.stackWires j).length := fun j =>
    lt_of_lt_of_le (Nat.add_lt_add_left (st.popped_lt j) (u j)) (hu_bd j)
  let x := xOfPos P posOf
  have hmem_acc : ∀ c ∈ scAccessibleColors subLbl baseCnt colAt st,
      ∃ w₂ ∈ accessCells N4 3 x, L₂.block w₂ = c := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨j, _, rfl⟩
    let i := scTopLabel subLbl st j
    let k := scTotalPopped subLbl baseCnt st i
    let hj_lt := hpos_lt j
    let w₀ := (P.stackWires j).get ⟨posOf j, hj_lt⟩
    have hw0_blk : L₁.block w₀ = i := by
      have hs := hsubLbl j ⟨st.popped j, st.popped_lt j⟩
      exact hs.symm
    obtain ⟨hw0_false, hx_upd⟩ := xOfPos_succ_update P posOf j hj_lt
    let x' := Function.update x w₀ true
    have hpre1 : N4.evalPrefix 1 x = x := by
      rw [hN4_eq, KCompNet.evalPrefix_succ (a := 0) (ha := by simp [KCompNet.depth])]
      simp [eval_L0_xOfPos_eq_self, x]
    have hpre1' : N4.evalPrefix 1 x' = x' := by
      change N4.evalPrefix 1 (Function.update (xOfPos P posOf) w₀ true) =
        Function.update (xOfPos P posOf) w₀ true
      rw [← hx_upd, hN4_eq, KCompNet.evalPrefix_succ (a := 0) (ha := by simp [KCompNet.depth])]
      simp [eval_L0_xOfPos_eq_self]
    have hpre2 : N4.evalPrefix 2 x = L₁.eval x := by
      rw [hN4_eq, KCompNet.evalPrefix_succ (a := 1) (ha := by simp [KCompNet.depth])]
      have h1 : KCompNet.evalPrefix ([L₀, L₁, L₂, L₃] : KCompNet n) 1 x = x := by
        simpa [hN4_eq] using hpre1
      rw [h1]; rfl
    have hpre2' : N4.evalPrefix 2 x' = L₁.eval x' := by
      rw [hN4_eq, KCompNet.evalPrefix_succ (a := 1) (ha := by simp [KCompNet.depth])]
      have h1 : KCompNet.evalPrefix ([L₀, L₁, L₂, L₃] : KCompNet n) 1 x' = x' := by
        simpa [hN4_eq] using hpre1'
      rw [h1]; rfl
    have hk_eq : k = ((L₁.blockWires i).filter (fun w => x w = true)).card := htot st i
    let zs := ((L₁.blockWires i).filter (fun w => x w = false)).card
    have hsum_tf : k + zs = L₁.blockSize i := by
      rw [hk_eq]
      have hdisj : Disjoint ((L₁.blockWires i).filter (fun w => x w = true))
          ((L₁.blockWires i).filter (fun w => x w = false)) := by
        rw [Finset.disjoint_left]
        intro w ht hf
        have ht' := (Finset.mem_filter.mp ht).2
        have hf' := (Finset.mem_filter.mp hf).2
        rw [ht'] at hf'; cases hf'
      have hunion : (L₁.blockWires i).filter (fun w => x w = true) ∪
          (L₁.blockWires i).filter (fun w => x w = false) = L₁.blockWires i := by
        ext w
        simp only [Finset.mem_union, Finset.mem_filter, KCompLayer.mem_blockWires]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
        · intro h; cases hx : x w <;> [exact Or.inr ⟨h, rfl⟩; exact Or.inl ⟨h, rfl⟩]
      rw [← Finset.card_union_of_disjoint hdisj, hunion]; rfl
    have hw0_zs : w₀ ∈ (L₁.blockWires i).filter (fun w => x w = false) :=
      Finset.mem_filter.mpr ⟨(KCompLayer.mem_blockWires _ _ _).mpr hw0_blk, hw0_false⟩
    have hzs_pos : 1 ≤ zs := Finset.card_pos.mpr ⟨w₀, hw0_zs⟩
    have hk_lt_sz : k < L₁.blockSize i := by omega
    have hk_lt_rev : k < (L₁.blockList i).reverse.length := by
      rw [List.length_reverse, L₁.blockList_length]; exact hk_lt_sz
    let p : ℕ := L₁.blockSize i - 1 - k
    have hp_lt : p < (L₁.blockList i).length := by
      rw [L₁.blockList_length]; omega
    let w₁ : Fin n := (L₁.blockList i).reverse.get ⟨k, hk_lt_rev⟩
    have hw1_get : w₁ = (L₁.blockList i).get ⟨p, hp_lt⟩ := by
      dsimp only [w₁, p]
      rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_reverse]
      have hlen_eq : (L₁.blockList i).length = L₁.blockSize i := L₁.blockList_length i
      congr 1
    have hw1_blk : L₁.block w₁ = i := by
      rw [hw1_get]
      exact (L₁.mem_blockList i _).mp (List.getElem_mem hp_lt)
    have hw1_rank : L₁.rankInBlock w₁ = zs - 1 := by
      rw [hw1_get, rankInBlock_blockList_get]
      dsimp only [p]; omega
    have hzs_upd : ((L₁.blockWires i).filter (fun w => x' w = false)).card = zs - 1 := by
      have heq_er : (L₁.blockWires i).filter (fun w => x' w = false) =
          ((L₁.blockWires i).filter (fun w => x w = false)).erase w₀ := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_erase, KCompLayer.mem_blockWires, x']
        by_cases hvw : w = w₀
        · subst hvw; simp
        · simp [hvw, Function.update_of_ne]
      rw [heq_er, Finset.card_erase_of_mem hw0_zs]
    have hw1_f : N4.evalPrefix 2 x w₁ = false := by
      rw [hpre2, KCompLayer.eval_bool_eq_decide, hw1_blk, hw1_rank, decide_eq_false_iff_not]
      change ¬ zs ≤ zs - 1; omega
    have hw1_t : N4.evalPrefix 2 x' w₁ = true := by
      rw [hpre2', KCompLayer.eval_bool_eq_decide, hw1_blk, hw1_rank, decide_eq_true_eq]
      rw [hzs_upd]
    have hw1_acc : HasAccess N4 2 w₁ x := ⟨hw1_f, w₀, hw0_false, hw1_t⟩
    have h2_lt : 2 < N4.depth := by rw [hN4_dep]; omega
    obtain ⟨w₂, hw2_blk, hw2_acc⟩ := access_propagates_one_layer N4 h2_lt hw1_acc
    have hN4_2_eq : (N4[2]'h2_lt).block = L₂.block := by
      have : N4[2]'h2_lt = L₂ := by simp [hN4_eq]
      rw [this]
    have hcol_eq : scTopColor subLbl baseCnt colAt st j = L₂.block w₁ := by
      change colAt i k = L₂.block w₁
      rw [hcolAt i k hk_lt_rev]
    refine ⟨w₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2_acc⟩, ?_⟩
    calc
      L₂.block w₂ = (N4[2]'h2_lt).block w₂ := by rw [hN4_2_eq]
      _ = (N4[2]'h2_lt).block w₁ := hw2_blk
      _ = L₂.block w₁ := by rw [hN4_2_eq]
      _ = scTopColor subLbl baseCnt colAt st j := hcol_eq.symm
  let pickW : ℕ → Fin n := fun c =>
    if hc : c ∈ scAccessibleColors subLbl baseCnt colAt st then
      Classical.choose (hmem_acc c hc)
    else ⟨0, hn_pos⟩
  refine Finset.card_le_card_of_injOn pickW
    (fun c hc => by
      have hc' : c ∈ scAccessibleColors subLbl baseCnt colAt st := Finset.mem_coe.mp hc
      dsimp only [pickW]; simp only [hc', ↓reduceDIte]
      exact (Classical.choose_spec (hmem_acc c hc')).1)
    (fun c₁ hc₁ c₂ hc₂ heq => by
      have hc₁' : c₁ ∈ scAccessibleColors subLbl baseCnt colAt st := Finset.mem_coe.mp hc₁
      have hc₂' : c₂ ∈ scAccessibleColors subLbl baseCnt colAt st := Finset.mem_coe.mp hc₂
      have h1 : L₂.block (pickW c₁) = c₁ := by
        dsimp only [pickW]; simp only [hc₁', ↓reduceDIte]
        exact (Classical.choose_spec (hmem_acc c₁ hc₁')).2
      have h2 : L₂.block (pickW c₂) = c₂ := by
        dsimp only [pickW]; simp only [hc₂', ↓reduceDIte]
        exact (Classical.choose_spec (hmem_acc c₂ hc₂')).2
      rw [← h1, ← h2, heq])

-- Helper 3 for `dkp23_depth4_lower_bound`: `t + 1` consecutive singleton `{c₀}` states force `t ≤ L₂.blockSize c₀`.
private theorem secondCubes_all_one_contradiction {n m r t T : ℕ} (ht_le_T : t ≤ T)
    (L₁ L₂ : KCompLayer n) (subLbl : Fin m → Fin r → ℕ) (baseCnt : ℕ → ℕ) (colAt : ℕ → ℕ → ℕ)
    (hcolAt : ∀ i cnt (h : cnt < (L₁.blockList i).reverse.length),
      colAt i cnt = L₂.block ((L₁.blockList i).reverse.get ⟨cnt, h⟩))
    (traj : ℕ → SecondCubesState m r) (chosen : ℕ → Fin m) (c₀ : ℕ)
    (hc₀ : ∀ a ≤ t, scAccessibleColors subLbl baseCnt colAt (traj a) = {c₀})
    (hS_step_color : ∀ a < T,
      let c_top := scTopColor subLbl baseCnt colAt (traj a) (chosen a)
      let i_a := scTopLabel subLbl (traj a) (chosen a)
      let k_a := scTotalPopped subLbl baseCnt (traj a) i_a
      colAt i_a k_a = c_top ∧
      k_a < L₁.blockSize i_a ∧
      ∀ b : ℕ, a < b → b ≤ T →
        scTotalPopped subLbl baseCnt (traj a) i_a < scTotalPopped subLbl baseCnt (traj b) i_a) :
    t ≤ L₂.blockSize c₀ := by
  let mapWire : Fin t → Fin n := fun a =>
    let i_a := scTopLabel subLbl (traj a.val) (chosen a.val)
    let k_a := scTotalPopped subLbl baseCnt (traj a.val) i_a
    have hk_lt := (hS_step_color a.val (lt_of_lt_of_le a.isLt ht_le_T)).2.1
    (L₁.blockList i_a).reverse.get ⟨k_a, by
      rw [List.length_reverse, L₁.blockList_length]; exact hk_lt⟩
  have hbij : (Finset.univ : Finset (Fin t)).card ≤ (L₂.blockWires c₀).card := by
    refine Finset.card_le_card_of_injOn mapWire
      (fun a _ => by
        let i_a := scTopLabel subLbl (traj a.val) (chosen a.val)
        let k_a := scTotalPopped subLbl baseCnt (traj a.val) i_a
        have hs_a := hS_step_color a.val (lt_of_lt_of_le a.isLt ht_le_T)
        have hk_lt := hs_a.2.1
        have hk_rev : k_a < (L₁.blockList i_a).reverse.length := by
          rw [List.length_reverse, L₁.blockList_length]; exact hk_lt
        have hmem_s : scTopColor subLbl baseCnt colAt (traj a.val) (chosen a.val) ∈
            scAccessibleColors subLbl baseCnt colAt (traj a.val) :=
          Finset.mem_image.mpr ⟨chosen a.val, Finset.mem_univ _, rfl⟩
        rw [hc₀ a.val a.isLt.le, Finset.mem_singleton] at hmem_s
        have hcol_eq : colAt i_a k_a = c₀ := hs_a.1.trans hmem_s
        have hget_col : L₂.block (mapWire a) = colAt i_a k_a := (hcolAt i_a k_a hk_rev).symm
        exact Finset.mem_coe.mpr ((KCompLayer.mem_blockWires _ _ _).mpr (hget_col.trans hcol_eq)))
      (fun a₁ _ a₂ _ heq => by
        let i₁ := scTopLabel subLbl (traj a₁.val) (chosen a₁.val)
        let k₁ := scTotalPopped subLbl baseCnt (traj a₁.val) i₁
        let i₂ := scTopLabel subLbl (traj a₂.val) (chosen a₂.val)
        let k₂ := scTotalPopped subLbl baseCnt (traj a₂.val) i₂
        have hblk1 : L₁.block (mapWire a₁) = i₁ := by
          dsimp only [mapWire, i₁]
          rw [List.get_eq_getElem, ← L₁.mem_blockList]
          exact List.mem_reverse.mp (List.getElem_mem _)
        have hblk2 : L₁.block (mapWire a₂) = i₂ := by
          dsimp only [mapWire, i₂]
          rw [List.get_eq_getElem, ← L₁.mem_blockList]
          exact List.mem_reverse.mp (List.getElem_mem _)
        have hi_eq : i₁ = i₂ := hblk1.symm.trans ((congrArg L₁.block heq).trans hblk2)
        have hget_blk : ∀ {b₁ b₂ p₁ p₂ : ℕ}
            (hp₁ : p₁ < (L₁.blockList b₁).reverse.length)
            (hp₂ : p₂ < (L₁.blockList b₂).reverse.length),
            b₁ = b₂ → (L₁.blockList b₁).reverse.get ⟨p₁, hp₁⟩ =
              (L₁.blockList b₂).reverse.get ⟨p₂, hp₂⟩ → p₁ = p₂ := by
          rintro b₁ b₂ p₁ p₂ hp₁ hp₂ rfl heq'
          rw [List.get_eq_getElem, List.get_eq_getElem] at heq'
          exact (List.Nodup.getElem_inj_iff
            (List.nodup_reverse.mpr (L₁.blockList_nodup b₁))).mp heq'
        have hk1_lt := (hS_step_color a₁.val (lt_of_lt_of_le a₁.isLt ht_le_T)).2.1
        have hk2_lt := (hS_step_color a₂.val (lt_of_lt_of_le a₂.isLt ht_le_T)).2.1
        have hk1_rev : k₁ < (L₁.blockList i₁).reverse.length := by
          rw [List.length_reverse, L₁.blockList_length]; exact hk1_lt
        have hk2_rev : k₂ < (L₁.blockList i₂).reverse.length := by
          rw [List.length_reverse, L₁.blockList_length]; exact hk2_lt
        have hk_eq : k₁ = k₂ := hget_blk hk1_rev hk2_rev hi_eq heq
        apply Fin.ext
        rcases lt_trichotomy a₁.val a₂.val with hlt | heqv | hgt
        · have hinc := (hS_step_color a₁.val (lt_of_lt_of_le a₁.isLt ht_le_T)).2.2 a₂.val hlt
            (le_trans a₂.isLt.le ht_le_T)
          change k₁ < scTotalPopped subLbl baseCnt (traj a₂.val) i₁ at hinc
          rw [hi_eq] at hinc
          omega
        · exact heqv
        · have hinc := (hS_step_color a₂.val (lt_of_lt_of_le a₂.isLt ht_le_T)).2.2 a₁.val hgt
            (le_trans a₁.isLt.le ht_le_T)
          change k₂ < scTotalPopped subLbl baseCnt (traj a₁.val) i₂ at hinc
          rw [← hi_eq] at hinc
          omega)
  rw [KCompLayer.blockSize]
  simpa [Fintype.card_fin] using hbij

/-- **DKP '23 Depth-4 Arity Lower Bound (`dkp23_depth4_lower_bound`):**
Every depth-`≤ 4` `k`-sorting network on `n` wires with `r := intCubeRootFloor n ≥ 5600` satisfies
`r ^ 2 / 100 ≤ N.arity` (via `mkLeftStackPartition`, `dkp23_lemma12_hoeffding_substacks`,
`secondCubes_greedy_run`, and `dkp23_lemma6_growing_branch`). -/
theorem dkp23_depth4_lower_bound {n : ℕ} (hn5600 : 5600 ^ 3 ≤ n)
    {N : KCompNet n} (hN : IsKSortingNet N) (hd : N.depth ≤ 4) :
    (intCubeRootFloor n) ^ 2 / 100 ≤ N.arity := by
  classical
  set r : ℕ := intCubeRootFloor n
  have hr5600 : 5600 ≤ r := le_intCubeRootFloor hn5600
  have hn_lt : n < (r + 1) ^ 3 := lt_succ_intCubeRootFloor_cube n
  have hr3_le_n : r ^ 3 ≤ n := intCubeRootFloor_cube_le n
  have hn_pos : 1 ≤ n := le_trans (by decide : 1 ≤ 5600 ^ 3) hn5600
  set t : ℕ := r ^ 2 / 100
  have ht_ge : 313600 ≤ t := by
    dsimp only [t]
    have : 5600 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hr5600 2
    omega
  have ht_pos : 1 ≤ t := by omega
  have hr_ge2 : 2 ≤ r := by omega
  have hr_lt_t : r < t := by
    dsimp only [t]
    have hr2 : 101 * r ≤ r * r := Nat.mul_le_mul_right r (by omega)
    have hsq : r * r = r ^ 2 := (sq r).symm
    omega
  have htn : t ≤ n := by
    have htr : t ≤ r ^ 3 := by
      dsimp only [t]
      have : r ^ 2 ≤ r ^ 3 := by
        have h1 : 1 ≤ r := by omega
        have h2 : r ^ 2 * 1 ≤ r ^ 2 * r := Nat.mul_le_mul_left _ h1
        simpa [pow_succ] using h2
      omega
    exact le_trans htr hr3_le_n
  by_contra hlt_ar
  have hN_lt : N.arity < t := Nat.lt_of_not_le hlt_ar
  obtain ⟨hN4_sort, hN4_dep, hN4_ar⟩ := padToDepth4_spec hn_pos hN hd
  let N4 := padToDepth4 N
  change IsKSortingNet N4 at hN4_sort
  change N4.depth = 4 at hN4_dep
  change N4.arity = N.arity at hN4_ar
  have hN4_lt : N4.arity < t := hN4_ar ▸ hN_lt
  rcases List.length_eq_four.mp (show N4.length = 4 from hN4_dep) with ⟨L₀, L₁, L₂, L₃, hN4_eq⟩
  have hL0_ar : L₀.arity < t :=
    lt_of_le_of_lt (KCompNet.layer_arity_le (by rw [hN4_eq]; simp)) hN4_lt
  have hL1_ar : L₁.arity < t :=
    lt_of_le_of_lt (KCompNet.layer_arity_le (by rw [hN4_eq]; simp)) hN4_lt
  have hL2_ar : L₂.arity < t :=
    lt_of_le_of_lt (KCompNet.layer_arity_le (by rw [hN4_eq]; simp)) hN4_lt
  let P := mkLeftStackPartition L₀ ht_pos htn hL0_ar
  let m := P.m
  have hm_pos : 1 ≤ m := P.hm_pos
  have hLen : ∀ j : Fin m, t ≤ (P.stackWires j).length ∧ (P.stackWires j).length < 3 * t :=
    P.stack_len_bounds
  have hmt : m * t ≤ n := by
    calc
      m * t = ∑ _j : Fin m, t := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ j : Fin m, (P.stackWires j).length := Finset.sum_le_sum fun j _ => (hLen j).1
      _ = n := P.sum_stack_len
  have hm_lb : 100 * r < 3 * m := by
    have hn_lt_3tm : n < 3 * t * m := by
      calc
        n = ∑ j : Fin m, (P.stackWires j).length := P.sum_stack_len.symm
        _ ≤ ∑ _j : Fin m, (3 * t - 1) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have := (hLen j).2; omega
        _ = m * (3 * t - 1) := by simp [Finset.sum_const, smul_eq_mul]
        _ < 3 * t * m := by
              have h1 : m * (3 * t - 1) < m * (3 * t) := Nat.mul_lt_mul_of_pos_left (by omega) hm_pos
              nlinarith
    have h100t : 100 * t ≤ r ^ 2 := by dsimp only [t]; omega
    have h100n : 100 * r ^ 3 ≤ 100 * n := Nat.mul_le_mul_left 100 hr3_le_n
    have hr2_pos : 0 < r ^ 2 := by positivity
    have h1 : 100 * n < 100 * (3 * t * m) := Nat.mul_lt_mul_left (by omega) |>.mpr hn_lt_3tm
    have h2 : 100 * (3 * t * m) ≤ 3 * r ^ 2 * m := by nlinarith
    have h3 : 100 * r * r ^ 2 < (3 * m) * r ^ 2 := by nlinarith [show r ^ 3 = r * r ^ 2 by ring]
    exact Nat.lt_of_mul_lt_mul_right h3
  let lbl : (j : Fin m) → Fin (P.stackWires j).length → ℕ :=
    fun j p => L₁.block ((P.stackWires j).get p)
  let labels : Finset ℕ := Finset.univ.image L₁.block
  have hlabels_card : labels.card ≤ n := by
    calc
      labels.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := Fintype.card_fin n
  have hlbl_cap : ∀ a ∈ labels,
      (∑ j : Fin m, ((Finset.univ : Finset (Fin (P.stackWires j).length)).filter
        (fun p => lbl j p = a)).card) < t := by
    intro a _
    let S := (Finset.univ : Finset (Fin m)).sigma fun j =>
      (Finset.univ : Finset (Fin (P.stackWires j).length)).filter (fun p => lbl j p = a)
    have hsum_eq : (∑ j : Fin m, ((Finset.univ : Finset (Fin (P.stackWires j).length)).filter
        (fun p => lbl j p = a)).card) = S.card :=
      (Finset.card_sigma (s := (Finset.univ : Finset (Fin m)))
        (t := fun j => (Finset.univ : Finset (Fin (P.stackWires j).length)).filter
          (fun p => lbl j p = a))).symm
    have hS_le : S.card ≤ L₁.blockSize a := by
      refine Finset.card_le_card_of_injOn
        (fun ⟨j, p⟩ => (P.stackWires j).get p)
        (fun ⟨j, p⟩ hp => by
          have hp_m := (Finset.mem_sigma.mp hp).2
          have hbl : lbl j p = a := (Finset.mem_filter.mp hp_m).2
          exact Finset.mem_coe.mpr ((KCompLayer.mem_blockWires _ _ _).mpr hbl))
        (fun ⟨j₁, p₁⟩ _ ⟨j₂, p₂⟩ _ heq => by
          have h1 := P.owner_pos_eq_of_getElem j₁ p₁.val p₁.isLt
          have h2 := P.owner_pos_eq_of_getElem j₂ p₂.val p₂.isLt
          have heq_w : (P.stackWires j₁).get p₁ = (P.stackWires j₂).get p₂ := heq
          have hj_eq : j₁ = j₂ := by
            rw [← h1.1, ← h2.1]
            exact congrArg P.block_owner heq_w
          subst hj_eq
          have hp_eq : p₁.val = p₂.val := by
            rw [← h1.2, ← h2.2]
            exact congrArg P.wirePos heq_w
          exact Sigma.ext rfl (heq_of_eq (Fin.ext hp_eq)))
    exact lt_of_le_of_lt (le_trans (hsum_eq ▸ hS_le) (L₁.blockSize_all_le_arity a)) hL1_ar
  obtain ⟨u, hu_bd, hu_sparse⟩ := dkp23_lemma12_hoeffding_substacks hm_pos hr5600 rfl hn_lt hmt
    hm_lb (fun j => (P.stackWires j).length) hLen lbl labels hlabels_card hlbl_cap
  let subLbl : Fin m → Fin r → ℕ := fun j q =>
    L₁.block ((P.stackWires j).get ⟨u j + q.val, lt_of_lt_of_le (by omega) (hu_bd j)⟩)
  have hsparse_all : ∀ a : ℕ,
      10 * (Finset.univ.filter (fun j : Fin m => ∃ q : Fin r, subLbl j q = a)).card < m := by
    intro a
    by_cases ha : a ∈ labels
    · have hsp := hu_sparse a ha
      have hset_eq : Finset.univ.filter (fun j : Fin m => ∃ q : Fin r, subLbl j q = a) =
          Finset.univ.filter (fun j : Fin m =>
            ∃ q : Fin r, ∃ hq : u j + q.val < (P.stackWires j).length,
              lbl j ⟨u j + q.val, hq⟩ = a) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨q, hq⟩
          exact ⟨q, lt_of_lt_of_le (by omega) (hu_bd j), hq⟩
        · rintro ⟨q, _, hq⟩
          exact ⟨q, hq⟩
      rwa [hset_eq]
    · have hemp : Finset.univ.filter (fun j : Fin m => ∃ q : Fin r, subLbl j q = a) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j _ ⟨q, hq⟩
        apply ha
        exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, hq⟩
      rw [hemp, Finset.card_empty]
      omega
  let baseCnt : ℕ → ℕ := fun i =>
    ((Finset.univ : Finset (Fin n)).filter (fun w =>
      L₁.block w = i ∧ P.wirePos w < u (P.block_owner w))).card
  let colAt : ℕ → ℕ → ℕ := fun i cnt =>
    if h : cnt < (L₁.blockList i).reverse.length then
      L₂.block ((L₁.blockList i).reverse.get ⟨cnt, h⟩)
    else 0
  have hcolAt_eq : ∀ i cnt (h : cnt < (L₁.blockList i).reverse.length),
      colAt i cnt = L₂.block ((L₁.blockList i).reverse.get ⟨cnt, h⟩) := fun i cnt h => by
    change (if h' : cnt < (L₁.blockList i).reverse.length then
      L₂.block ((L₁.blockList i).reverse.get ⟨cnt, h'⟩) else 0) = _
    simp only [h, ↓reduceDIte]
  obtain ⟨traj, chosen, _, htraj_step⟩ :=
    secondCubes_greedy_run hm_pos hr_ge2 subLbl baseCnt colAt hsparse_all
  let posOf : SecondCubesState m r → Fin m → ℕ := fun st j => u j + st.popped j
  have hposOf_lt : ∀ st : SecondCubesState m r, ∀ j : Fin m,
      posOf st j < (P.stackWires j).length := fun st j =>
    lt_of_lt_of_le (Nat.add_lt_add_left (st.popped_lt j) (u j)) (hu_bd j)
  have htot_eq_true : ∀ (st : SecondCubesState m r) (i : ℕ),
      scTotalPopped subLbl baseCnt st i =
        ((L₁.blockWires i).filter (fun w => xOfPos P (posOf st) w = true)).card :=
    fun st i => scTotalPopped_eq_card_true P u hu_bd subLbl (fun _ _ => rfl) baseCnt
      (fun _ => rfl) st i
  have hacc_card : ∀ (st : SecondCubesState m r),
      (scAccessibleColors subLbl baseCnt colAt st).card ≤
        (accessCells N4 3 (xOfPos P (posOf st))).card :=
    fun st => scAccessibleColors_card_le_accessCells hn_pos hN4_eq hN4_dep P u hu_bd subLbl
      (fun _ _ => rfl) baseCnt colAt hcolAt_eq htot_eq_true st
  let T : ℕ := ((4 * m) / 5 + 1) * (r - 1)
  have hS_monotone : ∀ a : ℕ, a < T →
      2 ≤ (scAccessibleColors subLbl baseCnt colAt (traj a)).card →
      2 ≤ (scAccessibleColors subLbl baseCnt colAt (traj (a + 1))).card := by
    intro a ha hge2
    obtain ⟨_, _, h3_step, hle2_step⟩ := htraj_step a ha
    by_cases h3 : 3 ≤ (scAccessibleColors subLbl baseCnt colAt (traj a)).card
    · have hsub := h3_step h3
      have hcard_er : (scAccessibleColors subLbl baseCnt colAt (traj a)).card - 1 ≤
          ((scAccessibleColors subLbl baseCnt colAt (traj a)).erase
            (scTopColor subLbl baseCnt colAt (traj a) (chosen a))).card :=
        Finset.pred_card_le_card_erase
      have := Finset.card_le_card hsub
      omega
    · have hle2 : (scAccessibleColors subLbl baseCnt colAt (traj a)).card ≤ 2 := by omega
      have := Finset.card_le_card (hle2_step hle2)
      omega
  have hS_pos : ∀ st : SecondCubesState m r,
      1 ≤ (scAccessibleColors subLbl baseCnt colAt st).card := fun st =>
    Finset.card_pos.mpr ⟨_, Finset.mem_image.mpr ⟨⟨0, hm_pos⟩, Finset.mem_univ _, rfl⟩⟩
  have hS_step_color : ∀ a : ℕ, a < T →
      let c_top := scTopColor subLbl baseCnt colAt (traj a) (chosen a)
      let i_a := scTopLabel subLbl (traj a) (chosen a)
      let k_a := scTotalPopped subLbl baseCnt (traj a) i_a
      colAt i_a k_a = c_top ∧
      k_a < L₁.blockSize i_a ∧
      ∀ b : ℕ, a < b → b ≤ T →
        scTotalPopped subLbl baseCnt (traj a) i_a < scTotalPopped subLbl baseCnt (traj b) i_a := by
    intro a ha c_top i_a k_a
    have hcol : colAt i_a k_a = c_top := rfl
    have hlt_sz : k_a < L₁.blockSize i_a := by
      dsimp only [k_a]
      rw [htot_eq_true (traj a) i_a]
      let w₀ := (P.stackWires (chosen a)).get
        ⟨posOf (traj a) (chosen a), hposOf_lt (traj a) (chosen a)⟩
      have hw0_blk : w₀ ∈ L₁.blockWires i_a := (KCompLayer.mem_blockWires _ _ _).mpr rfl
      have hw0_f : xOfPos P (posOf (traj a)) w₀ = false :=
        (xOfPos_succ_update P (posOf (traj a)) (chosen a) (hposOf_lt (traj a) (chosen a))).1
      have hss : (L₁.blockWires i_a).filter (fun w => xOfPos P (posOf (traj a)) w = true) ⊂
          L₁.blockWires i_a := by
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        refine ⟨w₀, hw0_blk, fun hm => ?_⟩
        rw [(Finset.mem_filter.mp hm).2] at hw0_f; cases hw0_f
      exact Finset.card_lt_card hss
    have hmono_pop : ∀ s u : ℕ, s ≤ u → u ≤ T → ∀ i : ℕ,
        scTotalPopped subLbl baseCnt (traj s) i ≤ scTotalPopped subLbl baseCnt (traj u) i := by
      intro s u hsu huT i
      induction u with
      | zero =>
          have : s = 0 := by omega
          subst this; exact le_rfl
      | succ u ih =>
          rcases eq_or_lt_of_le hsu with rfl | hlt_su
          · exact le_rfl
          · have hsu' : s ≤ u := Nat.lt_succ_iff.mp hlt_su
            have ih' := ih hsu' (Nat.le_of_lt huT)
            obtain ⟨_, hstep, _⟩ := htraj_step u (Nat.lt_of_succ_le huT)
            rw [hstep, scTotalPopped_popAt]
            omega
    refine ⟨hcol, hlt_sz, fun b hab hbT => ?_⟩
    obtain ⟨_, hstep, _⟩ := htraj_step a ha
    have hinc : scTotalPopped subLbl baseCnt (traj (a + 1)) i_a = k_a + 1 := by
      rw [hstep, scTotalPopped_popAt]
      simp [i_a, k_a]
    have hge := hmono_pop (a + 1) b hab hbT i_a
    omega
  have ht_le_T : 2 * t ≤ T := by
    have ht_2r : 2 * t ≤ r ^ 2 / 50 := by dsimp only [t]; omega
    have h25r2 : r ^ 2 ≤ 50 * (((4 * m) / 5 + 1) * (r - 1)) := by
      have hm_r : 100 * r + 1 ≤ 3 * m := hm_lb
      have h4m5 : 4 * m + 4 ≥ 5 * ((4 * m) / 5 + 1) - 4 := by omega
      have hm1 : 25 * r ≤ (4 * m) / 5 + 1 := by omega
      have hm_mul : 25 * r * (r - 1) ≤ ((4 * m) / 5 + 1) * (r - 1) :=
        Nat.mul_le_mul_right _ hm1
      have h50 : r ^ 2 ≤ 50 * (25 * r * (r - 1)) := by
        have hr_le_mul : r ≤ 1250 * (r - 1) := by omega
        calc
          r ^ 2 = r * r := sq r
          _ ≤ r * (1250 * (r - 1)) := Nat.mul_le_mul_left r hr_le_mul
          _ = 50 * (25 * r * (r - 1)) := by ring
      exact le_trans h50 (Nat.mul_le_mul_left 50 hm_mul)
    dsimp only [T]
    omega
  -- Either `traj t₀` reaches `≥ 2` colors for some `t₀ ≤ t`, or all `a ≤ t` stay singleton.
  let hasTwo : ℕ → Prop := fun a => 2 ≤ (scAccessibleColors subLbl baseCnt colAt (traj a)).card
  have hex_two : ∃ t₀ : ℕ, t₀ ≤ t ∧ hasTwo t₀ := by
    by_contra hnone
    push Not at hnone
    have hall_one : ∀ a : ℕ, a ≤ t →
        (scAccessibleColors subLbl baseCnt colAt (traj a)).card = 1 := by
      intro a ha
      have hlt2 : ¬ hasTwo a := hnone a ha
      have hge1 := hS_pos (traj a)
      dsimp only [hasTwo] at hlt2; omega
    have h0_eq : ∃ c₀ : ℕ, ∀ a : ℕ, a ≤ t →
        scAccessibleColors subLbl baseCnt colAt (traj a) = {c₀} := by
      obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp (hall_one 0 (Nat.zero_le t))
      refine ⟨c₀, fun a ha => ?_⟩
      induction a with
      | zero => exact hc₀
      | succ k ih =>
          have hk_le : k ≤ t := by omega
          have hk_lt_T : k < T := lt_of_le_of_lt hk_le (by omega)
          have hSk := ih hk_le
          obtain ⟨_, _, _, hle2⟩ := htraj_step k hk_lt_T
          have hsub : scAccessibleColors subLbl baseCnt colAt (traj k) ⊆
              scAccessibleColors subLbl baseCnt colAt (traj (k + 1)) :=
            hle2 (by rw [hSk]; simp)
          rw [hSk, Finset.singleton_subset_iff] at hsub
          obtain ⟨c', hc'⟩ := Finset.card_eq_one.mp (hall_one (k + 1) ha)
          rw [hc', Finset.mem_singleton] at hsub
          rw [hc', hsub]
    rcases h0_eq with ⟨c₀, hc₀⟩
    have hcap_fail : t ≤ L₂.blockSize c₀ :=
      secondCubes_all_one_contradiction (by omega) L₁ L₂ subLbl baseCnt colAt hcolAt_eq
        traj chosen c₀ hc₀ hS_step_color
    have hlt_L2 : L₂.blockSize c₀ < t := lt_of_le_of_lt (L₂.blockSize_all_le_arity c₀) hL2_ar
    omega
  rcases hex_two with ⟨t₀, ht0_lt, ht0_two⟩
  have hS_tail : ∀ a : ℕ, t₀ ≤ a → a ≤ T →
      2 ≤ (scAccessibleColors subLbl baseCnt colAt (traj a)).card := by
    intro a hta haT
    induction a with
    | zero =>
        have : t₀ = 0 := by omega
        subst this; exact ht0_two
    | succ k ih =>
        rcases eq_or_lt_of_le hta with heq | hlt_k
        · rw [← heq]; exact ht0_two
        · exact hS_monotone k (Nat.lt_of_succ_le haT) (ih (by omega) (by omega))
  let xs : List (Fin n → Bool) :=
    (List.range (T + 1 - t₀)).map (fun s => xOfPos P (posOf (traj (t₀ + s))))
  have hxs_ne : xs ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp only [xs, List.length_map, List.length_range, List.length_nil] at hlen
    omega
  have hxs_len : t ≤ xs.length := by
    simp only [xs, List.length_map, List.length_range]
    omega
  have hxs_branch : ∀ i (hi : i + 1 < xs.length),
      IsZeroToOneStep (xs[i]'(by omega)) (xs[i + 1]'hi) := by
    intro i hi
    have hi_lt : t₀ + i < T := by
      simp only [xs, List.length_map, List.length_range] at hi
      omega
    have hget0 : xs[i]'(by omega) = xOfPos P (posOf (traj (t₀ + i))) := by
      simp [xs]
    have hget1 : xs[i + 1]'hi = xOfPos P (posOf (traj (t₀ + i + 1))) := by
      simp [xs, Nat.add_assoc]
    rw [hget0, hget1]
    obtain ⟨hj_pop, hstep_pop, _⟩ := htraj_step (t₀ + i) hi_lt
    let j := chosen (t₀ + i)
    have hpos_lt := hposOf_lt (traj (t₀ + i)) j
    obtain ⟨hw0, hupd⟩ := xOfPos_succ_update P (posOf (traj (t₀ + i))) j hpos_lt
    have hpos_next : posOf (traj (t₀ + i + 1)) =
        Function.update (posOf (traj (t₀ + i))) j (posOf (traj (t₀ + i)) j + 1) := by
      funext k
      dsimp only [posOf]
      rw [hstep_pop]
      dsimp only [scPopAt]
      by_cases hkj : k = j
      · subst hkj; simp [j, Nat.add_assoc]
      · rw [Function.update_of_ne hkj, Function.update_of_ne hkj]
    rw [hpos_next, hupd]
    exact ⟨_, hw0, rfl⟩
  have hxs_acc : ∀ i (hi : i < xs.length),
      2 ≤ (accessCells N4 (N4.depth - 1) (xs[i]'hi)).card := by
    intro i hi
    have hi_le : t₀ + i ≤ T := by
      simp only [xs, List.length_map, List.length_range] at hi
      omega
    have hget : xs[i]'hi = xOfPos P (posOf (traj (t₀ + i))) := by
      simp [xs]
    rw [hget, hN4_dep]
    exact le_trans (hS_tail (t₀ + i) (by omega) hi_le) (hacc_card (traj (t₀ + i)))
  rcases dkp23_lemma6_growing_branch hN4_sort hxs_ne hxs_branch hxs_acc with ⟨_, _, _, hxs_ar⟩
  omega

/-- **DKP '23 Theorem 11 & DKP '24 Lemma 15 Tight Depth-`4` Arity (`dkp23_theorem11_depth4_tight`):**
Minimal comparator arity of depth-`4` `k`-sorting networks on `n` wires is `Θ(n^{2/3})`:
1. **Upper bound (`DKP '24 Lemma 15`):** for all `n ≥ 1`, there exists a depth-`4` sorting network
   of arity `≤ min n (2 * ⌈n^{1/3}⌉^2) ≤ 8 * n^{2/3}`.
2. **Exact integer lower bound (`[DKP23-E3]`):** for all `n ≥ 5600^3`, every depth-`≤ 4` sorting
   network satisfies `⌊n^{1/3}⌋^2 / 100 ≤ N.arity`.
3. **Uniform real lower bound (`n ≥ 1`, small-`n` absorption):** for every `n ≥ 1` and every
   depth-`≤ 4` sorting network `N`, `(n : ℝ) ^ (2 / 3 : ℝ) / 5600 ^ 2 ≤ N.arity`. -/
theorem dkp23_theorem11_depth4_tight :
    (∀ n : ℕ, 1 ≤ n → ∃ N : KCompNet n, IsKSortingNet N ∧ N.depth = 4 ∧
      N.arity ≤ min n (2 * (intCubeRootCeil n) ^ 2) ∧
      (N.arity : ℝ) ≤ 8 * (n : ℝ) ^ ((2 : ℝ) / 3)) ∧
    (∀ n : ℕ, 5600 ^ 3 ≤ n → ∀ N : KCompNet n, IsKSortingNet N → N.depth ≤ 4 →
      (intCubeRootFloor n) ^ 2 / 100 ≤ N.arity) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ N : KCompNet n, IsKSortingNet N → N.depth ≤ 4 →
      (n : ℝ) ^ ((2 : ℝ) / 3) / (5600 : ℝ) ^ 2 ≤ (N.arity : ℝ)) := by
  refine ⟨fun _ hn => dkp24_lemma15_depth4_upper_bound hn,
    fun _ hn _ hN hd => dkp23_depth4_lower_bound hn hN hd, fun n hn N hN hd => ?_⟩
  set r : ℕ := intCubeRootFloor n
  have hn_lt : n < (r + 1) ^ 3 := lt_succ_intCubeRootFloor_cube n
  have hn_rpow : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ ((r : ℝ) + 1) ^ 2 := by
    have hn_le : (n : ℝ) ≤ ((r : ℝ) + 1) ^ 3 := by
      have : (n : ℝ) < (((r + 1 : ℕ) : ℝ)) ^ 3 := by exact_mod_cast hn_lt
      push_cast at this
      exact this.le
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
    have hpow := Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le (by norm_num : (0 : ℝ) ≤ 2 / 3)
    have hrpow_eq : (((r : ℝ) + 1) ^ 3) ^ ((2 : ℝ) / 3) = ((r : ℝ) + 1) ^ 2 := by
      rw [← Real.rpow_natCast ((r : ℝ) + 1) 3, ← Real.rpow_mul hr_nn]
      norm_num
    rwa [hrpow_eq] at hpow
  by_cases hr5600 : 5600 ≤ r
  · have h5600_cube : 5600 ^ 3 ≤ n := by
      have hpow : 5600 ^ 3 ≤ r ^ 3 := Nat.pow_le_pow_left hr5600 3
      exact le_trans hpow (intCubeRootFloor_cube_le n)
    have har := dkp23_depth4_lower_bound h5600_cube hN hd
    have hnat : (r + 1) ^ 2 ≤ 5600 ^ 2 * (r ^ 2 / 100) := by
      have hr99 : 99 ≤ r ^ 2 := by nlinarith [hr5600]
      have hdiv : r ^ 2 ≤ 100 * (r ^ 2 / 100) + 99 := by omega
      have hsq_pos : 1 ≤ r ^ 2 / 100 := by
        have : 5600 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hr5600 2
        omega
      nlinarith [hr5600, hr99, hdiv, hsq_pos]
    have hreal : ((r : ℝ) + 1) ^ 2 ≤ (5600 : ℝ) ^ 2 * ((r ^ 2 / 100 : ℕ) : ℝ) := by
      have h : ((r + 1 : ℕ) : ℝ) ^ 2 ≤ ((5600 : ℕ) : ℝ) ^ 2 * ((r ^ 2 / 100 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simpa using h
    have har_r : ((r ^ 2 / 100 : ℕ) : ℝ) ≤ (N.arity : ℝ) := by exact_mod_cast har
    have hmul : (5600 : ℝ) ^ 2 * ((r ^ 2 / 100 : ℕ) : ℝ) ≤ (5600 : ℝ) ^ 2 * (N.arity : ℝ) :=
      mul_le_mul_of_nonneg_left har_r (by positivity)
    rw [div_le_iff₀ (by positivity), mul_comm (N.arity : ℝ) ((5600 : ℝ) ^ 2)]
    exact le_trans hn_rpow (le_trans hreal hmul)
  · have hr_le : r + 1 ≤ 5600 := by omega
    have hsq_le : ((r : ℝ) + 1) ^ 2 ≤ (5600 : ℝ) ^ 2 := by
      have : (r + 1 : ℕ) ^ 2 ≤ 5600 ^ 2 := Nat.pow_le_pow_left hr_le 2
      have hcast : ((r + 1 : ℕ) : ℝ) ^ 2 ≤ ((5600 : ℕ) : ℝ) ^ 2 := by exact_mod_cast this
      simpa using hcast
    have har1 : (1 : ℝ) ≤ (N.arity : ℝ) := by exact_mod_cast KCompNet.one_le_arity hn N
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hn_rpow, hsq_le, har1]

end Depth4TightTheorem

end PNP.DKP23Depth4CubeUpperAndSecondCubesCore
