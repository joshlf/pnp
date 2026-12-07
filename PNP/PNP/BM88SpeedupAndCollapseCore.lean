/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BM88ArthurMerlinGamesCore

/-!
# Babai–Moran (1988) Speedup, Constant-Round Collapse, `AM = AM₁`, and `AM ⊆ Π₂ᵖ`

This module formalizes the three flagship theorems of László Babai and Shlomo Moran,
*"Arthur-Merlin games: A randomized proof system, and a hierarchy of complexity classes"*,
*Journal of Computer and System Sciences* **36**(2):254–276, 1988
(`doi:10.1016/0022-0000(88)90028-1`):

## Main Results

1. **Flagship Theorem 1 — Swapping Lemma (`bm88_ma_subset_am`, `MA ⊆ AM`):**
   Amplifying Arthur's public coins by `2 * u` parallel trials with `u = 6 * (|y| + 2)` shrinks
   per-witness error below `2 ^ (-(|y| + 2))`, allowing Arthur and Merlin to swap order by a finite
   union bound over all `2 ^ |y|` Merlin messages (`swap_ma2_eval`), yielding `InMA L → InAM L`
   (and `InAMk 3 L → InAM L` via Markov splitting on the outer Arthur round).
2. **Flagship Theorem 2 — Speedup & Constant-Round Collapse (`bm88_mam_subset_am`,
   `bm88_amam_subset_am`, `bm88_am_speedup_step`, `bm88_const_round_collapse_to_am`):**
   - `swap_ma_succ3_eval`: amplifies the `(k + 2)`-move inner Arthur-first subgame `A₂ M₃ ⋯` of any
     `MA[k + 3]` game by `2 * u` (`u ≥ 6 * (|M₁| + 2)`) and swaps `M₁` past `A₂`, merging `M₁`
     with `M₃^{\otimes 2u}` to collapse `MA[k + 3] ⊆ AM[k + 2]` (`MAM ⊆ AM` at `k = 0`).
   - `bm88_am_drop_two`: amplifies any `AM[k + 4]` game to `(63/64, 1/64)` via `36`-fold parallel
     repetition, splits on the first Arthur coin `r₁`, applies `swap_ma_succ3_eval` to the inner
     `MA[k + 3]` subgame, and merges `A₁` with `A₂^{\otimes 2u}`, proving `AM[k + 4] ⊆ AM[k + 2]`
     (in particular `AMAM ⊆ AM` at `k = 0`).
   - `bm88_const_round_collapse_to_am`: by strong induction on `k ≥ 2`, collapses the entire
     constant-round hierarchy to `AM = AM[2]`:
     `∀ k ≥ 2, (InAMk k L ↔ InAM L) ∧ (InMAk (k + 1) L ↔ InAM L)` and
     `∀ k ≥ 1, InAMk (2 * k) L ↔ InAMk (k + 1) L`.
3. **Flagship Theorem 3 — Perfect Completeness (`bm88_am_perfect_completeness`, `AM = AM₁`) and
   Sipser–Lautemann Inclusion (`bm88_am_subset_pi2`, `AM ⊆ Π₂ᵖ`):**
   - Develops bitwise `bm88WordXor` (`CorePolyTimeFn` + bijection on `wordsOfLen M`) and proves
     exact XOR-shift covering completeness (`bm88_xor_shift_perfect_cover`) and soundness
     (`bm88_xor_shift_soundness_ub`).
   - Compiles every `InAM` game into a `2`-round `AMGame .arthur 2` with exact completeness `= 1`
     and soundness `≤ 1/3` (`bm88_am_perfect_completeness`), and embeds every `InAM1` language
     directly into clocked `BinaryMachine` `InBM_PiP 2` (`bm88_am1_subset_pi2`, `bm88_am_subset_pi2`).
-/

set_option autoImplicit false

namespace PNP.BM88

open scoped BigOperators
open PNP.HeytingRefutationLattice
  (pairWord fstWord sndWord pairWord_length fstWord_pairWord sndWord_pairWord)
open PNP.HeytingFPBinaryBridge
  (CorePolyTimeFn core_id core_const core_fst core_snd core_fst_of core_snd_of core_comp core_pair
    core_append core_ite core_iteBool core_consBit_of core_tailW_of core_isNil_of
    core_loopBits_bounded core_unaryLenMul)
open PNP.ConstructiveKarpLipton
  (wordsOfLen wordsOfLen_length wordsOfLen_nodup mem_wordsOfLen_iff)
open PNP.BogdanovTrevisanAMDerandCore
  (core_polyUnary wordsOfLen_add_eq_flatMap)
open PNP.SecondOrderBoundedArith (InBM_P)
open PNP.SecondOrderPHHierarchy
  (InBM_PiP altQuantSat inBM_P_iff_corePolyTimeFn core_take core_drop core_lenLe core_lenEq
    core_andBool core_orBool core_notBool core_headBool core_boundedAll coeff_poly_le_pow_plus_two)

/-! ## Section 1: Pure-`ℚ` Markov Splitting, Prefix Averages, and `MA ⊆ AM` Swapping -/

/-- Exact rational decay bound: whenever `6 * (q + 2) ≤ u`, `((8 : ℚ) / 9) ^ u ≤ (1 / 2) ^ (q + 2)`. -/
theorem eight_ninths_pow_le_half_pow {q u : Nat} (hu : 6 * (q + 2) ≤ u) :
    ((8 : ℚ) / 9) ^ u ≤ ((1 : ℚ) / 2) ^ (q + 2) :=
  le_trans
    (pow_le_pow_of_le_one (by positivity) (by norm_num) hu)
    (eight_ninths_pow_six_mul_le (q + 2))

private theorem eight_ninths_pow_36_le : ((8 : ℚ) / 9) ^ 36 ≤ (1 : ℚ) / 64 := by
  have h36 : (36 : Nat) = 6 * 6 := rfl
  rw [h36, pow_mul]
  calc (((8 : ℚ) / 9) ^ 6) ^ 6 ≤ ((1 : ℚ) / 2) ^ 6 :=
        pow_le_pow_left₀ (by positivity) eight_ninths_pow_six_le_half 6
    _ = 1 / 64 := by norm_num

private theorem bm88_u_ge_aux (c d n : Nat) :
    6 * (c * (n + 1) ^ d + 2) ≤ 6 * (c + 2) * (n + 1) ^ d := by
  have hpow : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
  nlinarith

private theorem bm88_two_u_plus_one_le (uC uD c d n : Nat) :
    (2 * (uC * (n + 1) ^ uD) + 1) * (c * (n + 1) ^ d) ≤
      (2 * uC + 1) * c * (n + 1) ^ (uD + d) := by
  have hpow : 1 ≤ (n + 1) ^ uD := Nat.one_le_pow uD (n + 1) (Nat.succ_pos n)
  have h1 : 2 * (uC * (n + 1) ^ uD) + 1 ≤ (2 * uC + 1) * (n + 1) ^ uD := by nlinarith
  calc (2 * (uC * (n + 1) ^ uD) + 1) * (c * (n + 1) ^ d)
      ≤ ((2 * uC + 1) * (n + 1) ^ uD) * (c * (n + 1) ^ d) :=
        Nat.mul_le_mul_right _ h1
    _ = (2 * uC + 1) * c * (n + 1) ^ (uD + d) := by rw [pow_add]; ring

private theorem bm88_m_plus_two_u_m_le (uC uD c d n : Nat) :
    c * (n + 1) ^ d + 2 * (uC * (n + 1) ^ uD) * (c * (n + 1) ^ d) ≤
      (2 * uC + 1) * c * (n + 1) ^ (uD + d) := by
  have h := bm88_two_u_plus_one_le uC uD c d n
  have heq : c * (n + 1) ^ d + 2 * (uC * (n + 1) ^ uD) * (c * (n + 1) ^ d) =
      (2 * (uC * (n + 1) ^ uD) + 1) * (c * (n + 1) ^ d) := by ring
  rw [heq]; exact h

private theorem bm88_perf_coin_le (c d n : Nat) :
    (c * (n + 1) ^ d + 2) * (c * (n + 1) ^ d) ≤ (c + 2) * c * (n + 1) ^ (d + d) := by
  have hpow : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
  have h1 : c * (n + 1) ^ d + 2 ≤ (c + 2) * (n + 1) ^ d := by nlinarith
  calc (c * (n + 1) ^ d + 2) * (c * (n + 1) ^ d)
      ≤ ((c + 2) * (n + 1) ^ d) * (c * (n + 1) ^ d) := Nat.mul_le_mul_right _ h1
    _ = (c + 2) * c * (n + 1) ^ (d + d) := by rw [pow_add]; ring

private theorem bm88_perf_msg_le (c d mc md n : Nat) :
    c * (n + 1) ^ d + (c * (n + 1) ^ d + 2) * (mc * (n + 1) ^ md) ≤
      (c + (c + 2) * mc) * (n + 1) ^ (d + md) := by
  have hpowD : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
  have hpowW : 1 ≤ (n + 1) ^ md := Nat.one_le_pow md (n + 1) (Nat.succ_pos n)
  have h1 : c * (n + 1) ^ d + 2 ≤ (c + 2) * (n + 1) ^ d := by nlinarith
  have h2 : (c * (n + 1) ^ d + 2) * (mc * (n + 1) ^ md) ≤
      ((c + 2) * mc) * (n + 1) ^ (d + md) := by
    calc (c * (n + 1) ^ d + 2) * (mc * (n + 1) ^ md)
        ≤ ((c + 2) * (n + 1) ^ d) * (mc * (n + 1) ^ md) := Nat.mul_le_mul_right _ h1
      _ = ((c + 2) * mc) * (n + 1) ^ (d + md) := by rw [pow_add]; ring
  have h3 : c * (n + 1) ^ d ≤ c * (n + 1) ^ (d + md) := by
    rw [pow_add, ← Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ hpowW
  have heq : (c + (c + 2) * mc) * (n + 1) ^ (d + md) =
      c * (n + 1) ^ (d + md) + ((c + 2) * mc) * (n + 1) ^ (d + md) := by ring
  rw [heq]
  exact Nat.add_le_add h3 h2

/-- Exact `2^w * (1/2)^(w + 2) = 1/4` cancellation identity for union-bound swapping. -/
theorem two_pow_mul_half_pow_add_two (w : Nat) :
    (2 : ℚ) ^ w * ((1 : ℚ) / 2) ^ (w + 2) = 1 / 4 := by
  rw [pow_add, one_div, inv_pow, ← mul_assoc, mul_inv_cancel₀ (by positivity : (2 : ℚ) ^ w ≠ 0),
    one_mul]
  norm_num

/-- Markov splitting on a uniform average over `wordsOfLen m`: if `63 / 64 ≤ avg f` and
every `f r ≤ 1`, while `3 / 4 ≤ g r` whenever `2 / 3 ≤ f r` (and `0 ≤ g r` always), then
`2 / 3 ≤ avg g`. -/
theorem markov_boost_complete {m : Nat} (f g : Word → ℚ)
    (hf1 : ∀ r ∈ wordsOfLen m, f r ≤ 1)
    (hg0 : ∀ r ∈ wordsOfLen m, 0 ≤ g r)
    (havg : (63 : ℚ) / 64 ≤ ((wordsOfLen m).map f).sum / (2 : ℚ) ^ m)
    (hstep : ∀ r ∈ wordsOfLen m, (2 : ℚ) / 3 ≤ f r → (3 : ℚ) / 4 ≤ g r) :
    (2 : ℚ) / 3 ≤ ((wordsOfLen m).map g).sum / (2 : ℚ) ^ m := by
  have hden : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [le_div_iff₀ hden] at havg ⊢
  have hpt : ∀ r ∈ wordsOfLen m, (9 : ℚ) / 4 * f r - 3 / 2 ≤ g r := by
    intro r hr
    by_cases h23 : (2 : ℚ) / 3 ≤ f r
    · have hf := hf1 r hr
      have hg := hstep r hr h23
      linarith
    · have hg := hg0 r hr
      linarith
  have hsum : ((wordsOfLen m).map fun r => (9 : ℚ) / 4 * f r - 3 / 2).sum ≤
      ((wordsOfLen m).map g).sum :=
    list_sum_map_le_rat _ _ _ hpt
  have hlin : ((wordsOfLen m).map fun r => (9 : ℚ) / 4 * f r - 3 / 2).sum =
      (9 : ℚ) / 4 * ((wordsOfLen m).map f).sum - (3 : ℚ) / 2 * (2 : ℚ) ^ m := by
    have hsub : (fun r => (9 : ℚ) / 4 * f r - 3 / 2) =
        (fun r => (9 : ℚ) / 4 * f r + (-(3 : ℚ) / 2)) := by
      funext r; ring
    rw [hsub, list_sum_map_add_rat, list_sum_map_mul_left_rat, list_sum_map_const_rat,
      wordsOfLen_length, Nat.cast_pow, Nat.cast_ofNat]
    ring
  linarith

/-- Markov splitting on a uniform average over `wordsOfLen m`: if `avg f ≤ 1 / 64` and
every `0 ≤ f r`, while `g r ≤ 1 / 4` whenever `f r ≤ 1 / 3` (and `g r ≤ 1` always), then
`avg g ≤ 1 / 3`. -/
theorem markov_boost_sound {m : Nat} (f g : Word → ℚ)
    (hf0 : ∀ r ∈ wordsOfLen m, 0 ≤ f r)
    (hg1 : ∀ r ∈ wordsOfLen m, g r ≤ 1)
    (havg : ((wordsOfLen m).map f).sum / (2 : ℚ) ^ m ≤ (1 : ℚ) / 64)
    (hstep : ∀ r ∈ wordsOfLen m, f r ≤ (1 : ℚ) / 3 → g r ≤ (1 : ℚ) / 4) :
    ((wordsOfLen m).map g).sum / (2 : ℚ) ^ m ≤ (1 : ℚ) / 3 := by
  have hden : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [div_le_iff₀ hden] at havg ⊢
  have hpt : ∀ r ∈ wordsOfLen m, g r ≤ (1 : ℚ) / 4 + (9 : ℚ) / 4 * f r := by
    intro r hr
    by_cases h13 : f r ≤ (1 : ℚ) / 3
    · have hf := hf0 r hr
      have hg := hstep r hr h13
      linarith
    · have hg := hg1 r hr
      linarith
  have hsum : ((wordsOfLen m).map g).sum ≤
      ((wordsOfLen m).map fun r => (1 : ℚ) / 4 + (9 : ℚ) / 4 * f r).sum :=
    list_sum_map_le_rat _ _ _ hpt
  have hlin : ((wordsOfLen m).map fun r => (1 : ℚ) / 4 + (9 : ℚ) / 4 * f r).sum =
      (1 : ℚ) / 4 * (2 : ℚ) ^ m + (9 : ℚ) / 4 * ((wordsOfLen m).map f).sum := by
    rw [list_sum_map_add_rat, list_sum_map_const_rat, list_sum_map_mul_left_rat,
      wordsOfLen_length, Nat.cast_pow, Nat.cast_ofNat]
    ring
  linarith

/-- Uniform average over `wordsOfLen (a + b)` splits into nested uniform averages over
`wordsOfLen a` and `wordsOfLen b`. -/
theorem avg_wordsOfLen_add_split (a b : Nat) (f : Word → Word → ℚ) :
    ((wordsOfLen (a + b)).map fun w => f (w.take a) (w.drop a)).sum / (2 : ℚ) ^ (a + b) =
      ((wordsOfLen a).map fun u =>
        ((wordsOfLen b).map fun v => f u v).sum / (2 : ℚ) ^ b).sum / (2 : ℚ) ^ a := by
  rw [wordsOfLen_add_eq_flatMap a b, list_sum_flatMap_rat]
  have hmap :
      ((wordsOfLen a).map fun u =>
        (((wordsOfLen b).map (u ++ ·)).map fun w => f (w.take a) (w.drop a)).sum) =
      ((wordsOfLen a).map fun u => ((wordsOfLen b).map fun v => f u v).sum) := by
    refine List.map_congr_left fun u hu => ?_
    have huL : u.length = a := (mem_wordsOfLen_iff a u).mp hu
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun v _ => ?_)
    simp only [Function.comp_def, List.take_left' huL, List.drop_left' huL]
  rw [hmap, pow_add]
  have hdiv : ∀ (xs : List Word) (h : Word → ℚ) (c : ℚ),
      (xs.map fun u => h u / c).sum = (xs.map h).sum / c := by
    intro xs h c
    have heq : (xs.map fun u => h u / c) = (xs.map fun u => h u * c⁻¹) :=
      List.map_congr_left fun u _ => div_eq_mul_inv _ _
    rw [heq, list_sum_map_mul_right_rat, ← div_eq_mul_inv]
  rw [hdiv, div_div, mul_comm ((2 : ℚ) ^ b) ((2 : ℚ) ^ a)]

/-- Verifier predicate for the `2`-move `MA → AM` amplified swap (`M₁ A₂ → A₂^{\otimes 2u} M₁`). -/
def swapMajPred2 (V : Word → Bool) (m u : Nat) (z : Word) : Bool :=
  decide (u ≤ (List.range (2 * u)).countP fun i =>
    V (pairWord (pairWord (fstWord (fstWord z)) (sndWord z))
      (sliceWord (sndWord (fstWord z)) i m)))

/-- Exact countP-to-`parMajPayoff` identity for `2 * u` slices of a `1`-move Arthur subgame. -/
private theorem swapMajPred2_eq_parMajPayoff (V : Word → Bool) (m u : Nat) (base R y : Word) :
    (if swapMajPred2 V m u (pairWord (pairWord base R) y) = true then (1 : ℚ) else 0) =
      parMajPayoff V u (fun i : Fin (2 * u) => pairWord (pairWord base y) (sliceWord R i.1 m)) := by
  dsimp only [swapMajPred2, parMajPayoff, parAccCount]
  simp only [fstWord_pairWord, sndWord_pairWord]
  have hcnt :
      (List.range (2 * u)).countP (fun i => V (pairWord (pairWord base y) (sliceWord R i m))) =
      (Finset.univ.filter fun i : Fin (2 * u) =>
        V (pairWord (pairWord base y) (sliceWord R i.1 m)) = true).card := by
    have hfin : (Finset.univ.filter fun i : Fin (2 * u) =>
        V (pairWord (pairWord base y) (sliceWord R i.1 m)) = true).card =
        ((List.finRange (2 * u)).filter fun i : Fin (2 * u) =>
          V (pairWord (pairWord base y) (sliceWord R i.1 m))).length := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange (2 * u)).filter _)]
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
        List.mem_filter, List.mem_finRange]
    rw [hfin, List.countP_eq_length_filter]
    have hmap : List.range (2 * u) = (List.finRange (2 * u)).map Fin.val := by
      apply List.ext_getElem <;> simp
    rw [hmap, List.filter_map, List.length_map]
    rfl
  rw [hcnt]
  by_cases hge : u ≤ (Finset.univ.filter fun i : Fin (2 * u) =>
      V (pairWord (pairWord base y) (sliceWord R i.1 m)) = true).card <;>
    simp [hge]

/-- **Core Quantifier-Swapping Lemma for `MA[2]` (`swap_ma2_eval`):**
Amplifying Arthur's coins `2 * u` times with `6 * (wLen + 2) ≤ u` and swapping `M₁` after `A₂`
maps `≥ 2/3` to `≥ 3/4` and `≤ 1/3` to `≤ 1/4`. -/
theorem swap_ma2_eval (V : Word → Bool) (m wLen u : Nat) (hu : 6 * (wLen + 2) ≤ u) (base : Word) :
    ((2 : ℚ) / 3 ≤ evalGameVal V m wLen .merlin 2 base →
      (3 : ℚ) / 4 ≤ evalGameVal (swapMajPred2 V m u) (2 * u * m) wLen .arthur 2 base) ∧
    (evalGameVal V m wLen .merlin 2 base ≤ (1 : ℚ) / 3 →
      evalGameVal (swapMajPred2 V m u) (2 * u * m) wLen .arthur 2 base ≤ (1 : ℚ) / 4) := by
  have hdec : ((8 : ℚ) / 9) ^ u ≤ ((1 : ℚ) / 2) ^ (wLen + 2) := eight_ninths_pow_le_half_pow hu
  have h14 : ((8 : ℚ) / 9) ^ u ≤ (1 : ℚ) / 4 := by
    refine le_trans hdec ?_
    have h2 : 2 ≤ wLen + 2 := by omega
    calc ((1 : ℚ) / 2) ^ (wLen + 2) ≤ ((1 : ℚ) / 2) ^ 2 :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) h2
      _ = 1 / 4 := by norm_num
  have hpar_eq : ∀ y : Word,
      ((wordsOfLen (2 * u * m)).map fun R =>
        if swapMajPred2 V m u (pairWord (pairWord base R) y) = true then (1 : ℚ) else 0).sum /
          (2 : ℚ) ^ (2 * u * m) =
      evalParPayoff m wLen (parMajPayoff V u) .arthur 1 (fun _ => pairWord base y) := fun y => by
    dsimp only [evalParPayoff]
    congr 1
    exact congrArg List.sum (List.map_congr_left fun R _ =>
      swapMajPred2_eq_parMajPayoff V m u base R y)
  refine ⟨fun hc => ?_, fun hs => ?_⟩
  · obtain ⟨q, hq, hmax⟩ := exists_eq_listMax
      (xs := (wordsOfLen wLen).map fun y => evalGameVal V m wLen .arthur 1 (pairWord base y))
      (by simp [wordsOfLen_ne_nil])
      (fun q hq => by
        rcases List.mem_map.mp hq with ⟨y, _, rfl⟩
        exact evalGameVal_nonneg V m wLen .arthur 1 _)
    rcases List.mem_map.mp hq with ⟨y₀, hy₀, rfl⟩
    have hy0_ge : (2 : ℚ) / 3 ≤ evalGameVal V m wLen .arthur 1 (pairWord base y₀) := by
      rw [← hmax]; exact hc
    have hcomp := bm88_k_round_parallel_completeness V m wLen u .arthur 1 (pairWord base y₀) hy0_ge
    rw [← hpar_eq y₀] at hcomp
    have hle :
        ((wordsOfLen (2 * u * m)).map fun R =>
          if swapMajPred2 V m u (pairWord (pairWord base R) y₀) = true then (1 : ℚ) else 0).sum /
            (2 : ℚ) ^ (2 * u * m) ≤
        evalGameVal (swapMajPred2 V m u) (2 * u * m) wLen .arthur 2 base := by
      dsimp only [evalGameVal]
      refine div_le_div_of_nonneg_right (list_sum_map_le_rat _ _ _ fun R _ => ?_) (by positivity)
      exact le_listMax (List.mem_map.mpr ⟨y₀, hy₀, rfl⟩)
    linarith
  · have hstep :
        evalGameVal (swapMajPred2 V m u) (2 * u * m) wLen .arthur 2 base ≤
        ((wordsOfLen wLen).map fun y =>
          evalParPayoff m wLen (parMajPayoff V u) .arthur 1 (fun _ => pairWord base y)).sum := by
      dsimp only [evalGameVal]
      have h1 :
          ((wordsOfLen (2 * u * m)).map fun R =>
            listMax ((wordsOfLen wLen).map fun y =>
              if swapMajPred2 V m u (pairWord (pairWord base R) y) = true then (1 : ℚ) else 0)).sum ≤
          ((wordsOfLen (2 * u * m)).map fun R =>
            ((wordsOfLen wLen).map fun y =>
              if swapMajPred2 V m u (pairWord (pairWord base R) y) = true then (1 : ℚ) else 0).sum).sum :=
        list_sum_map_le_rat _ _ _ fun R _ =>
          listMax_le_sum fun q hq => by
            rcases List.mem_map.mp hq with ⟨y, _, rfl⟩
            cases swapMajPred2 V m u (pairWord (pairWord base R) y) <;> norm_num
      calc _ ≤ ((wordsOfLen (2 * u * m)).map fun R =>
                ((wordsOfLen wLen).map fun y =>
                  if swapMajPred2 V m u (pairWord (pairWord base R) y) = true then (1 : ℚ) else 0).sum).sum /
                (2 : ℚ) ^ (2 * u * m) :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ = ((wordsOfLen wLen).map fun y =>
              ((wordsOfLen (2 * u * m)).map fun R =>
                if swapMajPred2 V m u (pairWord (pairWord base R) y) = true then (1 : ℚ) else 0).sum).sum /
              (2 : ℚ) ^ (2 * u * m) := by
            rw [list_sum_comm_rat]
        _ = ((wordsOfLen wLen).map fun y =>
              ((wordsOfLen (2 * u * m)).map fun R =>
                if swapMajPred2 V m u (pairWord (pairWord base R) y) = true then (1 : ℚ) else 0).sum /
                (2 : ℚ) ^ (2 * u * m)).sum := by
            have hdiv : ∀ (xs : List Word) (h : Word → ℚ) (c : ℚ),
                (xs.map fun y => h y / c).sum = (xs.map h).sum / c := by
              intro xs h c
              have heq : (xs.map fun y => h y / c) = (xs.map fun y => h y * c⁻¹) :=
                List.map_congr_left fun y _ => div_eq_mul_inv _ _
              rw [heq, list_sum_map_mul_right_rat, ← div_eq_mul_inv]
            rw [hdiv]
        _ = ((wordsOfLen wLen).map fun y =>
              evalParPayoff m wLen (parMajPayoff V u) .arthur 1 (fun _ => pairWord base y)).sum :=
            congrArg List.sum (List.map_congr_left fun y _ => hpar_eq y)
    have hbound :
        ((wordsOfLen wLen).map fun y =>
          evalParPayoff m wLen (parMajPayoff V u) .arthur 1 (fun _ => pairWord base y)).sum ≤
        (1 : ℚ) / 4 := by
      calc _ ≤ ((wordsOfLen wLen).map fun _ => ((1 : ℚ) / 2) ^ (wLen + 2)).sum := by
            refine list_sum_map_le_rat _ _ _ fun y hy => ?_
            have hy_le : evalGameVal V m wLen .arthur 1 (pairWord base y) ≤ (1 : ℚ) / 3 :=
              le_trans (le_listMax (List.mem_map.mpr ⟨y, hy, rfl⟩)) hs
            exact le_trans
              (bm88_k_round_parallel_soundness V m wLen u .arthur 1 (pairWord base y) hy_le)
              hdec
        _ = (2 : ℚ) ^ wLen * ((1 : ℚ) / 2) ^ (wLen + 2) := by
            rw [list_sum_map_const_rat, wordsOfLen_length, Nat.cast_pow, Nat.cast_ofNat]
        _ = 1 / 4 := two_pow_mul_half_pow_add_two wLen
    exact le_trans hstep hbound

/-- **Flagship Theorem 1 (Babai–Moran 1988, `MA ⊆ AM`, `bm88_ma_subset_am`):**
Every clocked polynomial-time `MA` game converts into a clocked polynomial-time `AM` game
with completeness `≥ 3/4 ≥ 2/3` and soundness `≤ 1/4 ≤ 1/3` by amplifying Arthur's coins
`2 * 6 * (|y| + 2)` times and swapping quantifiers via the union bound over all `2 ^ |y|`
Merlin messages. -/
theorem bm88_ma_subset_am {L : Word → Bool} (hMA : InMA L) : InAM L := by
  obtain ⟨G, hG⟩ := hMA
  let uC := 6 * (G.msgC + 2)
  let uD := G.msgD
  let xFn : Word → Word := fun z => fstWord (fstWord z)
  have hxFn : CorePolyTimeFn xFn := core_fst_of core_fst
  let mFn : Word → Word := fun z => List.replicate (G.coinC * ((xFn z).length + 1) ^ G.coinD) true
  have hmFn : CorePolyTimeFn mFn := core_polyUnary G.coinC G.coinD hxFn
  let uFn : Word → Word := fun z => List.replicate (uC * ((xFn z).length + 1) ^ uD) true
  have huFn : CorePolyTimeFn uFn := core_polyUnary uC uD hxFn
  let twoUFn : Word → Word := fun z => List.replicate (2 * (uFn z).length) true
  have htwoUFn : CorePolyTimeFn twoUFn :=
    (core_append huFn huFn).of_eq fun z => by
      simp only [twoUFn, uFn, List.length_replicate]
      rw [← List.replicate_add]; congr 1; omega
  let sliceAcc : Word → Nat → Bool := fun z i =>
    G.acceptsRaw (pairWord (pairWord (xFn z) (sndWord z))
      (sliceWord (sndWord (fstWord z)) i (mFn z).length))
  have hsliceAcc : CorePolyTimeFn (fun p => [sliceAcc (fstWord p) (sndWord p).length]) := by
    have hsliceR : CorePolyTimeFn (fun p =>
        sliceWord (sndWord (fstWord (fstWord p))) (sndWord p).length (mFn (fstWord p)).length) :=
      (core_take
        (core_drop (core_snd_of (core_fst_of core_fst))
          (core_unaryLenMul core_snd (core_comp hmFn core_fst)))
        (core_comp hmFn core_fst)).of_eq fun _ => by simp only [sliceWord, List.length_replicate]
    exact (core_comp G.core_acceptsRaw
      (core_pair (core_pair (core_comp hxFn core_fst) (core_snd_of core_fst)) hsliceR)).of_eq
      fun _ => rfl
  let R : Word → Bool := fun z =>
    decide ((uFn z).length ≤ (List.range (twoUFn z).length).countP (sliceAcc z))
  have hR : CorePolyTimeFn (fun z => [R z]) :=
    (core_lenLe huFn (core_boundedCount_bm88 htwoUFn hsliceAcc)).of_eq fun z => by
      simp only [R, List.length_replicate]
  obtain ⟨G', hcc, hcd, hmc, hmd, hAcc⟩ :=
    AMGame.ofCorePolyTime .arthur 2 R hR (2 * uC * G.coinC) (uD + G.coinD) G.msgC G.msgD
  refine ⟨G', fun x => ?_⟩
  let u := uC * (x.length + 1) ^ uD
  have hcl : G'.coinLen x.length = 2 * u * G.coinLen x.length := by
    simp only [AMGame.coinLen, hcc, hcd, u, pow_add]; ring
  have hml : G'.msgLen x.length = G.msgLen x.length := by
    simp only [AMGame.msgLen, hmc, hmd]
  have hu_ge : 6 * (G.msgLen x.length + 2) ≤ u :=
    bm88_u_ge_aux G.msgC G.msgD x.length
  have hval_eq : G'.gameVal x =
      evalGameVal (swapMajPred2 G.acceptsRaw (G.coinLen x.length) u)
        (2 * u * G.coinLen x.length) (G.msgLen x.length) .arthur 2 x := by
    dsimp only [AMGame.gameVal]
    rw [hcl, hml, evalGameVal_congr _ _ _ _ _ hAcc]
    dsimp only [evalGameVal]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
    refine listMax_map_congr _ _ _ fun y _ => ?_
    have hReq : R (pairWord (pairWord x r) y) =
        swapMajPred2 G.acceptsRaw (G.coinLen x.length) u (pairWord (pairWord x r) y) := by
      simp only [R, swapMajPred2, sliceAcc, xFn, mFn, uFn, twoUFn, fstWord_pairWord,
        sndWord_pairWord, List.length_replicate, AMGame.coinLen, u]
    rw [hReq]
  have hsw := swap_ma2_eval G.acceptsRaw (G.coinLen x.length) (G.msgLen x.length) u hu_ge x
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [hval_eq]
    exact le_trans (by norm_num : (2 : ℚ) / 3 ≤ 3 / 4) (hsw.1 ((hG x).1 hx))
  · rw [hval_eq]
    exact le_trans (hsw.2 ((hG x).2 hx)) (by norm_num : (1 : ℚ) / 4 ≤ 1 / 3)

/-- **`AM[3] ⊆ AM[2]` (`bm88_am3_subset_am`):**
Amplifying an `AM[3]` (`A₁ M₁ A₂`) game by `36` parallel copies yields `(63/64, 1/64)`, after which
splitting on `A₁`, swapping the inner `M₁ A₂` to `A₂^{\otimes 2u} M₁` via `swap_ma2_eval`, and
merging `A₁` with `A₂^{\otimes 2u}` collapses `AM[3]` into `AM[2]`. -/
theorem bm88_am3_subset_am {L : Word → Bool} (hAM3 : InAMk 3 L) : InAM L := by
  obtain ⟨G0, hG0⟩ := hAM3
  obtain ⟨G, _, _, _, _, hAmp⟩ := bm88_parallel_game_amplification G0 36 0
  have h89 : ((8 : ℚ) / 9) ^ 36 ≤ (1 : ℚ) / 64 := eight_ninths_pow_36_le
  let uC := 6 * (G.msgC + 2)
  let uD := G.msgD
  let xFn : Word → Word := fun z => fstWord (fstWord z)
  have hxFn : CorePolyTimeFn xFn := core_fst_of core_fst
  let mFn : Word → Word := fun z => List.replicate (G.coinC * ((xFn z).length + 1) ^ G.coinD) true
  have hmFn : CorePolyTimeFn mFn := core_polyUnary G.coinC G.coinD hxFn
  let uFn : Word → Word := fun z => List.replicate (uC * ((xFn z).length + 1) ^ uD) true
  have huFn : CorePolyTimeFn uFn := core_polyUnary uC uD hxFn
  let twoUFn : Word → Word := fun z => List.replicate (2 * (uFn z).length) true
  have htwoUFn : CorePolyTimeFn twoUFn :=
    (core_append huFn huFn).of_eq fun z => by
      simp only [twoUFn, uFn, List.length_replicate]
      rw [← List.replicate_add]; congr 1; omega
  let r1Fn : Word → Word := fun z => (sndWord (fstWord z)).take (mFn z).length
  have hr1Fn : CorePolyTimeFn r1Fn := core_take (core_snd_of core_fst) hmFn
  let r2Fn : Word → Word := fun z => (sndWord (fstWord z)).drop (mFn z).length
  have hr2Fn : CorePolyTimeFn r2Fn := core_drop (core_snd_of core_fst) hmFn
  let sliceAcc : Word → Nat → Bool := fun z i =>
    G.acceptsRaw (pairWord (pairWord (pairWord (xFn z) (r1Fn z)) (sndWord z))
      (sliceWord (r2Fn z) i (mFn z).length))
  have hsliceAcc : CorePolyTimeFn (fun p => [sliceAcc (fstWord p) (sndWord p).length]) := by
    have hsliceR : CorePolyTimeFn (fun p =>
        sliceWord (r2Fn (fstWord p)) (sndWord p).length (mFn (fstWord p)).length) :=
      (core_take
        (core_drop (core_comp hr2Fn core_fst)
          (core_unaryLenMul core_snd (core_comp hmFn core_fst)))
        (core_comp hmFn core_fst)).of_eq fun _ => by simp only [sliceWord, List.length_replicate]
    exact (core_comp G.core_acceptsRaw
      (core_pair (core_pair (core_pair (core_comp hxFn core_fst) (core_comp hr1Fn core_fst))
        (core_snd_of core_fst)) hsliceR)).of_eq fun _ => rfl
  let R : Word → Bool := fun z =>
    decide ((uFn z).length ≤ (List.range (twoUFn z).length).countP (sliceAcc z))
  have hR : CorePolyTimeFn (fun z => [R z]) :=
    (core_lenLe huFn (core_boundedCount_bm88 htwoUFn hsliceAcc)).of_eq fun z => by
      simp only [R, List.length_replicate]
  obtain ⟨G', hcc, hcd, hmc, hmd, hAcc⟩ :=
    AMGame.ofCorePolyTime .arthur 2 R hR ((2 * uC + 1) * G.coinC) (uD + G.coinD) G.msgC G.msgD
  refine ⟨G', fun x => ?_⟩
  let m := G.coinLen x.length
  let wLen := G.msgLen x.length
  let u := uC * (x.length + 1) ^ uD
  have hm_le : m + 2 * u * m ≤ G'.coinLen x.length := by
    simp only [AMGame.coinLen, hcc, hcd, m, u]
    exact bm88_m_plus_two_u_m_le uC uD G.coinC G.coinD x.length
  have hml : G'.msgLen x.length = wLen := by simp [AMGame.msgLen, hmc, hmd, wLen]
  have hu_ge : 6 * (wLen + 2) ≤ u :=
    bm88_u_ge_aux G.msgC G.msgD x.length
  have hslice_take : ∀ (R12 : Word) (i : Nat), i < 2 * u →
      sliceWord (R12.drop m) i m = sliceWord ((R12.take (m + 2 * u * m)).drop m) i m := by
    intro R12 i hi
    have hdrop : (R12.take (m + 2 * u * m)).drop m = (R12.drop m).take (2 * u * m) := by
      rw [List.drop_take]
      congr 1; omega
    rw [hdrop]
    dsimp only [sliceWord]
    rw [List.drop_take, List.take_take]
    congr 1
    have hle : i * m + m ≤ 2 * u * m := by
      have hi1 : i + 1 ≤ 2 * u := hi
      calc i * m + m = (i + 1) * m := by rw [Nat.succ_mul]
        _ ≤ 2 * u * m := Nat.mul_le_mul_right m hi1
    omega
  have hR_take : ∀ (R12 y : Word),
      R (pairWord (pairWord x R12) y) =
      swapMajPred2 G.acceptsRaw m u
        (pairWord (pairWord (pairWord x ((R12.take (m + 2 * u * m)).take m))
          ((R12.take (m + 2 * u * m)).drop m)) y) := by
    intro R12 y
    simp only [R, swapMajPred2, sliceAcc, xFn, mFn, uFn, twoUFn, r1Fn, r2Fn, fstWord_pairWord,
      sndWord_pairWord, List.length_replicate]
    have htk : (R12.take (m + 2 * u * m)).take m = R12.take m := by
      rw [List.take_take]; congr 1; omega
    rw [htk]
    apply congrArg (fun n => decide (u ≤ n))
    refine List.countP_congr fun i hi => ?_
    rw [List.mem_range] at hi
    have hms := hslice_take R12 i hi
    simp only [m, u, AMGame.coinLen] at hms ⊢
    rw [hms]
  have hval_split : G'.gameVal x =
      ((wordsOfLen m).map fun r1 =>
        evalGameVal (swapMajPred2 G.acceptsRaw m u) (2 * u * m) wLen .arthur 2
          (pairWord x r1)).sum / (2 : ℚ) ^ m := by
    dsimp only [AMGame.gameVal]
    rw [hml, evalGameVal_congr _ _ _ _ _ hAcc]
    dsimp only [evalGameVal]
    have hmap1 :
        ((wordsOfLen (G'.coinLen x.length)).map fun R12 =>
          listMax ((wordsOfLen wLen).map fun y =>
            if R (pairWord (pairWord x R12) y) = true then (1 : ℚ) else 0)) =
        ((wordsOfLen (G'.coinLen x.length)).map fun R12 =>
          listMax ((wordsOfLen wLen).map fun y =>
            if swapMajPred2 G.acceptsRaw m u
              (pairWord (pairWord (pairWord x ((R12.take (m + 2 * u * m)).take m))
                ((R12.take (m + 2 * u * m)).drop m)) y) = true then (1 : ℚ) else 0)) :=
      List.map_congr_left fun R12 _ => listMax_map_congr _ _ _ fun y _ => by rw [hR_take R12 y]
    rw [hmap1, avg_wordsOfLen_take hm_le (fun w =>
      listMax ((wordsOfLen wLen).map fun y =>
        if swapMajPred2 G.acceptsRaw m u
          (pairWord (pairWord (pairWord x (w.take m)) (w.drop m)) y) = true then (1 : ℚ) else 0))]
    exact avg_wordsOfLen_add_split m (2 * u * m) (fun r1 R2 =>
      listMax ((wordsOfLen wLen).map fun y =>
        if swapMajPred2 G.acceptsRaw m u (pairWord (pairWord (pairWord x r1) R2) y) = true
        then (1 : ℚ) else 0))
  have hG_amp := hAmp x
  have hG_avg : G.gameVal x =
      ((wordsOfLen m).map fun r1 =>
        evalGameVal G.acceptsRaw m wLen .merlin 2 (pairWord x r1)).sum / (2 : ℚ) ^ m := rfl
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · have hc63 : (63 : ℚ) / 64 ≤
        ((wordsOfLen m).map fun r1 =>
          evalGameVal G.acceptsRaw m wLen .merlin 2 (pairWord x r1)).sum / (2 : ℚ) ^ m := by
      have h1 := hG_amp.2.1 ((hG0 x).1 hx)
      rw [hG_avg] at h1
      simp only [pow_zero, mul_one] at h1
      linarith
    rw [hval_split]
    exact markov_boost_complete _ _
      (fun r1 _ => evalGameVal_le_one _ _ _ _ _ _)
      (fun r1 _ => evalGameVal_nonneg _ _ _ _ _ _)
      hc63
      (fun r1 _ h23 => (swap_ma2_eval G.acceptsRaw m wLen u hu_ge (pairWord x r1)).1 h23)
  · have hs164 :
        ((wordsOfLen m).map fun r1 =>
          evalGameVal G.acceptsRaw m wLen .merlin 2 (pairWord x r1)).sum / (2 : ℚ) ^ m ≤
        (1 : ℚ) / 64 := by
      have h1 := hG_amp.2.2 ((hG0 x).2 hx)
      rw [hG_avg] at h1
      simp only [pow_zero, mul_one] at h1
      linarith
    rw [hval_split]
    exact markov_boost_sound _ _
      (fun r1 _ => evalGameVal_nonneg _ _ _ _ _ _)
      (fun r1 _ => evalGameVal_le_one _ _ _ _ _ _)
      hs164
      (fun r1 _ h13 => (swap_ma2_eval G.acceptsRaw m wLen u hu_ge (pairWord x r1)).2 h13)

/-! ## Section 2: General Speedup (`MA[k + 3] ⊆ AM[k + 2]`, `AM[k + 4] ⊆ AM[k + 2]`) & Constant-Round Collapse -/

/-- Unpack copy `i`'s original `(k + 3)`-move `MA[k + 3]` transcript from a `(k + 2)`-move swapped
`AM[k + 2]` transcript where `R₂` holds `2 * u` copies of `A₂` and `Y₁₃` packs `y₁` in slice `0`
followed by `2 * u` copies of `M₃` in slices `1 .. 2 * u`. -/
def unpackSwapCopy (m wLen : Nat) : Nat → Word → Nat → Word
  | 0, z, i =>
      pairWord
        (pairWord (pairWord (fstWord (fstWord z)) (sliceWord (sndWord z) 0 wLen))
          (sliceWord (sndWord (fstWord z)) i m))
        (sliceWord (sndWord z) (i + 1) wLen)
  | k + 1, z, i =>
      let stride := match playerAt .arthur k with | .arthur => m | .merlin => wLen
      pairWord (unpackSwapCopy m wLen k (fstWord z) i) (sliceWord (sndWord z) i stride)

/-- Stepping `unpackSwapCopy` past an outer move `W` appends slice `i` of `W`. -/
@[simp] theorem unpackSwapCopy_succ_pairWord (m wLen k : Nat) (u W : Word) (i : Nat) :
    unpackSwapCopy m wLen (k + 1) (pairWord u W) i =
      pairWord (unpackSwapCopy m wLen k u i)
        (sliceWord W i (match playerAt .arthur k with | .arthur => m | .merlin => wLen)) := by
  simp only [unpackSwapCopy, fstWord_pairWord, sndWord_pairWord]

/-- `unpackSwapCopy` with polynomial lengths is computable in `CorePolyTimeFn`. -/
theorem core_unpackSwapCopy (coinC coinD msgC msgD : Nat) :
    ∀ k : Nat, CorePolyTimeFn (fun p =>
      unpackSwapCopy (coinC * ((fstIter (k + 2) (fstWord p)).length + 1) ^ coinD)
        (msgC * ((fstIter (k + 2) (fstWord p)).length + 1) ^ msgD)
        k (fstWord p) (sndWord p).length)
  | 0 => by
      have hx : CorePolyTimeFn (fun p => fstIter 2 (fstWord p)) :=
        core_comp (core_fstIter 2) core_fst
      have hm : CorePolyTimeFn (fun p =>
          List.replicate (coinC * ((fstIter 2 (fstWord p)).length + 1) ^ coinD) true) :=
        core_polyUnary coinC coinD hx
      have hw : CorePolyTimeFn (fun p =>
          List.replicate (msgC * ((fstIter 2 (fstWord p)).length + 1) ^ msgD) true) :=
        core_polyUnary msgC msgD hx
      have hy1 : CorePolyTimeFn (fun p =>
          sliceWord (sndWord (fstWord p)) 0
            (msgC * ((fstIter 2 (fstWord p)).length + 1) ^ msgD)) :=
        (core_take (core_snd_of core_fst) hw).of_eq fun p => by
          simp only [sliceWord, Nat.zero_mul, List.drop_zero, List.length_replicate]
      have hr2 : CorePolyTimeFn (fun p =>
          sliceWord (sndWord (fstWord (fstWord p))) (sndWord p).length
            (coinC * ((fstIter 2 (fstWord p)).length + 1) ^ coinD)) :=
        (core_take (core_drop (core_snd_of (core_fst_of core_fst)) (core_unaryLenMul core_snd hm))
          hm).of_eq fun p => by simp only [sliceWord, List.length_replicate]
      have hy3 : CorePolyTimeFn (fun p =>
          sliceWord (sndWord (fstWord p)) ((sndWord p).length + 1)
            (msgC * ((fstIter 2 (fstWord p)).length + 1) ^ msgD)) :=
        (core_take
          (core_drop (core_snd_of core_fst) (core_unaryLenMul (core_consBit_of core_snd true) hw))
          hw).of_eq fun p => by simp only [sliceWord, List.length_cons, List.length_replicate]
      exact (core_pair (core_pair (core_pair (core_fst_of (core_fst_of core_fst)) hy1) hr2)
        hy3).of_eq fun p => rfl
  | k + 1 => by
      have hx : CorePolyTimeFn (fun p => fstIter (k + 3) (fstWord p)) :=
        core_comp (core_fstIter (k + 3)) core_fst
      have hprev : CorePolyTimeFn (fun p =>
          unpackSwapCopy (coinC * ((fstIter (k + 3) (fstWord p)).length + 1) ^ coinD)
            (msgC * ((fstIter (k + 3) (fstWord p)).length + 1) ^ msgD)
            k (fstWord (fstWord p)) (sndWord p).length) :=
        (core_comp (core_unpackSwapCopy coinC coinD msgC msgD k)
          (core_pair (core_fst_of core_fst) core_snd)).of_eq fun p => by
          simp only [fstWord_pairWord, sndWord_pairWord, fstIter]
      have hstride : CorePolyTimeFn (fun p =>
          List.replicate (match playerAt .arthur k with
            | .arthur => coinC * ((fstIter (k + 3) (fstWord p)).length + 1) ^ coinD
            | .merlin => msgC * ((fstIter (k + 3) (fstWord p)).length + 1) ^ msgD) true) := by
        cases playerAt .arthur k
        · exact core_polyUnary coinC coinD hx
        · exact core_polyUnary msgC msgD hx
      have hslice : CorePolyTimeFn (fun p =>
          sliceWord (sndWord (fstWord p)) (sndWord p).length
            (match playerAt .arthur k with
              | .arthur => coinC * ((fstIter (k + 3) (fstWord p)).length + 1) ^ coinD
              | .merlin => msgC * ((fstIter (k + 3) (fstWord p)).length + 1) ^ msgD)) :=
        (core_take (core_drop (core_snd_of core_fst) (core_unaryLenMul core_snd hstride))
          hstride).of_eq fun p => by simp only [sliceWord, List.length_replicate]
      exact (core_pair hprev hslice).of_eq fun _ => rfl

/-- Majority verifier predicate on `unpackSwapCopy` for `MA[k + 3] → AM[k + 2]`. -/
def swapMajPred (V : Word → Bool) (m wLen u k : Nat) (z : Word) : Bool :=
  decide (u ≤ (List.range (2 * u)).countP fun i => V (unpackSwapCopy m wLen k z i))

/-- Slice `i < 2 * u` of `W` only depends on the prefix `W.take (2 * u * stride)`. -/
private theorem sliceWord_take_mul {W : Word} {i stride t : Nat} (hi : i < t) :
    sliceWord (W.take (t * stride)) i stride = sliceWord W i stride := by
  dsimp only [sliceWord]
  rw [List.drop_take, List.take_take]
  congr 1
  have hi1 : (i + 1) * stride ≤ t * stride := Nat.mul_le_mul_right stride hi
  rw [Nat.succ_mul] at hi1
  omega

/-- Exact identity between the suffix of `evalGameVal (swapMajPred ...)` after `(R₂, Y₁₃)` and
`evalParPayoff` on the `2 * u` unpacked copies, even when `m' ≥ 2 * u * m` and
`wLen' ≥ 2 * u * wLen`. -/
private theorem evalGameVal_swapMajPred_suffix (V : Word → Bool) (m wLen u m' wLen' : Nat)
    (hm' : 2 * u * m ≤ m') (hw' : 2 * u * wLen ≤ wLen') :
    ∀ (rem hist : Nat) (acc : Word),
      evalGameVal (swapMajPred V m wLen u (hist + rem)) m' wLen' (playerAt .arthur hist) rem acc =
      evalParPayoff m wLen (parMajPayoff V u) (playerAt .arthur hist) rem
        (fun i : Fin (2 * u) => unpackSwapCopy m wLen hist acc i.1)
  | 0, hist, acc => by
      dsimp only [evalGameVal, evalParPayoff, swapMajPred, parMajPayoff, parAccCount]
      have hcnt :
          (List.range (2 * u)).countP (fun i => V (unpackSwapCopy m wLen hist acc i)) =
          (Finset.univ.filter fun i : Fin (2 * u) =>
            V (unpackSwapCopy m wLen hist acc i.1) = true).card := by
        have hfin : (Finset.univ.filter fun i : Fin (2 * u) =>
            V (unpackSwapCopy m wLen hist acc i.1) = true).card =
            ((List.finRange (2 * u)).filter fun i : Fin (2 * u) =>
              V (unpackSwapCopy m wLen hist acc i.1)).length := by
          rw [← List.toFinset_card_of_nodup ((List.nodup_finRange (2 * u)).filter _)]
          congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
            List.mem_filter, List.mem_finRange]
        rw [hfin, List.countP_eq_length_filter]
        have hmap : List.range (2 * u) = (List.finRange (2 * u)).map Fin.val := by
          apply List.ext_getElem <;> simp
        rw [hmap, List.filter_map, List.length_map]
        rfl
      simp only [Nat.add_zero, hcnt]
      by_cases hge : u ≤ (Finset.univ.filter fun i : Fin (2 * u) =>
          V (unpackSwapCopy m wLen hist acc i.1) = true).card <;>
        simp [hge]
  | rem + 1, hist, acc => by
      have h1 : hist + (rem + 1) = (hist + 1) + rem := by omega
      have hstep : playerAt .arthur (hist + 1) = (playerAt .arthur hist).flip := by
        simp only [playerAt]
        rcases Nat.mod_two_eq_zero_or_one hist with h | h
        · have h' : (hist + 1) % 2 = 1 := by omega
          simp [h, h']
        · have h' : (hist + 1) % 2 = 0 := by omega
          simp [h, h']
      cases hp : playerAt .arthur hist with
      | arthur =>
          have hfl : playerAt .arthur (hist + 1) = .merlin := by rw [hstep, hp]; rfl
          dsimp only [evalGameVal, evalParPayoff]
          have hmap :
              ((wordsOfLen m').map fun R =>
                evalGameVal (swapMajPred V m wLen u (hist + (rem + 1))) m' wLen' .merlin rem
                  (pairWord acc R)) =
              ((wordsOfLen m').map fun R =>
                evalParPayoff m wLen (parMajPayoff V u) .merlin rem
                  (fun i : Fin (2 * u) =>
                    pairWord (unpackSwapCopy m wLen hist acc i.1)
                      (sliceWord (R.take (2 * u * m)) i.1 m))) := by
            refine List.map_congr_left fun R _ => ?_
            rw [h1, ← hfl, evalGameVal_swapMajPred_suffix V m wLen u m' wLen' hm' hw' rem (hist + 1)
              (pairWord acc R)]
            congr 1; funext i
            rw [unpackSwapCopy_succ_pairWord, hp, sliceWord_take_mul i.2]
          rw [hmap]
          exact avg_wordsOfLen_take hm' (fun R =>
            evalParPayoff m wLen (parMajPayoff V u) .merlin rem
              (fun i : Fin (2 * u) =>
                pairWord (unpackSwapCopy m wLen hist acc i.1) (sliceWord R i.1 m)))
      | merlin =>
          have hfl : playerAt .arthur (hist + 1) = .arthur := by rw [hstep, hp]; rfl
          dsimp only [evalGameVal, evalParPayoff]
          have hmap :
              ((wordsOfLen wLen').map fun Y =>
                evalGameVal (swapMajPred V m wLen u (hist + (rem + 1))) m' wLen' .arthur rem
                  (pairWord acc Y)) =
              ((wordsOfLen wLen').map fun Y =>
                evalParPayoff m wLen (parMajPayoff V u) .arthur rem
                  (fun i : Fin (2 * u) =>
                    pairWord (unpackSwapCopy m wLen hist acc i.1)
                      (sliceWord (Y.take (2 * u * wLen)) i.1 wLen))) := by
            refine List.map_congr_left fun Y _ => ?_
            rw [h1, ← hfl, evalGameVal_swapMajPred_suffix V m wLen u m' wLen' hm' hw' rem (hist + 1)
              (pairWord acc Y)]
            congr 1; funext i
            rw [unpackSwapCopy_succ_pairWord, hp, sliceWord_take_mul i.2]
          rw [hmap]
          exact listMax_wordsOfLen_take hw' (fun Y =>
            evalParPayoff m wLen (parMajPayoff V u) .arthur rem
              (fun i : Fin (2 * u) =>
                pairWord (unpackSwapCopy m wLen hist acc i.1) (sliceWord Y i.1 wLen)))

/-- Exact `listMax` splitting identity over `wordsOfLen wLen'` (`wLen + 2 * u * wLen ≤ wLen'`)
into nested `listMax` over `y₁ ∈ wordsOfLen wLen` and `Y₃ ∈ wordsOfLen (2 * u * wLen)`. -/
private theorem listMax_split_y1_Y3 {wLen u wLen' : Nat}
    (hw' : (2 * u + 1) * wLen ≤ wLen') (F : Word → Word → ℚ) :
    listMax ((wordsOfLen wLen').map fun Y =>
      F (sliceWord Y 0 wLen) ((Y.drop wLen).take (2 * u * wLen))) =
    listMax ((wordsOfLen wLen).map fun y1 =>
      listMax ((wordsOfLen (2 * u * wLen)).map fun Y3 => F y1 Y3)) := by
  have hsum_le : wLen + 2 * u * wLen ≤ wLen' := by nlinarith
  refine le_antisymm ?_ ?_
  · refine listMax_le (listMax_nonneg _) fun q hq => ?_
    rcases List.mem_map.mp hq with ⟨Y, hY, rfl⟩
    have hYl : Y.length = wLen' := (mem_wordsOfLen_iff wLen' Y).mp hY
    have hy1 : sliceWord Y 0 wLen ∈ wordsOfLen wLen := by
      rw [mem_wordsOfLen_iff, sliceWord, Nat.zero_mul, List.drop_zero, List.length_take, hYl]
      omega
    have hY3 : (Y.drop wLen).take (2 * u * wLen) ∈ wordsOfLen (2 * u * wLen) := by
      rw [mem_wordsOfLen_iff, List.length_take, List.length_drop, hYl]
      omega
    have hinner : F (sliceWord Y 0 wLen) ((Y.drop wLen).take (2 * u * wLen)) ≤
        listMax ((wordsOfLen (2 * u * wLen)).map fun Y3 => F (sliceWord Y 0 wLen) Y3) :=
      le_listMax (List.mem_map.mpr ⟨(Y.drop wLen).take (2 * u * wLen), hY3, rfl⟩)
    exact le_trans hinner (le_listMax (List.mem_map.mpr ⟨sliceWord Y 0 wLen, hy1, rfl⟩))
  · refine listMax_le (listMax_nonneg _) fun q hq => ?_
    rcases List.mem_map.mp hq with ⟨y1, hy1, rfl⟩
    have hy1l : y1.length = wLen := (mem_wordsOfLen_iff wLen y1).mp hy1
    refine listMax_le (listMax_nonneg _) fun r hr => ?_
    rcases List.mem_map.mp hr with ⟨Y3, hY3, rfl⟩
    have hY3l : Y3.length = 2 * u * wLen := (mem_wordsOfLen_iff _ Y3).mp hY3
    let Y := y1 ++ Y3 ++ List.replicate (wLen' - (wLen + 2 * u * wLen)) false
    have hYmem : Y ∈ wordsOfLen wLen' := by
      rw [mem_wordsOfLen_iff]
      simp only [Y, List.length_append, hy1l, hY3l, List.length_replicate]
      omega
    have hs0 : sliceWord Y 0 wLen = y1 := by
      dsimp only [Y]
      rw [List.append_assoc]
      exact sliceWord_append_zero hy1l
    have hd : (Y.drop wLen).take (2 * u * wLen) = Y3 := by
      dsimp only [Y]
      rw [List.append_assoc, List.drop_left' hy1l, List.take_left' hY3l]
    exact le_listMax (List.mem_map.mpr ⟨Y, hYmem, by rw [hs0, hd]⟩)

/-- **Core General Speedup Swap Lemma (`swap_ma_succ3_eval`):**
For ANY `k : Nat`, amplifying the `(k + 2)`-move inner Arthur-first subgame `A₂ M₃ ⋯` of a
`(k + 3)`-move `MA[k + 3]` game by `2 * u` parallel trials (`6 * (wLen + 2) ≤ u`), swapping `M₁`
past `A₂`, and merging `M₁` with `M₃^{\otimes 2u}` maps `≥ 2/3` to `≥ 3/4` and `≤ 1/3` to `≤ 1/4`. -/
theorem swap_ma_succ3_eval (V : Word → Bool) (m wLen u m' wLen' k : Nat)
    (hm' : 2 * u * m ≤ m') (hw' : (2 * u + 1) * wLen ≤ wLen')
    (hu : 6 * (wLen + 2) ≤ u) (base : Word) :
    ((2 : ℚ) / 3 ≤ evalGameVal V m wLen .merlin (k + 3) base →
      (3 : ℚ) / 4 ≤ evalGameVal (swapMajPred V m wLen u k) m' wLen' .arthur (k + 2) base) ∧
    (evalGameVal V m wLen .merlin (k + 3) base ≤ (1 : ℚ) / 3 →
      evalGameVal (swapMajPred V m wLen u k) m' wLen' .arthur (k + 2) base ≤ (1 : ℚ) / 4) := by
  have hw2 : 2 * u * wLen ≤ wLen' := by nlinarith
  have hdec : ((8 : ℚ) / 9) ^ u ≤ ((1 : ℚ) / 2) ^ (wLen + 2) := eight_ninths_pow_le_half_pow hu
  have h14 : ((8 : ℚ) / 9) ^ u ≤ (1 : ℚ) / 4 := by
    refine le_trans hdec ?_
    calc ((1 : ℚ) / 2) ^ (wLen + 2) ≤ ((1 : ℚ) / 2) ^ 2 :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num
  -- Unfold outer `A₂` and `M₁₃` rounds of the swapped `(k + 2)`-move game:
  have hswap_eq :
      evalGameVal (swapMajPred V m wLen u k) m' wLen' .arthur (k + 2) base =
      ((wordsOfLen (2 * u * m)).map fun R2 =>
        listMax ((wordsOfLen wLen).map fun y1 =>
          evalParPayoff m wLen (parMajPayoff V u) .merlin (k + 1)
            (fun i : Fin (2 * u) => pairWord (pairWord base y1) (sliceWord R2 i.1 m)))).sum /
        (2 : ℚ) ^ (2 * u * m) := by
    dsimp only [evalGameVal]
    have hmap :
        ((wordsOfLen m').map fun R2 =>
          listMax ((wordsOfLen wLen').map fun Y13 =>
            evalGameVal (swapMajPred V m wLen u k) m' wLen' .arthur k
              (pairWord (pairWord base R2) Y13))) =
        ((wordsOfLen m').map fun R2 =>
          listMax ((wordsOfLen wLen).map fun y1 =>
            evalParPayoff m wLen (parMajPayoff V u) .merlin (k + 1)
              (fun i : Fin (2 * u) =>
                pairWord (pairWord base y1) (sliceWord (R2.take (2 * u * m)) i.1 m)))) := by
      refine List.map_congr_left fun R2 _ => ?_
      have hinner :
          ((wordsOfLen wLen').map fun Y13 =>
            evalGameVal (swapMajPred V m wLen u k) m' wLen' .arthur k
              (pairWord (pairWord base R2) Y13)) =
          ((wordsOfLen wLen').map fun Y13 =>
            evalParPayoff m wLen (parMajPayoff V u) .arthur k
              (fun i : Fin (2 * u) =>
                pairWord
                  (pairWord (pairWord base (sliceWord Y13 0 wLen))
                    (sliceWord (R2.take (2 * u * m)) i.1 m))
                  (sliceWord ((Y13.drop wLen).take (2 * u * wLen)) i.1 wLen))) := by
        refine List.map_congr_left fun Y13 _ => ?_
        have hsuf := evalGameVal_swapMajPred_suffix V m wLen u m' wLen' hm' hw2 k 0
          (pairWord (pairWord base R2) Y13)
        simp only [Nat.zero_add, playerAt, ↓reduceIte] at hsuf
        rw [hsuf]
        refine congrArg (evalParPayoff m wLen (parMajPayoff V u) .arthur k) (funext fun i => ?_)
        simp only [unpackSwapCopy, fstWord_pairWord, sndWord_pairWord]
        rw [sliceWord_take_mul i.2]
        refine congrArg (pairWord (pairWord (pairWord base (sliceWord Y13 0 wLen))
          (sliceWord R2 i.1 m))) ?_
        rw [sliceWord_take_mul i.2]
        dsimp only [sliceWord]
        rw [List.drop_drop, show (i.1 + 1) * wLen = wLen + i.1 * wLen by
          rw [Nat.succ_mul, Nat.add_comm]]
      rw [hinner]
      exact listMax_split_y1_Y3 hw' (fun y1 Y3 =>
        evalParPayoff m wLen (parMajPayoff V u) .arthur k
          (fun i : Fin (2 * u) =>
            pairWord (pairWord (pairWord base y1) (sliceWord (R2.take (2 * u * m)) i.1 m))
              (sliceWord Y3 i.1 wLen)))
    rw [hmap]
    exact avg_wordsOfLen_take hm' (fun R2 =>
      listMax ((wordsOfLen wLen).map fun y1 =>
        evalParPayoff m wLen (parMajPayoff V u) .merlin (k + 1)
          (fun i : Fin (2 * u) => pairWord (pairWord base y1) (sliceWord R2 i.1 m))))
  rw [hswap_eq]
  refine ⟨fun hc => ?_, fun hs => ?_⟩
  · obtain ⟨q, hq, hmax⟩ := exists_eq_listMax
      (xs := (wordsOfLen wLen).map fun y1 => evalGameVal V m wLen .arthur (k + 2) (pairWord base y1))
      (by simp [wordsOfLen_ne_nil])
      (fun q hq => by
        rcases List.mem_map.mp hq with ⟨y1, _, rfl⟩
        exact evalGameVal_nonneg V m wLen .arthur (k + 2) _)
    rcases List.mem_map.mp hq with ⟨y1, hy1, rfl⟩
    have hy1_ge : (2 : ℚ) / 3 ≤ evalGameVal V m wLen .arthur (k + 2) (pairWord base y1) := by
      rw [← hmax]; exact hc
    have hcomp :=
      bm88_k_round_parallel_completeness V m wLen u .arthur (k + 2) (pairWord base y1) hy1_ge
    have hle :
        evalParPayoff m wLen (parMajPayoff V u) .arthur (k + 2) (fun _ => pairWord base y1) ≤
        ((wordsOfLen (2 * u * m)).map fun R2 =>
          listMax ((wordsOfLen wLen).map fun y =>
            evalParPayoff m wLen (parMajPayoff V u) .merlin (k + 1)
              (fun i : Fin (2 * u) => pairWord (pairWord base y) (sliceWord R2 i.1 m)))).sum /
          (2 : ℚ) ^ (2 * u * m) := by
      dsimp only [evalParPayoff]
      refine div_le_div_of_nonneg_right (list_sum_map_le_rat _ _ _ fun R2 _ => ?_) (by positivity)
      exact le_listMax (List.mem_map.mpr ⟨y1, hy1, rfl⟩)
    linarith
  · have h1 :
        ((wordsOfLen (2 * u * m)).map fun R2 =>
          listMax ((wordsOfLen wLen).map fun y1 =>
            evalParPayoff m wLen (parMajPayoff V u) .merlin (k + 1)
              (fun i : Fin (2 * u) => pairWord (pairWord base y1) (sliceWord R2 i.1 m)))).sum /
          (2 : ℚ) ^ (2 * u * m) ≤
        ((wordsOfLen wLen).map fun y1 =>
          evalParPayoff m wLen (parMajPayoff V u) .arthur (k + 2) (fun _ => pairWord base y1)).sum := by
      have hsum_le :
          ((wordsOfLen (2 * u * m)).map fun R2 =>
            listMax ((wordsOfLen wLen).map fun y1 =>
              evalParPayoff m wLen (parMajPayoff V u) .merlin (k + 1)
                (fun i : Fin (2 * u) => pairWord (pairWord base y1) (sliceWord R2 i.1 m)))).sum ≤
          ((wordsOfLen (2 * u * m)).map fun R2 =>
            ((wordsOfLen wLen).map fun y1 =>
              evalParPayoff m wLen (parMajPayoff V u) .merlin (k + 1)
                (fun i : Fin (2 * u) => pairWord (pairWord base y1) (sliceWord R2 i.1 m))).sum).sum :=
        list_sum_map_le_rat _ _ _ fun R2 _ =>
          listMax_le_sum fun q hq => by
            rcases List.mem_map.mp hq with ⟨y1, _, rfl⟩
            exact evalParPayoff_nonneg m wLen (fun _ => by dsimp [parMajPayoff]; split_ifs <;> norm_num)
              .merlin (k + 1) _
      calc _ ≤ ((wordsOfLen (2 * u * m)).map fun R2 =>
                ((wordsOfLen wLen).map fun y1 =>
                  evalParPayoff m wLen (parMajPayoff V u) .merlin (k + 1)
                    (fun i : Fin (2 * u) => pairWord (pairWord base y1) (sliceWord R2 i.1 m))).sum).sum /
                (2 : ℚ) ^ (2 * u * m) :=
            div_le_div_of_nonneg_right hsum_le (by positivity)
        _ = ((wordsOfLen wLen).map fun y1 =>
              ((wordsOfLen (2 * u * m)).map fun R2 =>
                evalParPayoff m wLen (parMajPayoff V u) .merlin (k + 1)
                  (fun i : Fin (2 * u) => pairWord (pairWord base y1) (sliceWord R2 i.1 m))).sum).sum /
              (2 : ℚ) ^ (2 * u * m) := by
            rw [list_sum_comm_rat]
        _ = ((wordsOfLen wLen).map fun y1 =>
              evalParPayoff m wLen (parMajPayoff V u) .arthur (k + 2) (fun _ => pairWord base y1)).sum := by
            have hdiv : ∀ (xs : List Word) (h : Word → ℚ) (c : ℚ),
                (xs.map fun y => h y / c).sum = (xs.map h).sum / c := by
              intro xs h c
              have heq : (xs.map fun y => h y / c) = (xs.map fun y => h y * c⁻¹) :=
                List.map_congr_left fun y _ => div_eq_mul_inv _ _
              rw [heq, list_sum_map_mul_right_rat, ← div_eq_mul_inv]
            rw [← hdiv]
            rfl
    have h2 :
        ((wordsOfLen wLen).map fun y1 =>
          evalParPayoff m wLen (parMajPayoff V u) .arthur (k + 2) (fun _ => pairWord base y1)).sum ≤
        (1 : ℚ) / 4 := by
      calc _ ≤ ((wordsOfLen wLen).map fun _ => ((1 : ℚ) / 2) ^ (wLen + 2)).sum := by
            refine list_sum_map_le_rat _ _ _ fun y1 hy1 => ?_
            have hy1_le : evalGameVal V m wLen .arthur (k + 2) (pairWord base y1) ≤ (1 : ℚ) / 3 :=
              le_trans (le_listMax (List.mem_map.mpr ⟨y1, hy1, rfl⟩)) hs
            exact le_trans
              (bm88_k_round_parallel_soundness V m wLen u .arthur (k + 2) (pairWord base y1) hy1_le)
              hdec
        _ = (2 : ℚ) ^ wLen * ((1 : ℚ) / 2) ^ (wLen + 2) := by
            rw [list_sum_map_const_rat, wordsOfLen_length, Nat.cast_pow, Nat.cast_ofNat]
        _ = 1 / 4 := two_pow_mul_half_pow_add_two wLen
    exact le_trans h1 h2

/-- **General `MA[k + 3] ⊆ AM[k + 2]` Collapse (`bm88_mak_succ3_subset_amk_succ2`):**
Every `(k + 3)`-move Merlin-first game collapses into a `(k + 2)`-move Arthur-first game. -/
theorem bm88_mak_succ3_subset_amk_succ2 (k : Nat) {L : Word → Bool} (h : InMAk (k + 3) L) :
    InAMk (k + 2) L := by
  obtain ⟨G, hG⟩ := h
  let uC := 6 * (G.msgC + 2)
  let uD := G.msgD
  let xFn : Word → Word := fstIter (k + 2)
  have hxFn : CorePolyTimeFn xFn := core_fstIter (k + 2)
  let uFn : Word → Word := fun z => List.replicate (uC * ((xFn z).length + 1) ^ uD) true
  have huFn : CorePolyTimeFn uFn := core_polyUnary uC uD hxFn
  let twoUFn : Word → Word := fun z => List.replicate (2 * (uFn z).length) true
  have htwoUFn : CorePolyTimeFn twoUFn :=
    (core_append huFn huFn).of_eq fun z => by
      simp only [twoUFn, uFn, List.length_replicate]
      rw [← List.replicate_add]; congr 1; omega
  let copyAcc : Word → Nat → Bool := fun z i =>
    G.acceptsRaw (unpackSwapCopy (G.coinLen (xFn z).length) (G.msgLen (xFn z).length) k z i)
  have hcopyAcc : CorePolyTimeFn (fun p => [copyAcc (fstWord p) (sndWord p).length]) :=
    core_comp G.core_acceptsRaw (core_unpackSwapCopy G.coinC G.coinD G.msgC G.msgD k)
  let R : Word → Bool := fun z =>
    decide ((uFn z).length ≤ (List.range (twoUFn z).length).countP (copyAcc z))
  have hR : CorePolyTimeFn (fun z => [R z]) :=
    (core_lenLe huFn (core_boundedCount_bm88 htwoUFn hcopyAcc)).of_eq fun z => by
      simp only [R, List.length_replicate]
  obtain ⟨G', hcc, hcd, hmc, hmd, hAcc⟩ :=
    AMGame.ofCorePolyTime .arthur (k + 2) R hR
      (2 * uC * G.coinC) (uD + G.coinD) ((2 * uC + 1) * G.msgC) (uD + G.msgD)
  refine ⟨G', fun x => ?_⟩
  let m := G.coinLen x.length
  let wLen := G.msgLen x.length
  let u := uC * (x.length + 1) ^ uD
  have hm' : 2 * u * m ≤ G'.coinLen x.length := by
    simp only [AMGame.coinLen, hcc, hcd, m, u, pow_add]; apply le_of_eq; ring
  have hw' : (2 * u + 1) * wLen ≤ G'.msgLen x.length := by
    simp only [AMGame.msgLen, hmc, hmd, wLen, u]
    exact bm88_two_u_plus_one_le uC uD G.msgC G.msgD x.length
  have hu_ge : 6 * (wLen + 2) ≤ u :=
    bm88_u_ge_aux G.msgC G.msgD x.length
  have hfst : ∀ (rem hist : Nat) (hk : hist + rem = k + 2) (p : Player) (acc : Word),
      fstIter hist acc = x →
      evalGameVal R (G'.coinLen x.length) (G'.msgLen x.length) p rem acc =
      evalGameVal (swapMajPred G.acceptsRaw m wLen u k)
        (G'.coinLen x.length) (G'.msgLen x.length) p rem acc := by
    intro rem
    induction rem with
    | zero =>
        intro hist hk p acc hacc
        have hh : hist = k + 2 := by omega
        subst hh
        have hReq : R acc = swapMajPred G.acceptsRaw m wLen u k acc := by
          dsimp only [R, swapMajPred, copyAcc, xFn, uFn, twoUFn, m, wLen, u]
          simp only [hacc, List.length_replicate]
        simp only [evalGameVal, hReq]
    | succ rem ih =>
        intro hist hk p acc hacc
        cases p <;> dsimp only [evalGameVal]
        · congr 1
          exact congrArg List.sum (List.map_congr_left fun r _ =>
            ih (hist + 1) (by omega) .merlin (pairWord acc r) (by simpa using hacc))
        · exact listMax_map_congr _ _ _ fun y _ =>
            ih (hist + 1) (by omega) .arthur (pairWord acc y) (by simpa using hacc)
  have hval : G'.gameVal x =
      evalGameVal (swapMajPred G.acceptsRaw m wLen u k)
        (G'.coinLen x.length) (G'.msgLen x.length) .arthur (k + 2) x := by
    dsimp only [AMGame.gameVal]
    rw [evalGameVal_congr _ _ _ _ _ hAcc]
    exact hfst (k + 2) 0 (Nat.zero_add _) .arthur x rfl
  have hsw := swap_ma_succ3_eval G.acceptsRaw m wLen u (G'.coinLen x.length) (G'.msgLen x.length)
    k hm' hw' hu_ge x
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [hval]
    exact le_trans (by norm_num : (2 : ℚ) / 3 ≤ 3 / 4) (hsw.1 ((hG x).1 hx))
  · rw [hval]
    exact le_trans (hsw.2 ((hG x).2 hx)) (by norm_num : (1 : ℚ) / 4 ≤ 1 / 3)

/-- **`MAM ⊆ AM` (`bm88_mam_subset_am`):** the `k = 0` specialization of
`bm88_mak_succ3_subset_amk_succ2`. -/
theorem bm88_mam_subset_am {L : Word → Bool} (hMAM : InMAk 3 L) : InAM L :=
  bm88_mak_succ3_subset_amk_succ2 0 hMAM

/-- Unpack copy `i`'s original `(k + 4)`-move `AM[k + 4]` transcript from a merged `(k + 2)`-move
`AM[k + 2]` transcript where `R₁₂` stores `r₁` in its first `m` bits and `2 * u` copies of `A₂`
in the following `2 * u * m` bits, while `Y₁₃` stores `y₁` in slice `0` and `2 * u` copies of `M₃`
in slices `1 .. 2 * u`. -/
def unpackMergeSwapCopy (m wLen : Nat) : Nat → Word → Nat → Word
  | 0, z, i =>
      let x := fstWord (fstWord z)
      let R12 := sndWord (fstWord z)
      let Y13 := sndWord z
      pairWord
        (pairWord (pairWord (pairWord x (R12.take m)) (sliceWord Y13 0 wLen))
          (sliceWord (R12.drop m) i m))
        (sliceWord Y13 (i + 1) wLen)
  | k + 1, z, i =>
      let stride := match playerAt .arthur k with | .arthur => m | .merlin => wLen
      pairWord (unpackMergeSwapCopy m wLen k (fstWord z) i) (sliceWord (sndWord z) i stride)

/-- Stepping `unpackMergeSwapCopy` past an outer move `W` appends slice `i` of `W`. -/
@[simp] theorem unpackMergeSwapCopy_succ_pairWord (m wLen k : Nat) (u W : Word) (i : Nat) :
    unpackMergeSwapCopy m wLen (k + 1) (pairWord u W) i =
      pairWord (unpackMergeSwapCopy m wLen k u i)
        (sliceWord W i (match playerAt .arthur k with | .arthur => m | .merlin => wLen)) := by
  simp only [unpackMergeSwapCopy, fstWord_pairWord, sndWord_pairWord]

/-- `unpackMergeSwapCopy` with polynomial lengths is computable in `CorePolyTimeFn`. -/
theorem core_unpackMergeSwapCopy (coinC coinD msgC msgD : Nat) :
    ∀ k : Nat, CorePolyTimeFn (fun p =>
      unpackMergeSwapCopy (coinC * ((fstIter (k + 2) (fstWord p)).length + 1) ^ coinD)
        (msgC * ((fstIter (k + 2) (fstWord p)).length + 1) ^ msgD)
        k (fstWord p) (sndWord p).length)
  | 0 => by
      have hx : CorePolyTimeFn (fun p => fstIter 2 (fstWord p)) :=
        core_comp (core_fstIter 2) core_fst
      have hm : CorePolyTimeFn (fun p =>
          List.replicate (coinC * ((fstIter 2 (fstWord p)).length + 1) ^ coinD) true) :=
        core_polyUnary coinC coinD hx
      have hw : CorePolyTimeFn (fun p =>
          List.replicate (msgC * ((fstIter 2 (fstWord p)).length + 1) ^ msgD) true) :=
        core_polyUnary msgC msgD hx
      have hR12 : CorePolyTimeFn (fun p => sndWord (fstWord (fstWord p))) :=
        core_snd_of (core_fst_of core_fst)
      have hr1 : CorePolyTimeFn (fun p =>
          (sndWord (fstWord (fstWord p))).take
            (coinC * ((fstIter 2 (fstWord p)).length + 1) ^ coinD)) :=
        (core_take hR12 hm).of_eq fun _ => by simp only [List.length_replicate]
      have hy1 : CorePolyTimeFn (fun p =>
          sliceWord (sndWord (fstWord p)) 0
            (msgC * ((fstIter 2 (fstWord p)).length + 1) ^ msgD)) :=
        (core_take (core_snd_of core_fst) hw).of_eq fun _ => by
          simp only [sliceWord, Nat.zero_mul, List.drop_zero, List.length_replicate]
      have hr2 : CorePolyTimeFn (fun p =>
          sliceWord ((sndWord (fstWord (fstWord p))).drop
              (coinC * ((fstIter 2 (fstWord p)).length + 1) ^ coinD))
            (sndWord p).length (coinC * ((fstIter 2 (fstWord p)).length + 1) ^ coinD)) :=
        (core_take
          (core_drop (core_drop hR12 hm) (core_unaryLenMul core_snd hm)) hm).of_eq fun _ => by
          simp only [sliceWord, List.length_replicate]
      have hy3 : CorePolyTimeFn (fun p =>
          sliceWord (sndWord (fstWord p)) ((sndWord p).length + 1)
            (msgC * ((fstIter 2 (fstWord p)).length + 1) ^ msgD)) :=
        (core_take
          (core_drop (core_snd_of core_fst) (core_unaryLenMul (core_consBit_of core_snd true) hw))
          hw).of_eq fun _ => by simp only [sliceWord, List.length_cons, List.length_replicate]
      exact (core_pair (core_pair (core_pair (core_pair (core_fst_of (core_fst_of core_fst)) hr1)
        hy1) hr2) hy3).of_eq fun _ => rfl
  | k + 1 => by
      have hx : CorePolyTimeFn (fun p => fstIter (k + 3) (fstWord p)) :=
        core_comp (core_fstIter (k + 3)) core_fst
      have hprev : CorePolyTimeFn (fun p =>
          unpackMergeSwapCopy (coinC * ((fstIter (k + 3) (fstWord p)).length + 1) ^ coinD)
            (msgC * ((fstIter (k + 3) (fstWord p)).length + 1) ^ msgD)
            k (fstWord (fstWord p)) (sndWord p).length) :=
        (core_comp (core_unpackMergeSwapCopy coinC coinD msgC msgD k)
          (core_pair (core_fst_of core_fst) core_snd)).of_eq fun _ => by
          simp only [fstWord_pairWord, sndWord_pairWord, fstIter]
      have hstride : CorePolyTimeFn (fun p =>
          List.replicate (match playerAt .arthur k with
            | .arthur => coinC * ((fstIter (k + 3) (fstWord p)).length + 1) ^ coinD
            | .merlin => msgC * ((fstIter (k + 3) (fstWord p)).length + 1) ^ msgD) true) := by
        cases playerAt .arthur k
        · exact core_polyUnary coinC coinD hx
        · exact core_polyUnary msgC msgD hx
      have hslice : CorePolyTimeFn (fun p =>
          sliceWord (sndWord (fstWord p)) (sndWord p).length
            (match playerAt .arthur k with
              | .arthur => coinC * ((fstIter (k + 3) (fstWord p)).length + 1) ^ coinD
              | .merlin => msgC * ((fstIter (k + 3) (fstWord p)).length + 1) ^ msgD)) :=
        (core_take (core_drop (core_snd_of core_fst) (core_unaryLenMul core_snd hstride))
          hstride).of_eq fun _ => by simp only [sliceWord, List.length_replicate]
      exact (core_pair hprev hslice).of_eq fun _ => rfl

/-- Majority verifier predicate on `unpackMergeSwapCopy` for `AM[k + 4] → AM[k + 2]`. -/
def mergeSwapMajPred (V : Word → Bool) (m wLen u k : Nat) (z : Word) : Bool :=
  decide (u ≤ (List.range (2 * u)).countP fun i => V (unpackMergeSwapCopy m wLen k z i))

private theorem evalGameVal_mergeSwap_eq_swap (V : Word → Bool) (m wLen u m' wLen' : Nat) :
    ∀ (rem hist : Nat) (p : Player) (acc1 acc2 : Word),
      (∀ i < 2 * u,
        unpackMergeSwapCopy m wLen hist acc1 i = unpackSwapCopy m wLen hist acc2 i) →
      evalGameVal (mergeSwapMajPred V m wLen u (hist + rem)) m' wLen' p rem acc1 =
      evalGameVal (swapMajPred V m wLen u (hist + rem)) m' wLen' p rem acc2
  | 0, hist, _, acc1, acc2, h => by
      have hcnt :
          (List.range (2 * u)).countP (fun i => V (unpackMergeSwapCopy m wLen hist acc1 i)) =
          (List.range (2 * u)).countP (fun i => V (unpackSwapCopy m wLen hist acc2 i)) :=
        List.countP_congr fun i hi => by rw [h i (List.mem_range.mp hi)]
      have hpred : mergeSwapMajPred V m wLen u (hist + 0) acc1 =
          swapMajPred V m wLen u (hist + 0) acc2 := by
        simp only [mergeSwapMajPred, swapMajPred, Nat.add_zero]
        exact congrArg (fun n => decide (u ≤ n)) hcnt
      simp only [evalGameVal, hpred]
  | rem + 1, hist, .arthur, acc1, acc2, h => by
      have h1 : hist + (rem + 1) = (hist + 1) + rem := by omega
      dsimp only [evalGameVal]
      congr 1
      refine congrArg List.sum (List.map_congr_left fun R _ => ?_)
      rw [h1]
      exact evalGameVal_mergeSwap_eq_swap V m wLen u m' wLen' rem (hist + 1) .merlin
        (pairWord acc1 R) (pairWord acc2 R) fun i hi => by
          simp only [unpackMergeSwapCopy_succ_pairWord, unpackSwapCopy_succ_pairWord, h i hi]
  | rem + 1, hist, .merlin, acc1, acc2, h => by
      have h1 : hist + (rem + 1) = (hist + 1) + rem := by omega
      dsimp only [evalGameVal]
      refine listMax_map_congr _ _ _ fun Y _ => ?_
      rw [h1]
      exact evalGameVal_mergeSwap_eq_swap V m wLen u m' wLen' rem (hist + 1) .arthur
        (pairWord acc1 Y) (pairWord acc2 Y) fun i hi => by
          simp only [unpackMergeSwapCopy_succ_pairWord, unpackSwapCopy_succ_pairWord, h i hi]

/-- **Two-Round Speedup (`bm88_am_drop_two`, `AM[k + 4] ⊆ AM[k + 2]`):**
For every `k : Nat`, any clocked `(k + 4)`-move Arthur–Merlin game collapses into a clocked
`(k + 2)`-move Arthur–Merlin game via constant `36`-fold parallel amplification, Markov splitting
on the outer Arthur round `A₁`, `swap_ma_succ3_eval` on the inner `MA[k + 3]` subgame, and merging
`A₁` with `A₂^{\otimes 2u}`. -/
theorem bm88_am_drop_two (k : Nat) {L : Word → Bool} (h : InAMk (k + 4) L) :
    InAMk (k + 2) L := by
  obtain ⟨G0, hG0⟩ := h
  obtain ⟨G, _, _, _, _, hAmp⟩ := bm88_parallel_game_amplification G0 36 0
  have h89 : ((8 : ℚ) / 9) ^ 36 ≤ (1 : ℚ) / 64 := eight_ninths_pow_36_le
  let uC := 6 * (G.msgC + 2)
  let uD := G.msgD
  let xFn : Word → Word := fstIter (k + 2)
  have hxFn : CorePolyTimeFn xFn := core_fstIter (k + 2)
  let uFn : Word → Word := fun z => List.replicate (uC * ((xFn z).length + 1) ^ uD) true
  have huFn : CorePolyTimeFn uFn := core_polyUnary uC uD hxFn
  let twoUFn : Word → Word := fun z => List.replicate (2 * (uFn z).length) true
  have htwoUFn : CorePolyTimeFn twoUFn :=
    (core_append huFn huFn).of_eq fun z => by
      simp only [twoUFn, uFn, List.length_replicate]
      rw [← List.replicate_add]; congr 1; omega
  let copyAcc : Word → Nat → Bool := fun z i =>
    G.acceptsRaw (unpackMergeSwapCopy (G.coinLen (xFn z).length) (G.msgLen (xFn z).length) k z i)
  have hcopyAcc : CorePolyTimeFn (fun p => [copyAcc (fstWord p) (sndWord p).length]) :=
    core_comp G.core_acceptsRaw (core_unpackMergeSwapCopy G.coinC G.coinD G.msgC G.msgD k)
  let R : Word → Bool := fun z =>
    decide ((uFn z).length ≤ (List.range (twoUFn z).length).countP (copyAcc z))
  have hR : CorePolyTimeFn (fun z => [R z]) :=
    (core_lenLe huFn (core_boundedCount_bm88 htwoUFn hcopyAcc)).of_eq fun z => by
      simp only [R, List.length_replicate]
  obtain ⟨G', hcc, hcd, hmc, hmd, hAcc⟩ :=
    AMGame.ofCorePolyTime .arthur (k + 2) R hR
      ((2 * uC + 1) * G.coinC) (uD + G.coinD) ((2 * uC + 1) * G.msgC) (uD + G.msgD)
  refine ⟨G', fun x => ?_⟩
  let m := G.coinLen x.length
  let wLen := G.msgLen x.length
  let u := uC * (x.length + 1) ^ uD
  have hm_sum : m + 2 * u * m ≤ G'.coinLen x.length := by
    simp only [AMGame.coinLen, hcc, hcd, m, u]
    exact bm88_m_plus_two_u_m_le uC uD G.coinC G.coinD x.length
  have hw' : (2 * u + 1) * wLen ≤ G'.msgLen x.length := by
    simp only [AMGame.msgLen, hmc, hmd, wLen, u]
    exact bm88_two_u_plus_one_le uC uD G.msgC G.msgD x.length
  have hu_ge : 6 * (wLen + 2) ≤ u :=
    bm88_u_ge_aux G.msgC G.msgD x.length
  have hfst : ∀ (rem hist : Nat) (hk : hist + rem = k + 2) (p : Player) (acc : Word),
      fstIter hist acc = x →
      evalGameVal R (G'.coinLen x.length) (G'.msgLen x.length) p rem acc =
      evalGameVal (mergeSwapMajPred G.acceptsRaw m wLen u k)
        (G'.coinLen x.length) (G'.msgLen x.length) p rem acc := by
    intro rem
    induction rem with
    | zero =>
        intro hist hk p acc hacc
        have hh : hist = k + 2 := by omega
        subst hh
        have hReq : R acc = mergeSwapMajPred G.acceptsRaw m wLen u k acc := by
          dsimp only [R, mergeSwapMajPred, copyAcc, xFn, uFn, twoUFn, m, wLen, u]
          simp only [hacc, List.length_replicate]
        simp only [evalGameVal, hReq]
    | succ rem ih =>
        intro hist hk p acc hacc
        cases p <;> dsimp only [evalGameVal]
        · congr 1
          exact congrArg List.sum (List.map_congr_left fun r _ =>
            ih (hist + 1) (by omega) .merlin (pairWord acc r) (by simpa using hacc))
        · exact listMax_map_congr _ _ _ fun y _ =>
            ih (hist + 1) (by omega) .arthur (pairWord acc y) (by simpa using hacc)
  have hslice_take : ∀ (R12 : Word) (i : Nat), i < 2 * u →
      sliceWord (R12.drop m) i m = sliceWord ((R12.take (m + 2 * u * m)).drop m) i m := by
    intro R12 i hi
    have hdrop : (R12.take (m + 2 * u * m)).drop m = (R12.drop m).take (2 * u * m) := by
      rw [List.drop_take]; congr 1; omega
    rw [hdrop]
    exact (sliceWord_take_mul hi).symm
  have hR12_eq : ∀ R12 : Word,
      evalGameVal (mergeSwapMajPred G.acceptsRaw m wLen u k)
        (G'.coinLen x.length) (G'.msgLen x.length) .merlin (k + 1) (pairWord x R12) =
      evalGameVal (swapMajPred G.acceptsRaw m wLen u k)
        (G'.coinLen x.length) (G'.msgLen x.length) .merlin (k + 1)
        (pairWord (pairWord x ((R12.take (m + 2 * u * m)).take m))
          ((R12.take (m + 2 * u * m)).drop m)) := fun R12 => by
    dsimp only [evalGameVal]
    refine listMax_map_congr _ _ _ fun Y13 _ => ?_
    have h0 := evalGameVal_mergeSwap_eq_swap G.acceptsRaw m wLen u
      (G'.coinLen x.length) (G'.msgLen x.length) k 0 .arthur
      (pairWord (pairWord x R12) Y13)
      (pairWord (pairWord (pairWord x ((R12.take (m + 2 * u * m)).take m))
        ((R12.take (m + 2 * u * m)).drop m)) Y13)
      (fun i hi => by
        simp only [unpackMergeSwapCopy, unpackSwapCopy, fstWord_pairWord, sndWord_pairWord]
        have htk : (R12.take (m + 2 * u * m)).take m = R12.take m := by
          rw [List.take_take]; congr 1; omega
        rw [htk, hslice_take R12 i hi])
    simpa [Nat.zero_add] using h0
  have hval_split : G'.gameVal x =
      ((wordsOfLen m).map fun r1 =>
        evalGameVal (swapMajPred G.acceptsRaw m wLen u k)
          (2 * u * m) (G'.msgLen x.length) .arthur (k + 2) (pairWord x r1)).sum / (2 : ℚ) ^ m := by
    dsimp only [AMGame.gameVal]
    rw [evalGameVal_congr _ _ _ _ _ hAcc, hfst (k + 2) 0 (Nat.zero_add _) .arthur x rfl]
    change ((wordsOfLen (G'.coinLen x.length)).map fun R12 =>
      evalGameVal (mergeSwapMajPred G.acceptsRaw m wLen u k)
        (G'.coinLen x.length) (G'.msgLen x.length) .merlin (k + 1) (pairWord x R12)).sum /
      (2 : ℚ) ^ G'.coinLen x.length = _
    have hmap1 :
        ((wordsOfLen (G'.coinLen x.length)).map fun R12 =>
          evalGameVal (mergeSwapMajPred G.acceptsRaw m wLen u k)
            (G'.coinLen x.length) (G'.msgLen x.length) .merlin (k + 1) (pairWord x R12)) =
        ((wordsOfLen (G'.coinLen x.length)).map fun R12 =>
          evalGameVal (swapMajPred G.acceptsRaw m wLen u k)
            (G'.coinLen x.length) (G'.msgLen x.length) .merlin (k + 1)
            (pairWord (pairWord x ((R12.take (m + 2 * u * m)).take m))
              ((R12.take (m + 2 * u * m)).drop m))) :=
      List.map_congr_left fun R12 _ => hR12_eq R12
    rw [hmap1, avg_wordsOfLen_take hm_sum (fun w =>
      evalGameVal (swapMajPred G.acceptsRaw m wLen u k)
        (G'.coinLen x.length) (G'.msgLen x.length) .merlin (k + 1)
        (pairWord (pairWord x (w.take m)) (w.drop m))),
      avg_wordsOfLen_add_split m (2 * u * m) (fun r1 R2 =>
        evalGameVal (swapMajPred G.acceptsRaw m wLen u k)
          (G'.coinLen x.length) (G'.msgLen x.length) .merlin (k + 1)
          (pairWord (pairWord x r1) R2))]
    -- Replace inner coin length `G'.coinLen x.length` with `2 * u * m` via `evalGameVal_swapMajPred_suffix`:
    congr 1
    refine congrArg List.sum (List.map_congr_left fun r1 _ => ?_)
    dsimp only [evalGameVal]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun R2 _ => ?_)
    refine listMax_map_congr _ _ _ fun Y13 _ => ?_
    have hle1 : 2 * u * m ≤ G'.coinLen x.length := by omega
    have hw2 : 2 * u * wLen ≤ G'.msgLen x.length := by
      have : 2 * u * wLen ≤ (2 * u + 1) * wLen := by
        rw [Nat.add_mul, Nat.one_mul]; exact Nat.le_add_right _ _
      exact le_trans this hw'
    have hs1 := evalGameVal_swapMajPred_suffix G.acceptsRaw m wLen u
      (G'.coinLen x.length) (G'.msgLen x.length) hle1 hw2 k 0
      (pairWord (pairWord (pairWord x r1) R2) Y13)
    have hs2 := evalGameVal_swapMajPred_suffix G.acceptsRaw m wLen u
      (2 * u * m) (G'.msgLen x.length) (le_refl _) hw2 k 0
      (pairWord (pairWord (pairWord x r1) R2) Y13)
    simp only [Nat.zero_add, playerAt, ↓reduceIte] at hs1 hs2
    rw [hs1, hs2]
  have hG_amp := hAmp x
  have hG_avg : G.gameVal x =
      ((wordsOfLen m).map fun r1 =>
        evalGameVal G.acceptsRaw m wLen .merlin (k + 3) (pairWord x r1)).sum / (2 : ℚ) ^ m := rfl
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · have hc63 : (63 : ℚ) / 64 ≤
        ((wordsOfLen m).map fun r1 =>
          evalGameVal G.acceptsRaw m wLen .merlin (k + 3) (pairWord x r1)).sum / (2 : ℚ) ^ m := by
      have h1 := hG_amp.2.1 ((hG0 x).1 hx)
      rw [hG_avg] at h1
      simp only [pow_zero, mul_one] at h1
      linarith
    rw [hval_split]
    exact markov_boost_complete _ _
      (fun r1 _ => evalGameVal_le_one _ _ _ _ _ _)
      (fun r1 _ => evalGameVal_nonneg _ _ _ _ _ _)
      hc63
      (fun r1 _ h23 =>
        (swap_ma_succ3_eval G.acceptsRaw m wLen u (2 * u * m) (G'.msgLen x.length) k
          (le_refl _) hw' hu_ge (pairWord x r1)).1 h23)
  · have hs164 :
        ((wordsOfLen m).map fun r1 =>
          evalGameVal G.acceptsRaw m wLen .merlin (k + 3) (pairWord x r1)).sum / (2 : ℚ) ^ m ≤
        (1 : ℚ) / 64 := by
      have h1 := hG_amp.2.2 ((hG0 x).2 hx)
      rw [hG_avg] at h1
      simp only [pow_zero, mul_one] at h1
      linarith
    rw [hval_split]
    exact markov_boost_sound _ _
      (fun r1 _ => evalGameVal_nonneg _ _ _ _ _ _)
      (fun r1 _ => evalGameVal_le_one _ _ _ _ _ _)
      hs164
      (fun r1 _ h13 =>
        (swap_ma_succ3_eval G.acceptsRaw m wLen u (2 * u * m) (G'.msgLen x.length) k
          (le_refl _) hw' hu_ge (pairWord x r1)).2 h13)

/-- **`AMAM ⊆ AM` (`bm88_amam_subset_am`):** the `k = 0` specialization of `bm88_am_drop_two`. -/
theorem bm88_amam_subset_am {L : Word → Bool} (h : InAMk 4 L) : InAM L :=
  bm88_am_drop_two 0 h

/-- **Flagship Theorem 2 — Complete Constant-Round Collapse (`bm88_const_round_collapse_to_am`):**
For every constant `k ≥ 2`, the `k`-round Arthur–Merlin class `AM[k]` and the `(k + 1)`-round
Merlin–Arthur class `MA[k + 1]` both collapse identically to `AM = AM[2]`. -/
theorem bm88_const_round_collapse_to_am (k : Nat) (hk : 2 ≤ k) (L : Word → Bool) :
    (InAMk k L ↔ InAM L) ∧ (InMAk (k + 1) L ↔ InAM L) := by
  have hAM_col : ∀ n : Nat, 2 ≤ n → (InAMk n L ↔ InAM L) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro hn
        refine ⟨fun hIn => ?_, fun hIn => bm88_amk_mono hn hIn⟩
        match n with
        | 0 | 1 => omega
        | 2 => exact hIn
        | 3 => exact bm88_am3_subset_am hIn
        | m + 4 => exact (ih (m + 2) (by omega) (by omega)).mp (bm88_am_drop_two m hIn)
  have hAMk := hAM_col k hk
  refine ⟨hAMk, ⟨fun hMA => ?_, fun hAM => ?_⟩⟩
  · exact (hAM_col (k + 2) (by omega)).mp (bm88_mak_subset_amk_succ (k + 1) hMA)
  · exact bm88_mak_mono (show 3 ≤ k + 1 by omega) (bm88_amk_subset_mak_succ 2 hAM)

/-- **Babai–Moran Single-Step Round Collapse (`AM[k + 1] = AM[k]` for `k ≥ 2`):** -/
theorem bm88_am_succ_eq_amk (k : Nat) (hk : 2 ≤ k) (L : Word → Bool) :
    InAMk (k + 1) L ↔ InAMk k L :=
  ((bm88_const_round_collapse_to_am (k + 1) (by omega) L).1).trans
    ((bm88_const_round_collapse_to_am k hk L).1).symm

/-- **Babai–Moran Speedup Identity (`AM[2 * k] = AM[k + 1]` for `k ≥ 1`):** -/
theorem bm88_am_double_eq_succ (k : Nat) (hk : 1 ≤ k) (L : Word → Bool) :
    InAMk (2 * k) L ↔ InAMk (k + 1) L :=
  ((bm88_const_round_collapse_to_am (2 * k) (by omega) L).1).trans
    ((bm88_const_round_collapse_to_am (k + 1) (by omega) L).1).symm

/-! ## Section 3: Bitwise XOR, Sipser–Lautemann Shift Covering, `AM = AM₁`, and `AM ⊆ Π₂ᵖ` -/

/-- Bitwise XOR of two binary words (truncated to their minimum length). -/
def bm88WordXor (u v : Word) : Word :=
  List.zipWith xor u v

/-- Length of `bm88WordXor u v` is `min u.length v.length`. -/
theorem bm88WordXor_length (u v : Word) :
    (bm88WordXor u v).length = min u.length v.length := by
  simp [bm88WordXor]

/-- Commutativity of `bm88WordXor`. -/
theorem bm88WordXor_comm (u v : Word) : bm88WordXor u v = bm88WordXor v u := by
  induction u generalizing v with
  | nil => cases v <;> simp [bm88WordXor]
  | cons a as ih =>
      cases v with
      | nil => simp [bm88WordXor]
      | cons b bs =>
          simp only [bm88WordXor, List.zipWith_cons_cons, Bool.xor_comm a b]
          exact congrArg (xor b a :: ·) (ih bs)

/-- Right involution `(u ⊕ v) ⊕ v = u` for equal-length words. -/
theorem bm88WordXor_idem_right :
    ∀ {u v : Word}, u.length = v.length → bm88WordXor (bm88WordXor u v) v = u
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
      have ih := bm88WordXor_idem_right (Nat.succ.inj h)
      simp only [bm88WordXor, List.zipWith_cons_cons, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      exact congrArg (a :: ·) ih
  | [], _ :: _, h | _ :: _, [], h => by simp at h

/-- Word reversal in `CorePolyTimeFn`. -/
private theorem core_revWord {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => (f u).reverse) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: sndWord acc)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem)
        (core_iteBool (core_headBool hrem)
          (core_consBit_of hout true) (core_consBit_of hout false)))).of_eq fun p => by
      dsimp only [step]
      cases fstWord (fstWord (sndWord p)) with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  rcases hf with ⟨wf⟩
  have hloop := core_loopBits_bounded ⟨wf⟩ (core_pair ⟨wf⟩ (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = (f u).length)
    (2 * wf.coeff + 2) wf.deg
    (fun u => ⟨f u, [], rfl, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, out, heq, hl⟩ => by
      subst heq
      have h1 : 1 ≤ (u.length + 1) ^ wf.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hfl := wf.len_le u
      refine ⟨by rw [pairWord_length, Nat.add_mul, Nat.mul_assoc]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [step], hl⟩
      | cons b rt =>
          exact ⟨rt, b :: out, by simp [step], by simp only [List.length_cons] at hl ⊢; omega⟩)
  have hfold : ∀ (ks rem out u : Word), rem.length = ks.length →
      ks.foldl (fun a b => step b a u) (pairWord rem out) = pairWord [] (rem.reverse ++ out) := by
    intro ks
    induction ks with
    | nil =>
        intro rem out u h
        have hr : rem = [] := List.eq_nil_of_length_eq_zero h
        subst hr; simp
    | cons _ kst ih =>
        intro rem out u h
        cases rem with
        | nil => simp at h
        | cons b rt =>
            simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
            rw [ih rt (b :: out) u (Nat.succ.inj h)]
            simp [List.reverse_cons, List.append_assoc]
  exact (core_snd_of hloop).of_eq fun u => by
    rw [hfold (f u) (f u) [] u rfl, sndWord_pairWord, List.append_nil]

/-- Bitwise XOR `bm88WordXor` is computable in `CorePolyTimeFn`. -/
theorem core_bm88WordXor {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun u => bm88WordXor (f u) (g u)) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rF := fstWord (fstWord acc)
    let rG := sndWord (fstWord acc)
    let revOut := sndWord acc
    if rF.isEmpty || rG.isEmpty then acc
    else pairWord (pairWord rF.tail rG.tail) (xor (rF.headD false) (rG.headD false) :: revOut)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrF := core_fst_of (core_fst_of hacc)
  have hrG := core_snd_of (core_fst_of hacc)
  have hrev := core_snd_of hacc
  have hxorB : CorePolyTimeFn (fun p =>
      [xor ((fstWord (fstWord (fstWord (sndWord p)))).headD false)
        ((sndWord (fstWord (fstWord (sndWord p)))).headD false)]) :=
    (core_iteBool (core_headBool hrF) (core_notBool (core_headBool hrG))
      (core_headBool hrG)).of_eq fun p => by
      cases (fstWord (fstWord (fstWord (sndWord p)))).headD false <;>
        cases (sndWord (fstWord (fstWord (sndWord p)))).headD false <;> rfl
  have hpush : CorePolyTimeFn (fun p =>
      xor ((fstWord (fstWord (fstWord (sndWord p)))).headD false)
        ((sndWord (fstWord (fstWord (sndWord p)))).headD false) ::
          sndWord (fstWord (sndWord p))) :=
    (core_iteBool hxorB (core_consBit_of hrev true) (core_consBit_of hrev false)).of_eq fun p => by
      cases xor ((fstWord (fstWord (fstWord (sndWord p)))).headD false)
        ((sndWord (fstWord (fstWord (sndWord p)))).headD false) <;> rfl
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_orBool (core_isNil_of hrF) (core_isNil_of hrG)) hacc
      (core_pair (core_pair (core_tailW_of hrF) (core_tailW_of hrG)) hpush)).of_eq fun _ => rfl
  rcases hf with ⟨wf⟩
  rcases hg with ⟨wg⟩
  let D := max wf.deg wg.deg
  let C := 4 * wf.coeff + 2 * wg.coeff + 6
  have hloop := core_loopBits_bounded ⟨wf⟩
    (core_pair (core_pair ⟨wf⟩ ⟨wg⟩) (core_const [])) hstep
    (fun u acc => ∃ rF rG revOut, acc = pairWord (pairWord rF rG) revOut ∧
      rF.length + revOut.length ≤ (f u).length ∧ rG.length ≤ (g u).length)
    C D
    (fun u => ⟨f u, g u, [], rfl, Nat.le_refl _, Nat.le_refl _⟩)
    (fun u _ acc ⟨rF, rG, revOut, heq, hsumF, hleG⟩ => by
      subst heq
      have h1pow : 1 ≤ (u.length + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hfl : (f u).length ≤ wf.coeff * (u.length + 1) ^ D :=
        Nat.le_trans (wf.len_le u)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
      have hgl : (g u).length ≤ wg.coeff * (u.length + 1) ^ D :=
        Nat.le_trans (wg.len_le u)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
      refine ⟨by
        simp only [pairWord_length, C]
        simp only [Nat.add_mul, Nat.mul_assoc]; omega, ?_⟩
      cases rF with
      | nil => exact ⟨[], rG, revOut, by simp [step], hsumF, hleG⟩
      | cons a rFt =>
          cases rG with
          | nil => exact ⟨a :: rFt, [], revOut, by simp [step], hsumF, hleG⟩
          | cons b rGt =>
              exact ⟨rFt, rGt, xor a b :: revOut, by simp [step],
                by simp only [List.length_cons] at hsumF ⊢; omega,
                by simp only [List.length_cons] at hleG ⊢; omega⟩)
  have hfold : ∀ (xs rF rG revOut u : Word), rF.length ≤ xs.length →
      xs.foldl (fun a b => step b a u) (pairWord (pairWord rF rG) revOut) =
        pairWord (pairWord (rF.drop (min rF.length rG.length)) (rG.drop (min rF.length rG.length)))
          ((bm88WordXor rF rG).reverse ++ revOut) := by
    intro xs
    induction xs with
    | nil =>
        intro rF rG revOut u h
        have hnil : rF = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)
        subst hnil; simp [bm88WordXor]
    | cons _ xs ih =>
        intro rF rG revOut u h
        cases rF with
        | nil =>
            simp only [List.length_nil, Nat.zero_min, List.drop_zero, bm88WordXor,
              List.zipWith_nil_left, List.reverse_nil, List.nil_append]
            clear h ih
            induction xs with
            | nil => simp [step]
            | cons hd ys ihy =>
                rw [List.foldl_cons, show step hd (pairWord (pairWord [] rG) revOut) u =
                  pairWord (pairWord [] rG) revOut by simp [step]]
                exact ihy
        | cons a rFt =>
            cases rG with
            | nil =>
                simp only [List.length_nil, Nat.min_zero, List.drop_zero, bm88WordXor,
                  List.zipWith_nil_right, List.reverse_nil, List.nil_append]
                clear h ih
                induction xs with
                | nil => simp [step]
                | cons hd ys ihy =>
                    rw [List.foldl_cons, show step hd (pairWord (pairWord (a :: rFt) []) revOut) u =
                      pairWord (pairWord (a :: rFt) []) revOut by simp [step]]
                    exact ihy
            | cons b rGt =>
                simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord,
                  List.isEmpty_cons, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
                  List.tail_cons, List.headD_cons]
                rw [ih rFt rGt (xor a b :: revOut) u (Nat.le_of_succ_le_succ (by simpa using h))]
                simp only [bm88WordXor, List.zipWith_cons_cons, List.reverse_cons,
                  List.append_assoc, List.singleton_append, List.length_cons, Nat.succ_min_succ,
                  List.drop_succ_cons]
  exact (core_revWord (core_snd_of hloop)).of_eq fun u => by
    rw [hfold (f u) (f u) (g u) [] u (Nat.le_refl _), sndWord_pairWord, List.append_nil,
      List.reverse_reverse]

/-- Sum over `wordsOfLen M` is invariant under XORing by any fixed `M`-bit shift `s`. -/
theorem sum_wordsOfLen_bm88WordXor_rat (M : Nat) (s : Word) (hs : s.length = M) (f : Word → ℚ) :
    ((wordsOfLen M).map fun r => f (bm88WordXor r s)).sum = ((wordsOfLen M).map f).sum := by
  have h1 : ((wordsOfLen M).map fun r => f (bm88WordXor r s)).sum =
      ∑ r ∈ (wordsOfLen M).toFinset, f (bm88WordXor r s) := by
    rw [List.sum_toFinset _ (wordsOfLen_nodup M)]
  have h2 : ((wordsOfLen M).map f).sum = ∑ r ∈ (wordsOfLen M).toFinset, f r := by
    rw [List.sum_toFinset _ (wordsOfLen_nodup M)]
  rw [h1, h2]
  refine Finset.sum_nbij' (fun r => bm88WordXor r s) (fun r => bm88WordXor r s) ?_ ?_ ?_ ?_
    (fun _ _ => rfl)
  · intro r hr
    rw [List.mem_toFinset, mem_wordsOfLen_iff] at hr ⊢
    rw [bm88WordXor_length, hr, hs, Nat.min_self]
  · intro r hr
    rw [List.mem_toFinset, mem_wordsOfLen_iff] at hr ⊢
    rw [bm88WordXor_length, hr, hs, Nat.min_self]
  · intro r hr
    rw [List.mem_toFinset, mem_wordsOfLen_iff] at hr
    exact bm88WordXor_idem_right (hr.trans hs.symm)
  · intro r hr
    rw [List.mem_toFinset, mem_wordsOfLen_iff] at hr
    exact bm88WordXor_idem_right (hr.trans hs.symm)

/-- Elementary exponential-dominates-quadratic bound: `k ^ 2 < 2 ^ k` for all `k ≥ 5`. -/
theorem sq_lt_two_pow_of_ge_five : ∀ k : Nat, 5 ≤ k → k ^ 2 < 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
      have h2n : 2 * n + 1 < n ^ 2 := by nlinarith
      calc (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
        _ < n ^ 2 + n ^ 2 := Nat.add_lt_add_left h2n _
        _ = 2 * n ^ 2 := by ring
        _ < 2 * 2 ^ n := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ = 2 ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- **Sipser–Lautemann Perfect-Completeness Shift Covering (`bm88_xor_shift_perfect_cover`):**
If `Good : Word → Bool` misses strictly less than a `1 / q` fraction of `{0, 1}^M` (i.e.,
`q * (bad count) < 2 ^ M`), then for **EVERY** `q`-tuple of shifts `S ∈ wordsOfLen (q * M)` there
exists `r ∈ wordsOfLen M` such that `Good (r ⊕ s_j) = true` for ALL `j < q`. -/
theorem bm88_xor_shift_perfect_cover (M q : Nat) (Good : Word → Bool)
    (hbad : (q : ℚ) * (((wordsOfLen M).map fun r => if Good r then (0 : ℚ) else 1).sum /
      (2 : ℚ) ^ M) < 1)
    (S : Word) (hS : S ∈ wordsOfLen (q * M)) :
    ∃ r ∈ wordsOfLen M, ∀ j : Fin q, Good (bm88WordXor r (sliceWord S j.1 M)) = true := by
  by_contra hnone
  push Not at hnone
  have h1 : ∀ r ∈ wordsOfLen M,
      (1 : ℚ) ≤ ∑ j : Fin q, (if Good (bm88WordXor r (sliceWord S j.1 M)) then (0 : ℚ) else 1) := by
    intro r hr
    obtain ⟨j₀, hj₀⟩ := hnone r hr
    have hf : Good (bm88WordXor r (sliceWord S j₀.1 M)) = false := Bool.eq_false_iff.mpr hj₀
    have hmem : (1 : ℚ) ≤ (if Good (bm88WordXor r (sliceWord S j₀.1 M)) then (0 : ℚ) else 1) := by
      simp [hf]
    refine le_trans hmem
      (Finset.single_le_sum
        (f := fun j : Fin q => if Good (bm88WordXor r (sliceWord S j.1 M)) then (0 : ℚ) else 1)
        (fun j _ => by cases Good (bm88WordXor r (sliceWord S j.1 M)) <;> norm_num)
        (Finset.mem_univ j₀))
  have hsum_lb : (2 : ℚ) ^ M ≤
      ((wordsOfLen M).map fun r =>
        ∑ j : Fin q, (if Good (bm88WordXor r (sliceWord S j.1 M)) then (0 : ℚ) else 1)).sum := by
    calc (2 : ℚ) ^ M = ((wordsOfLen M).map fun _ => (1 : ℚ)).sum := by
          rw [list_sum_map_const_rat, wordsOfLen_length, Nat.cast_pow, Nat.cast_ofNat, mul_one]
      _ ≤ _ := list_sum_map_le_rat _ _ _ h1
  have hswap :
      ((wordsOfLen M).map fun r =>
        ∑ j : Fin q, (if Good (bm88WordXor r (sliceWord S j.1 M)) then (0 : ℚ) else 1)).sum =
      ∑ j : Fin q, ((wordsOfLen M).map fun r =>
        if Good (bm88WordXor r (sliceWord S j.1 M)) then (0 : ℚ) else 1).sum := by
    have haux : ∀ (xs : List Word) (g : Fin q → Word → ℚ),
        (xs.map fun r => ∑ j : Fin q, g j r).sum = ∑ j : Fin q, (xs.map (g j)).sum := by
      intro xs g
      induction xs with
      | nil => simp
      | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
    exact haux (wordsOfLen M) _
  have hsum_eq :
      ∑ j : Fin q, ((wordsOfLen M).map fun r =>
        if Good (bm88WordXor r (sliceWord S j.1 M)) then (0 : ℚ) else 1).sum =
      (q : ℚ) * ((wordsOfLen M).map fun r => if Good r then (0 : ℚ) else 1).sum := by
    have hc : ∀ j : Fin q,
        ((wordsOfLen M).map fun r =>
          if Good (bm88WordXor r (sliceWord S j.1 M)) then (0 : ℚ) else 1).sum =
        ((wordsOfLen M).map fun r => if Good r then (0 : ℚ) else 1).sum := fun j =>
      sum_wordsOfLen_bm88WordXor_rat M (sliceWord S j.1 M)
        ((mem_wordsOfLen_iff M _).mp (sliceWord_mem_wordsOfLen hS j))
        (fun r => if Good r then (0 : ℚ) else 1)
    rw [Finset.sum_congr rfl fun j _ => hc j, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hswap, hsum_eq] at hsum_lb
  have hden : (0 : ℚ) < (2 : ℚ) ^ M := by positivity
  rw [← mul_div_assoc, div_lt_iff₀ hden, one_mul] at hbad
  linarith

/-- **Sipser–Lautemann Shift Soundness Bound (`bm88_xor_shift_soundness_ub`):**
If `Good : Word → Bool` has density `p ≤ ε` (`0 ≤ ε`) on `{0, 1}^M`, then for a uniform `q`-tuple
of shifts `S ∈ wordsOfLen (q * M)`, the probability that SOME `r ∈ wordsOfLen M` satisfies
`∀ j < q, Good (r ⊕ s_j) = true` is at most `(2 : ℚ) ^ M * ε ^ q`. -/
theorem bm88_xor_shift_soundness_ub (M q : Nat) (Good : Word → Bool) {ε : ℚ}
    (hdens : ((wordsOfLen M).map fun r => if Good r then (1 : ℚ) else 0).sum / (2 : ℚ) ^ M ≤ ε) :
    ((wordsOfLen (q * M)).map fun S =>
      if ∃ r ∈ wordsOfLen M, ∀ j : Fin q, Good (bm88WordXor r (sliceWord S j.1 M)) = true
      then (1 : ℚ) else 0).sum / (2 : ℚ) ^ (q * M) ≤
    (2 : ℚ) ^ M * ε ^ q := by
  have hpt : ∀ S ∈ wordsOfLen (q * M),
      (if ∃ r ∈ wordsOfLen M, ∀ j : Fin q, Good (bm88WordXor r (sliceWord S j.1 M)) = true
        then (1 : ℚ) else 0) ≤
      ((wordsOfLen M).map fun r =>
        ∏ j : Fin q, (if Good (bm88WordXor r (sliceWord S j.1 M)) then (1 : ℚ) else 0)).sum := by
    intro S _
    by_cases hex : ∃ r ∈ wordsOfLen M, ∀ j : Fin q, Good (bm88WordXor r (sliceWord S j.1 M)) = true
    · simp only [hex, ↓reduceIte]
      rcases hex with ⟨r₀, hr₀, hall⟩
      have hterm : (1 : ℚ) =
          ∏ j : Fin q, (if Good (bm88WordXor r₀ (sliceWord S j.1 M)) then (1 : ℚ) else 0) :=
        (Finset.prod_eq_one fun j _ => by simp [hall j]).symm
      refine le_trans (le_of_eq hterm)
        (le_trans (le_listMax (List.mem_map.mpr ⟨r₀, hr₀, rfl⟩)) (listMax_le_sum fun v hv => ?_))
      rcases List.mem_map.mp hv with ⟨r, _, rfl⟩
      exact Finset.prod_nonneg fun j _ => by
        cases Good (bm88WordXor r (sliceWord S j.1 M)) <;> norm_num
    · simp only [hex, ↓reduceIte]
      exact list_sum_nonneg_rat fun v hv => by
        rcases List.mem_map.mp hv with ⟨r, _, rfl⟩
        exact Finset.prod_nonneg fun j _ => by
          cases Good (bm88WordXor r (sliceWord S j.1 M)) <;> norm_num
  have hstep1 :
      ((wordsOfLen (q * M)).map fun S =>
        if ∃ r ∈ wordsOfLen M, ∀ j : Fin q, Good (bm88WordXor r (sliceWord S j.1 M)) = true
        then (1 : ℚ) else 0).sum / (2 : ℚ) ^ (q * M) ≤
      ((wordsOfLen M).map fun r =>
        ((wordsOfLen (q * M)).map fun S =>
          ∏ j : Fin q, (if Good (bm88WordXor r (sliceWord S j.1 M)) then (1 : ℚ) else 0)).sum /
          (2 : ℚ) ^ (q * M)).sum := by
    have hdiv : ∀ (xs : List Word) (h : Word → ℚ) (c : ℚ),
        (xs.map fun y => h y / c).sum = (xs.map h).sum / c := by
      intro xs h c
      have heq : (xs.map fun y => h y / c) = (xs.map fun y => h y * c⁻¹) :=
        List.map_congr_left fun y _ => div_eq_mul_inv _ _
      rw [heq, list_sum_map_mul_right_rat, ← div_eq_mul_inv]
    rw [hdiv, ← list_sum_comm_rat]
    exact div_le_div_of_nonneg_right (list_sum_map_le_rat _ _ _ hpt) (by positivity)
  have hstep2 :
      ((wordsOfLen M).map fun r =>
        ((wordsOfLen (q * M)).map fun S =>
          ∏ j : Fin q, (if Good (bm88WordXor r (sliceWord S j.1 M)) then (1 : ℚ) else 0)).sum /
          (2 : ℚ) ^ (q * M)).sum ≤
      (2 : ℚ) ^ M * ε ^ q := by
    have hnn : 0 ≤ ((wordsOfLen M).map fun r => if Good r then (1 : ℚ) else 0).sum / (2 : ℚ) ^ M :=
      div_nonneg (list_sum_nonneg_rat fun v hv => by
        rcases List.mem_map.mp hv with ⟨r, _, rfl⟩; cases Good r <;> norm_num) (by positivity)
    calc _ ≤ ((wordsOfLen M).map fun _ => ε ^ q).sum := by
          refine list_sum_map_le_rat _ _ _ fun r hr => ?_
          rw [avg_wordsOfLen_prod_rat M q (fun _ s =>
            if Good (bm88WordXor r s) then (1 : ℚ) else 0)]
          have hxor : ∀ s_unused : Fin q,
              ((wordsOfLen M).map fun s => if Good (bm88WordXor r s) then (1 : ℚ) else 0).sum /
                (2 : ℚ) ^ M =
              ((wordsOfLen M).map fun s => if Good s then (1 : ℚ) else 0).sum / (2 : ℚ) ^ M :=
            fun _ => by
              congr 1
              have hcomm :
                  ((wordsOfLen M).map fun s => if Good (bm88WordXor r s) then (1 : ℚ) else 0) =
                  ((wordsOfLen M).map fun s => if Good (bm88WordXor s r) then (1 : ℚ) else 0) :=
                List.map_congr_left fun s _ => by rw [bm88WordXor_comm]
              rw [hcomm]
              exact sum_wordsOfLen_bm88WordXor_rat M r ((mem_wordsOfLen_iff M r).mp hr)
                (fun s => if Good s then (1 : ℚ) else 0)
          rw [Finset.prod_congr rfl fun j _ => hxor j, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
          exact pow_le_pow_left₀ hnn hdens q
      _ = (2 : ℚ) ^ M * ε ^ q := by
          rw [list_sum_map_const_rat, wordsOfLen_length, Nat.cast_pow, Nat.cast_ofNat]
  exact le_trans hstep1 hstep2

/-- **Flagship Theorem 3a — Perfect Completeness (`bm88_am_perfect_completeness`, `AM = AM₁`):**
Every `AM` language admits a clocked polynomial-time `2`-round `AMGame .arthur 2` with exact
completeness **`= 1`** on every YES instance and soundness `≤ 1/3` on every NO instance. -/
theorem bm88_am_perfect_completeness (L : Word → Bool) : InAM L ↔ InAM1 L := by
  constructor
  · intro hAM
    obtain ⟨G0, hG0⟩ := hAM
    let sC := 12 * G0.coinC + 16
    let uC := 6 * sC
    let uD := G0.coinD
    obtain ⟨G1, hcc1, hcd1, hmc1, hmd1, hAmp⟩ := bm88_parallel_game_amplification G0 uC uD
    let xFn : Word → Word := fun z => fstWord (fstWord z)
    have hxFn : CorePolyTimeFn xFn := core_fst_of core_fst
    let mFn : Word → Word := fun z =>
      List.replicate (G1.coinC * ((xFn z).length + 1) ^ G1.coinD) true
    have hmFn : CorePolyTimeFn mFn := core_polyUnary G1.coinC G1.coinD hxFn
    let wFn : Word → Word := fun z =>
      List.replicate (G1.msgC * ((xFn z).length + 1) ^ G1.msgD) true
    have hwFn : CorePolyTimeFn wFn := core_polyUnary G1.msgC G1.msgD hxFn
    let qFn : Word → Word := fun z => true :: true :: mFn z
    have hqFn : CorePolyTimeFn qFn := core_consBit_of (core_consBit_of hmFn true) true
    let rFn : Word → Word := fun z => (sndWord z).take (mFn z).length
    have hrFn : CorePolyTimeFn rFn := core_take core_snd hmFn
    let yRestFn : Word → Word := fun z => (sndWord z).drop (mFn z).length
    have hyRestFn : CorePolyTimeFn yRestFn := core_drop core_snd hmFn
    let checkShift : Word → Nat → Bool := fun z j =>
      G1.acceptsRaw (pairWord
        (pairWord (xFn z) (bm88WordXor (rFn z) (sliceWord (sndWord (fstWord z)) j (mFn z).length)))
        (sliceWord (yRestFn z) j (wFn z).length))
    have hcheckShift : CorePolyTimeFn (fun p => [checkShift (fstWord p) (sndWord p).length]) := by
      have hsj : CorePolyTimeFn (fun p =>
          sliceWord (sndWord (fstWord (fstWord p))) (sndWord p).length (mFn (fstWord p)).length) :=
        (core_take
          (core_drop (core_snd_of (core_fst_of core_fst))
            (core_unaryLenMul core_snd (core_comp hmFn core_fst)))
          (core_comp hmFn core_fst)).of_eq fun _ => by simp only [sliceWord, List.length_replicate]
      have hyj : CorePolyTimeFn (fun p =>
          sliceWord (yRestFn (fstWord p)) (sndWord p).length (wFn (fstWord p)).length) :=
        (core_take
          (core_drop (core_comp hyRestFn core_fst)
            (core_unaryLenMul core_snd (core_comp hwFn core_fst)))
          (core_comp hwFn core_fst)).of_eq fun _ => by simp only [sliceWord, List.length_replicate]
      have hxor := core_bm88WordXor (core_comp hrFn core_fst) hsj
      exact (core_comp G1.core_acceptsRaw
        (core_pair (core_pair (core_comp hxFn core_fst) hxor) hyj)).of_eq fun _ => rfl
    let R : Word → Bool := fun z =>
      (List.range (qFn z).length).all fun j => checkShift z j
    have hR : CorePolyTimeFn (fun z => [R z]) := core_boundedAll hqFn hcheckShift
    let coinC' := (G1.coinC + 2) * G1.coinC
    let coinD' := G1.coinD + G1.coinD
    let msgC' := G1.coinC + (G1.coinC + 2) * G1.msgC
    let msgD' := G1.coinD + G1.msgD
    obtain ⟨G', hcc', hcd', hmc', hmd', hAcc⟩ :=
      AMGame.ofCorePolyTime .arthur 2 R hR coinC' coinD' msgC' msgD'
    refine ⟨G', fun x => ?_⟩
    let M := G1.coinLen x.length
    let W := G1.msgLen x.length
    let q := M + 2
    let s := sC * (x.length + 1) ^ G0.coinD
    let u := uC * (x.length + 1) ^ uD
    have hM_eq : M = 2 * u * G0.coinLen x.length := by
      simp only [M, AMGame.coinLen, hcc1, hcd1, u, uD, pow_add]; ring
    have hs_ge5 : 5 ≤ s := by
      have hpow : 1 ≤ (x.length + 1) ^ G0.coinD := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have : 16 * 1 ≤ (12 * G0.coinC + 16) * (x.length + 1) ^ G0.coinD :=
        Nat.mul_le_mul (by omega) hpow
      exact le_trans (by decide : 5 ≤ 16 * 1) this
    have hM4_lt : M + 4 < 2 ^ s := by
      have hpow : 1 ≤ (x.length + 1) ^ G0.coinD := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have h12m : 12 * G0.coinLen x.length + 4 ≤ s := by
        have h1 : 4 ≤ 16 * (x.length + 1) ^ G0.coinD := by
          have := Nat.mul_le_mul_left 16 hpow; omega
        have h2 : 12 * G0.coinLen x.length + 16 * (x.length + 1) ^ G0.coinD = s := by
          dsimp only [s, sC, AMGame.coinLen]; ring
        omega
      have hsq : M + 4 ≤ s ^ 2 := by
        have hu_eq : u = 6 * s := by dsimp only [u, uC, uD, s]; ring
        have hM12 : M = s * (12 * G0.coinLen x.length) := by rw [hM_eq, hu_eq]; ring
        have h4s : 4 ≤ s * 4 := by
          have hs1 : 1 ≤ s := by omega
          simpa using Nat.mul_le_mul_right 4 hs1
        calc M + 4 ≤ s * (12 * G0.coinLen x.length) + s * 4 := by rw [hM12]; omega
          _ = s * (12 * G0.coinLen x.length + 4) := by ring
          _ ≤ s * s := Nat.mul_le_mul_left s h12m
          _ = s ^ 2 := by ring
      exact lt_of_le_of_lt hsq (sq_lt_two_pow_of_ge_five s hs_ge5)
    have h89_ub : ((8 : ℚ) / 9) ^ u ≤ ((1 : ℚ) / 2) ^ s := by
      have hu_eq : u = 6 * s := by dsimp only [u, uC, uD, s]; ring
      rw [hu_eq]
      exact eight_ninths_pow_six_mul_le s
    have hqM_le : q * M ≤ G'.coinLen x.length := by
      simp only [AMGame.coinLen, hcc', hcd', coinC', coinD', q, M]
      exact bm88_perf_coin_le G1.coinC G1.coinD x.length
    have hMW_le : M + q * W ≤ G'.msgLen x.length := by
      simp only [AMGame.msgLen, hmc', hmd', msgC', msgD', q, M, W, AMGame.coinLen]
      exact bm88_perf_msg_le G1.coinC G1.coinD G1.msgC G1.msgD x.length
    classical
    let Good : Word → Bool := fun rk =>
      decide (∃ y ∈ wordsOfLen W, G1.acceptsRaw (pairWord (pairWord x rk) y) = true)
    have hG1_val : G1.gameVal x =
        ((wordsOfLen M).map fun rk => if Good rk then (1 : ℚ) else 0).sum / (2 : ℚ) ^ M := by
      dsimp only [AMGame.gameVal]
      rw [evalGameVal_arthur_two]
      congr 1
      refine congrArg List.sum (List.map_congr_left fun rk _ => ?_)
      simp only [Good, decide_eq_true_eq, W]
    have hR_pair : ∀ S Y : Word,
        R (pairWord (pairWord x S) Y) = true ↔
        ∀ j : Fin q,
          G1.acceptsRaw (pairWord
            (pairWord x (bm88WordXor (Y.take M) (sliceWord S j.1 M)))
            (sliceWord (Y.drop M) j.1 W)) = true := fun S Y => by
      simp only [R, checkShift, xFn, mFn, wFn, qFn, rFn, yRestFn, fstWord_pairWord,
        sndWord_pairWord, List.length_cons, List.length_replicate, List.all_eq_true,
        List.mem_range, M, W, q, AMGame.coinLen, AMGame.msgLen]
      exact ⟨fun h j => h j.1 j.2, fun h j hj => h ⟨j, hj⟩⟩
    have hS_take : ∀ (S : Word) (j : Fin q),
        sliceWord (S.take (q * M)) j.1 M = sliceWord S j.1 M :=
      fun S j => sliceWord_take_mul j.2
    have hG'_eq : G'.gameVal x =
        ((wordsOfLen (q * M)).map fun S =>
          if ∃ Y ∈ wordsOfLen (G'.msgLen x.length), R (pairWord (pairWord x S) Y) = true
          then (1 : ℚ) else 0).sum / (2 : ℚ) ^ (q * M) := by
      dsimp only [AMGame.gameVal]
      rw [evalGameVal_congr _ _ _ _ _ hAcc, evalGameVal_arthur_two]
      have hmap :
          ((wordsOfLen (G'.coinLen x.length)).map fun S =>
            if ∃ Y ∈ wordsOfLen (G'.msgLen x.length), R (pairWord (pairWord x S) Y) = true
            then (1 : ℚ) else 0) =
          ((wordsOfLen (G'.coinLen x.length)).map fun S =>
            if ∃ Y ∈ wordsOfLen (G'.msgLen x.length),
                R (pairWord (pairWord x (S.take (q * M))) Y) = true
            then (1 : ℚ) else 0) := by
        refine List.map_congr_left fun S _ => ?_
        have hiff :
            (∃ Y ∈ wordsOfLen (G'.msgLen x.length), R (pairWord (pairWord x S) Y) = true) ↔
            (∃ Y ∈ wordsOfLen (G'.msgLen x.length),
              R (pairWord (pairWord x (S.take (q * M))) Y) = true) :=
          exists_congr fun Y => and_congr_right fun _ => by
            rw [hR_pair S Y, hR_pair (S.take (q * M)) Y]
            exact forall_congr' fun j => by rw [hS_take S j]
        simp only [hiff]
      rw [hmap]
      exact avg_wordsOfLen_take hqM_le (fun S =>
        if ∃ Y ∈ wordsOfLen (G'.msgLen x.length), R (pairWord (pairWord x S) Y) = true
        then (1 : ℚ) else 0)
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · -- Completeness `= 1`:
      have hc1 := (hAmp x).2.1 ((hG0 x).1 hx)
      have hbad_frac :
          ((wordsOfLen M).map fun rk => if Good rk then (0 : ℚ) else 1).sum / (2 : ℚ) ^ M ≤
          ((8 : ℚ) / 9) ^ u := by
        have hsum1 :
            ((wordsOfLen M).map fun rk => if Good rk then (1 : ℚ) else 0).sum +
            ((wordsOfLen M).map fun rk => if Good rk then (0 : ℚ) else 1).sum =
            (2 : ℚ) ^ M := by
          rw [← list_sum_map_add_rat]
          have h1 : ((wordsOfLen M).map fun rk =>
              (if Good rk then (1 : ℚ) else 0) + (if Good rk then (0 : ℚ) else 1)) =
              ((wordsOfLen M).map fun _ => (1 : ℚ)) :=
            List.map_congr_left fun rk _ => by cases Good rk <;> norm_num
          rw [h1, list_sum_map_const_rat, wordsOfLen_length, Nat.cast_pow, Nat.cast_ofNat, mul_one]
        have hden : (0 : ℚ) < (2 : ℚ) ^ M := by positivity
        rw [hG1_val, le_div_iff₀ hden] at hc1
        rw [div_le_iff₀ hden]
        linarith
      have hq_bad : (q : ℚ) * (((wordsOfLen M).map fun rk => if Good rk then (0 : ℚ) else 1).sum /
          (2 : ℚ) ^ M) < 1 := by
        have hq_lt : (q : ℚ) < (2 : ℚ) ^ s := by
          have : q < 2 ^ s := by omega
          exact_mod_cast this
        calc (q : ℚ) * (((wordsOfLen M).map fun rk => if Good rk then (0 : ℚ) else 1).sum /
              (2 : ℚ) ^ M)
            ≤ (q : ℚ) * ((8 : ℚ) / 9) ^ u :=
              mul_le_mul_of_nonneg_left hbad_frac (Nat.cast_nonneg q)
          _ ≤ (q : ℚ) * ((1 : ℚ) / 2) ^ s :=
              mul_le_mul_of_nonneg_left h89_ub (Nat.cast_nonneg q)
          _ < (2 : ℚ) ^ s * ((1 : ℚ) / 2) ^ s :=
              mul_lt_mul_of_pos_right hq_lt (by positivity)
          _ = 1 := by rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
      rw [hG'_eq]
      have hall : ∀ S ∈ wordsOfLen (q * M),
          ∃ Y ∈ wordsOfLen (G'.msgLen x.length), R (pairWord (pairWord x S) Y) = true := by
        intro S hS
        obtain ⟨r, hr, hcov⟩ := bm88_xor_shift_perfect_cover M q Good hq_bad S hS
        have hr_len : r.length = M := (mem_wordsOfLen_iff M r).mp hr
        have hpick : ∀ j : Fin q,
            ∃ y ∈ wordsOfLen W,
              G1.acceptsRaw (pairWord (pairWord x (bm88WordXor r (sliceWord S j.1 M))) y) = true :=
          fun j => decide_eq_true_eq.mp (hcov j)
        let ys : Fin q → Word := fun j => Classical.choose (hpick j)
        have hys_len : ∀ j : Fin q, (ys j).length = W :=
          fun j => (mem_wordsOfLen_iff W _).mp (Classical.choose_spec (hpick j)).1
        have hys_acc : ∀ j : Fin q,
            G1.acceptsRaw (pairWord (pairWord x (bm88WordXor r (sliceWord S j.1 M))) (ys j)) =
              true :=
          fun j => (Classical.choose_spec (hpick j)).2
        let Y := r ++ packWords ys ++ List.replicate (G'.msgLen x.length - (M + q * W)) false
        refine ⟨Y, ?_, ?_⟩
        · rw [mem_wordsOfLen_iff]
          simp only [Y, List.length_append, hr_len, packWords_length ys hys_len,
            List.length_replicate]
          omega
        · rw [hR_pair]
          intro j
          have htk : Y.take M = r := by
            dsimp only [Y]; rw [List.append_assoc]; exact List.take_left' hr_len
          have hdp : sliceWord (Y.drop M) j.1 W = ys j := by
            dsimp only [Y]
            rw [List.append_assoc, List.drop_left' hr_len, ← sliceWord_take_mul j.2,
              List.take_left' (packWords_length ys hys_len), sliceWord_packWords ys hys_len j]
          rw [htk, hdp]
          exact hys_acc j
      have hmap1 :
          ((wordsOfLen (q * M)).map fun S =>
            if ∃ Y ∈ wordsOfLen (G'.msgLen x.length), R (pairWord (pairWord x S) Y) = true
            then (1 : ℚ) else 0) =
          ((wordsOfLen (q * M)).map fun _ => (1 : ℚ)) :=
        List.map_congr_left fun S hS => by simp [hall S hS]
      rw [hmap1, list_sum_map_const_rat, wordsOfLen_length, Nat.cast_pow, Nat.cast_ofNat, mul_one]
      exact div_self (by positivity)
    · -- Soundness `≤ 1 / 3`:
      have hs1 := (hAmp x).2.2 ((hG0 x).2 hx)
      rw [hG1_val] at hs1
      have heps4 : ((8 : ℚ) / 9) ^ u ≤ (1 : ℚ) / 4 := by
        have h4 : (4 : ℚ) < (2 : ℚ) ^ s := by
          have : 4 < 2 ^ s := by omega
          exact_mod_cast this
        have hden : (0 : ℚ) < (2 : ℚ) ^ s := by positivity
        refine le_trans h89_ub ?_
        rw [one_div, inv_pow, inv_le_comm₀ hden (by norm_num)]
        linarith
      have hdens : ((wordsOfLen M).map fun rk => if Good rk then (1 : ℚ) else 0).sum /
          (2 : ℚ) ^ M ≤ (1 : ℚ) / 4 := le_trans hs1 heps4
      rw [hG'_eq]
      have hle_good :
          ((wordsOfLen (q * M)).map fun S =>
            if ∃ Y ∈ wordsOfLen (G'.msgLen x.length), R (pairWord (pairWord x S) Y) = true
            then (1 : ℚ) else 0).sum / (2 : ℚ) ^ (q * M) ≤
          ((wordsOfLen (q * M)).map fun S =>
            if ∃ r ∈ wordsOfLen M, ∀ j : Fin q,
                Good (bm88WordXor r (sliceWord S j.1 M)) = true
            then (1 : ℚ) else 0).sum / (2 : ℚ) ^ (q * M) := by
        refine div_le_div_of_nonneg_right (list_sum_map_le_rat _ _ _ fun S _ => ?_) (by positivity)
        by_cases hex : ∃ Y ∈ wordsOfLen (G'.msgLen x.length), R (pairWord (pairWord x S) Y) = true
        · rcases hex with ⟨Y, hY, hRY⟩
          have hYl : Y.length = G'.msgLen x.length := (mem_wordsOfLen_iff _ Y).mp hY
          have hex_r : ∃ r ∈ wordsOfLen M,
              ∀ j : Fin q, Good (bm88WordXor r (sliceWord S j.1 M)) = true := by
            refine ⟨Y.take M, ?_, fun j => ?_⟩
            · rw [mem_wordsOfLen_iff, List.length_take, hYl]; omega
            · rw [hR_pair] at hRY
              refine decide_eq_true ⟨sliceWord (Y.drop M) j.1 W, ?_, hRY j⟩
              rw [mem_wordsOfLen_iff, sliceWord, List.length_take, List.length_drop,
                List.length_drop, hYl]
              have hj : (j.1 + 1) * W ≤ q * W := Nat.mul_le_mul_right W j.2
              rw [Nat.succ_mul] at hj
              omega
          simp only [hex_r, ↓reduceIte]
          split_ifs <;> norm_num
        · simp only [hex, ↓reduceIte]
          split_ifs <;> norm_num
      have hub := bm88_xor_shift_soundness_ub M q Good hdens
      have hfinal : (2 : ℚ) ^ M * ((1 : ℚ) / 4) ^ q ≤ (1 : ℚ) / 3 := by
        have h4 : ((1 : ℚ) / 4) ^ q = ((1 : ℚ) / 2) ^ M * ((1 : ℚ) / 2) ^ (M + 4) := by
          dsimp only [q]
          rw [show (1 : ℚ) / 4 = ((1 : ℚ) / 2) ^ 2 by norm_num, ← pow_mul,
            show 2 * (M + 2) = M + (M + 4) by omega, pow_add]
        rw [h4, ← mul_assoc, one_div, one_div, inv_pow, inv_pow,
          mul_inv_cancel₀ (by positivity), one_mul]
        calc ((2 : ℚ) ^ (M + 4))⁻¹ ≤ ((2 : ℚ) ^ 4)⁻¹ := by
              rw [inv_le_inv₀ (by positivity) (by positivity)]
              exact pow_le_pow_right₀ (by norm_num) (by omega)
          _ ≤ 3⁻¹ := by norm_num
      exact le_trans (le_trans hle_good hub) hfinal
  · rintro ⟨G, hG⟩
    exact ⟨G, fun x => ⟨fun hx => by rw [(hG x).1 hx]; norm_num, (hG x).2⟩⟩

/-- **Perfect-Completeness `AM₁ ⊆ Π₂ᵖ` Inclusion (`bm88_am1_subset_pi2`):**
Every `InAM1 L` language sits directly inside clocked `BinaryMachine` `InBM_PiP 2 L`, since
`gameVal x = 1` iff every `r ∈ {0,1}^m` has an accepting witness `y ∈ {0,1}^wLen`, whereas
`gameVal x ≤ 1/3 < 1` forces some `r ∈ {0,1}^m` with no accepting witness. -/
theorem bm88_am1_subset_pi2 {L : Word → Bool} (hAM1 : InAM1 L) : InBM_PiP 2 L := by
  obtain ⟨G, hG⟩ := hAM1
  let xFn : Word → Word := fun z => fstWord (fstWord z)
  have hxFn : CorePolyTimeFn xFn := core_fst_of core_fst
  let mFn : Word → Word := fun z =>
    List.replicate (G.coinC * ((xFn z).length + 1) ^ G.coinD) true
  have hmFn : CorePolyTimeFn mFn := core_polyUnary G.coinC G.coinD hxFn
  let wFn : Word → Word := fun z =>
    List.replicate (G.msgC * ((xFn z).length + 1) ^ G.msgD) true
  have hwFn : CorePolyTimeFn wFn := core_polyUnary G.msgC G.msgD hxFn
  let R : Word → Bool := fun z =>
    !(decide ((sndWord (fstWord z)).length = (mFn z).length)) ||
      (decide ((sndWord z).length = (wFn z).length) && G.acceptsRaw z)
  have hR : CorePolyTimeFn (fun z => [R z]) :=
    (core_orBool (core_notBool (core_lenEq (core_snd_of core_fst) hmFn))
      (core_andBool (core_lenEq core_snd hwFn) G.core_acceptsRaw)).of_eq fun _ => rfl
  let degs : Fin 2 → Nat := fun i =>
    if i.1 = 0 then G.coinC + G.coinD else G.msgC + G.msgD
  refine ⟨degs, R, (inBM_P_iff_corePolyTimeFn R).mpr hR, fun x => ?_⟩
  show L x = true ↔
    ∀ r : Word, r.length ≤ (x.length + 2) ^ (degs 0) →
      ∃ y : Word, y.length ≤ ((pairWord x r).length + 2) ^ (degs 1) ∧
        R (pairWord (pairWord x r) y) = true
  have hR_pair : ∀ r y : Word,
      R (pairWord (pairWord x r) y) =
        (!(decide (r.length = G.coinLen x.length)) ||
          (decide (y.length = G.msgLen x.length) && G.acceptsRaw (pairWord (pairWord x r) y))) :=
    fun r y => Bool.eq_iff_iff.mpr (by
      simp only [R, xFn, mFn, wFn, fstWord_pairWord, sndWord_pairWord, List.length_replicate,
        AMGame.coinLen, AMGame.msgLen]; rfl)
  have hm_bd : G.coinLen x.length ≤ (x.length + 2) ^ (degs 0) :=
    coeff_poly_le_pow_plus_two G.coinC G.coinD x.length
  have hw_bd : ∀ r : Word, G.msgLen x.length ≤ ((pairWord x r).length + 2) ^ (degs 1) := fun r => by
    have hxle : x.length ≤ (pairWord x r).length := by rw [pairWord_length]; omega
    exact le_trans (coeff_poly_le_pow_plus_two G.msgC G.msgD x.length)
      (Nat.pow_le_pow_left (by omega) _)
  constructor
  · intro hx r _
    by_cases hrl : r.length = G.coinLen x.length
    · have hv1 : G.gameVal x = 1 := (hG x).1 hx
      dsimp only [AMGame.gameVal] at hv1
      rw [evalGameVal_arthur_two] at hv1
      have hr_mem : r ∈ wordsOfLen (G.coinLen x.length) := (mem_wordsOfLen_iff _ r).mpr hrl
      have hex : ∃ y ∈ wordsOfLen (G.msgLen x.length),
          G.acceptsRaw (pairWord (pairWord x r) y) = true := by
        by_contra hno
        have hlt :
            ((wordsOfLen (G.coinLen x.length)).map fun r' =>
              if ∃ y ∈ wordsOfLen (G.msgLen x.length),
                  G.acceptsRaw (pairWord (pairWord x r') y) = true
              then (1 : ℚ) else 0).sum < (2 : ℚ) ^ G.coinLen x.length := by
          have h1 : ∀ (xs : List Word) (f : Word → ℚ),
              (∀ a ∈ xs, f a ≤ 1) → (∃ a ∈ xs, f a = 0) → (xs.map f).sum < (xs.length : ℚ) := by
            intro xs f hle hex0
            induction xs with
            | nil => rcases hex0 with ⟨_, h, _⟩; cases h
            | cons a as ih =>
                simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
                rcases hex0 with ⟨u, hu, hu0⟩
                rcases List.mem_cons.mp hu with rfl | hmem
                · have has : (as.map f).sum ≤ (as.length : ℚ) := by
                    calc (as.map f).sum ≤ (as.map fun _ => (1 : ℚ)).sum :=
                          list_sum_map_le_rat _ _ _ fun b hb => hle b (List.mem_cons_of_mem _ hb)
                      _ = (as.length : ℚ) := by rw [list_sum_map_const_rat, mul_one]
                  linarith
                · have ha := hle a List.mem_cons_self
                  have ih' := ih (fun b hb => hle b (List.mem_cons_of_mem _ hb)) ⟨u, hmem, hu0⟩
                  linarith
          have hlt' := h1 (wordsOfLen (G.coinLen x.length))
            (fun r' => if ∃ y ∈ wordsOfLen (G.msgLen x.length),
                G.acceptsRaw (pairWord (pairWord x r') y) = true then (1 : ℚ) else 0)
            (fun r' _ => by split_ifs <;> norm_num)
            ⟨r, hr_mem, by simp [hno]⟩
          rw [wordsOfLen_length, Nat.cast_pow, Nat.cast_ofNat] at hlt'
          exact hlt'
        have hden : (0 : ℚ) < (2 : ℚ) ^ G.coinLen x.length := by positivity
        rw [div_eq_iff (ne_of_gt hden), one_mul] at hv1
        linarith
      rcases hex with ⟨y, hy, hacc⟩
      have hyl : y.length = G.msgLen x.length := (mem_wordsOfLen_iff _ y).mp hy
      refine ⟨y, hyl ▸ hw_bd r, ?_⟩
      rw [hR_pair]; simp [hrl, hyl, hacc]
    · exact ⟨[], Nat.zero_le _, by rw [hR_pair]; simp [hrl]⟩
  · intro hall
    by_contra hne
    have hLx : L x = false := Bool.eq_false_iff.mpr hne
    have hle13 : G.gameVal x ≤ (1 : ℚ) / 3 := (hG x).2 hLx
    have hv1 : G.gameVal x = 1 := by
      dsimp only [AMGame.gameVal]
      rw [evalGameVal_arthur_two]
      have hmap :
          ((wordsOfLen (G.coinLen x.length)).map fun r =>
            if ∃ y ∈ wordsOfLen (G.msgLen x.length),
                G.acceptsRaw (pairWord (pairWord x r) y) = true
            then (1 : ℚ) else 0) =
          ((wordsOfLen (G.coinLen x.length)).map fun _ => (1 : ℚ)) := by
        refine List.map_congr_left fun r hr => ?_
        have hrl : r.length = G.coinLen x.length := (mem_wordsOfLen_iff _ r).mp hr
        obtain ⟨y, _, hRy⟩ := hall r (hrl ▸ hm_bd)
        rw [hR_pair, hrl] at hRy
        simp only [decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
          decide_eq_true_eq] at hRy
        have hex : ∃ y ∈ wordsOfLen (G.msgLen x.length),
            G.acceptsRaw (pairWord (pairWord x r) y) = true :=
          ⟨y, (mem_wordsOfLen_iff _ y).mpr hRy.1, hRy.2⟩
        simp [hex]
      rw [hmap, list_sum_map_const_rat, wordsOfLen_length, Nat.cast_pow, Nat.cast_ofNat, mul_one]
      exact div_self (by positivity)
    linarith

/-- **Flagship Theorem 3b (`bm88_am_subset_pi2`, `AM ⊆ Π₂ᵖ`):**
Every `InAM` language lies in clocked `BinaryMachine` `InBM_PiP 2` (combining `AM = AM₁` with
`AM₁ ⊆ Π₂ᵖ`). -/
theorem bm88_am_subset_pi2 {L : Word → Bool} (hAM : InAM L) : InBM_PiP 2 L :=
  bm88_am1_subset_pi2 ((bm88_am_perfect_completeness L).mp hAM)

/-- **Babai–Moran Hierarchy Chain (`P ⊆ BPP ⊆ MA ⊆ AM = AM₁ ⊆ Π₂ᵖ` and `NP ⊆ MA ⊆ AM`):** -/
theorem bm88_hierarchy_chain (L : Word → Bool) :
    (InBM_P L → InBPP L) ∧
    (InBM_P L → InNP L) ∧
    (InBPP L → InMA L) ∧
    (InNP L → InMA L) ∧
    (InMA L → InAM L) ∧
    (InAM L ↔ InAM1 L) ∧
    (InAM L → InBM_PiP 2 L) :=
  ⟨bm88_p_subset_bpp, bm88_p_subset_np, bm88_bpp_subset_ma, bm88_np_subset_ma,
   bm88_ma_subset_am, bm88_am_perfect_completeness L, bm88_am_subset_pi2⟩

end PNP.BM88
