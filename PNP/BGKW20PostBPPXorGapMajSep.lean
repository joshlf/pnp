/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import PNP.BGKW20NoisyQueryCore

/-!
# Post-Selected `Xor ◦ GapMaj^n` Separation and Expected-Cost Composition Contrast

This module formalizes Section 1.1 and Section 2 of Ben-David, Göös, Kothari, and Watson
(*"When Is Amplification Necessary for Composition in Randomized Query Complexity?"*,
*APPROX/RANDOM 2020*, LIPIcs Vol. 176, pp. 28:1–28:16,
`https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2020.28`):

1. **Question-A Counterexample (`Which ◦ GapOr^2`, Section 1):**
   - Defines `whichGapOr m := whichFn.compose (gapOr m)`, proving `BPP_{1/3}(whichGapOr m) ≤ 2`,
     `0`-error expected query complexity `≤ 5` (`HasPromiseExpRandDT`), a Markov depth-truncation
     composition upper bound `BPP_{1/3}(f ◦ (whichGapOr m)^n) ≤ 30 · BPP_{1/6}(f)`, and
     `BPP_{1/n}(whichGapOr m) = Ω(log n)`.
2. **`Fact 5` (`PostBPP` Conjunction Extraction) & `[BGKW20-E1]` Sign Correction (Section 2):**
   - Proves `fact5_conjunction_extraction`: any `PostBPP_ε` tree of depth `d` yields a width-`≤ d`
     conjunction `c` with `c(D_z) > 0` and `ε * c(D_z) - (1 - ε) * c(D_{!z}) ≥ 0`, preserving the
     exact `-` identity `2 * (ε * E_A - (1 - ε) * E_B)` (`[BGKW20-E1]`) and refuting the printed `+`
     variant (`fact5_e1_plus_typo_refuted`).
3. **`Fact 6` (`GapMaj` Conjunction Ratio) & `PostBPP_{1/n}(GapMaj)` Bound (Section 3):**
   - Proves the exact subcube Hamming-weight counting bijection `subcubeHammingCard` and `Fact 6`
     (`C(G_z) ≤ 3^w · C(G_{1 - z})` for `3 ∣ m`, `w ≤ m / 7`), yielding
     `PostBPP_{1/n}(GapMaj_m) = Ω(log n)`.
4. **Piecewise-`ℚ` Decay `[BGKW20-E2]` / `[P2-BGKW20-E2-UPPER]` & `Xor_n` Fourier Parity (Section 4):**
   - Proves the piecewise-`ℚ` inequality `(1 - 1 / u) ^ ((n + 1) / 2) ≤ 1 / 4` (`2 ≤ n`, `1 ≤ u`,
     `u ^ 4 ≤ n`) with zero real exponentials (`bgkw20_e2_piecewise_rat_decay`), proves negative controls
     for `(1 + 1 / u) ^ (-((n + 1) / 2)) ≤ 1 / 4` at `n ∈ {2, 3, 4}` (`[P2-BGKW20-E2-UPPER]`),
     and proves the exact Fourier character expectation identity `C(D_1) = C(D) * (1 - ∏ a_i)`.
5. **`Theorem 3` (`PostBPP(Xor ◦ GapMaj^n) > (1/14) n log_2 n`) (Section 5):**
   - Proves `theorem3_postBPP_xor_gapMaj_gt_logb`, its `Nat.log 2 n` form, and the `Observation 1`
     consequence `PostBPP*_{1/3}(Xor_n) > (1/14) n log_2 n`.
-/

set_option autoImplicit false

namespace PNP.BGKW20PostBPPXorGapMajSep

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore (QueryDT dtDepth Subcube)
open PNP.RandomizedQueryAndCommCore (FinDist RandDT HasRandRelDTDepth)
open PNP.BGKW20NoisyQueryCore

/-! ## Section 1: `Which ◦ GapOr^2` Question-A Counterexample & Expected Cost -/

/-- The Question-A counterexample `Which ◦ GapOr^2` on `2 * m` input bits. -/
def whichGapOr (m : Nat) : PromiseBool (2 * m) :=
  whichFn.compose (gapOr m)

/-- Uniform finite distribution over `Fin m` (`m > 0`). -/
noncomputable def uniformFinDist (m : Nat) (hm : 0 < m) : FinDist (Fin m) where
  entries := (List.finRange m).map fun i => ((m : ℝ)⁻¹, i)
  nonneg := fun e he => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  sum_one := by
    rw [List.map_map]
    have hsum : ((List.finRange m).map (Prod.fst ∘ fun i : Fin m => ((m : ℝ)⁻¹, i))).sum =
        (List.finRange m).length * (m : ℝ)⁻¹ := by
      clear * -
      induction List.finRange m with
      | nil => simp
      | cons _ xs ih =>
          simp only [List.map_cons, Function.comp_apply, List.sum_cons, List.length_cons, ih]
          push_cast; ring
    rw [hsum, List.length_finRange]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm))

private theorem uniformFinDist_expect {m : Nat} (hm : 0 < m) (g : Fin m → ℝ) :
    (uniformFinDist m hm).expect g = (m : ℝ)⁻¹ * ((List.finRange m).map g).sum := by
  dsimp only [FinDist.expect, uniformFinDist]
  rw [List.map_map]
  have hfl : ∀ l : List (Fin m),
      (l.map ((fun e : ℝ × Fin m => e.1 * g e.2) ∘ fun i : Fin m => ((m : ℝ)⁻¹, i))).sum =
        (m : ℝ)⁻¹ * (l.map g).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
        simp only [List.map_cons, Function.comp_apply, List.sum_cons, ih]
        ring
  exact hfl (List.finRange m)

private theorem whichGapOr_dom_cases {m : Nat} {x : Assignment (2 * m)}
    (hx : (whichGapOr m).dom x) :
    (0 < m ∧ 2 ∣ m) ∧
    (((gapOr m).val (blockSlice x 0) = true ∧ (gapOr m).val (blockSlice x 1) = false ∧
        hammingWt (blockSlice x 0) = m / 2 ∧ hammingWt (blockSlice x 1) = 0 ∧
        (whichGapOr m).val x = false) ∨
     ((gapOr m).val (blockSlice x 0) = false ∧ (gapOr m).val (blockSlice x 1) = true ∧
        hammingWt (blockSlice x 0) = 0 ∧ hammingWt (blockSlice x 1) = m / 2 ∧
        (whichGapOr m).val x = true)) := by
  obtain ⟨hxg, hxf⟩ := hx
  have h0 := hxg 0
  have h1 := hxg 1
  obtain ⟨hw0f, hw0t⟩ := gapOr_val_iff h0
  obtain ⟨hw1f, hw1t⟩ := gapOr_val_iff h1
  obtain ⟨hm, hdiv, _⟩ := h0
  obtain ⟨hvf, hvt⟩ := whichFn_val_iff hxf
  dsimp only [whichGapOr, PromiseBool.compose]
  refine ⟨⟨hm, hdiv⟩, ?_⟩
  cases hb0 : (gapOr m).val (blockSlice x 0) with
  | true =>
      left
      have hwhich : whichFn.val (fun i => (gapOr m).val (blockSlice x i)) = false := by
        cases hw : whichFn.val (fun i => (gapOr m).val (blockSlice x i)) with
        | false => rfl
        | true =>
            have hpair := hvt.mp hw
            rw [hb0] at hpair
            cases hpair.1
      have hpair := hvf.mp hwhich
      refine ⟨rfl, hpair.2, hw0t.mp hb0, hw1f.mp hpair.2, hwhich⟩
  | false =>
      right
      have hwhich : whichFn.val (fun i => (gapOr m).val (blockSlice x i)) = true := by
        cases hw : whichFn.val (fun i => (gapOr m).val (blockSlice x i)) with
        | true => rfl
        | false =>
            have hpair := hvf.mp hw
            rw [hb0] at hpair
            cases hpair.1
      have hpair := hvt.mp hwhich
      refine ⟨rfl, hpair.2, hw0f.mp hb0, hw1t.mp hpair.2, hwhich⟩

private theorem list_map_if_bool_eq_filter_len {α : Type} (l : List α) (P : α → Bool) :
    (l.map fun a => if P a = true then (1 : ℝ) else 0).sum =
      ((l.filter P).length : ℝ) := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
      cases P a <;> simp [add_comm]

private theorem finRange_filter_eq_hammingWt {m : Nat} (y : Assignment m) :
    ((List.finRange m).filter fun i => y i).length = hammingWt y := by
  have hndf : ((List.finRange m).filter fun i => y i).Nodup := (List.nodup_finRange m).filter _
  have hto : ((List.finRange m).filter fun i => y i).toFinset =
      Finset.univ.filter fun i : Fin m => y i = true := by
    ext i; simp
  dsimp only [hammingWt]
  rw [← hto, List.toFinset_card_of_nodup hndf]

private theorem finRange_not_filter_add {m : Nat} (P : Fin m → Bool) :
    ((List.finRange m).filter fun j => !P j).length +
      ((List.finRange m).filter P).length = m := by
  have hgen : ∀ l : List (Fin m),
      (l.filter fun j => !P j).length + (l.filter P).length = l.length := fun l => by
    induction l with
    | nil => simp
    | cons a as ih =>
        simp only [List.filter_cons, List.length_cons]
        cases P a <;> simp <;> omega
  simpa [List.length_finRange] using hgen (List.finRange m)

/-- Two-query `BPP_{1/3}` upper bound for `whichGapOr m`: querying two independent random bits
in block `0` achieves error `≤ 1/4 ≤ 1/3` (`BPP_{1/3}(Which ◦ GapOr^2) ≤ 2`). -/
theorem bpp_whichGapOr_le_two {m : Nat} (hm : 0 < m) (hdiv : 2 ∣ m) :
    HasPromiseRandDTDepth (whichGapOr m) (1 / 3) 2 := by
  refine (hasPromiseRandDTDepth_iff (whichGapOr m) (1 / 3) 2 (by norm_num)).mpr ?_
  let mkTree : Fin m × Fin m → QueryDT (2 * m) Bool := fun p =>
    .branch (blockIdx 0 p.1) fun b₁ =>
      if b₁ then .leaf false else .branch (blockIdx 0 p.2) fun b₂ => .leaf (!b₂)
  let T : RandDT (2 * m) Bool := ((uniformFinDist m hm).prod (uniformFinDist m hm)).map mkTree
  refine ⟨T, ?_, fun x hx => ?_⟩
  · refine RandDT.depth_le_of_all T 2 fun e he => ?_
    obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp he
    dsimp only [mkTree, dtDepth]
    refine Nat.succ_le_succ (max_le ?_ ?_)
    · simp only [Bool.false_eq_true, ↓reduceIte, dtDepth]; norm_num
    · simp only [↓reduceIte, dtDepth]; norm_num
  · have hcases := whichGapOr_dom_cases hx
    have hrew : T.eventProb (fun b => b != (whichGapOr m).val x) x =
        (uniformFinDist m hm).expect fun i =>
          (uniformFinDist m hm).expect fun j =>
            if (mkTree (i, j)).eval x != (whichGapOr m).val x then (1 : ℝ) else 0 := by
      dsimp only [RandDT.eventProb, FinDist.prob, T]
      rw [FinDist.expect_map, FinDist.expect_prod]
    rw [hrew]
    obtain ⟨⟨_, _⟩, hL | hR⟩ := hcases
    · obtain ⟨_, _, hwt0, _, hval⟩ := hL
      have hinner : ∀ i : Fin m, (uniformFinDist m hm).expect (fun j =>
          if (mkTree (i, j)).eval x != (whichGapOr m).val x then (1 : ℝ) else 0) =
          if blockSlice x 0 i then 0 else
            ((m : ℝ) - (hammingWt (blockSlice x 0) : ℝ)) / (m : ℝ) := by
        intro i
        by_cases hbi : x (blockIdx 0 i) = true
        · have hrew0 : (uniformFinDist m hm).expect (fun j =>
              if (mkTree (i, j)).eval x != (whichGapOr m).val x then (1 : ℝ) else 0) =
              (uniformFinDist m hm).expect fun _ => (0 : ℝ) :=
            (uniformFinDist m hm).expect_congr fun _ _ => by
              dsimp only [mkTree]
              simp [PNP.QueryTFNP.QueryDT.eval, hbi, hval]
          rw [hrew0, (uniformFinDist m hm).expect_const 0]
          have hbs : blockSlice x 0 i = true := hbi
          simp [hbs]
        · have hbf : x (blockIdx 0 i) = false := Bool.eq_false_iff.mpr hbi
          have hrewj : (uniformFinDist m hm).expect (fun j =>
              if (mkTree (i, j)).eval x != (whichGapOr m).val x then (1 : ℝ) else 0) =
              (uniformFinDist m hm).expect fun j =>
                if !(blockSlice x 0 j) then (1 : ℝ) else 0 :=
            (uniformFinDist m hm).expect_congr fun e _ => by
              dsimp only [mkTree, PNP.QueryTFNP.QueryDT.eval, blockSlice]
              simp only [hbf, Bool.false_eq_true, ↓reduceIte, PNP.QueryTFNP.QueryDT.eval, hval]
              by_cases hxj : x (blockIdx 0 e.2) = true <;> simp [hxj]
          have hpart := finRange_not_filter_add (blockSlice x 0)
          rw [finRange_filter_eq_hammingWt (blockSlice x 0)] at hpart
          have hcast : (((List.finRange m).filter fun j => !(blockSlice x 0 j)).length : ℝ) =
              (m : ℝ) - (hammingWt (blockSlice x 0) : ℝ) := by
            have hle : hammingWt (blockSlice x 0) ≤ m := hammingWt_le _
            rw [Nat.eq_sub_of_add_eq hpart, Nat.cast_sub hle]
          rw [hrewj, uniformFinDist_expect, list_map_if_bool_eq_filter_len, hcast, div_eq_mul_inv,
            mul_comm]
          have hbs : blockSlice x 0 i = false := hbf
          simp [hbs]
      have houter : (uniformFinDist m hm).expect (fun i =>
          (uniformFinDist m hm).expect fun j =>
            if (mkTree (i, j)).eval x != (whichGapOr m).val x then (1 : ℝ) else 0) =
          (((m : ℝ) - (hammingWt (blockSlice x 0) : ℝ)) / (m : ℝ)) ^ 2 := by
        have hcon : ((uniformFinDist m hm).expect fun i =>
            (uniformFinDist m hm).expect fun j =>
              if (mkTree (i, j)).eval x != (whichGapOr m).val x then (1 : ℝ) else 0) =
            (uniformFinDist m hm).expect fun i =>
              if blockSlice x 0 i then 0 else
                ((m : ℝ) - (hammingWt (blockSlice x 0) : ℝ)) / (m : ℝ) :=
          (uniformFinDist m hm).expect_congr fun e _ => hinner e.2
        rw [hcon, uniformFinDist_expect]
        have hconst : ((List.finRange m).map fun i =>
            if blockSlice x 0 i then 0 else
              ((m : ℝ) - (hammingWt (blockSlice x 0) : ℝ)) / (m : ℝ)).sum =
            (((List.finRange m).filter fun i => !(blockSlice x 0 i)).length : ℝ) *
              (((m : ℝ) - (hammingWt (blockSlice x 0) : ℝ)) / (m : ℝ)) := by
          have hfl : ∀ l : List (Fin m),
              (l.map fun i => if blockSlice x 0 i then (0 : ℝ) else
                ((m : ℝ) - (hammingWt (blockSlice x 0) : ℝ)) / (m : ℝ)).sum =
              ((l.filter fun i => !(blockSlice x 0 i)).length : ℝ) *
                (((m : ℝ) - (hammingWt (blockSlice x 0) : ℝ)) / (m : ℝ)) := by
            intro l
            induction l with
            | nil => simp
            | cons a as ih =>
                simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
                cases blockSlice x 0 a <;> (simp; try ring)
          exact hfl (List.finRange m)
        rw [hconst]
        have hpart := finRange_not_filter_add (blockSlice x 0)
        rw [finRange_filter_eq_hammingWt (blockSlice x 0)] at hpart
        have hcast : (((List.finRange m).filter fun j => !(blockSlice x 0 j)).length : ℝ) =
            (m : ℝ) - (hammingWt (blockSlice x 0) : ℝ) := by
          have hle : hammingWt (blockSlice x 0) ≤ m := hammingWt_le _
          rw [Nat.eq_sub_of_add_eq hpart, Nat.cast_sub hle]
        rw [hcast]
        ring
      rw [houter, hwt0]
      obtain ⟨r, rfl⟩ := hdiv
      have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      have hdiv2 : (2 * r) / 2 = r := by omega
      rw [hdiv2]
      push_cast
      have hratio : ((2 * (r : ℝ) - (r : ℝ)) / (2 * (r : ℝ))) = 1 / 2 := by
        have hr0 : (r : ℝ) ≠ 0 := ne_of_gt hrpos
        field_simp; ring
      rw [hratio]
      norm_num
    · obtain ⟨_, _, hwt0, _, hval⟩ := hR
      have hall0 : ∀ i : Fin m, blockSlice x 0 i = false := by
        intro i
        by_contra hnt
        have hti : blockSlice x 0 i = true := Bool.eq_true_of_not_eq_false hnt
        have hmem : i ∈ Finset.univ.filter fun j : Fin m => blockSlice x 0 j = true :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hti⟩
        have hpos : 0 < hammingWt (blockSlice x 0) := Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      have hzero : (uniformFinDist m hm).expect (fun i =>
          (uniformFinDist m hm).expect fun j =>
            if (mkTree (i, j)).eval x != (whichGapOr m).val x then (1 : ℝ) else 0) = 0 := by
        refine Eq.trans ((uniformFinDist m hm).expect_congr fun ei _ => ?_)
          ((uniformFinDist m hm).expect_const 0)
        refine Eq.trans ((uniformFinDist m hm).expect_congr fun ej _ => ?_)
          ((uniformFinDist m hm).expect_const 0)
        dsimp only [mkTree]
        have hi0 : x (blockIdx 0 ei.2) = false := hall0 ei.2
        have hj0 : x (blockIdx 0 ej.2) = false := hall0 ej.2
        simp [PNP.QueryTFNP.QueryDT.eval, hi0, hj0, hval]
      rw [hzero]
      norm_num

private def scanBlock0Aux (m : Nat) : Nat → QueryDT (2 * m) Bool
  | 0 => .leaf true
  | k + 1 =>
      if hk : k < m then
        .branch (blockIdx 0 ⟨k, hk⟩) fun b => if b then .leaf false else scanBlock0Aux m k
      else
        scanBlock0Aux m k

private theorem scanBlock0Aux_path_le (m : Nat) :
    ∀ k x, dtPathCost (scanBlock0Aux m k) x ≤ k
  | 0, _ => Nat.le_refl 0
  | k + 1, x => by
      dsimp only [scanBlock0Aux]
      split_ifs with hk
      · dsimp only [dtPathCost]
        by_cases hxb : x (blockIdx 0 ⟨k, hk⟩) = true
        · simp [hxb, dtPathCost]
        · have hxf : x (blockIdx 0 ⟨k, hk⟩) = false := Bool.eq_false_iff.mpr hxb
          simp only [hxf, Bool.false_eq_true, ↓reduceIte]
          have ih := scanBlock0Aux_path_le m k x
          omega
      · exact Nat.le_trans (scanBlock0Aux_path_le m k x) (Nat.le_succ k)

private theorem scanBlock0Aux_eval_false (m : Nat) :
    ∀ k x, (scanBlock0Aux m k).eval x = false ↔
      ∃ j : Nat, ∃ _ : j < k, ∃ hjm : j < m, x (blockIdx 0 ⟨j, hjm⟩) = true
  | 0, _ => by simp [scanBlock0Aux, PNP.QueryTFNP.QueryDT.eval]
  | k + 1, x => by
      dsimp only [scanBlock0Aux]
      split_ifs with hk
      · dsimp only [PNP.QueryTFNP.QueryDT.eval]
        cases hxk : x (blockIdx 0 ⟨k, hk⟩) with
        | true =>
            simp only [↓reduceIte, PNP.QueryTFNP.QueryDT.eval, true_iff]
            exact ⟨k, Nat.lt_succ_self k, hk, hxk⟩
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [scanBlock0Aux_eval_false m k x]
            constructor
            · rintro ⟨j, hjk, hjm, hxj⟩
              exact ⟨j, Nat.lt_succ_of_lt hjk, hjm, hxj⟩
            · rintro ⟨j, hjk, hjm, hxj⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | rfl
              · exact ⟨j, hlt, hjm, hxj⟩
              · rw [hxk] at hxj; cases hxj
      · rw [scanBlock0Aux_eval_false m k x]
        constructor
        · rintro ⟨j, hjk, hjm, hxj⟩
          exact ⟨j, Nat.lt_succ_of_lt hjk, hjm, hxj⟩
        · rintro ⟨j, hjk, hjm, hxj⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | rfl
          · exact ⟨j, hlt, hjm, hxj⟩
          · exact absurd hjm hk

private def probeWhichTree {m : Nat} : List (Fin m) → QueryDT (2 * m) Bool
  | [] => scanBlock0Aux m m
  | j :: js =>
      .branch (blockIdx 0 j) fun b₀ =>
        if b₀ then .leaf false
        else .branch (blockIdx 1 j) fun b₁ => if b₁ then .leaf true else probeWhichTree js

private theorem probeWhichTree_eval_dom {m : Nat} {x : Assignment (2 * m)}
    (hx : (whichGapOr m).dom x) :
    ∀ ls : List (Fin m), (probeWhichTree ls).eval x = (whichGapOr m).val x
  | [] => by
      dsimp only [probeWhichTree]
      obtain ⟨⟨hm, _⟩, hL | hR⟩ := whichGapOr_dom_cases hx
      · obtain ⟨_, _, hwt0, _, hval⟩ := hL
        have hpos : 0 < hammingWt (blockSlice x 0) := by omega
        obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
        have hxj : x (blockIdx 0 j) = true := (Finset.mem_filter.mp hj).2
        have hres : (scanBlock0Aux m m).eval x = false :=
          (scanBlock0Aux_eval_false m m x).mpr ⟨j.val, j.isLt, j.isLt, by simpa using hxj⟩
        rw [hres, hval]
      · obtain ⟨_, _, hwt0, _, hval⟩ := hR
        cases hres : (scanBlock0Aux m m).eval x with
        | true => rw [hval]
        | false =>
            obtain ⟨j, _, hjm, hxj⟩ := (scanBlock0Aux_eval_false m m x).mp hres
            have hmem : (⟨j, hjm⟩ : Fin m) ∈
                Finset.univ.filter fun u : Fin m => blockSlice x 0 u = true :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩
            have hpos : 0 < hammingWt (blockSlice x 0) :=
              Finset.card_pos.mpr ⟨⟨j, hjm⟩, hmem⟩
            omega
  | j :: js => by
      dsimp only [probeWhichTree, PNP.QueryTFNP.QueryDT.eval]
      obtain ⟨⟨hm, _⟩, hL | hR⟩ := whichGapOr_dom_cases hx
      · obtain ⟨_, _, _, hwt1, hval⟩ := hL
        cases h0 : x (blockIdx 0 j) with
        | true => simp [PNP.QueryTFNP.QueryDT.eval, hval]
        | false =>
            have h1 : x (blockIdx 1 j) = false := by
              by_contra hnt
              have ht1 : x (blockIdx 1 j) = true := Bool.eq_true_of_not_eq_false hnt
              have hmem : j ∈ Finset.univ.filter fun u : Fin m => blockSlice x 1 u = true :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1⟩
              have hpos : 0 < hammingWt (blockSlice x 1) := Finset.card_pos.mpr ⟨j, hmem⟩
              omega
            simp only [Bool.false_eq_true, ↓reduceIte, PNP.QueryTFNP.QueryDT.eval, h1]
            exact probeWhichTree_eval_dom hx js
      · obtain ⟨_, _, hwt0, _, hval⟩ := hR
        have h0 : x (blockIdx 0 j) = false := by
          by_contra hnt
          have ht0 : x (blockIdx 0 j) = true := Bool.eq_true_of_not_eq_false hnt
          have hmem : j ∈ Finset.univ.filter fun u : Fin m => blockSlice x 0 u = true :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0⟩
          have hpos : 0 < hammingWt (blockSlice x 0) := Finset.card_pos.mpr ⟨j, hmem⟩
          omega
        simp only [h0, Bool.false_eq_true, ↓reduceIte]
        cases h1 : x (blockIdx 1 j) with
        | true => simp [PNP.QueryTFNP.QueryDT.eval, h1, hval]
        | false =>
            simp only [PNP.QueryTFNP.QueryDT.eval, h1, Bool.false_eq_true, ↓reduceIte]
            exact probeWhichTree_eval_dom hx js

private theorem iidList_exp_probeWhichTree {m : Nat} (hm : 0 < m)
    {x : Assignment (2 * m)} (hx : (whichGapOr m).dom x) :
    ∀ k : Nat,
      (FinDist.iidList k (uniformFinDist m hm)).expect (fun ls => (dtPathCost (probeWhichTree ls) x : ℝ)) ≤
        4 + ((m : ℝ) - 4) * (1 / 2 : ℝ) ^ k
  | 0 => by
      simp only [FinDist.iidList, FinDist.expect_pure, probeWhichTree, pow_zero, mul_one]
      have hle : (dtPathCost (scanBlock0Aux m m) x : ℝ) ≤ (m : ℝ) :=
        Nat.cast_le.mpr (scanBlock0Aux_path_le m m x)
      linarith
  | k + 1 => by
      dsimp only [FinDist.iidList]
      rw [FinDist.expect_map, FinDist.expect_prod]
      have ih := iidList_exp_probeWhichTree hm hx k
      have hcases := whichGapOr_dom_cases hx
      have hstep : ∀ j : Fin m,
          (FinDist.iidList k (uniformFinDist m hm)).expect
            (fun ls => (dtPathCost (probeWhichTree (j :: ls)) x : ℝ)) ≤
            2 + (if blockSlice x 0 j || blockSlice x 1 j then 0
              else 4 + ((m : ℝ) - 4) * (1 / 2 : ℝ) ^ k) := by
        intro j
        dsimp only [probeWhichTree, dtPathCost, blockSlice]
        by_cases h0 : x (blockIdx 0 j) = true
        · simp only [h0, ↓reduceIte, dtPathCost, Nat.add_zero, Nat.cast_one, FinDist.expect_const,
            Bool.true_or]
          linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k,
            (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
        · have h0f : x (blockIdx 0 j) = false := Bool.eq_false_iff.mpr h0
          by_cases h1 : x (blockIdx 1 j) = true
          · simp only [h0f, h1, Bool.false_eq_true, ↓reduceIte, dtPathCost, Nat.add_zero,
              FinDist.expect_const, Bool.or_true]
            norm_num
          · have h1f : x (blockIdx 1 j) = false := Bool.eq_false_iff.mpr h1
            simp only [h0f, h1f, Bool.false_eq_true, ↓reduceIte, dtPathCost, Bool.or_false]
            have hcast : ∀ ls : List (Fin m),
                ((1 + (1 + dtPathCost (probeWhichTree ls) x) : Nat) : ℝ) =
                  2 + (dtPathCost (probeWhichTree ls) x : ℝ) := by
              intro ls; push_cast; ring
            simp_rw [hcast]
            have hadd : (FinDist.iidList k (uniformFinDist m hm)).expect
                (fun ls => 2 + (dtPathCost (probeWhichTree ls) x : ℝ)) =
                2 + (FinDist.iidList k (uniformFinDist m hm)).expect
                  (fun ls => (dtPathCost (probeWhichTree ls) x : ℝ)) := by
              dsimp only [FinDist.expect]
              have hsum1 := (FinDist.iidList k (uniformFinDist m hm)).sum_one
              have haux : ∀ L : List (ℝ × List (Fin m)),
                  (L.map fun e => e.1 * (2 + (dtPathCost (probeWhichTree e.2) x : ℝ))).sum =
                  2 * (L.map Prod.fst).sum +
                    (L.map fun e => e.1 * (dtPathCost (probeWhichTree e.2) x : ℝ)).sum := by
                intro L
                induction L with
                | nil => simp
                | cons e' r' ih' =>
                    simp only [List.map_cons, List.sum_cons, ih']
                    ring
              rw [haux, hsum1, mul_one]
            rw [hadd]
            linarith
      have hmono : ((uniformFinDist m hm).expect fun j =>
          (FinDist.iidList k (uniformFinDist m hm)).expect
            (fun ls => (dtPathCost (probeWhichTree (j :: ls)) x : ℝ))) ≤
          (uniformFinDist m hm).expect fun j =>
            2 + (if blockSlice x 0 j || blockSlice x 1 j then 0
              else 4 + ((m : ℝ) - 4) * (1 / 2 : ℝ) ^ k) :=
        FinDist.expect_le_expect _ fun e _ => hstep e.2
      have hmiss : (uniformFinDist m hm).expect (fun j =>
          2 + (if blockSlice x 0 j || blockSlice x 1 j then 0
            else 4 + ((m : ℝ) - 4) * (1 / 2 : ℝ) ^ k)) =
          2 + (1 / 2 : ℝ) * (4 + ((m : ℝ) - 4) * (1 / 2 : ℝ) ^ k) := by
        rw [uniformFinDist_expect]
        have horwt : ((List.finRange m).filter fun j =>
            blockSlice x 0 j || blockSlice x 1 j).length = m / 2 := by
          obtain ⟨⟨_, hdiv⟩, hL | hR⟩ := hcases
          · obtain ⟨_, _, hwt0, hwt1, _⟩ := hL
            have hall1 : ∀ j : Fin m, blockSlice x 1 j = false := by
              intro j
              by_contra hnt
              have ht1 : blockSlice x 1 j = true := Bool.eq_true_of_not_eq_false hnt
              have hm1 : 0 < hammingWt (blockSlice x 1) :=
                Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ht1⟩⟩
              omega
            have hfeq : (List.finRange m).filter (fun j => blockSlice x 0 j || blockSlice x 1 j) =
                (List.finRange m).filter (fun j => blockSlice x 0 j) :=
              List.filter_congr fun j _ => by simp [hall1 j]
            rw [hfeq, finRange_filter_eq_hammingWt, hwt0]
          · obtain ⟨_, _, hwt0, hwt1, _⟩ := hR
            have hall0 : ∀ j : Fin m, blockSlice x 0 j = false := by
              intro j
              by_contra hnt
              have ht0 : blockSlice x 0 j = true := Bool.eq_true_of_not_eq_false hnt
              have hm0 : 0 < hammingWt (blockSlice x 0) :=
                Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ht0⟩⟩
              omega
            have hfeq : (List.finRange m).filter (fun j => blockSlice x 0 j || blockSlice x 1 j) =
                (List.finRange m).filter (fun j => blockSlice x 1 j) :=
              List.filter_congr fun j _ => by simp [hall0 j]
            rw [hfeq, finRange_filter_eq_hammingWt, hwt1]
        have hfl : ∀ l : List (Fin m),
            (l.map fun j => 2 + (if blockSlice x 0 j || blockSlice x 1 j then 0
              else 4 + ((m : ℝ) - 4) * (1 / 2 : ℝ) ^ k)).sum =
            2 * (l.length : ℝ) +
              ((l.filter fun j => !(blockSlice x 0 j || blockSlice x 1 j)).length : ℝ) *
                (4 + ((m : ℝ) - 4) * (1 / 2 : ℝ) ^ k) := by
          intro l
          induction l with
          | nil => simp
          | cons a as ihl =>
              simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons, ihl]
              cases blockSlice x 0 a || blockSlice x 1 a <;> (simp; try ring)
        rw [hfl (List.finRange m), List.length_finRange]
        have hpart : ((List.finRange m).filter fun j =>
            !(blockSlice x 0 j || blockSlice x 1 j)).length +
            ((List.finRange m).filter fun j =>
              blockSlice x 0 j || blockSlice x 1 j).length = m := by
          have hgen : ∀ (l : List (Fin m)) (P : Fin m → Bool),
              (l.filter fun j => !P j).length + (l.filter P).length = l.length := by
            intro l P
            induction l with
            | nil => simp
            | cons a as ihl =>
                simp only [List.filter_cons, List.length_cons]
                cases P a <;> simp <;> omega
          simpa [List.length_finRange] using
            hgen (List.finRange m) fun j => blockSlice x 0 j || blockSlice x 1 j
        rw [horwt] at hpart
        obtain ⟨⟨_, hdiv⟩, _⟩ := hcases
        obtain ⟨r, rfl⟩ := hdiv
        have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
        have h2r : (2 * (r : ℝ))⁻¹ * (2 * (r : ℝ)) = 1 := inv_mul_cancel₀ (by positivity)
        have hdiv2 : (2 * r) / 2 = r := by omega
        have hmiss_len : ((List.finRange (2 * r)).filter fun j =>
            !(blockSlice x 0 j || blockSlice x 1 j)).length = r := by omega
        rw [hmiss_len]
        push_cast
        have h1 : (2 * (r : ℝ))⁻¹ * (2 * (2 * (r : ℝ))) = 2 := by
          calc (2 * (r : ℝ))⁻¹ * (2 * (2 * (r : ℝ)))
              = ((2 * (r : ℝ))⁻¹ * (2 * (r : ℝ))) * 2 := by ring
            _ = 1 * 2 := by rw [h2r]
            _ = 2 := by ring
        have h2 : (2 * (r : ℝ))⁻¹ * ((r : ℝ) * (4 + ((2 * (r : ℝ) : ℝ) - 4) * (1 / 2 : ℝ) ^ k)) =
            (1 / 2 : ℝ) * (4 + (2 * (r : ℝ) - 4) * (1 / 2 : ℝ) ^ k) := by
          calc (2 * (r : ℝ))⁻¹ * ((r : ℝ) * (4 + (2 * (r : ℝ) - 4) * (1 / 2 : ℝ) ^ k))
              = ((2 * (r : ℝ))⁻¹ * (2 * (r : ℝ))) *
                  ((1 / 2 : ℝ) * (4 + (2 * (r : ℝ) - 4) * (1 / 2 : ℝ) ^ k)) := by ring
            _ = 1 * ((1 / 2 : ℝ) * (4 + (2 * (r : ℝ) - 4) * (1 / 2 : ℝ) ^ k)) := by rw [h2r]
            _ = (1 / 2 : ℝ) * (4 + (2 * (r : ℝ) - 4) * (1 / 2 : ℝ) ^ k) := by ring
        rw [mul_add, h1, h2]
      refine le_trans hmono ?_
      rw [hmiss, pow_succ]
      exact le_of_eq (by ring)

/-- Zero-error expected-cost upper bound for `Which ◦ GapOr^2`:
`HasPromiseExpRandDT (whichGapOr m) 0 5` (`0`-error, `O(1)` expected queries) whenever `0 < m`
and `2 ∣ m`. -/
theorem expRandDT_whichGapOr_zero_error_le_five {m : Nat} (hm : 0 < m) (hdiv : 2 ∣ m) :
    HasPromiseExpRandDT (whichGapOr m) 0 5 := by
  let _ := hdiv
  let T : RandDT (2 * m) Bool := (FinDist.iidList m (uniformFinDist m hm)).map probeWhichTree
  refine ⟨T, fun x hx => ?_, fun x hx => ?_⟩
  · dsimp only [randExpCost, T]
    rw [FinDist.expect_map]
    have hbd := iidList_exp_probeWhichTree hm hx m
    have htail : 4 + ((m : ℝ) - 4) * (1 / 2 : ℝ) ^ m ≤ 5 := by
      have hm_le_pow : m ≤ 2 ^ m := Nat.le_of_lt (Nat.lt_pow_self (a := 2) (by decide))
      have hm_le_powR : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hm_le_pow
      have hpowpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hinv_eq : (1 / 2 : ℝ) ^ m = ((2 : ℝ) ^ m)⁻¹ := by
        rw [one_div, inv_pow]
      rw [hinv_eq]
      have hle1 : (m : ℝ) * ((2 : ℝ) ^ m)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hpowpos]
        exact hm_le_powR
      have hnn : 0 ≤ ((2 : ℝ) ^ m)⁻¹ := by positivity
      linarith
    exact le_trans hbd htail
  · dsimp only [RandDT.relErrProb, T]
    rw [FinDist.expect_map]
    refine le_of_eq (Eq.trans ((FinDist.iidList m (uniformFinDist m hm)).expect_congr fun e _ => ?_)
      ((FinDist.iidList m (uniformFinDist m hm)).expect_const 0))
    have hev := probeWhichTree_eval_dom hx e.2
    simp [PromiseBool.promiseRel, hx, hev]

private def truncateDT {n : Nat} : Nat → QueryDT n Bool → QueryDT n Bool
  | _, .leaf b => .leaf b
  | 0, .branch _ _ => .leaf false
  | d + 1, .branch v k => .branch v fun b => truncateDT d (k b)

private theorem truncateDT_depth_le {n : Nat} :
    ∀ (d : Nat) (t : QueryDT n Bool), dtDepth (truncateDT d t) ≤ d
  | _, .leaf _ => by simp [truncateDT, dtDepth]
  | 0, .branch _ _ => by simp [truncateDT, dtDepth]
  | d + 1, .branch v k => by
      dsimp only [truncateDT, dtDepth]
      have hF := truncateDT_depth_le d (k false)
      have hT := truncateDT_depth_le d (k true)
      omega

private theorem truncateDT_eq_of_path_le {n : Nat} :
    ∀ (d : Nat) (t : QueryDT n Bool) (x : Assignment n),
      dtPathCost t x ≤ d → (truncateDT d t).eval x = t.eval x
  | 0, .leaf _, _, _ => rfl
  | _ + 1, .leaf _, _, _ => rfl
  | 0, .branch v k, x, h => by
      dsimp only [dtPathCost] at h
      omega
  | d + 1, .branch v k, x, h => by
      dsimp only [truncateDT, PNP.QueryTFNP.QueryDT.eval, dtPathCost] at *
      exact truncateDT_eq_of_path_le d (k (x v)) x (by omega)

/-- Markov truncation lemma: any expected-cost randomized tree with error `≤ ε` and expected cost
`≤ c` on `f.dom` truncates at depth `D` to a worst-case depth-`D` tree with error
`≤ ε + c / (D + 1)`. -/
theorem hasPromiseExpRandDT_truncate {n : Nat} {f : PromiseBool n} {ε c : ℝ} (hc : 0 ≤ c)
    (hε : 0 ≤ ε) (h : HasPromiseExpRandDT f ε c) (D : Nat) :
    HasPromiseRandDTDepth f (ε + c / ((D : ℝ) + 1)) D := by
  classical
  have hε' : 0 ≤ ε + c / ((D : ℝ) + 1) := add_nonneg hε (div_nonneg hc (by positivity))
  refine (hasPromiseRandDTDepth_iff f _ D hε').mpr ?_
  obtain ⟨T, hcost, herr⟩ := h
  let Ttrunc : RandDT n Bool := T.map (truncateDT D)
  refine ⟨Ttrunc, ?_, fun z hz => ?_⟩
  · refine RandDT.depth_le_of_all Ttrunc D fun e he => ?_
    obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp he
    exact truncateDT_depth_le D e₀.2
  · have hmarkov : T.expect (fun t => if D + 1 ≤ dtPathCost t z then (1 : ℝ) else 0) ≤
        c / ((D : ℝ) + 1) := by
      have hpt : T.expect (fun t => if D + 1 ≤ dtPathCost t z then (1 : ℝ) else 0) ≤
          ((D : ℝ) + 1)⁻¹ * randExpCost T z := by
        dsimp only [randExpCost]
        rw [← T.expect_const_mul]
        refine FinDist.expect_le_expect T fun e _ => ?_
        by_cases hgt : D + 1 ≤ dtPathCost e.2 z
        · simp only [hgt, ↓reduceIte]
          have hge : (D : ℝ) + 1 ≤ (dtPathCost e.2 z : ℝ) := by exact_mod_cast hgt
          have hpos : (0 : ℝ) < (D : ℝ) + 1 := by positivity
          have hmul := mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr (le_of_lt hpos))
          rwa [inv_mul_cancel₀ (ne_of_gt hpos)] at hmul
        · simp only [hgt, ↓reduceIte]
          exact mul_nonneg (inv_nonneg.mpr (by positivity)) (Nat.cast_nonneg _)
      rw [div_eq_mul_inv, mul_comm]
      exact le_trans hpt (mul_le_mul_of_nonneg_left (hcost z hz) (inv_nonneg.mpr (by positivity)))
    have herr_bnd : Ttrunc.eventProb (fun b => b != f.val z) z ≤
        T.relErrProb f.promiseRel z +
          T.expect (fun t => if D + 1 ≤ dtPathCost t z then (1 : ℝ) else 0) := by
      dsimp only [RandDT.eventProb, FinDist.prob, RandDT.relErrProb, Ttrunc]
      rw [FinDist.expect_map]
      have hadd : T.expect (fun t => if f.promiseRel z (t.eval z) then (0 : ℝ) else 1) +
          T.expect (fun t => if D + 1 ≤ dtPathCost t z then (1 : ℝ) else 0) =
          T.expect (fun t => (if f.promiseRel z (t.eval z) then (0 : ℝ) else 1) +
            if D + 1 ≤ dtPathCost t z then (1 : ℝ) else 0) := by
        have hlin : ∀ (g₁ g₂ : QueryDT n Bool → ℝ),
            T.expect g₁ + T.expect g₂ = T.expect fun t => g₁ t + g₂ t := by
          intro g₁ g₂
          dsimp only [FinDist.expect]
          clear * -
          induction T.entries with
          | nil => simp
          | cons e rest ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; ring
        exact hlin _ _
      rw [hadd]
      refine FinDist.expect_le_expect T fun e _ => ?_
      by_cases hgt : D + 1 ≤ dtPathCost e.2 z
      · simp only [hgt, ↓reduceIte]
        have hn0 : (0 : ℝ) ≤ if f.promiseRel z (e.2.eval z) then 0 else 1 := by
          split <;> norm_num
        have hle1 : (if ((truncateDT D e.2).eval z != f.val z) = true then (1 : ℝ) else 0) ≤ 1 := by
          split <;> norm_num
        linarith
      · have hleD : dtPathCost e.2 z ≤ D := by omega
        have heq : (truncateDT D e.2).eval z = e.2.eval z :=
          truncateDT_eq_of_path_le D e.2 z hleD
        simp only [hgt, ↓reduceIte, add_zero, heq]
        by_cases heval : e.2.eval z = f.val z
        · simp [heval, PromiseBool.promiseRel, hz]
        · simp [heval, PromiseBool.promiseRel, hz]
    exact le_trans herr_bnd (add_le_add (herr z hz) hmarkov)

/-! ## Section 2: `Fact 5` (`PostBPP` Conjunction Extraction) & `[BGKW20-E1]` Sign Fix -/

/-- Probability that subcube `c : Subcube k α` evaluates to `true` under finite distribution
`D : FinDist (Assignment k)`. -/
def subcubeProb {k : Nat} {α : Type} (D : FinDist (Assignment k)) (c : Subcube k α) : ℝ :=
  D.expect fun x => if c.mem x then 1 else 0

/-- Support predicate stating every entry in `D : FinDist (Assignment k)` with positive weight
lies in `h⁻¹(z)`. -/
def FinDistSupportedOnVal {k : Nat} (D : FinDist (Assignment k)) (h : PromiseBool k)
    (z : Bool) : Prop :=
  ∀ e ∈ D.entries, e.1 = 0 ∨ (h.dom e.2 ∧ h.val e.2 = z)

/-- Explicit `[BGKW20-E1]` identity with the minus sign (`-`, NOT `+`):
writing `E_A = (1 / 2) * cDz` and `E_B = (1 / 2) * cDnotz`,
`ε * cDz - (1 - ε) * cDnotz = 2 * (ε * E_A - (1 - ε) * E_B)`. -/
theorem fact5_e1_exact_minus_identity (ε cDz cDnotz : ℝ) :
    let eA := (1 / 2 : ℝ) * cDz
    let eB := (1 / 2 : ℝ) * cDnotz
    ε * cDz - (1 - ε) * cDnotz = 2 * (ε * eA - (1 - ε) * eB) := by
  dsimp only
  ring

/-- Refutation of the printed `+` typo in `Fact 5`: at `ε = 1/3`, `E_A = 1/2`, `E_B = 1/6`,
the exact minus RHS equals `1/9` whereas the erroneous plus RHS equals `5/9`. -/
theorem fact5_e1_plus_typo_refuted :
    2 * ((1 / 3 : ℚ) * (1 / 2) - (1 - 1 / 3) * (1 / 6)) = 1 / 9 ∧
    2 * ((1 / 3 : ℚ) * (1 / 2) + (1 - 1 / 3) * (1 / 6)) = 5 / 9 ∧
    (1 / 9 : ℚ) ≠ 5 / 9 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

private theorem list_sum_nonneg_of_all {l : List ℝ} (hl : ∀ r ∈ l, 0 ≤ r) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.sum_cons]
      exact add_nonneg (hl a List.mem_cons_self) (ih fun r hr => hl r (List.mem_cons_of_mem a hr))

private theorem list_exists_pos_of_sum_pos {α : Type} (l : List α) (f : α → ℝ)
    (hsum : 0 < (l.map f).sum) : ∃ a ∈ l, 0 < f a := by
  induction l with
  | nil => simp at hsum
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons] at hsum
      by_cases ha : 0 < f a
      · exact ⟨a, List.mem_cons_self, ha⟩
      · have has : 0 < (as.map f).sum := by linarith
        obtain ⟨b, hb, hfb⟩ := ih has
        exact ⟨b, List.mem_cons_of_mem a hb, hfb⟩

private theorem list_exists_ge_zero_of_sum_nonneg_nonempty {α : Type} (l : List α)
    (f : α → ℝ) (hne : l ≠ []) (hsum : 0 ≤ (l.map f).sum) : ∃ a ∈ l, 0 ≤ f a := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a as ih =>
      by_cases ha : 0 ≤ f a
      · exact ⟨a, List.mem_cons_self, ha⟩
      · cases as with
        | nil =>
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
            exact absurd hsum ha
        | cons b bs =>
            simp only [List.map_cons, List.sum_cons] at hsum
            have hrem : 0 ≤ ((b :: bs).map f).sum := by
              simp only [List.map_cons, List.sum_cons]; linarith
            obtain ⟨c, hc, hfc⟩ := ih (List.cons_ne_nil b bs) hrem
            exact ⟨c, List.mem_cons_of_mem a hc, hfc⟩

private theorem list_sum_flatMap {α β : Type} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, ih]

private theorem randDT_expect_opt_eq_subcubes {k : Nat} (T : RandDT k (Option Bool))
    (D : FinDist (Assignment k)) (b : Bool) :
    D.expect (fun x => T.eventProb (fun o => o == some b) x) =
      ((T.entries.flatMap fun e =>
          (dtLeafSubcubes e.2).map fun c => (e.1, c)).map fun pc =>
          if pc.2.val = some b then pc.1 * subcubeProb D pc.2 else 0).sum := by
  let pairs := T.entries.flatMap fun e => (dtLeafSubcubes e.2).map fun c => (e.1, c)
  have hsingle : ∀ (x : Assignment k) (e : ℝ × QueryDT k (Option Bool)),
      (if (e.2.eval x == some b) = true then e.1 else 0) =
      ((dtLeafSubcubes e.2).map fun c =>
        if c.val = some b then if c.mem x then e.1 else 0 else 0).sum := by
    intro x e
    let g : Option Bool → ℝ := fun o => if o == some b then e.1 else 0
    have hsum := dtLeafSubcubes_sum_eval e.2 x g
    have hcongr : (dtLeafSubcubes e.2).map (fun c => if c.mem x then g c.val else 0) =
        (dtLeafSubcubes e.2).map fun c =>
          if c.val = some b then if c.mem x then e.1 else 0 else 0 := by
      refine List.map_congr_left fun c _ => ?_
      dsimp only [g]
      by_cases hcv : c.val = some b <;> by_cases hcm : c.mem x = true <;> simp [hcv, hcm]
    rw [← hcongr, hsum]
  have hswap : ∀ (L : List (ℝ × QueryDT k (Option Bool))),
      D.expect (fun x => (L.map fun e => if (e.2.eval x == some b) = true then e.1 else 0).sum) =
      (L.map fun e => D.expect fun x => if (e.2.eval x == some b) = true then e.1 else 0).sum := by
    intro L
    induction L with
    | nil =>
        simp only [List.map_nil, List.sum_nil]
        exact D.expect_const 0
    | cons e rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have hadd : D.expect (fun x =>
            (if (e.2.eval x == some b) = true then e.1 else 0) +
            (rest.map fun e' => if (e'.2.eval x == some b) = true then e'.1 else 0).sum) =
            D.expect (fun x => if (e.2.eval x == some b) = true then e.1 else 0) +
            D.expect (fun x =>
              (rest.map fun e' => if (e'.2.eval x == some b) = true then e'.1 else 0).sum) := by
          dsimp only [FinDist.expect]
          clear * -
          induction D.entries with
          | nil => simp
          | cons d ds ihd => simp only [List.map_cons, List.sum_cons, ihd]; ring
        rw [hadd, ih]
  have hswap_sub : ∀ (p : ℝ) (L : List (Subcube k (Option Bool))),
      D.expect (fun x => (L.map fun c =>
        if c.val = some b then if c.mem x then p else 0 else 0).sum) =
      (L.map fun c => if c.val = some b then p * subcubeProb D c else 0).sum := by
    intro p L
    induction L with
    | nil =>
        simp only [List.map_nil, List.sum_nil]
        exact D.expect_const 0
    | cons c cs ih =>
        simp only [List.map_cons, List.sum_cons]
        have hadd : D.expect (fun x =>
            (if c.val = some b then if c.mem x then p else 0 else 0) +
            (cs.map fun c' =>
              if c'.val = some b then if c'.mem x then p else 0 else 0).sum) =
            D.expect (fun x => if c.val = some b then if c.mem x then p else 0 else 0) +
            D.expect (fun x =>
              (cs.map fun c' =>
                if c'.val = some b then if c'.mem x then p else 0 else 0).sum) := by
          dsimp only [FinDist.expect]
          clear * -
          induction D.entries with
          | nil => simp
          | cons d ds ihd => simp only [List.map_cons, List.sum_cons, ihd]; ring
        rw [hadd, ih]
        congr 1
        by_cases hcv : c.val = some b
        · simp only [hcv, ↓reduceIte, subcubeProb]
          rw [← D.expect_const_mul]
          refine D.expect_congr fun ed _ => ?_
          by_cases hmem : c.mem ed.2 = true <;> simp [hmem]
        · simp only [hcv, ↓reduceIte]
          exact D.expect_const 0
  have hLHS : D.expect (fun x => T.eventProb (fun o => o == some b) x) =
      (T.entries.map fun e => D.expect fun x =>
        if (e.2.eval x == some b) = true then e.1 else 0).sum := by
    rw [← hswap]
    refine D.expect_congr fun ed _ => ?_
    dsimp only [RandDT.eventProb, FinDist.prob, FinDist.expect]
    refine congrArg List.sum (List.map_congr_left fun et _ => ?_)
    by_cases he : (et.2.eval ed.2 == some b) = true <;> simp [he]
  rw [hLHS, list_sum_flatMap]
  refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
  rw [List.map_map]
  have hrew : D.expect (fun x => if (e.2.eval x == some b) = true then e.1 else 0) =
      D.expect (fun x => ((dtLeafSubcubes e.2).map fun c =>
        if c.val = some b then if c.mem x then e.1 else 0 else 0).sum) :=
    D.expect_congr fun ed _ => hsingle ed.2 e
  rw [hrew, hswap_sub]
  rfl

/-- **`Fact 5` (BGKW '20 `PostBPP` Conjunction Extraction + `[BGKW20-E1]` Sign Fix):**
Given `h : PromiseBool k`, distributions `D₀, D₁` supported on `h⁻¹(false)` and `h⁻¹(true)`,
and `HasPostBPPDepth h ε d` with `0 ≤ ε < 1`, there exist a conjunction `c : Subcube k (Option Bool)`
of width `c.fixed.length ≤ d` and a target label `z : Bool` such that `0 < subcubeProb D_z c` and
`ε * subcubeProb D_z c ≥ (1 - ε) * subcubeProb D_{!z} c`. -/
theorem fact5_conjunction_extraction {k : Nat} {h : PromiseBool k} {ε : ℝ} {d : Nat}
    (_hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {D₀ D₁ : FinDist (Assignment k)}
    (hD₀ : FinDistSupportedOnVal D₀ h false) (hD₁ : FinDistSupportedOnVal D₁ h true)
    (hpost : HasPostBPPDepth h ε d) :
    ∃ (c : Subcube k (Option Bool)) (z : Bool),
      c.fixed.length ≤ d ∧ 0 < subcubeProb (if z then D₁ else D₀) c ∧
      (1 - ε) * subcubeProb (if z then D₀ else D₁) c ≤ ε * subcubeProb (if z then D₁ else D₀) c := by
  obtain ⟨T, hTdep, hTerr⟩ := hpost
  have hdiff0 : 0 ≤ D₀.expect (fun x =>
      ε * T.eventProb (fun o => o == some false) x -
      (1 - ε) * T.eventProb (fun o => o == some true) x) := by
    have hpt : ∀ e ∈ D₀.entries, 0 ≤ e.1 *
        (ε * T.eventProb (fun o => o == some false) e.2 -
         (1 - ε) * T.eventProb (fun o => o == some true) e.2) := by
      intro e he
      have hw := D₀.nonneg e he
      rcases hD₀ e he with h0 | ⟨hdom, hval⟩
      · rw [h0, zero_mul]
      · obtain ⟨_, hbad⟩ := hTerr e.2 hdom
        have hsplit := randDT_opt_isSome_split T false e.2
        simp only [Bool.not_false] at hsplit
        have hb : T.eventProb (fun o => o == some (!h.val e.2)) e.2 =
            T.eventProb (fun o => o == some true) e.2 := by simp [hval]
        rw [hb, hsplit] at hbad
        have hineq : 0 ≤ ε * T.eventProb (fun o => o == some false) e.2 -
            (1 - ε) * T.eventProb (fun o => o == some true) e.2 := by
          linarith
        exact mul_nonneg hw hineq
    exact list_sum_nonneg_of_all fun r hr => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
      exact hpt e he
  have hdiff1 : 0 ≤ D₁.expect (fun x =>
      ε * T.eventProb (fun o => o == some true) x -
      (1 - ε) * T.eventProb (fun o => o == some false) x) := by
    have hpt : ∀ e ∈ D₁.entries, 0 ≤ e.1 *
        (ε * T.eventProb (fun o => o == some true) e.2 -
         (1 - ε) * T.eventProb (fun o => o == some false) e.2) := by
      intro e he
      have hw := D₁.nonneg e he
      rcases hD₁ e he with h0 | ⟨hdom, hval⟩
      · rw [h0, zero_mul]
      · obtain ⟨_, hbad⟩ := hTerr e.2 hdom
        have hsplit := randDT_opt_isSome_split T true e.2
        simp only [Bool.not_true] at hsplit
        have hb : T.eventProb (fun o => o == some (!h.val e.2)) e.2 =
            T.eventProb (fun o => o == some false) e.2 := by simp [hval]
        rw [hb, hsplit] at hbad
        have hineq : 0 ≤ ε * T.eventProb (fun o => o == some true) e.2 -
            (1 - ε) * T.eventProb (fun o => o == some false) e.2 := by
          linarith
        exact mul_nonneg hw hineq
    exact list_sum_nonneg_of_all fun r hr => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
      exact hpt e he
  have hcorr_pos : 0 < D₀.expect (fun x => T.eventProb (fun o => o == some false) x) +
      D₁.expect (fun x => T.eventProb (fun o => o == some true) x) := by
    have hp0 : 0 < D₀.expect (fun x => T.eventProb (fun o => o == some false) x) := by
      have hnon : ∀ e ∈ D₀.entries, 0 ≤ e.1 * T.eventProb (fun o => o == some false) e.2 :=
        fun e he => mul_nonneg (D₀.nonneg e he) (T.prob_bounds _).1
      obtain ⟨e₀, he₀, hp⟩ := list_exists_pos_of_sum_pos D₀.entries Prod.fst
        (by rw [D₀.sum_one]; exact zero_lt_one)
      rcases hD₀ e₀ he₀ with h0 | ⟨hdom, hval⟩
      · linarith
      · obtain ⟨hts, hbad⟩ := hTerr e₀.2 hdom
        have hsplit := randDT_opt_isSome_split T false e₀.2
        simp only [Bool.not_false] at hsplit
        have hb : T.eventProb (fun o => o == some (!h.val e₀.2)) e₀.2 =
            T.eventProb (fun o => o == some true) e₀.2 := by simp [hval]
        rw [hb] at hbad
        have hcorr : 0 < T.eventProb (fun o => o == some false) e₀.2 := by nlinarith
        have hpos_term : 0 < e₀.1 * T.eventProb (fun o => o == some false) e₀.2 :=
          mul_pos hp hcorr
        have hle_sum : ∀ (L : List (ℝ × Assignment k)) (x₀ : ℝ × Assignment k),
            x₀ ∈ L → (∀ y ∈ L, 0 ≤ y.1 * T.eventProb (fun o => o == some false) y.2) →
            x₀.1 * T.eventProb (fun o => o == some false) x₀.2 ≤
              (L.map fun y => y.1 * T.eventProb (fun o => o == some false) y.2).sum := by
          intro L x₀ hx₀ hL
          induction L with
          | nil => cases hx₀
          | cons a as ihl =>
              simp only [List.map_cons, List.sum_cons]
              rcases List.mem_cons.mp hx₀ with rfl | hmem
              · exact le_add_of_nonneg_right (list_sum_nonneg_of_all fun r hr => by
                  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
                  exact hL y (List.mem_cons_of_mem _ hy))
              · exact le_trans (ihl hmem fun y hy => hL y (List.mem_cons_of_mem _ hy))
                  (le_add_of_nonneg_left (hL a List.mem_cons_self))
        exact lt_of_lt_of_le hpos_term (hle_sum D₀.entries e₀ he₀ hnon)
    have hnn1 : 0 ≤ D₁.expect (fun x => T.eventProb (fun o => o == some true) x) :=
      list_sum_nonneg_of_all fun r hr => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
        exact mul_nonneg (D₁.nonneg e he) (T.prob_bounds _).1
    linarith
  let pairs : List (ℝ × Subcube k (Option Bool)) :=
    T.entries.flatMap fun e => (dtLeafSubcubes e.2).map fun c => (e.1, c)
  have hpairs_width : ∀ pc ∈ pairs, pc.2.fixed.length ≤ d ∧ 0 ≤ pc.1 := by
    intro pc hpc
    obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hpc
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hmem
    refine ⟨le_trans (dtLeafSubcubes_width_le e.2 hc) (le_trans (T.dtDepth_le_depth e he) hTdep),
      T.nonneg e he⟩
  have hlinexp : ∀ (D : FinDist (Assignment k)) (f g : Assignment k → ℝ),
      D.expect (fun x => ε * f x - (1 - ε) * g x) = ε * D.expect f - (1 - ε) * D.expect g := by
    intro D f g
    dsimp only [FinDist.expect]
    induction D.entries with
    | nil => simp
    | cons e rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [hlinexp, randDT_expect_opt_eq_subcubes T D₀ false,
    randDT_expect_opt_eq_subcubes T D₀ true] at hdiff0
  rw [hlinexp, randDT_expect_opt_eq_subcubes T D₁ true,
    randDT_expect_opt_eq_subcubes T D₁ false] at hdiff1
  rw [randDT_expect_opt_eq_subcubes T D₀ false,
    randDT_expect_opt_eq_subcubes T D₁ true] at hcorr_pos
  let score : ℝ × Subcube k (Option Bool) → ℝ := fun pc =>
    match pc.2.val with
    | none => 0
    | some false => pc.1 * (ε * subcubeProb D₀ pc.2 - (1 - ε) * subcubeProb D₁ pc.2)
    | some true => pc.1 * (ε * subcubeProb D₁ pc.2 - (1 - ε) * subcubeProb D₀ pc.2)
  let corrWt : ℝ × Subcube k (Option Bool) → ℝ := fun pc =>
    match pc.2.val with
    | none => 0
    | some false => pc.1 * subcubeProb D₀ pc.2
    | some true => pc.1 * subcubeProb D₁ pc.2
  have hsum_score : (pairs.map score).sum =
      (ε * (pairs.map fun pc => if pc.2.val = some false then pc.1 * subcubeProb D₀ pc.2 else 0).sum -
       (1 - ε) * (pairs.map fun pc => if pc.2.val = some true then pc.1 * subcubeProb D₀ pc.2 else 0).sum) +
      (ε * (pairs.map fun pc => if pc.2.val = some true then pc.1 * subcubeProb D₁ pc.2 else 0).sum -
       (1 - ε) * (pairs.map fun pc => if pc.2.val = some false then pc.1 * subcubeProb D₁ pc.2 else 0).sum) := by
    have hgen : ∀ L : List (ℝ × Subcube k (Option Bool)),
        (L.map score).sum =
        (ε * (L.map fun pc => if pc.2.val = some false then pc.1 * subcubeProb D₀ pc.2 else 0).sum -
         (1 - ε) * (L.map fun pc => if pc.2.val = some true then pc.1 * subcubeProb D₀ pc.2 else 0).sum) +
        (ε * (L.map fun pc => if pc.2.val = some true then pc.1 * subcubeProb D₁ pc.2 else 0).sum -
         (1 - ε) * (L.map fun pc => if pc.2.val = some false then pc.1 * subcubeProb D₁ pc.2 else 0).sum) := by
      intro L
      induction L with
      | nil => simp
      | cons pc ps ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          rcases hval : pc.2.val with _ | b
          · simp [score, hval]
          · cases b <;> (simp [score, hval]; try ring)
    exact hgen pairs
  have hsum_corr : (pairs.map corrWt).sum =
      (pairs.map fun pc => if pc.2.val = some false then pc.1 * subcubeProb D₀ pc.2 else 0).sum +
      (pairs.map fun pc => if pc.2.val = some true then pc.1 * subcubeProb D₁ pc.2 else 0).sum := by
    have hgen : ∀ L : List (ℝ × Subcube k (Option Bool)),
        (L.map corrWt).sum =
        (L.map fun pc => if pc.2.val = some false then pc.1 * subcubeProb D₀ pc.2 else 0).sum +
        (L.map fun pc => if pc.2.val = some true then pc.1 * subcubeProb D₁ pc.2 else 0).sum := by
      intro L
      induction L with
      | nil => simp
      | cons pc ps ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          rcases hval : pc.2.val with _ | b
          · simp [corrWt, hval]
          · cases b <;> (simp [corrWt, hval]; try ring)
    exact hgen pairs
  have hscore_nn : 0 ≤ (pairs.map score).sum := by linarith
  have hcorr_gt : 0 < (pairs.map corrWt).sum := by linarith
  classical
  let good : List (ℝ × Subcube k (Option Bool)) :=
    pairs.filter fun pc =>
      decide (0 < pc.1 ∧ ∃ z : Bool, pc.2.val = some z ∧
        0 < subcubeProb (if z then D₁ else D₀) pc.2)
  have hgood_ne : good ≠ [] := by
    intro hnil
    have hzero : (pairs.map corrWt).sum = 0 := by
      have hall : ∀ pc ∈ pairs, corrWt pc = 0 := by
        intro pc hpc
        have hnot : ¬ (0 < pc.1 ∧ ∃ z : Bool, pc.2.val = some z ∧
            0 < subcubeProb (if z then D₁ else D₀) pc.2) := by
          intro hcond
          have hmem : pc ∈ good := List.mem_filter.mpr ⟨hpc, decide_eq_true hcond⟩
          rw [hnil] at hmem; cases hmem
        have hp_nn : 0 ≤ pc.1 := (hpairs_width pc hpc).2
        have hprob_nn : ∀ D : FinDist (Assignment k), 0 ≤ subcubeProb D pc.2 := fun D =>
          list_sum_nonneg_of_all fun r hr => by
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
            refine mul_nonneg (D.nonneg e he) ?_
            by_cases hm : pc.2.mem e.2 = true <;> simp [hm]
        rcases hval : pc.2.val with _ | b
        · simp [corrWt, hval]
        · by_cases hp0 : pc.1 = 0
          · cases b <;> simp [corrWt, hval, hp0]
          · have hlt : 0 < pc.1 := lt_of_le_of_ne hp_nn (Ne.symm hp0)
            have hle0 : subcubeProb (if b then D₁ else D₀) pc.2 ≤ 0 := by
              by_contra hpos
              exact hnot ⟨hlt, b, hval, lt_of_not_ge hpos⟩
            have hge0 := hprob_nn (if b then D₁ else D₀)
            have heq0 : subcubeProb (if b then D₁ else D₀) pc.2 = 0 := le_antisymm hle0 hge0
            cases b <;> simp_all [corrWt]
      have hgen_zero : ∀ L : List (ℝ × Subcube k (Option Bool)),
          (∀ pc ∈ L, corrWt pc = 0) → (L.map corrWt).sum = 0 := by
        intro L hL
        induction L with
        | nil => simp
        | cons pc ps ih =>
            simp only [List.map_cons, List.sum_cons, hL pc List.mem_cons_self, zero_add]
            exact ih fun p hp => hL p (List.mem_cons_of_mem pc hp)
      exact hgen_zero pairs hall
    linarith
  have hgood_sum : (pairs.map score).sum ≤ (good.map score).sum := by
    have hsplit : ∀ L : List (ℝ × Subcube k (Option Bool)),
        (∀ pc ∈ L, 0 ≤ pc.1) →
        (L.map score).sum ≤
          ((L.filter fun pc => decide (0 < pc.1 ∧ ∃ z : Bool, pc.2.val = some z ∧
            0 < subcubeProb (if z then D₁ else D₀) pc.2)).map score).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons pc ps ih =>
          have hps := ih fun p hp => hL p (List.mem_cons_of_mem pc hp)
          simp only [List.map_cons, List.sum_cons, List.filter_cons]
          by_cases hcond : (0 < pc.1 ∧ ∃ z : Bool, pc.2.val = some z ∧
              0 < subcubeProb (if z then D₁ else D₀) pc.2)
          · simp only [decide_eq_true hcond, ↓reduceIte, List.map_cons, List.sum_cons]
            linarith
          · simp only [decide_eq_false hcond, Bool.false_eq_true, ↓reduceIte]
            have hle0 : score pc ≤ 0 := by
              have hp_nn : 0 ≤ pc.1 := hL pc List.mem_cons_self
              have hprob_nn : ∀ D : FinDist (Assignment k), 0 ≤ subcubeProb D pc.2 := fun D =>
                list_sum_nonneg_of_all fun r hr => by
                  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
                  refine mul_nonneg (D.nonneg e he) ?_
                  by_cases hm : pc.2.mem e.2 = true <;> simp [hm]
              rcases hval : pc.2.val with _ | b
              · simp [score, hval]
              · by_cases hpos1 : 0 < pc.1
                · have hle_z : subcubeProb (if b then D₁ else D₀) pc.2 ≤ 0 := by
                    by_contra hpos2
                    exact hcond ⟨hpos1, b, hval, lt_of_not_ge hpos2⟩
                  have heq0 : subcubeProb (if b then D₁ else D₀) pc.2 = 0 :=
                    le_antisymm hle_z (hprob_nn _)
                  cases hb : b
                  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at heq0
                    dsimp only [score]
                    rw [hval, hb, heq0, mul_zero, zero_sub]
                    exact mul_nonpos_of_nonneg_of_nonpos hp_nn
                      (neg_nonpos.mpr (mul_nonneg (by linarith) (hprob_nn D₁)))
                  · simp only [hb, ↓reduceIte] at heq0
                    dsimp only [score]
                    rw [hval, hb]
                    dsimp only
                    rw [heq0, mul_zero, zero_sub]
                    exact mul_nonpos_of_nonneg_of_nonpos hp_nn
                      (neg_nonpos.mpr (mul_nonneg (by linarith) (hprob_nn D₀)))
                · have heq0 : pc.1 = 0 := le_antisymm (le_of_not_gt hpos1) hp_nn
                  cases b <;> simp [score, hval, heq0]
            linarith
    exact hsplit pairs fun pc hpc => (hpairs_width pc hpc).2
  obtain ⟨⟨p₀, c₀⟩, hmem, hscore_ge⟩ :=
    list_exists_ge_zero_of_sum_nonneg_nonempty good score hgood_ne (le_trans hscore_nn hgood_sum)
  obtain ⟨hpairs_mem, hcond⟩ := List.mem_filter.mp hmem
  obtain ⟨hp_pos, z₀, hval_eq, hsub_pos⟩ := of_decide_eq_true hcond
  have hwid := (hpairs_width (p₀, c₀) hpairs_mem).1
  refine ⟨c₀, z₀, hwid, hsub_pos, ?_⟩
  cases z₀ with
  | false =>
      dsimp only [score] at hscore_ge
      rw [hval_eq] at hscore_ge
      have hdiff_ge : 0 ≤ ε * subcubeProb D₀ c₀ - (1 - ε) * subcubeProb D₁ c₀ :=
        nonneg_of_mul_nonneg_right hscore_ge hp_pos
      simpa using show (1 - ε) * subcubeProb D₁ c₀ ≤ ε * subcubeProb D₀ c₀ by linarith
  | true =>
      dsimp only [score] at hscore_ge
      rw [hval_eq] at hscore_ge
      have hdiff_ge : 0 ≤ ε * subcubeProb D₁ c₀ - (1 - ε) * subcubeProb D₀ c₀ :=
        nonneg_of_mul_nonneg_right hscore_ge hp_pos
      simpa using show (1 - ε) * subcubeProb D₀ c₀ ≤ ε * subcubeProb D₁ c₀ by linarith

/-! ## Section 3: Exact Subcube Weight Counting, `Fact 6`, & `PostBPP_{1/n}(GapMaj)` -/

/-- Number of positive (`true`) literals fixed by `c : Subcube m α`. -/
def subcubePosCount {m : Nat} {α : Type} (c : Subcube m α) : Nat :=
  (c.fixed.toFinset.filter fun i => c.assign i = true).card

/-- Number of negative (`false`) literals fixed by `c : Subcube m α`. -/
def subcubeNegCount {m : Nat} {α : Type} (c : Subcube m α) : Nat :=
  (c.fixed.toFinset.filter fun i => c.assign i = false).card

/-- Exact partition of `c.fixed.length` into positive plus negative literals. -/
theorem subcubePosCount_add_negCount {m : Nat} {α : Type} (c : Subcube m α) :
    subcubePosCount c + subcubeNegCount c = c.fixed.length := by
  classical
  dsimp only [subcubePosCount, subcubeNegCount]
  have hdisj : Disjoint (c.fixed.toFinset.filter fun i => c.assign i = true)
      (c.fixed.toFinset.filter fun i => c.assign i = false) :=
    Finset.disjoint_left.mpr fun i h1 h2 => by
      have a1 := (Finset.mem_filter.mp h1).2
      have a2 := (Finset.mem_filter.mp h2).2
      rw [a1] at a2; cases a2
  have hunion : c.fixed.toFinset.filter (fun i => c.assign i = true) ∪
      c.fixed.toFinset.filter (fun i => c.assign i = false) = c.fixed.toFinset := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
    · intro hm
      by_cases ha : c.assign i = true
      · left; exact ⟨hm, ha⟩
      · right; exact ⟨hm, Bool.eq_false_iff.mpr ha⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, List.toFinset_card_of_nodup c.fixed_nodup]

/-- Exact binomial count of assignments of Hamming weight `k` satisfying subcube `c`:
`{ x : Assignment m | |x| = k ∧ c.mem x }.card = (m - w).choose (k - u)` whenever `u ≤ k`
(and `0` whenever `k < u`). -/
theorem subcubeHammingCard {m : Nat} {α : Type} (c : Subcube m α) (k : Nat) :
    (subcubePosCount c ≤ k →
      (Finset.univ.filter fun x : Assignment m => hammingWt x = k ∧ c.mem x = true).card =
        (m - c.fixed.length).choose (k - subcubePosCount c)) ∧
    (k < subcubePosCount c →
      (Finset.univ.filter fun x : Assignment m => hammingWt x = k ∧ c.mem x = true).card = 0) := by
  classical
  let K := c.fixed.toFinset
  let posK := K.filter fun i => c.assign i = true
  have hKcard : K.card = c.fixed.length := List.toFinset_card_of_nodup c.fixed_nodup
  have hmem_iff : ∀ x : Assignment m, c.mem x = true ↔ ∀ i ∈ K, x i = c.assign i := fun x => by
    dsimp only [Subcube.mem, K]
    rw [List.all_eq_true]
    constructor
    · intro h i hi
      exact beq_iff_eq.mp (h i (List.mem_toFinset.mp hi))
    · intro h i hi
      exact beq_iff_eq.mpr (h i (List.mem_toFinset.mpr hi))
  have hpos_sub : ∀ x : Assignment m, c.mem x = true →
      posK ⊆ Finset.univ.filter fun i : Fin m => x i = true := by
    intro x hx i hi
    obtain ⟨hiK, hai⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hmem_iff x).mp hx i hiK |>.trans hai⟩
  constructor
  · intro hle
    let A := Finset.univ.filter fun x : Assignment m => hammingWt x = k ∧ c.mem x = true
    let B := (Finset.univ \ K).powersetCard (k - posK.card)
    have hbij : A.card = B.card := by
      refine Finset.card_bij
        (fun x _ => (Finset.univ.filter fun i : Fin m => x i = true) \ K) ?_ ?_ ?_
      · intro x hx
        obtain ⟨hwt, hcm⟩ := (Finset.mem_filter.mp hx).2
        let S := Finset.univ.filter fun i : Fin m => x i = true
        have hsub : S \ K ⊆ Finset.univ \ K := fun i hi => by
          obtain ⟨_, hnot⟩ := Finset.mem_sdiff.mp hi
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
        have hinter : S ∩ K = posK := by
          ext i
          simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, S, posK]
          constructor
          · rintro ⟨hxi, hiK⟩
            exact ⟨hiK, ((hmem_iff x).mp hcm i hiK).symm.trans hxi⟩
          · rintro ⟨hiK, hai⟩
            exact ⟨((hmem_iff x).mp hcm i hiK).trans hai, hiK⟩
        have hcard_sdiff : (S \ K).card = k - posK.card := by
          have := Finset.card_sdiff_add_card_inter S K
          rw [hinter] at this
          have hScard : S.card = k := hwt
          omega
        exact Finset.mem_powersetCard.mpr ⟨hsub, hcard_sdiff⟩
      · intro x hx y hy heq
        obtain ⟨_, hcx⟩ := (Finset.mem_filter.mp hx).2
        obtain ⟨_, hcy⟩ := (Finset.mem_filter.mp hy).2
        funext i
        by_cases hiK : i ∈ K
        · rw [(hmem_iff x).mp hcx i hiK, (hmem_iff y).mp hcy i hiK]
        · have hxiff : x i = true ↔ i ∈ (Finset.univ.filter fun j => x j = true) \ K := by
            simp [hiK]
          have hyiff : y i = true ↔ i ∈ (Finset.univ.filter fun j => y j = true) \ K := by
            simp [hiK]
          rw [heq] at hxiff
          cases hxi : x i <;> cases hyi : y i <;> simp_all
      · intro T hT
        obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
        let x : Assignment m := fun i => if i ∈ K then c.assign i else decide (i ∈ T)
        refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_, ?_⟩, ?_⟩
        · have hS : Finset.univ.filter (fun i : Fin m => x i = true) = posK ∪ T := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, x, posK]
            by_cases hiK : i ∈ K
            · have hiT : i ∉ T := fun ht => (Finset.mem_sdiff.mp (hTsub ht)).2 hiK
              simp [hiK, hiT]
            · simp [hiK]
          have hdisj : Disjoint posK T := Finset.disjoint_left.mpr fun i hp ht =>
            (Finset.mem_sdiff.mp (hTsub ht)).2 (Finset.mem_filter.mp hp).1
          dsimp only [hammingWt]
          rw [hS, Finset.card_union_of_disjoint hdisj, hTcard]
          exact Nat.add_sub_of_le hle
        · exact (hmem_iff x).mpr fun i hiK => by simp [x, hiK]
        · ext i
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, x]
          by_cases hiK : i ∈ K
          · have hiT' : i ∉ T := fun ht => (Finset.mem_sdiff.mp (hTsub ht)).2 hiK
            simp [hiK, hiT']
          · simp [hiK]
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff, Finset.card_univ, Fintype.card_fin]
    have hKsub : K ∩ Finset.univ = K := Finset.inter_univ K
    rw [hKsub, hKcard]
    rfl
  · intro hlt
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hwt, hcm⟩ := (Finset.mem_filter.mp hx).2
    have hle := Finset.card_le_card (hpos_sub x hcm)
    have hScard : (Finset.univ.filter fun i : Fin m => x i = true).card = k := hwt
    rw [hScard] at hle
    exact absurd hle (not_le_of_gt hlt)

/-- Uniform finite distribution over `(gapMaj m)⁻¹(z)` when `0 < m` and `3 ∣ m`. -/
noncomputable def gapMajDist (m : Nat) (hm : 0 < m) (hdiv : 3 ∣ m) (z : Bool) :
    FinDist (Assignment m) :=
  let wt := if z then 2 * (m / 3) else m / 3
  let support := (Finset.univ.filter fun x : Assignment m => hammingWt x = wt).toList
  { entries := support.map fun x => ((support.length : ℝ)⁻¹, x)
    nonneg := fun e he => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
      exact inv_nonneg.mpr (Nat.cast_nonneg _)
    sum_one := by
      have hne_list : support ≠ [] := by
        obtain ⟨r, rfl⟩ := hdiv
        have hw_le : wt ≤ 3 * r := by
          dsimp only [wt]
          cases z <;> simp <;> omega
        let witness : Assignment (3 * r) := fun i => decide (i.val < wt)
        have hwt_wit : hammingWt witness = wt := by
          dsimp only [hammingWt, witness]
          have hfin : (Finset.univ.filter fun i : Fin (3 * r) => decide (i.val < wt) = true) =
              Finset.univ.filter fun i : Fin (3 * r) => i.val < wt := by
            ext i; simp
          have hcard : (Finset.univ.filter fun i : Fin (3 * r) => i.val < wt).card = wt := by
            conv_rhs => rw [← Fintype.card_fin wt, ← Finset.card_univ (α := Fin wt)]
            refine Finset.card_bij (fun (i : Fin (3 * r)) hi =>
                (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin wt))
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
              (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hw_le⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
          simpa [hfin] using hcard
        have hmem : witness ∈ support :=
          Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt_wit⟩)
        exact List.ne_nil_of_mem hmem
      have hlen_pos : 0 < support.length := List.length_pos_iff.mpr hne_list
      rw [List.map_map]
      have hsum : (support.map (Prod.fst ∘ fun x => ((support.length : ℝ)⁻¹, x))).sum =
          (support.length : ℝ) * (support.length : ℝ)⁻¹ := by
        have hfl : ∀ (L : List (Assignment m)) (w : ℝ),
            (L.map (Prod.fst ∘ fun x => (w, x))).sum = (L.length : ℝ) * w := by
          intro L w
          induction L with
          | nil => simp
          | cons _ xs ih =>
              simp only [List.map_cons, Function.comp_apply, List.sum_cons, List.length_cons, ih]
              push_cast; ring
        exact hfl support (support.length : ℝ)⁻¹
      rw [hsum]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hlen_pos)) }

/-- `gapMajDist m hm hdiv z` is supported strictly on `(gapMaj m)⁻¹(z)`. -/
theorem gapMajDist_supported (m : Nat) (hm : 0 < m) (hdiv : 3 ∣ m) (z : Bool) :
    FinDistSupportedOnVal (gapMajDist m hm hdiv z) (gapMaj m) z := by
  intro e he
  right
  dsimp only [gapMajDist] at he
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  have hwt : hammingWt x = if z then 2 * (m / 3) else m / 3 :=
    (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
  have hdom : (gapMaj m).dom x := by
    refine ⟨hm, hdiv, ?_⟩
    cases z <;> [left; right] <;> simpa using hwt
  refine ⟨hdom, ?_⟩
  cases hz : z with
  | false => exact (gapMaj_val_iff hdom).1.mpr (by simpa [hz] using hwt)
  | true => exact (gapMaj_val_iff hdom).2.mpr (by simpa [hz] using hwt)

/-- Exact rational count expression for `subcubeProb (gapMajDist m hm hdiv z) c`:
when `m = 3 * r`, `(3*r).choose r * subcubeProb (gapMajDist (3*r) hm hdiv z) c` equals the exact
`Nat` count `(3*r - w).choose (r - (if z then v else u))` whenever `w ≤ r`. -/
private theorem gapMajDist_subcubeProb_eq_choose {r : Nat} (hr : 0 < r)
    (hm : 0 < 3 * r) (hdiv : 3 ∣ 3 * r) {α : Type} (c : Subcube (3 * r) α)
    (hw : c.fixed.length ≤ r) (z : Bool) :
    subcubeProb (gapMajDist (3 * r) hm hdiv z) c =
      (((3 * r - c.fixed.length).choose
          (r - if z then subcubeNegCount c else subcubePosCount c) : Nat) : ℝ) /
        (((3 * r).choose r : Nat) : ℝ) := by
  dsimp only [subcubeProb, gapMajDist, FinDist.expect]
  rw [List.map_map]
  let wt := if z then 2 * ((3 * r) / 3) else (3 * r) / 3
  let S := Finset.univ.filter fun x : Assignment (3 * r) => hammingWt x = wt
  have hcardS_eq : S.card = (3 * r).choose wt := by
    have htri := subcubeHammingCard (⟨[], List.nodup_nil, fun _ => false, ()⟩ : Subcube (3 * r) Unit) wt
    have h0 : subcubePosCount (⟨[], List.nodup_nil, fun _ => false, ()⟩ : Subcube (3 * r) Unit) = 0 := by
      simp [subcubePosCount]
    have h1 := htri.1 (by omega)
    simp only [h0, Nat.sub_zero, List.length_nil] at h1
    have hmem : ∀ x : Assignment (3 * r),
        (⟨[], List.nodup_nil, fun _ => false, ()⟩ : Subcube (3 * r) Unit).mem x = true := fun x => rfl
    simpa [S, hmem] using h1
  have hchoose_symm : (3 * r).choose wt = (3 * r).choose r := by
    cases z
    · simp [wt, show (3 * r) / 3 = r by omega]
    · simp only [wt, ↓reduceIte, show (3 * r) / 3 = r by omega]
      rw [← Nat.choose_symm (show 2 * r ≤ 3 * r by omega), show 3 * r - 2 * r = r by omega]
  have hlen_eq : S.toList.length = (3 * r).choose r := by
    rw [Finset.length_toList, hcardS_eq, hchoose_symm]
  have hsum_filter : (S.toList.map ((fun e : ℝ × Assignment (3 * r) =>
        e.1 * if c.mem e.2 then 1 else 0) ∘
        fun x => ((S.toList.length : ℝ)⁻¹, x))).sum =
      ((Finset.univ.filter fun x : Assignment (3 * r) =>
          hammingWt x = wt ∧ c.mem x = true).card : ℝ) / ((3 * r).choose r : ℝ) := by
    have hfl : ∀ (l : List (Assignment (3 * r))) (w : ℝ),
        (l.map ((fun e : ℝ × Assignment (3 * r) => e.1 * if c.mem e.2 then 1 else 0) ∘
          fun x => (w, x))).sum =
        ((l.filter fun x => c.mem x).length : ℝ) * w := by
      intro l w
      induction l with
      | nil => simp
      | cons a as ih =>
          simp only [List.map_cons, Function.comp_apply, List.sum_cons, List.filter_cons, ih]
          cases c.mem a <;> (simp; try ring)
    rw [hfl S.toList (S.toList.length : ℝ)⁻¹, hlen_eq, div_eq_mul_inv]
    congr 1
    have hto : (S.toList.filter fun x => c.mem x).toFinset =
        Finset.univ.filter fun x : Assignment (3 * r) => hammingWt x = wt ∧ c.mem x = true := by
      ext x
      simp [S]
    rw [← List.toFinset_card_of_nodup (S.nodup_toList.filter _), hto]
  rw [hsum_filter]
  have hpos_le : subcubePosCount c ≤ c.fixed.length := by
    have := subcubePosCount_add_negCount c; omega
  have hneg_le : subcubeNegCount c ≤ c.fixed.length := by
    have := subcubePosCount_add_negCount c; omega
  have hpos_le_wt : subcubePosCount c ≤ wt := by
    dsimp only [wt]; cases z <;> simp <;> omega
  have hcard_num := (subcubeHammingCard c wt).1 hpos_le_wt
  rw [hcard_num]
  congr 1
  congr 1
  cases hz : z with
  | false =>
      simp only [wt, hz, Bool.false_eq_true, ↓reduceIte, show (3 * r) / 3 = r by omega]
  | true =>
      simp only [wt, hz, ↓reduceIte, show (3 * r) / 3 = r by omega]
      have hadd := subcubePosCount_add_negCount c
      have hle_wt : 2 * r - subcubePosCount c ≤ 3 * r - c.fixed.length := by omega
      rw [← Nat.choose_symm hle_wt]
      congr 1
      omega

private theorem seqExpCompose_branch_expCost {N : Nat} (v : Fin N) (T₀ T₁ : RandDT N Bool)
    (x : Assignment N) :
    randExpCost (RandDT.branch v T₀ T₁) x =
      1 + (if x v then randExpCost T₁ x else randExpCost T₀ x) := by
  dsimp only [randExpCost, RandDT.branch]
  rw [FinDist.expect_map, FinDist.expect_prod]
  cases hxv : x v with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, dtPathCost, hxv]
      have hcast : ∀ e₀ ∈ T₀.entries,
          T₁.expect (fun tr => ((1 + dtPathCost e₀.2 x : Nat) : ℝ)) =
            1 + (dtPathCost e₀.2 x : ℝ) := fun e₀ _ => by
        push_cast
        exact T₁.expect_const _
      have heq : (T₀.expect fun a => T₁.expect fun b =>
          ((1 + dtPathCost (if true then a else b) x : Nat) : ℝ)) =
          T₀.expect fun a => 1 + (dtPathCost a x : ℝ) := by
        refine T₀.expect_congr fun e₀ he₀ => ?_
        have := hcast e₀ he₀
        simpa using this
      have hadd : T₀.expect (fun a => 1 + (dtPathCost a x : ℝ)) =
          1 + T₀.expect fun a => (dtPathCost a x : ℝ) := by
        dsimp only [FinDist.expect]
        have hs := T₀.sum_one
        have hfl : ∀ L : List (ℝ × QueryDT N Bool),
            (L.map fun e => e.1 * (1 + (dtPathCost e.2 x : ℝ))).sum =
              (L.map Prod.fst).sum + (L.map fun e => e.1 * (dtPathCost e.2 x : ℝ)).sum := by
          intro L
          induction L with
          | nil => simp
          | cons e rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
        rw [hfl T₀.entries, hs]
      have heq' : (T₀.expect fun a => T₁.expect fun _ =>
          ((1 + dtPathCost a x : Nat) : ℝ)) =
          T₀.expect fun a => 1 + (dtPathCost a x : ℝ) :=
        T₀.expect_congr fun e₀ _ => by push_cast; exact T₁.expect_const _
      rw [heq', hadd]
  | true =>
      simp only [↓reduceIte, dtPathCost, hxv]
      have heq : (T₀.expect fun _ => T₁.expect fun b => ((1 + dtPathCost b x : Nat) : ℝ)) =
          T₁.expect fun b => 1 + (dtPathCost b x : ℝ) := by
        have hconst := T₀.expect_const (T₁.expect fun b => 1 + (dtPathCost b x : ℝ))
        have hcongr : (T₀.expect fun _ => T₁.expect fun b => ((1 + dtPathCost b x : Nat) : ℝ)) =
            T₀.expect fun _ => T₁.expect fun b => 1 + (dtPathCost b x : ℝ) :=
          T₀.expect_congr fun _ _ => T₁.expect_congr fun _ _ => by push_cast; rfl
        rw [hcongr, hconst]
      have hadd : T₁.expect (fun b => 1 + (dtPathCost b x : ℝ)) =
          1 + T₁.expect fun b => (dtPathCost b x : ℝ) := by
        dsimp only [FinDist.expect]
        have hs := T₁.sum_one
        have hfl : ∀ L : List (ℝ × QueryDT N Bool),
            (L.map fun e => e.1 * (1 + (dtPathCost e.2 x : ℝ))).sum =
              (L.map Prod.fst).sum + (L.map fun e => e.1 * (dtPathCost e.2 x : ℝ)).sum := by
          intro L
          induction L with
          | nil => simp
          | cons e rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
        rw [hfl T₁.entries, hs]
      rw [heq, hadd]

private def seqExpWithCont {N : Nat} :
    QueryDT N Bool → (Bool → RandDT N Bool) → RandDT N Bool
  | .leaf a, K => K a
  | .branch v k, K => RandDT.branch v (seqExpWithCont (k false) K) (seqExpWithCont (k true) K)

private theorem seqExpWithCont_expCost {N : Nat} (K : Bool → RandDT N Bool) (x : Assignment N) :
    ∀ tg : QueryDT N Bool,
      randExpCost (seqExpWithCont tg K) x = (dtPathCost tg x : ℝ) + randExpCost (K (tg.eval x)) x
  | .leaf _ => by simp [seqExpWithCont, dtPathCost, PNP.QueryTFNP.QueryDT.eval]
  | .branch v k => by
      dsimp only [seqExpWithCont, dtPathCost, PNP.QueryTFNP.QueryDT.eval]
      rw [seqExpCompose_branch_expCost]
      cases hxv : x v with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte,
            seqExpWithCont_expCost K x (k false)]
          push_cast; ring
      | true =>
          simp only [↓reduceIte, seqExpWithCont_expCost K x (k true)]
          push_cast; ring

private theorem seqExpWithCont_eventProb {N : Nat} (K : Bool → RandDT N Bool) (P : Bool → Bool)
    (x : Assignment N) :
    ∀ tg : QueryDT N Bool, (seqExpWithCont tg K).eventProb P x = (K (tg.eval x)).eventProb P x
  | .leaf _ => rfl
  | .branch v k => by
      dsimp only [seqExpWithCont]
      rw [PNP.QueryTFNP.QueryDT.eval, RandDT.branch_eventProb]
      cases hxv : x v with
      | false => simpa [hxv] using seqExpWithCont_eventProb K P x (k false)
      | true => simpa [hxv] using seqExpWithCont_eventProb K P x (k true)

private def seqExpComposeTree {n m : Nat} (S : RandDT m Bool) :
    QueryDT n Bool → RandDT (n * m) Bool
  | .leaf b => FinDist.pure (.leaf b)
  | .branch i k =>
      distBind (S.map (liftBlockDT i)) fun tg =>
        seqExpWithCont tg fun b => seqExpComposeTree S (k b)

private theorem randDT_zero_relErr_eval_eq {m : Nat} {g : PromiseBool m} (S : RandDT m Bool)
    {z : Assignment m} (hz : g.dom z) (hSerr : S.relErrProb g.promiseRel z ≤ 0) :
    ∀ e ∈ S.entries, e.1 = 0 ∨ e.2.eval z = g.val z := by
  classical
  intro e he
  by_cases he0 : e.1 = 0
  · exact Or.inl he0
  · right
    have hpos : 0 < e.1 := lt_of_le_of_ne (S.nonneg e he) (Ne.symm he0)
    have hrel := hSerr
    dsimp only [RandDT.relErrProb, FinDist.expect] at hrel
    by_contra hneq
    have hnot : ¬ g.promiseRel z (e.2.eval z) := fun hpr => hneq (hpr hz)
    have hbad : 0 < e.1 * (if g.promiseRel z (e.2.eval z) then (0 : ℝ) else 1) := by
      simp [hnot, hpos]
    have hterm_le : ∀ L : List (ℝ × QueryDT m Bool), ∀ a ∈ L,
        (∀ u ∈ L, 0 ≤ u.1 * (if g.promiseRel z (u.2.eval z) then (0 : ℝ) else 1)) →
        a.1 * (if g.promiseRel z (a.2.eval z) then (0 : ℝ) else 1) ≤
          (L.map fun u => u.1 * (if g.promiseRel z (u.2.eval z) then (0 : ℝ) else 1)).sum := by
      intro L a ha hL
      induction L with
      | nil => cases ha
      | cons hd tl ihl =>
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp ha with rfl | hmem
          · exact le_add_of_nonneg_right (list_sum_nonneg_of_all fun r hr => by
              obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
              exact hL u (List.mem_cons_of_mem _ hu))
          · exact le_trans (ihl hmem fun u hu => hL u (List.mem_cons_of_mem _ hu))
              (le_add_of_nonneg_left (hL hd List.mem_cons_self))
    have hle_sum := hterm_le S.entries e he fun u hu =>
      mul_nonneg (S.nonneg u hu) (by split <;> norm_num)
    linarith

private theorem seqExpComposeTree_expCost_le {n m : Nat} {g : PromiseBool m}
    (S : RandDT m Bool) {c : ℝ} (hc : 0 ≤ c)
    (hScost : ∀ z, g.dom z → randExpCost S z ≤ c)
    (hSerr : ∀ z, g.dom z → S.relErrProb g.promiseRel z ≤ 0)
    (x : Assignment (n * m)) (hx : ∀ i : Fin n, g.dom (blockSlice x i)) :
    ∀ t : QueryDT n Bool, randExpCost (seqExpComposeTree S t) x ≤ (dtDepth t : ℝ) * c
  | .leaf b => by
      simp [seqExpComposeTree, randExpCost, dtPathCost, dtDepth]
  | .branch i k => by
      dsimp only [seqExpComposeTree, randExpCost]
      rw [distExpect_bind, FinDist.expect_map]
      have hsub : ∀ b : Bool,
          randExpCost (seqExpComposeTree S (k b)) x ≤
            max (dtDepth (k false) : ℝ) (dtDepth (k true) : ℝ) * c := fun b => by
        refine le_trans (seqExpComposeTree_expCost_le S hc hScost hSerr x hx (k b)) ?_
        have hle : (dtDepth (k b) : ℝ) ≤ max (dtDepth (k false) : ℝ) (dtDepth (k true) : ℝ) := by
          cases b <;> [exact le_max_left _ _; exact le_max_right _ _]
        exact mul_le_mul_of_nonneg_right hle hc
      have hpath_lift : ∀ (tg : QueryDT m Bool),
          dtPathCost (liftBlockDT i tg) x = dtPathCost tg (blockSlice x i) := by
        intro tg
        induction tg with
        | leaf _ => rfl
        | branch j kt ih =>
            dsimp only [liftBlockDT, dtPathCost, blockSlice]
            rw [ih (x (blockIdx i j))]
      have hpt : ∀ e ∈ S.entries,
          (seqExpWithCont (liftBlockDT i e.2) fun b => seqExpComposeTree S (k b)).expect
            (fun tr => (dtPathCost tr x : ℝ)) ≤
          (dtPathCost e.2 (blockSlice x i) : ℝ) +
            max (dtDepth (k false) : ℝ) (dtDepth (k true) : ℝ) * c := by
        intro e _
        have heq := seqExpWithCont_expCost (fun b => seqExpComposeTree S (k b)) x (liftBlockDT i e.2)
        dsimp only [randExpCost] at heq
        rw [heq, hpath_lift, liftBlockDT_eval]
        have hb := hsub (e.2.eval (blockSlice x i))
        dsimp only [randExpCost] at hb
        linarith [hb]
      have hsum_le : S.expect (fun tg =>
          (seqExpWithCont (liftBlockDT i tg) fun b => seqExpComposeTree S (k b)).expect
            fun tr => (dtPathCost tr x : ℝ)) ≤
          S.expect (fun tg => (dtPathCost tg (blockSlice x i) : ℝ) +
            max (dtDepth (k false) : ℝ) (dtDepth (k true) : ℝ) * c) :=
        FinDist.expect_le_expect S hpt
      have hsplit : S.expect (fun tg => (dtPathCost tg (blockSlice x i) : ℝ) +
            max (dtDepth (k false) : ℝ) (dtDepth (k true) : ℝ) * c) =
          randExpCost S (blockSlice x i) +
            max (dtDepth (k false) : ℝ) (dtDepth (k true) : ℝ) * c := by
        dsimp only [randExpCost, FinDist.expect]
        have hs1 := S.sum_one
        have hfl : ∀ L : List (ℝ × QueryDT m Bool),
            (L.map fun e => e.1 * ((dtPathCost e.2 (blockSlice x i) : ℝ) +
              max (dtDepth (k false) : ℝ) (dtDepth (k true) : ℝ) * c)).sum =
            (L.map fun e => e.1 * (dtPathCost e.2 (blockSlice x i) : ℝ)).sum +
              (L.map Prod.fst).sum *
                (max (dtDepth (k false) : ℝ) (dtDepth (k true) : ℝ) * c) := by
          intro L
          induction L with
          | nil => simp
          | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring
        rw [hfl S.entries, hs1, one_mul]
      have hbound : S.expect (fun tg => (dtPathCost tg (blockSlice x i) : ℝ) +
            max (dtDepth (k false) : ℝ) (dtDepth (k true) : ℝ) * c) ≤
          c + max (dtDepth (k false) : ℝ) (dtDepth (k true) : ℝ) * c := by
        rw [hsplit]
        linarith [hScost (blockSlice x i) (hx i)]
      have hdepth_eq : (dtDepth (.branch i k) : ℝ) * c =
          c + max (dtDepth (k false) : ℝ) (dtDepth (k true) : ℝ) * c := by
        dsimp only [dtDepth]
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_max]
        ring
      rw [hdepth_eq]
      exact le_trans hsum_le hbound

private theorem seqExpComposeTree_eventProb_zeroErr {n m : Nat} {g : PromiseBool m}
    (S : RandDT m Bool)
    (hSerr : ∀ z, g.dom z → S.relErrProb g.promiseRel z ≤ 0)
    (x : Assignment (n * m)) (hx : ∀ i : Fin n, g.dom (blockSlice x i))
    (P : Bool → Bool) :
    ∀ t : QueryDT n Bool,
      (seqExpComposeTree S t).eventProb P x =
        if P (t.eval fun i => g.val (blockSlice x i)) then 1 else 0
  | .leaf b => by
      dsimp only [seqExpComposeTree, RandDT.eventProb, FinDist.prob, PNP.QueryTFNP.QueryDT.eval]
      simp only [FinDist.expect_pure]
      by_cases hp : P b = true <;> simp [hp, PNP.QueryTFNP.QueryDT.eval]
  | .branch i k => by
      dsimp only [seqExpComposeTree, RandDT.eventProb, FinDist.prob, PNP.QueryTFNP.QueryDT.eval]
      rw [distExpect_bind, FinDist.expect_map]
      have h0err := randDT_zero_relErr_eval_eq S (hx i) (hSerr (blockSlice x i) (hx i))
      have hstep : ∀ e ∈ S.entries,
          e.1 * (seqExpWithCont (liftBlockDT i e.2) fun b => seqExpComposeTree S (k b)).expect
            (fun tr => if P (tr.eval x) then 1 else 0) =
          e.1 * (if P ((k (g.val (blockSlice x i))).eval fun j => g.val (blockSlice x j))
            then 1 else 0) := by
        intro e he
        rcases h0err e he with he0 | heval
        · simp [he0]
        · have hevp := seqExpWithCont_eventProb (fun b => seqExpComposeTree S (k b)) P x
            (liftBlockDT i e.2)
          dsimp only [RandDT.eventProb, FinDist.prob] at hevp
          rw [hevp, liftBlockDT_eval, heval]
          have ih := seqExpComposeTree_eventProb_zeroErr S hSerr x hx P (k (g.val (blockSlice x i)))
          dsimp only [RandDT.eventProb, FinDist.prob] at ih
          rw [ih]
      have hcongr : S.expect (fun tg =>
          (seqExpWithCont (liftBlockDT i tg) fun b => seqExpComposeTree S (k b)).expect
            fun tr => if P (tr.eval x) then 1 else 0) =
          S.expect (fun _ =>
            if P ((k (g.val (blockSlice x i))).eval fun j => g.val (blockSlice x j))
              then (1 : ℝ) else 0) := by
        dsimp only [FinDist.expect]
        exact congrArg List.sum (List.map_congr_left hstep)
      rw [hcongr, S.expect_const]
      rfl

/-- Question-A composition upper bound: for **any** `f : PromiseBool n` with
`HasPromiseRandDTDepth f (1 / 6) d_f`, composing with `whichGapOr m` yields
`HasPromiseRandDTDepth (f.compose (whichGapOr m)) (1 / 3) (30 * d_f)` (`O(BPP(f))` with zero
logarithmic overhead!). -/
theorem whichGapOr_compose_bpp_le {n m d_f : Nat} (hm : 0 < m) (hdiv : 2 ∣ m)
    {f : PromiseBool n} (hf : HasPromiseRandDTDepth f (1 / 6) d_f) :
    HasPromiseRandDTDepth (f.compose (whichGapOr m)) (1 / 3) (30 * d_f) := by
  classical
  obtain ⟨Tf, hTfd, hTfe⟩ := (hasPromiseRandDTDepth_iff f (1 / 6) d_f (by norm_num)).mp hf
  obtain ⟨S, hScost, hSerr⟩ := expRandDT_whichGapOr_zero_error_le_five hm hdiv
  let Tcomp : RandDT (n * (2 * m)) Bool := distBind Tf (seqExpComposeTree S)
  have hexp : HasPromiseExpRandDT (f.compose (whichGapOr m)) (1 / 6) (5 * (d_f : ℝ)) := by
    refine ⟨Tcomp, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨hxg, _⟩ := hx
      dsimp only [randExpCost, Tcomp]
      rw [distExpect_bind]
      have hpt : ∀ e ∈ Tf.entries,
          (seqExpComposeTree S e.2).expect (fun tr => (dtPathCost tr x : ℝ)) ≤
            5 * (d_f : ℝ) := by
        intro e he
        have h1 := seqExpComposeTree_expCost_le S (by norm_num : (0 : ℝ) ≤ 5)
          hScost hSerr x hxg e.2
        have hd : (dtDepth e.2 : ℝ) ≤ (d_f : ℝ) :=
          Nat.cast_le.mpr (le_trans (Tf.dtDepth_le_depth e he) hTfd)
        have hmul : (dtDepth e.2 : ℝ) * 5 ≤ 5 * (d_f : ℝ) := by linarith
        exact le_trans h1 hmul
      exact le_trans (FinDist.expect_le_expect Tf hpt) (le_of_eq (Tf.expect_const _))
    · obtain ⟨hxg, hxf⟩ := hx
      dsimp only [RandDT.relErrProb, Tcomp]
      rw [distExpect_bind]
      let y : Assignment n := fun i => (whichGapOr m).val (blockSlice x i)
      have hcongr : Tf.expect (fun t =>
          (seqExpComposeTree S t).expect fun tr =>
            if (f.compose (whichGapOr m)).promiseRel x (tr.eval x) then (0 : ℝ) else 1) =
          Tf.expect fun t => if t.eval y != f.val y then (1 : ℝ) else 0 := by
        refine Tf.expect_congr fun e _ => ?_
        have hevp := seqExpComposeTree_eventProb_zeroErr S hSerr x hxg
          (fun b => b != f.val y) e.2
        dsimp only [RandDT.eventProb, FinDist.prob] at hevp
        have hleft : ((seqExpComposeTree S e.2).expect fun tr =>
            if (f.compose (whichGapOr m)).promiseRel x (tr.eval x) then (0 : ℝ) else 1) =
            (seqExpComposeTree S e.2).expect fun tr =>
              if tr.eval x != f.val y then (1 : ℝ) else 0 := by
          refine (seqExpComposeTree S e.2).expect_congr fun et _ => ?_
          have hiff : (f.compose (whichGapOr m)).promiseRel x (et.2.eval x) ↔
              et.2.eval x = f.val y :=
            ⟨fun h => h ⟨hxg, hxf⟩, fun heq _ => heq⟩
          by_cases htv : et.2.eval x = f.val y
          · rw [ite_eq_left_iff.mpr (fun hc => absurd (hiff.mpr htv) hc),
              ite_eq_right_iff.mpr (fun hc => by simp [htv] at hc)]
          · rw [ite_eq_right_iff.mpr (fun hc => absurd (hiff.mp hc) htv),
              ite_eq_left_iff.mpr (fun hc => by
                exfalso; apply hc; simp [htv])]
        rw [hleft, hevp]
      rw [hcongr]
      exact hTfe y hxf
  have htrunc := hasPromiseExpRandDT_truncate (by positivity : (0 : ℝ) ≤ 5 * (d_f : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 6) hexp (30 * d_f)
  obtain ⟨T, hTd, hTe⟩ := (hasPromiseRandDTDepth_iff _ _ _ (by positivity)).mp htrunc
  refine (hasPromiseRandDTDepth_iff (f.compose (whichGapOr m)) (1 / 3) (30 * d_f)
    (by norm_num)).mpr ⟨T, hTd, fun x hx => ?_⟩
  have hbound : 1 / 6 + 5 * (d_f : ℝ) / ((30 * d_f : Nat) + 1 : ℝ) ≤ 1 / 3 := by
    have hden : (0 : ℝ) < ((30 * d_f : Nat) + 1 : ℝ) := by positivity
    rw [← sub_nonneg]
    have hcalc : (1 / 3 : ℝ) - (1 / 6 + 5 * (d_f : ℝ) / ((30 * d_f : Nat) + 1 : ℝ)) =
        (1 : ℝ) / (6 * ((30 * d_f : Nat) + 1 : ℝ)) := by
      push_cast
      have hne : (30 * (d_f : ℝ) + 1) ≠ 0 := by positivity
      field_simp
      ring
    rw [hcalc]
    positivity
  exact le_trans (hTe x hx) hbound

/-! ## Section 3: Exact Binomial Ratios, `Fact 6`, & `PostBPP_{1/n}(GapMaj)` -/

private theorem succ_mul_choose_succ :
    ∀ M k : Nat, (k + 1) * (M + 1).choose (k + 1) = (M + 1) * M.choose k
  | 0, 0 => by simp
  | 0, k + 1 => by simp [Nat.choose_eq_zero_of_lt]
  | M + 1, 0 => by simp [Nat.choose_one_right]
  | M + 1, k + 1 => by
      have ih1 := succ_mul_choose_succ M k
      have ih2 := succ_mul_choose_succ M (k + 1)
      rw [Nat.choose_succ_succ (M + 1) (k + 1)]
      have hstep : (k + 1 + 1) * ((M + 1).choose (k + 1) + (M + 1).choose (k + 1 + 1)) =
          ((k + 1) * (M + 1).choose (k + 1) + (k + 1 + 1) * (M + 1).choose (k + 1 + 1)) +
            (M + 1).choose (k + 1) := by ring
      rw [hstep, ih1, ih2, ← Nat.mul_add (M + 1), ← Nat.choose_succ_succ M k]
      ring

private theorem mul_choose_pred {M r : Nat} (hr : r ≤ M) :
    (M + 1) * M.choose r = (M + 1 - r) * (M + 1).choose r := by
  rw [← Nat.choose_symm hr, ← Nat.choose_symm (by omega : r ≤ M + 1),
    show M + 1 - r = (M - r) + 1 by omega]
  exact (succ_mul_choose_succ M (M - r)).symm

private theorem choose_mono_le_half {N k : Nat} (hk : 2 * (k + 1) ≤ N) :
    N.choose k ≤ N.choose (k + 1) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have h1 := succ_mul_choose_succ M k
  have h2 := mul_choose_pred (by omega : k ≤ M)
  have hmul : (k + 1) * (M + 1).choose (k + 1) = (M + 1 - k) * (M + 1).choose k := h1.trans h2
  have hle : k + 1 ≤ M + 1 - k := by omega
  have hcmp : (k + 1) * (M + 1).choose k ≤ (k + 1) * (M + 1).choose (k + 1) := by
    rw [hmul]
    exact Nat.mul_le_mul_right _ hle
  exact Nat.le_of_mul_le_mul_left hcmp (Nat.succ_pos k)

private theorem choose_mono_range {N a b : Nat} (hab : a ≤ b) (hb : 2 * b ≤ N) :
    N.choose a ≤ N.choose b := by
  induction b with
  | zero =>
      have : a = 0 := by omega
      subst this; exact le_rfl
  | succ b ih =>
      rcases Nat.lt_or_eq_of_le hab with hlt | rfl
      · exact Nat.le_trans (ih (by omega) (by omega)) (choose_mono_le_half hb)
      · exact le_rfl

private theorem choose_drop_var_upper (r : Nat) :
    ∀ t : Nat, t ≤ r → 3 ^ t * ((3 * r - t).choose r) ≤ 2 ^ t * ((3 * r).choose r)
  | 0, _ => by simp
  | t + 1, ht => by
      have ih := choose_drop_var_upper r t (by omega)
      let M := 3 * r - (t + 1)
      have hr_le : r ≤ M := by omega
      have hpred := mul_choose_pred hr_le
      have hMeq : M + 1 = 3 * r - t := by omega
      have hineq : 3 * (M + 1 - r) ≤ 2 * (M + 1) := by omega
      have hmul : (M + 1) * (3 ^ (t + 1) * (M.choose r)) ≤
          (M + 1) * (2 ^ (t + 1) * ((3 * r).choose r)) := by
        calc (M + 1) * (3 ^ (t + 1) * (M.choose r))
            = 3 ^ (t + 1) * ((M + 1) * M.choose r) := by ring
          _ = 3 ^ (t + 1) * ((M + 1 - r) * (M + 1).choose r) := by rw [hpred]
          _ = (3 * (M + 1 - r)) * (3 ^ t * ((3 * r - t).choose r)) := by
              rw [hMeq, pow_succ']; ring
          _ ≤ (2 * (M + 1)) * (2 ^ t * ((3 * r).choose r)) :=
              Nat.mul_le_mul hineq ih
          _ = (M + 1) * (2 ^ (t + 1) * ((3 * r).choose r)) := by
              rw [pow_succ']; ring
      exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos M)

private theorem choose_drop_var_lower (r : Nat) :
    ∀ t : Nat, 7 * t ≤ 3 * r →
      2 ^ t * ((3 * r).choose r) ≤ 9 ^ t * ((3 * r - t).choose (r - t))
  | 0, _ => by simp
  | t + 1, ht => by
      have ih := choose_drop_var_lower r t (by omega)
      let M := 3 * r - (t + 1)
      let k := r - (t + 1)
      have hMeq : M + 1 = 3 * r - t := by omega
      have hkeq : k + 1 = r - t := by omega
      have hstep := succ_mul_choose_succ M k
      have hineq : 2 * (M + 1) ≤ 9 * (k + 1) := by omega
      have hmul : (M + 1) * (2 ^ (t + 1) * ((3 * r).choose r)) ≤
          (M + 1) * (9 ^ (t + 1) * (M.choose k)) := by
        calc (M + 1) * (2 ^ (t + 1) * ((3 * r).choose r))
            = 2 * (M + 1) * (2 ^ t * ((3 * r).choose r)) := by
                rw [pow_succ']; ring
          _ ≤ 9 * (k + 1) * (9 ^ t * ((3 * r - t).choose (r - t))) :=
              Nat.mul_le_mul hineq ih
          _ = 9 ^ (t + 1) * ((k + 1) * (M + 1).choose (k + 1)) := by
              rw [hkeq, hMeq, pow_succ']; ring
          _ = 9 ^ (t + 1) * ((M + 1) * M.choose k) := by rw [hstep]
          _ = (M + 1) * (9 ^ (t + 1) * (M.choose k)) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos M)

/-- **`Fact 6` (BGKW '20 `GapMaj` Conjunction Ratio):**
For every `0 < m` with `3 ∣ m`, every subcube `c : Subcube m α` of width `w := c.fixed.length ≤ m / 7`,
and every `z : Bool`, `subcubeProb (gapMajDist m hm hdiv z) c ≤ 3^w * subcubeProb (gapMajDist m hm hdiv (!z)) c`. -/
theorem fact6_gapMaj_conjunction_ratio {m : Nat} (hm : 0 < m) (hdiv : 3 ∣ m)
    {α : Type} (c : Subcube m α) (hw : c.fixed.length ≤ m / 7) (z : Bool) :
    subcubeProb (gapMajDist m hm hdiv z) c ≤
      (3 : ℝ) ^ c.fixed.length * subcubeProb (gapMajDist m hm hdiv (!z)) c := by
  obtain ⟨r, rfl⟩ := hdiv
  have hrpos : 0 < r := by omega
  have hwr : c.fixed.length ≤ r := by omega
  have h7w : 7 * c.fixed.length ≤ 3 * r := by omega
  have hnum_lt : 0 < (3 * r).choose r := Nat.choose_pos (by omega)
  have hden_pos : (0 : ℝ) < ((3 * r).choose r : ℝ) := Nat.cast_pos.mpr hnum_lt
  rw [gapMajDist_subcubeProb_eq_choose hrpos hm ⟨r, rfl⟩ c hwr z,
    gapMajDist_subcubeProb_eq_choose hrpos hm ⟨r, rfl⟩ c hwr (!z)]
  have hadd := subcubePosCount_add_negCount c
  have hhalf : 2 * r ≤ 3 * r - c.fixed.length := by omega
  have hup_mono : (3 * r - c.fixed.length).choose
      (r - if z then subcubeNegCount c else subcubePosCount c) ≤
      (3 * r - c.fixed.length).choose r :=
    choose_mono_range (by omega) hhalf
  have hlo_mono : (3 * r - c.fixed.length).choose (r - c.fixed.length) ≤
      (3 * r - c.fixed.length).choose
        (r - if !z then subcubeNegCount c else subcubePosCount c) := by
    have hhalf_b : 2 * (r - if !z then subcubeNegCount c else subcubePosCount c) ≤
        3 * r - c.fixed.length := by omega
    apply choose_mono_range
    · cases z <;> simp <;> omega
    · exact hhalf_b
  have hup := choose_drop_var_upper r c.fixed.length hwr
  have hlo := choose_drop_var_lower r c.fixed.length h7w
  have hcomb : 3 ^ c.fixed.length *
      (3 * r - c.fixed.length).choose
        (r - if z then subcubeNegCount c else subcubePosCount c) ≤
      9 ^ c.fixed.length *
      (3 * r - c.fixed.length).choose
        (r - if !z then subcubeNegCount c else subcubePosCount c) := by
    have h1 := Nat.mul_le_mul_left (3 ^ c.fixed.length) hup_mono
    have h2 := Nat.le_trans h1 hup
    have h3 := Nat.le_trans h2 hlo
    exact Nat.le_trans h3 (Nat.mul_le_mul_left (9 ^ c.fixed.length) hlo_mono)
  have h9eq : 9 ^ c.fixed.length = 3 ^ c.fixed.length * 3 ^ c.fixed.length := by
    rw [← Nat.mul_pow]
  rw [h9eq, Nat.mul_assoc] at hcomb
  have hnat : (3 * r - c.fixed.length).choose
      (r - if z then subcubeNegCount c else subcubePosCount c) ≤
      3 ^ c.fixed.length *
      (3 * r - c.fixed.length).choose
        (r - if !z then subcubeNegCount c else subcubePosCount c) :=
    Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos (by decide))
  have hreal : (((3 * r - c.fixed.length).choose
      (r - if z then subcubeNegCount c else subcubePosCount c) : Nat) : ℝ) ≤
      (3 : ℝ) ^ c.fixed.length *
      (((3 * r - c.fixed.length).choose
        (r - if !z then subcubeNegCount c else subcubePosCount c) : Nat) : ℝ) := by
    exact_mod_cast hnat
  have hdiv_le := div_le_div_of_nonneg_right hreal (le_of_lt hden_pos)
  simpa [mul_div_assoc] using hdiv_le

/-- Combining `Fact 5` and `Fact 6`: `PostBPP_{1/n}(GapMaj_m) = Ω(log n)`
(`m / 7 < d ∨ n - 1 ≤ 3 ^ d`). -/
theorem postBPP_gapMaj_omega_log {m n d : Nat} (hm : 0 < m) (hdiv : 3 ∣ m) (hn : 2 ≤ n)
    (hpost : HasPostBPPDepth (gapMaj m) (1 / (n : ℝ)) d) :
    m / 7 < d ∨ n - 1 ≤ 3 ^ d := by
  by_cases hdm : m / 7 < d
  · exact Or.inl hdm
  · right
    have hle : d ≤ m / 7 := Nat.le_of_not_lt hdm
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hε0 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    have hε1 : (1 : ℝ) / (n : ℝ) < 1 := by
      rw [div_lt_one hnpos]
      exact_mod_cast (by omega : 1 < n)
    obtain ⟨c, z, hwid, hpos, hineq⟩ := fact5_conjunction_extraction hε0 hε1
      (gapMajDist_supported m hm hdiv false) (gapMajDist_supported m hm hdiv true) hpost
    have hratio := fact6_gapMaj_conjunction_ratio hm hdiv c (le_trans hwid hle) z
    have hnot_eq : (if z then gapMajDist m hm hdiv false else gapMajDist m hm hdiv true) =
        gapMajDist m hm hdiv (!z) := by cases z <;> rfl
    have hz_eq : (if z then gapMajDist m hm hdiv true else gapMajDist m hm hdiv false) =
        gapMajDist m hm hdiv z := by cases z <;> rfl
    rw [hz_eq] at hpos
    rw [hnot_eq, hz_eq] at hineq
    have hpos_not : 0 < subcubeProb (gapMajDist m hm hdiv (!z)) c := by
      by_contra hle0
      have h0 : subcubeProb (gapMajDist m hm hdiv (!z)) c ≤ 0 := le_of_not_gt hle0
      have hnn : 0 ≤ subcubeProb (gapMajDist m hm hdiv (!z)) c := by
        dsimp only [subcubeProb]
        exact list_sum_nonneg_of_all fun r hr => by
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
          exact mul_nonneg ((gapMajDist m hm hdiv (!z)).nonneg e he)
            (by by_cases hm : c.mem e.2 = true <;> simp [hm])
      have heq0 : subcubeProb (gapMajDist m hm hdiv (!z)) c = 0 := le_antisymm h0 hnn
      rw [heq0, mul_zero] at hratio
      linarith
    have hcomb : (1 - 1 / (n : ℝ)) * subcubeProb (gapMajDist m hm hdiv (!z)) c ≤
        (1 / (n : ℝ)) * ((3 : ℝ) ^ c.fixed.length * subcubeProb (gapMajDist m hm hdiv (!z)) c) :=
      le_trans hineq (mul_le_mul_of_nonneg_left hratio hε0)
    have hcancel : 1 - 1 / (n : ℝ) ≤ (1 / (n : ℝ)) * (3 : ℝ) ^ c.fixed.length := by
      by_contra hlt
      have hlt' : (1 / (n : ℝ)) * (3 : ℝ) ^ c.fixed.length < 1 - 1 / (n : ℝ) := lt_of_not_ge hlt
      nlinarith
    have hmul_n : (n : ℝ) - 1 ≤ (3 : ℝ) ^ c.fixed.length := by
      have hstep := mul_le_mul_of_nonneg_left hcancel (le_of_lt hnpos)
      have hne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
      have hL : (n : ℝ) * (1 - 1 / (n : ℝ)) = (n : ℝ) - 1 := by field_simp
      have hR : (n : ℝ) * ((1 / (n : ℝ)) * (3 : ℝ) ^ c.fixed.length) = (3 : ℝ) ^ c.fixed.length := by
        field_simp
      rw [hL, hR] at hstep
      exact hstep
    have hpow_le : (3 : ℝ) ^ c.fixed.length ≤ (3 : ℝ) ^ d :=
      pow_le_pow_right₀ (by norm_num) hwid
    have hleR : ((n - 1 : Nat) : ℝ) ≤ ((3 ^ d : Nat) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast
      linarith
    exact_mod_cast hleR

/-! ## Section 4: Piecewise-`ℚ` Decay `[P2-BGKW20-E2-UPPER]` & `Xor_n` Fourier Parity -/

private theorem rat_bernoulli_pow {x : ℚ} (hx : 0 ≤ x) :
    ∀ k : Nat, 1 + (k : ℚ) * x ≤ (1 + x) ^ k
  | 0 => by simp
  | k + 1 => by
      have ih := rat_bernoulli_pow hx k
      have hx1 : 0 ≤ 1 + x := by linarith
      have hmul : (1 + x) * (1 + (k : ℚ) * x) ≤ (1 + x) ^ (k + 1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left ih hx1
      have hkx : 0 ≤ (k : ℚ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg x)
      have hid : 1 + ((k + 1 : Nat) : ℚ) * x ≤ (1 + x) * (1 + (k : ℚ) * x) := by
        push_cast; linarith
      exact le_trans hid hmul

/-- **Piecewise-`ℚ` `[BGKW20-E2]` & `[P2-BGKW20-E2-UPPER]` Decay Bound:**
For every `n ≥ 2` and rational `u ≥ 1` satisfying `u ^ 4 ≤ n`,
`(1 - 1 / u) ^ ((n + 1) / 2) ≤ 1 / 4`, proved piecewise purely in `ℚ` with zero real exponentials
(`n ∈ {2, 3, 4}` directly; `n ∈ {5, 6}`, `7 ≤ n ≤ 10`, and `n ≥ 11` via `(1 + 1 / u)^{-⌈n/2⌉}`). -/
theorem bgkw20_e2_piecewise_rat_decay {n : Nat} (hn : 2 ≤ n) {u : ℚ} (hu1 : 1 ≤ u)
    (hu4 : u ^ 4 ≤ (n : ℚ)) :
    (1 - 1 / u) ^ ((n + 1) / 2) ≤ 1 / 4 := by
  have hupos : (0 : ℚ) < u := lt_of_lt_of_le (by norm_num) hu1
  have h1mu_nn : 0 ≤ 1 - 1 / u := by
    have : 1 / u ≤ 1 := div_le_one_of_le₀ hu1 (le_of_lt hupos)
    linarith
  have h1mu_le1 : 1 - 1 / u ≤ 1 := by
    have : 0 ≤ 1 / u := by positivity
    linarith
  have hk_pos : 1 ≤ (n + 1) / 2 := by omega
  by_cases hn3 : n ≤ 3
  · have hlt : u < 4 / 3 := by
      by_contra hge
      have h43 : (4 / 3 : ℚ) ≤ u := le_of_not_gt hge
      have hp := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 4 / 3) h43 4
      have h256 : (256 / 81 : ℚ) ≤ (n : ℚ) := by
        calc (256 / 81 : ℚ) = (4 / 3 : ℚ) ^ 4 := by norm_num
          _ ≤ u ^ 4 := hp
          _ ≤ (n : ℚ) := hu4
      have h3 : (n : ℚ) ≤ 3 := by exact_mod_cast hn3
      linarith
    have hsub : 1 - 1 / u ≤ 1 / 4 := by
      have hmul : (3 / 4 : ℚ) * u ≤ 1 := by linarith
      have hdiv : 3 / 4 ≤ 1 / u := by
        rw [le_div_iff₀ hupos]
        linarith
      linarith
    have hpow1 : (1 - 1 / u) ^ ((n + 1) / 2) ≤ (1 - 1 / u) ^ 1 :=
      pow_le_pow_of_le_one h1mu_nn h1mu_le1 hk_pos
    rw [pow_one] at hpow1
    exact le_trans hpow1 hsub
  · by_cases hn4 : n = 4
    · subst hn4
      have hlt : u < 2 := by
        by_contra hge
        have hp := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 2) (le_of_not_gt hge) 4
        have h16 : (16 : ℚ) ≤ 4 := by
          calc (16 : ℚ) = (2 : ℚ) ^ 4 := by norm_num
            _ ≤ u ^ 4 := hp
            _ ≤ ((4 : Nat) : ℚ) := hu4
        norm_num at h16
      have hsub : 1 - 1 / u ≤ 1 / 2 := by
        have hdiv : 1 / 2 ≤ 1 / u := by
          rw [le_div_iff₀ hupos]
          linarith
        linarith
      have hpow2 : (1 - 1 / u) ^ ((4 + 1) / 2) ≤ (1 / 2 : ℚ) ^ 2 := by
        simpa only [show (4 + 1) / 2 = 2 by decide] using pow_le_pow_left₀ h1mu_nn hsub 2
      linarith [show (1 / 2 : ℚ) ^ 2 = 1 / 4 by norm_num]
    · have hn5 : 5 ≤ n := by omega
      have h1pu_pos : 0 < 1 + 1 / u := by positivity
      have hinv_le : 1 - 1 / u ≤ (1 + 1 / u)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ h1pu_pos]
        have : (1 - 1 / u) * (1 + 1 / u) = 1 - (1 / u) ^ 2 := by ring
        nlinarith [sq_nonneg (1 / u)]
      have hpow_inv : (1 - 1 / u) ^ ((n + 1) / 2) ≤ ((1 + 1 / u) ^ ((n + 1) / 2))⁻¹ := by
        rw [← inv_pow]
        exact pow_le_pow_left₀ h1mu_nn hinv_le ((n + 1) / 2)
      refine le_trans hpow_inv ?_
      have hpow_pos : 0 < (1 + 1 / u) ^ ((n + 1) / 2) := pow_pos h1pu_pos _
      rw [inv_eq_one_div, div_le_iff₀ hpow_pos]
      suffices hmain : (4 : ℚ) ≤ (1 + 1 / u) ^ ((n + 1) / 2) by linarith
      by_cases hn6 : n ≤ 6
      · have hk3 : (n + 1) / 2 = 3 := by omega
        rw [hk3]
        have hlt : u < 8 / 5 := by
          by_contra hge
          have hp := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 8 / 5) (le_of_not_gt hge) 4
          have h4096 : (4096 / 625 : ℚ) ≤ (n : ℚ) := by
            calc (4096 / 625 : ℚ) = (8 / 5 : ℚ) ^ 4 := by norm_num
              _ ≤ u ^ 4 := hp
              _ ≤ (n : ℚ) := hu4
          have h6 : (n : ℚ) ≤ 6 := by exact_mod_cast hn6
          linarith
        have hge13 : (13 / 8 : ℚ) ≤ 1 + 1 / u := by
          have : 5 / 8 ≤ 1 / u := by rw [le_div_iff₀ hupos]; linarith
          linarith
        have hp3 := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 13 / 8) hge13 3
        linarith [show (4 : ℚ) ≤ (13 / 8 : ℚ) ^ 3 by norm_num]
      · by_cases hn10 : n ≤ 10
        · have hk4 : 4 ≤ (n + 1) / 2 := by omega
          have hlt : u < 2 := by
            by_contra hge
            have hp := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 2) (le_of_not_gt hge) 4
            have h16 : (16 : ℚ) ≤ (n : ℚ) := by
              calc (16 : ℚ) = (2 : ℚ) ^ 4 := by norm_num
                _ ≤ u ^ 4 := hp
                _ ≤ (n : ℚ) := hu4
            have h10 : (n : ℚ) ≤ 10 := by exact_mod_cast hn10
            linarith
          have hge32 : (3 / 2 : ℚ) ≤ 1 + 1 / u := by
            have : 1 / 2 ≤ 1 / u := by rw [le_div_iff₀ hupos]; linarith
            linarith
          have hge1 : 1 ≤ 1 + 1 / u := by linarith
          have hp4 := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 3 / 2) hge32 4
          have hmon := pow_le_pow_right₀ hge1 hk4
          linarith [show (4 : ℚ) ≤ (3 / 2 : ℚ) ^ 4 by norm_num]
        · have hn11 : 11 ≤ n := by omega
          have hbern := rat_bernoulli_pow (by positivity : (0 : ℚ) ≤ 1 / u) ((n + 1) / 2)
          have hn3_gt : (16 * 81 : ℚ) < (n : ℚ) ^ 3 := by
            have hnR : (11 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn11
            have hp := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 11) hnR 3
            linarith [show (16 * 81 : ℚ) < (11 : ℚ) ^ 3 by norm_num]
          have h6u_lt : 6 * u < (n : ℚ) := by
            have hn_pos : (0 : ℚ) < (n : ℚ) := by positivity
            have hpow_lt : (6 * u) ^ 4 < (n : ℚ) ^ 4 := by
              calc (6 * u) ^ 4 = (16 * 81 : ℚ) * u ^ 4 := by ring
                _ ≤ (16 * 81 : ℚ) * (n : ℚ) := mul_le_mul_of_nonneg_left hu4 (by norm_num)
                _ < (n : ℚ) ^ 3 * (n : ℚ) := mul_lt_mul_of_pos_right hn3_gt hn_pos
                _ = (n : ℚ) ^ 4 := by ring
            by_contra hge
            have hpow_ge := pow_le_pow_left₀ (le_of_lt hn_pos) (le_of_not_gt hge) 4
            linarith
          have h2k : (n : ℚ) ≤ 2 * (((n + 1) / 2 : Nat) : ℚ) := by
            exact_mod_cast (by omega : n ≤ 2 * ((n + 1) / 2))
          have hk_mul : 3 * u < (((n + 1) / 2 : Nat) : ℚ) := by linarith
          have hterm : (3 : ℚ) ≤ (((n + 1) / 2 : Nat) : ℚ) * (1 / u) := by
            rw [mul_one_div, le_div_iff₀ hupos]
            linarith
          linarith

/-- Explicit Cold-P2 `[P2-BGKW20-E2-UPPER]` refutation: `(1 + 1 / u)^(-⌈n/2⌉) ≤ 1 / 4` fails
at `n = 2` (`u = 1`), `n = 3` (`u = 5/4`), and `n = 4` (`u = 4/3`). -/
theorem bgkw20_e2_inv_upper_fails_small_n :
    ((1 : ℚ) ≤ 1 ∧ (1 : ℚ) ^ 4 ≤ (2 : ℚ) ∧ (1 / 4 : ℚ) < (1 + 1 / (1 : ℚ))⁻¹ ^ ((2 + 1) / 2)) ∧
    ((1 : ℚ) ≤ 5 / 4 ∧ (5 / 4 : ℚ) ^ 4 ≤ (3 : ℚ) ∧
      (1 / 4 : ℚ) < (1 + 1 / (5 / 4 : ℚ))⁻¹ ^ ((3 + 1) / 2)) ∧
    ((1 : ℚ) ≤ 4 / 3 ∧ (4 / 3 : ℚ) ^ 4 ≤ (4 : ℚ) ∧
      (1 / 4 : ℚ) < (1 + 1 / (4 / 3 : ℚ))⁻¹ ^ ((4 + 1) / 2)) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩⟩

/-- Product of `n` independent finite distributions over `Fin n → α`. -/
def finVecDist {α : Type} : (n : Nat) → (Fin n → FinDist α) → FinDist (Fin n → α)
  | 0, _ => FinDist.pure Fin.elim0
  | n + 1, F =>
      distBind (F 0) fun x₀ =>
        (finVecDist n fun i => F i.succ).map fun xs => Fin.cons x₀ xs

/-- Product expectation identity for `finVecDist`:
`(finVecDist n F).expect (fun v => ∏ i, h i (v i)) = ∏ i, (F i).expect (h i)`. -/
theorem finVecDist_expect_prod {α : Type} :
    ∀ (n : Nat) (F : Fin n → FinDist α) (g : Fin n → α → ℝ),
      (finVecDist n F).expect (fun v => ∏ i : Fin n, g i (v i)) =
        ∏ i : Fin n, (F i).expect (g i)
  | 0, F, g => by
      simp [finVecDist]
  | n + 1, F, g => by
      dsimp only [finVecDist]
      rw [distExpect_bind]
      have hinner : ∀ x₀ : α,
          ((finVecDist n fun i => F i.succ).map fun xs => Fin.cons x₀ xs).expect
            (fun v => ∏ i : Fin (n + 1), g i (v i)) =
          g 0 x₀ * ∏ i : Fin n, (F i.succ).expect (g i.succ) := by
        intro x₀
        rw [FinDist.expect_map]
        have hrew : (finVecDist n fun i => F i.succ).expect
            (fun xs => ∏ i : Fin (n + 1), g i ((Fin.cons x₀ xs : Fin (n + 1) → α) i)) =
            (finVecDist n fun i => F i.succ).expect
              (fun xs => g 0 x₀ * ∏ i : Fin n, g i.succ (xs i)) := by
          refine (finVecDist n fun i => F i.succ).expect_congr fun e _ => ?_
          rw [Fin.prod_univ_succ (fun i : Fin (n + 1) =>
            g i ((Fin.cons x₀ e.2 : Fin (n + 1) → α) i))]
          simp only [Fin.cons_zero, Fin.cons_succ]
        rw [hrew, FinDist.expect_const_mul,
          finVecDist_expect_prod n (fun i => F i.succ) (fun i => g i.succ)]
      have houter : (F 0).expect (fun x₀ =>
          ((finVecDist n fun i => F i.succ).map fun xs => Fin.cons x₀ xs).expect
            (fun v => ∏ i : Fin (n + 1), g i (v i))) =
          (F 0).expect (fun x₀ => g 0 x₀ * ∏ i : Fin n, (F i.succ).expect (g i.succ)) :=
        (F 0).expect_congr fun e _ => hinner e.2
      rw [houter]
      have hmulR : (F 0).expect (fun x₀ => g 0 x₀ * ∏ i : Fin n, (F i.succ).expect (g i.succ)) =
          (F 0).expect (g 0) * ∏ i : Fin n, (F i.succ).expect (g i.succ) := by
        rw [mul_comm, ← (F 0).expect_const_mul]
        exact (F 0).expect_congr fun _ _ => mul_comm _ _
      rw [hmulR, ← Fin.prod_univ_succ (fun i => (F i).expect (g i))]

private def allAssignList : (n : Nat) → List (Assignment n)
  | 0 => [Fin.elim0]
  | n + 1 =>
      (allAssignList n).map (Fin.cons false) ++ (allAssignList n).map (Fin.cons true)

private theorem allAssignList_length : ∀ n : Nat, (allAssignList n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
      simp [allAssignList, allAssignList_length n, Nat.pow_succ, Nat.mul_two]

private theorem allAssignList_xor_cons (n : Nat) (b : Bool) (y : Assignment n) :
    xorFn (n + 1) (Fin.cons b y) = xor (b) (xorFn n y) := by
  classical
  have hwt : hammingWt (Fin.cons b y : Assignment (n + 1)) =
      (if b = true then 1 else 0) + hammingWt y := by
    have hw1 : hammingWt (Fin.cons b y : Assignment (n + 1)) =
        ∑ i : Fin (n + 1), if (Fin.cons b y : Assignment (n + 1)) i = true then 1 else 0 :=
      Finset.card_filter _ _
    have hw2 : hammingWt y = ∑ i : Fin n, if y i = true then 1 else 0 := Finset.card_filter _ _
    rw [hw1, hw2, Fin.sum_univ_succ]
    simp [Fin.cons_zero, Fin.cons_succ]
  dsimp only [xorFn]
  rw [hwt]
  rcases Nat.mod_two_eq_zero_or_one (hammingWt y) with hmod | hmod <;>
    cases b <;> simp [Nat.add_mod, hmod]

private theorem allAssignList_xor_count :
    ∀ (n : Nat), 1 ≤ n → ∀ (z : Bool),
      ((allAssignList n).filter fun y => xorFn n y == z).length = 2 ^ (n - 1)
  | 0, hn, _ => by omega
  | 1, _, z => by
      cases z <;> decide
  | n + 2, _, z => by
      have hf : ((allAssignList (n + 1)).filter ((fun y => xorFn (n + 2) y == z) ∘ Fin.cons false)).length =
          2 ^ n := by
        have heq : (allAssignList (n + 1)).filter ((fun y => xorFn (n + 2) y == z) ∘ Fin.cons false) =
            (allAssignList (n + 1)).filter fun y => xorFn (n + 1) y == z :=
          List.filter_congr fun y _ => by simp [Function.comp_apply, allAssignList_xor_cons]
        rw [heq]
        exact allAssignList_xor_count (n + 1) (by omega) z
      have ht : ((allAssignList (n + 1)).filter ((fun y => xorFn (n + 2) y == z) ∘ Fin.cons true)).length =
          2 ^ n := by
        have heq : (allAssignList (n + 1)).filter ((fun y => xorFn (n + 2) y == z) ∘ Fin.cons true) =
            (allAssignList (n + 1)).filter fun y => xorFn (n + 1) y == (!z) :=
          List.filter_congr fun y _ => by
            simp only [Function.comp_apply, allAssignList_xor_cons]
            cases xorFn (n + 1) y <;> cases z <;> rfl
        rw [heq]
        exact allAssignList_xor_count (n + 1) (by omega) (!z)
      rw [show allAssignList (n + 2) =
          (allAssignList (n + 1)).map (Fin.cons false) ++ (allAssignList (n + 1)).map (Fin.cons true)
        from rfl]
      rw [List.filter_append, List.length_append, List.filter_map, List.filter_map,
        List.length_map, List.length_map, hf, ht]
      simp [Nat.pow_succ, Nat.mul_two]

private theorem allAssignList_fourier_sums :
    ∀ (n : Nat) (a : Fin n → ℝ),
      ((allAssignList n).map fun y =>
        ∏ i : Fin n, (1 + a i * (if y i then (-1 : ℝ) else 1))).sum = (2 : ℝ) ^ n ∧
      ((allAssignList n).map fun y =>
        (if xorFn n y then (-1 : ℝ) else 1) *
          ∏ i : Fin n, (1 + a i * (if y i then (-1 : ℝ) else 1))).sum =
        (2 : ℝ) ^ n * ∏ i : Fin n, a i
  | 0, a => by
      simp [allAssignList, xorFn, hammingWt]
  | n + 1, a => by
      obtain ⟨ihP, ihQ⟩ := allAssignList_fourier_sums n (fun i => a i.succ)
      dsimp only [allAssignList]
      rw [List.map_append, List.sum_append, List.map_append, List.sum_append,
        List.map_map, List.map_map, List.map_map, List.map_map]
      have hP0 : ((allAssignList n).map ((fun y : Assignment (n + 1) =>
          ∏ i : Fin (n + 1), (1 + a i * (if y i then (-1 : ℝ) else 1))) ∘ Fin.cons false)).sum =
          (1 + a 0) * (2 : ℝ) ^ n := by
        have hrew : ((allAssignList n).map ((fun y : Assignment (n + 1) =>
            ∏ i : Fin (n + 1), (1 + a i * (if y i then (-1 : ℝ) else 1))) ∘ Fin.cons false)) =
            (allAssignList n).map fun y : Assignment n =>
              (1 + a 0) * ∏ i : Fin n, (1 + a i.succ * (if y i then (-1 : ℝ) else 1)) := by
          refine List.map_congr_left fun y _ => ?_
          simp only [Function.comp_apply, Fin.prod_univ_succ]
          simp
        rw [hrew]
        have hfl : ∀ L : List (Assignment n),
            (L.map fun y => (1 + a 0) * ∏ i : Fin n,
              (1 + a i.succ * (if y i then (-1 : ℝ) else 1))).sum =
            (1 + a 0) * (L.map fun y => ∏ i : Fin n,
              (1 + a i.succ * (if y i then (-1 : ℝ) else 1))).sum := by
          intro L
          induction L with
          | nil => simp
          | cons y ys ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
        rw [hfl, ihP]
      have hP1 : ((allAssignList n).map ((fun y : Assignment (n + 1) =>
          ∏ i : Fin (n + 1), (1 + a i * (if y i then (-1 : ℝ) else 1))) ∘ Fin.cons true)).sum =
          (1 - a 0) * (2 : ℝ) ^ n := by
        have hrew : ((allAssignList n).map ((fun y : Assignment (n + 1) =>
            ∏ i : Fin (n + 1), (1 + a i * (if y i then (-1 : ℝ) else 1))) ∘ Fin.cons true)) =
            (allAssignList n).map fun y : Assignment n =>
              (1 - a 0) * ∏ i : Fin n, (1 + a i.succ * (if y i then (-1 : ℝ) else 1)) := by
          refine List.map_congr_left fun y _ => ?_
          simp only [Function.comp_apply, Fin.prod_univ_succ]
          simp [sub_eq_add_neg]
        rw [hrew]
        have hfl : ∀ L : List (Assignment n),
            (L.map fun y => (1 - a 0) * ∏ i : Fin n,
              (1 + a i.succ * (if y i then (-1 : ℝ) else 1))).sum =
            (1 - a 0) * (L.map fun y => ∏ i : Fin n,
              (1 + a i.succ * (if y i then (-1 : ℝ) else 1))).sum := by
          intro L
          induction L with
          | nil => simp
          | cons y ys ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
        rw [hfl, ihP]
      have hQ0 : ((allAssignList n).map ((fun y : Assignment (n + 1) =>
          (if xorFn (n + 1) y then (-1 : ℝ) else 1) *
            ∏ i : Fin (n + 1), (1 + a i * (if y i then (-1 : ℝ) else 1))) ∘ Fin.cons false)).sum =
          (1 + a 0) * ((2 : ℝ) ^ n * ∏ i : Fin n, a i.succ) := by
        have hrew : ((allAssignList n).map ((fun y : Assignment (n + 1) =>
            (if xorFn (n + 1) y then (-1 : ℝ) else 1) *
              ∏ i : Fin (n + 1), (1 + a i * (if y i then (-1 : ℝ) else 1))) ∘ Fin.cons false)) =
            (allAssignList n).map fun y : Assignment n =>
              (1 + a 0) * ((if xorFn n y then (-1 : ℝ) else 1) *
                ∏ i : Fin n, (1 + a i.succ * (if y i then (-1 : ℝ) else 1))) := by
          refine List.map_congr_left fun y _ => ?_
          simp only [Function.comp_apply, allAssignList_xor_cons, Bool.false_xor, Fin.prod_univ_succ]
          simp [mul_left_comm]
        rw [hrew]
        have hfl : ∀ L : List (Assignment n),
            (L.map fun y => (1 + a 0) * ((if xorFn n y then (-1 : ℝ) else 1) *
              ∏ i : Fin n, (1 + a i.succ * (if y i then (-1 : ℝ) else 1)))).sum =
            (1 + a 0) * (L.map fun y => (if xorFn n y then (-1 : ℝ) else 1) *
              ∏ i : Fin n, (1 + a i.succ * (if y i then (-1 : ℝ) else 1))).sum := by
          intro L
          induction L with
          | nil => simp
          | cons y ys ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
        rw [hfl, ihQ]
      have hQ1 : ((allAssignList n).map ((fun y : Assignment (n + 1) =>
          (if xorFn (n + 1) y then (-1 : ℝ) else 1) *
            ∏ i : Fin (n + 1), (1 + a i * (if y i then (-1 : ℝ) else 1))) ∘ Fin.cons true)).sum =
          -(1 - a 0) * ((2 : ℝ) ^ n * ∏ i : Fin n, a i.succ) := by
        have hrew : ((allAssignList n).map ((fun y : Assignment (n + 1) =>
            (if xorFn (n + 1) y then (-1 : ℝ) else 1) *
              ∏ i : Fin (n + 1), (1 + a i * (if y i then (-1 : ℝ) else 1))) ∘ Fin.cons true)) =
            (allAssignList n).map fun y : Assignment n =>
              -(1 - a 0) * ((if xorFn n y then (-1 : ℝ) else 1) *
                ∏ i : Fin n, (1 + a i.succ * (if y i then (-1 : ℝ) else 1))) := by
          refine List.map_congr_left fun y _ => ?_
          simp only [Function.comp_apply, allAssignList_xor_cons, Bool.true_xor, Fin.prod_univ_succ]
          cases xorFn n y <;> simp <;> ring
        rw [hrew]
        have hfl : ∀ L : List (Assignment n),
            (L.map fun y => -(1 - a 0) * ((if xorFn n y then (-1 : ℝ) else 1) *
              ∏ i : Fin n, (1 + a i.succ * (if y i then (-1 : ℝ) else 1)))).sum =
            -(1 - a 0) * (L.map fun y => (if xorFn n y then (-1 : ℝ) else 1) *
              ∏ i : Fin n, (1 + a i.succ * (if y i then (-1 : ℝ) else 1))).sum := by
          intro L
          induction L with
          | nil => simp
          | cons y ys ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
        rw [hfl, ihQ]
      constructor
      · rw [hP0, hP1, pow_succ]; ring
      · rw [hQ0, hQ1, Fin.prod_univ_succ, pow_succ]; ring

/-- Uniform finite distribution over `xorFn⁻¹(z)` when `1 ≤ n`. -/
noncomputable def uniformXorDist (n : Nat) (hn : 1 ≤ n) (z : Bool) : FinDist (Assignment n) :=
  let sup := (allAssignList n).filter fun y => xorFn n y == z
  { entries := sup.map fun y => (((2 ^ (n - 1) : Nat) : ℝ)⁻¹, y)
    nonneg := fun e he => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
      exact inv_nonneg.mpr (Nat.cast_nonneg _)
    sum_one := by
      rw [List.map_map]
      have hsum : (sup.map (Prod.fst ∘ fun y => (((2 ^ (n - 1) : Nat) : ℝ)⁻¹, y))).sum =
          (sup.length : ℝ) * (((2 ^ (n - 1) : Nat) : ℝ)⁻¹) := by
        clear * -
        induction sup with
        | nil => simp
        | cons _ xs ih =>
            simp only [List.map_cons, Function.comp_apply, List.sum_cons, List.length_cons, ih]
            push_cast; ring
      rw [hsum, allAssignList_xor_count n hn z]
      exact mul_inv_cancel₀ (by positivity) }

/-- Exact `Xor_n` Fourier character expectation identity:
under `uniformXorDist n hn z`, `E_y[∏ i, (1 + a_i (-1)^{y_i})] = 1 + (if z then -1 else 1) ∏ a_i`. -/
theorem uniformXorDist_fourier_expect {n : Nat} (hn : 1 ≤ n) (z : Bool) (a : Fin n → ℝ) :
    (uniformXorDist n hn z).expect (fun y =>
      ∏ i : Fin n, (1 + a i * (if y i then (-1 : ℝ) else 1))) =
      1 + (if z then (-1 : ℝ) else 1) * ∏ i : Fin n, a i := by
  dsimp only [FinDist.expect, uniformXorDist]
  rw [List.map_map]
  let f : Assignment n → ℝ := fun y => ∏ i : Fin n, (1 + a i * (if y i then (-1 : ℝ) else 1))
  have hsum_filter : (((allAssignList n).filter fun y => xorFn n y == z).map
      ((fun e : ℝ × Assignment n => e.1 * f e.2) ∘
        fun y => (((2 ^ (n - 1) : Nat) : ℝ)⁻¹, y))).sum =
      (((2 ^ (n - 1) : Nat) : ℝ)⁻¹) *
        (((allAssignList n).filter fun y => xorFn n y == z).map f).sum := by
    have hfl : ∀ L : List (Assignment n),
        (L.map ((fun e : ℝ × Assignment n => e.1 * f e.2) ∘
          fun y => (((2 ^ (n - 1) : Nat) : ℝ)⁻¹, y))).sum =
        (((2 ^ (n - 1) : Nat) : ℝ)⁻¹) * (L.map f).sum := by
      intro L
      induction L with
      | nil => simp
      | cons y ys ih => simp only [List.map_cons, Function.comp_apply, List.sum_cons, ih]; ring
    exact hfl _
  have hsplit : ∀ L : List (Assignment n),
      2 * ((L.filter fun y => xorFn n y == z).map f).sum =
        (L.map f).sum + (if z then (-1 : ℝ) else 1) *
          (L.map fun y => (if xorFn n y then (-1 : ℝ) else 1) * f y).sum := by
    intro L
    induction L with
    | nil => simp
    | cons y ys ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        cases hxy : xorFn n y <;> cases hz : z <;> simp_all <;> linarith
  obtain ⟨hP, hQ⟩ := allAssignList_fourier_sums n a
  have hL := hsplit (allAssignList n)
  rw [hP, hQ] at hL
  have h2pow : (2 : ℝ) ^ n = 2 * ((2 ^ (n - 1) : Nat) : ℝ) := by
    rw [show n = (n - 1) + 1 by omega, pow_succ']
    push_cast; ring
  have hval : (((allAssignList n).filter fun y => xorFn n y == z).map f).sum =
      ((2 ^ (n - 1) : Nat) : ℝ) * (1 + (if z then (-1 : ℝ) else 1) * ∏ i : Fin n, a i) := by
    rw [h2pow] at hL
    linarith
  rw [hsum_filter, hval, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-! ## Section 5: `Theorem 3` (`PostBPP(Xor ◦ GapMaj^n) > (1/14) n log_2 n`) -/

/-- Project a global subcube `c : Subcube (n * m) α` onto block `i : Fin n`. -/
def blockSubcube {n m : Nat} {α : Type} (c : Subcube (n * m) α) (i : Fin n) : Subcube m Unit where
  fixed := (List.finRange m).filter fun j => decide (blockIdx i j ∈ c.fixed)
  fixed_nodup := (List.nodup_finRange m).filter _
  assign := fun j => c.assign (blockIdx i j)
  val := ()

/-- A joined block assignment `joinBlocks hm xs` lies in `c` iff each block `xs i` lies in
`blockSubcube c i`. -/
theorem blockSubcube_mem_iff {n m : Nat} (hm : 0 < m) {α : Type} (c : Subcube (n * m) α)
    (xs : Fin n → Assignment m) :
    c.mem (joinBlocks hm xs) = true ↔ ∀ i : Fin n, (blockSubcube c i).mem (xs i) = true := by
  dsimp only [Subcube.mem, blockSubcube]
  simp only [List.all_eq_true, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · intro h i j hj
    have := h (blockIdx i j) hj
    simpa [joinBlocks, unblockFst_blockIdx hm i j, unblockSnd_blockIdx hm i j] using this
  · intro h k hk
    have hblk := h (unblockFst hm k) (unblockSnd hm k) (by simpa [blockIdx_unblock hm k] using hk)
    simpa [joinBlocks, blockIdx_unblock hm k] using hblk

/-- The sum of block-projected conjunction widths `(blockSubcube c i).fixed.length` is at most
the global width `c.fixed.length`. -/
theorem blockSubcube_sum_width_le {n m : Nat} {α : Type} (c : Subcube (n * m) α) :
    (∑ i : Fin n, (blockSubcube c i).fixed.length) ≤ c.fixed.length := by
  classical
  have hm_eq : ∀ i : Fin n, (blockSubcube c i).fixed.length =
      (Finset.univ.filter fun j : Fin m => blockIdx i j ∈ c.fixed).card := fun i => by
    have hnd : ((List.finRange m).filter fun j => decide (blockIdx i j ∈ c.fixed)).Nodup :=
      (List.nodup_finRange m).filter _
    have hto : ((List.finRange m).filter fun j => decide (blockIdx i j ∈ c.fixed)).toFinset =
        Finset.univ.filter fun j : Fin m => blockIdx i j ∈ c.fixed := by
      ext j; simp
    rw [← hto, List.toFinset_card_of_nodup hnd]
    rfl
  simp_rw [hm_eq]
  have hm0 : ∀ i : Fin n, (Finset.univ.filter fun j : Fin m => blockIdx i j ∈ c.fixed).card =
      (Finset.univ.filter fun p : Fin n × Fin m => p.1 = i ∧ blockIdx p.1 p.2 ∈ c.fixed).card := by
    intro i
    refine Finset.card_bij (fun j _ => (i, j)) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp hj).2⟩
    · intro j₁ _ j₂ _ heq; exact (Prod.ext_iff.mp heq).2
    · intro p hp
      obtain ⟨_, rfl, hp2⟩ := Finset.mem_filter.mp hp
      exact ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2⟩, rfl⟩
  simp_rw [hm0]
  rw [← Finset.card_biUnion]
  · have hbij : (Finset.univ.biUnion fun i : Fin n =>
        Finset.univ.filter fun p : Fin n × Fin m => p.1 = i ∧ blockIdx p.1 p.2 ∈ c.fixed).card ≤
        c.fixed.toFinset.card := by
      refine Finset.card_le_card_of_injOn (fun p => blockIdx p.1 p.2) ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and] at hp
        obtain ⟨_, hp'⟩ := hp
        exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (Finset.mem_filter.mp hp').2.2)
      · intro p _ q _ heq
        have hval := congrArg Fin.val heq
        dsimp only [blockIdx] at hval
        have hmpos : 0 < m := Fin.pos p.2
        have hq1 : p.1.val = q.1.val := by
          have := congrArg (· / m) hval
          rw [Nat.mul_comm p.1.val m, Nat.mul_comm q.1.val m,
            Nat.mul_add_div hmpos, Nat.mul_add_div hmpos,
            Nat.div_eq_of_lt p.2.isLt, Nat.div_eq_of_lt q.2.isLt] at this
          omega
        have hq2 : p.2.val = q.2.val := by
          have := congrArg (· % m) hval
          rw [Nat.mul_comm p.1.val m, Nat.mul_comm q.1.val m,
            Nat.mul_add_mod, Nat.mul_add_mod,
            Nat.mod_eq_of_lt p.2.isLt, Nat.mod_eq_of_lt q.2.isLt] at this
          exact this
        exact Prod.ext (Fin.ext hq1) (Fin.ext hq2)
    exact le_trans hbij (List.toFinset_card_le _)
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hpi hpj
    have hi := (Finset.mem_filter.mp hpi).2.1
    have hj := (Finset.mem_filter.mp hpj).2.1
    exact hij (hi.symm.trans hj)

/-- Hard mixture distribution `D_z` over `(Xor_n ◦ GapMaj_m^n)⁻¹(z)` (`1 ≤ n`, `0 < m`, `3 ∣ m`). -/
noncomputable def xorGapMajDist (n m : Nat) (hn : 1 ≤ n) (hm : 0 < m) (hdiv : 3 ∣ m)
    (z : Bool) : FinDist (Assignment (n * m)) :=
  distBind (uniformXorDist n hn z) fun y =>
    (finVecDist n fun i => gapMajDist m hm hdiv (y i)).map (joinBlocks hm)

private theorem xorGapMajDist_supported {n m : Nat} (hn : 1 ≤ n) (hm : 0 < m) (hdiv : 3 ∣ m)
    (z : Bool) :
    FinDistSupportedOnVal (xorGapMajDist n m hn hm hdiv z)
      ((PromiseBool.ofTotal (xorFn n)).compose (gapMaj m)) z := by
  intro e he
  right
  dsimp only [xorGapMajDist, distBind] at he
  obtain ⟨ey, hey, hmap⟩ := List.mem_flatMap.mp he
  obtain ⟨ex, hex, rfl⟩ := List.mem_map.mp hmap
  obtain ⟨exs, hexs, rfl⟩ := List.mem_map.mp hex
  have hy_xor : xorFn n ey.2 = z := by
    dsimp only [uniformXorDist] at hey
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hey
    exact beq_iff_eq.mp (List.mem_filter.mp hy).2
  have hxs_mem : ∀ i : Fin n, ∃ w, (w, exs.2 i) ∈ (gapMajDist m hm hdiv (ey.2 i)).entries := by
    intro i
    have hrec : ∀ (k : Nat) (F : Fin k → FinDist (Assignment m)) (ev : ℝ × (Fin k → Assignment m)),
        ev ∈ (finVecDist k F).entries → ∀ j : Fin k, ∃ w, (w, ev.2 j) ∈ (F j).entries := by
      intro k
      induction k with
      | zero => intro _ _ _ j; exact Fin.elim0 j
      | succ k ihk =>
          intro F ev hev j
          dsimp only [finVecDist, distBind] at hev
          obtain ⟨e₀, he₀, hm₁⟩ := List.mem_flatMap.mp hev
          obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp hm₁
          obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp he₁
          refine Fin.cases ?_ ?_ j
          · exact ⟨e₀.1, he₀⟩
          · intro j'; exact ihk (fun l => F l.succ) e₂ he₂ j'
    exact hrec n (fun l => gapMajDist m hm hdiv (ey.2 l)) exs hexs i
  have hdom_all : ∀ i : Fin n,
      (gapMaj m).dom (blockSlice (joinBlocks hm exs.2) i) ∧
      (gapMaj m).val (blockSlice (joinBlocks hm exs.2) i) = ey.2 i := by
    intro i
    rw [blockSlice_joinBlocks hm exs.2 i]
    obtain ⟨w, hw⟩ := hxs_mem i
    rcases gapMajDist_supported m hm hdiv (ey.2 i) (w, exs.2 i) hw with hw0 | ⟨hd, hv⟩
    · exfalso
      dsimp only [gapMajDist] at hw
      obtain ⟨_, _, hweq⟩ := List.mem_map.mp hw
      have hlen_ne : (Finset.univ.filter fun x : Assignment m =>
          hammingWt x = if ey.2 i then 2 * (m / 3) else m / 3).toList.length ≠ 0 := by
        intro h0
        have hp := (gapMajDist m hm hdiv (ey.2 i)).sum_one
        dsimp only [gapMajDist] at hp
        have hnil : (Finset.univ.filter fun x : Assignment m =>
            hammingWt x = if ey.2 i then 2 * (m / 3) else m / 3).toList = [] :=
          List.eq_nil_of_length_eq_zero h0
        simp [hnil] at hp
      have hne : ((Finset.univ.filter fun x : Assignment m =>
          hammingWt x = if ey.2 i then 2 * (m / 3) else m / 3).toList.length : ℝ)⁻¹ ≠ 0 :=
        inv_ne_zero (Nat.cast_ne_zero.mpr hlen_ne)
      exact hne ((congrArg Prod.fst hweq).trans hw0)
    · exact ⟨hd, hv⟩
  refine ⟨⟨fun i => (hdom_all i).1, trivial⟩, ?_⟩
  dsimp only [PromiseBool.compose, PromiseBool.ofTotal]
  have hveq : (fun i => (gapMaj m).val (blockSlice (joinBlocks hm exs.2) i)) = ey.2 :=
    funext fun i => (hdom_all i).2
  rw [hveq, hy_xor]

private theorem xorGapMajDist_subcubeProb_eq {n m : Nat} (hn : 1 ≤ n) (hm : 0 < m)
    (hdiv : 3 ∣ m) (z : Bool) {α : Type} (c : Subcube (n * m) α) :
    subcubeProb (xorGapMajDist n m hn hm hdiv z) c =
      (uniformXorDist n hn z).expect fun y =>
        ∏ i : Fin n, subcubeProb (gapMajDist m hm hdiv (y i)) (blockSubcube c i) := by
  dsimp only [subcubeProb, xorGapMajDist]
  rw [distExpect_bind]
  refine (uniformXorDist n hn z).expect_congr fun ey _ => ?_
  rw [FinDist.expect_map]
  have hcongr : (finVecDist n fun i => gapMajDist m hm hdiv (ey.2 i)).expect
      (fun xs => if c.mem (joinBlocks hm xs) then (1 : ℝ) else 0) =
      (finVecDist n fun i => gapMajDist m hm hdiv (ey.2 i)).expect
        (fun xs => ∏ i : Fin n, if (blockSubcube c i).mem (xs i) then (1 : ℝ) else 0) := by
    refine (finVecDist n fun i => gapMajDist m hm hdiv (ey.2 i)).expect_congr fun exs _ => ?_
    by_cases hmem : c.mem (joinBlocks hm exs.2) = true
    · have hall := (blockSubcube_mem_iff hm c exs.2).mp hmem
      simp only [hmem, ↓reduceIte]
      symm
      exact Finset.prod_eq_one fun i _ => by simp [hall i]
    · have hnot : ¬ ∀ i : Fin n, (blockSubcube c i).mem (exs.2 i) = true :=
        fun hall => hmem ((blockSubcube_mem_iff hm c exs.2).mpr hall)
      obtain ⟨i₀, hi₀⟩ := not_forall.mp hnot
      simp only [hmem, Bool.false_eq_true, ↓reduceIte]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  rw [hcongr]
  exact finVecDist_expect_prod (n := n) (fun i => gapMajDist m hm hdiv (ey.2 i))
    (fun i x => if (blockSubcube c i).mem x then (1 : ℝ) else 0)

/-- **`Theorem 3` (BGKW '20 `PostBPP(Xor ◦ GapMaj^n) > (1/14) n log_2 n`, `[BGKW20-E2]`):**
For `2 ≤ n`, `0 < m`, `3 ∣ m`, `Nat.clog 2 n ≤ m`, any `PostBPP_{1/3}` tree for
`(PromiseBool.ofTotal (xorFn n)).compose (gapMaj m)` has depth strictly greater than
`(n : ℝ) * Real.logb 2 (n : ℝ) / 14`. -/
theorem theorem3_postBPP_xor_gapMaj_gt_logb {n m d : Nat} (hn : 2 ≤ n) (hm : 0 < m)
    (hdiv : 3 ∣ m) (hlogm : Nat.clog 2 n ≤ m)
    (hpost : HasPostBPPDepth ((PromiseBool.ofTotal (xorFn n)).compose (gapMaj m)) (1 / 3) d) :
    (n : ℝ) * Real.logb 2 (n : ℝ) / 14 < (d : ℝ) := by
  by_contra hnot
  have hd_le : (d : ℝ) ≤ (n : ℝ) * Real.logb 2 (n : ℝ) / 14 := le_of_not_gt hnot
  have hn1 : 1 ≤ n := by omega
  obtain ⟨c, z₀, hwid, hpos, hineq⟩ := fact5_conjunction_extraction (by norm_num) (by norm_num)
    (xorGapMajDist_supported hn1 hm hdiv false) (xorGapMajDist_supported hn1 hm hdiv true) hpost
  have hcw : (c.fixed.length : ℝ) ≤ (n : ℝ) * Real.logb 2 (n : ℝ) / 14 :=
    le_trans (Nat.cast_le.mpr hwid) hd_le
  let ci : Fin n → Bool → ℝ := fun i b => subcubeProb (gapMajDist m hm hdiv b) (blockSubcube c i)
  have hsub_nn : ∀ {α : Type} (D : FinDist (Assignment m)) (sc : Subcube m α), 0 ≤ subcubeProb D sc :=
    fun D sc => list_sum_nonneg_of_all fun r hr => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
      exact mul_nonneg (D.nonneg e he) (by by_cases hm : sc.mem e.2 = true <;> simp [hm])
  let cG : Fin n → ℝ := fun i => (ci i false + ci i true) / 2
  have hcG_nn : ∀ i, 0 ≤ cG i := fun i => by
    have h0 := hsub_nn (gapMajDist m hm hdiv false) (blockSubcube c i)
    have h1 := hsub_nn (gapMajDist m hm hdiv true) (blockSubcube c i)
    change 0 ≤ (ci i false + ci i true) / 2
    linarith
  let pD : ℝ := ∏ i : Fin n, cG i
  have hcD_formula : ∀ z : Bool,
      subcubeProb (xorGapMajDist n m hn1 hm hdiv z) c =
        pD * (1 + (if z then (-1 : ℝ) else 1) *
          ∏ i : Fin n, (if cG i = 0 then 0 else (ci i false - ci i true) / (ci i false + ci i true))) := by
    intro z
    rw [xorGapMajDist_subcubeProb_eq hn1 hm hdiv z c]
    let ai : Fin n → ℝ := fun i =>
      if cG i = 0 then 0 else (ci i false - ci i true) / (ci i false + ci i true)
    have hterm : ∀ (y : Assignment n) (i : Fin n),
        ci i (y i) = cG i * (1 + ai i * (if y i then (-1 : ℝ) else 1)) := by
      intro y i
      by_cases h0 : cG i = 0
      · have hnn0 : 0 ≤ ci i false := hsub_nn _ _
        have hnn1 : 0 ≤ ci i true := hsub_nn _ _
        have hadd0 : ci i false + ci i true = 0 := by dsimp only [cG] at h0; linarith
        have hf0 : ci i false = 0 := by linarith
        have ht0 : ci i true = 0 := by linarith
        cases y i <;> simp [h0, hf0, ht0]
      · have hsum_ne : ci i false + ci i true ≠ 0 := fun hadd =>
          h0 (by dsimp only [cG]; rw [hadd, zero_div])
        cases hyi : y i
        · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, ai, h0]
          dsimp only [cG]
          field_simp; ring
        · simp only [↓reduceIte, mul_neg, mul_one, ai, h0]
          dsimp only [cG]
          field_simp; ring
    have hprod_eq : ∀ y : Assignment n,
        (∏ i : Fin n, ci i (y i)) =
          pD * ∏ i : Fin n, (1 + ai i * (if y i then (-1 : ℝ) else 1)) := by
      intro y
      dsimp only [pD]
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => hterm y i
    have hcongr : (uniformXorDist n hn1 z).expect (fun y => ∏ i : Fin n, ci i (y i)) =
        pD * (uniformXorDist n hn1 z).expect
          (fun y => ∏ i : Fin n, (1 + ai i * (if y i then (-1 : ℝ) else 1))) := by
      rw [← (uniformXorDist n hn1 z).expect_const_mul]
      exact (uniformXorDist n hn1 z).expect_congr fun e _ => hprod_eq e.2
    rw [hcongr, uniformXorDist_fourier_expect hn1 z ai]
  have hpD_pos : 0 < pD := by
    have hpD_nn : 0 ≤ pD := Finset.prod_nonneg fun i _ => hcG_nn i
    by_contra hle0
    have heq0 : pD = 0 := le_antisymm (le_of_not_gt hle0) hpD_nn
    have hboth : subcubeProb (xorGapMajDist n m hn1 hm hdiv z₀) c = 0 := by
      rw [hcD_formula z₀, heq0, zero_mul]
    cases z₀ <;> simp_all
  have hci_pos : ∀ i : Fin n, 0 < cG i := fun i => by
    by_contra hle0
    have heq0 : cG i = 0 := le_antisymm (le_of_not_gt hle0) (hcG_nn i)
    have hprod0 : pD = 0 := Finset.prod_eq_zero (Finset.mem_univ i) heq0
    linarith
  let good : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n => 7 * ((blockSubcube c i).fixed.length : ℝ) ≤ Real.logb 2 (n : ℝ)
  have hgood_card : (n + 1) / 2 ≤ good.card := by
    by_contra hlt
    let bad : Finset (Fin n) := Finset.univ \ good
    have hpart : bad.card + good.card = n := by
      have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) good
      rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    have hbad_ge : (n : ℝ) / 2 < (bad.card : ℝ) := by
      have hbad_nat : n < 2 * bad.card := by omega
      have hbadR : (n : ℝ) < 2 * (bad.card : ℝ) := by exact_mod_cast hbad_nat
      linarith
    have hbad_lt : ∀ i ∈ bad, Real.logb 2 (n : ℝ) / 7 < ((blockSubcube c i).fixed.length : ℝ) := by
      intro i hi
      have hnot_good : ¬ (7 * ((blockSubcube c i).fixed.length : ℝ) ≤ Real.logb 2 (n : ℝ)) := by
        intro hle
        exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩)
      linarith
    have hsum_bad : (bad.card : ℝ) * (Real.logb 2 (n : ℝ) / 7) ≤
        ∑ i ∈ bad, ((blockSubcube c i).fixed.length : ℝ) := by
      have hpt : ∀ i ∈ bad, Real.logb 2 (n : ℝ) / 7 ≤ ((blockSubcube c i).fixed.length : ℝ) :=
        fun i hi => le_of_lt (hbad_lt i hi)
      have := Finset.sum_le_sum hpt
      simpa using this
    have hsum_all : (∑ i ∈ bad, ((blockSubcube c i).fixed.length : ℝ)) ≤
        (∑ i : Fin n, ((blockSubcube c i).fixed.length : ℝ)) :=
      Finset.sum_le_univ_sum_of_nonneg fun i => Nat.cast_nonneg _
    have hlog_pos : 0 < Real.logb 2 (n : ℝ) := by
      rw [Real.logb_pos_iff (by norm_num) (by exact_mod_cast (by omega : 0 < n))]
      exact_mod_cast (by omega : 1 < n)
    have hbad_strict : (n : ℝ) * Real.logb 2 (n : ℝ) / 14 <
        (bad.card : ℝ) * (Real.logb 2 (n : ℝ) / 7) := by
      have : (n : ℝ) * Real.logb 2 (n : ℝ) / 14 = ((n : ℝ) / 2) * (Real.logb 2 (n : ℝ) / 7) := by ring
      rw [this]
      exact mul_lt_mul_of_pos_right hbad_ge (by positivity)
    have htotal_le : (∑ i : Fin n, ((blockSubcube c i).fixed.length : ℝ)) ≤ (c.fixed.length : ℝ) := by
      exact_mod_cast blockSubcube_sum_width_le c
    linarith
  have hgood_bound : ∀ i ∈ good,
      |(if cG i = 0 then 0 else (ci i false - ci i true) / (ci i false + ci i true))| ≤
        ((1 - 1 / ((3 : ℚ) ^ (blockSubcube c i).fixed.length : ℚ) : ℚ) : ℝ) ∧
      ((3 : ℚ) ^ (blockSubcube c i).fixed.length : ℚ) ^ 4 ≤ (n : ℚ) := by
    intro i hi
    have h7w : 7 * ((blockSubcube c i).fixed.length : ℝ) ≤ Real.logb 2 (n : ℝ) :=
      (Finset.mem_filter.mp hi).2
    have hpow2_le_n : 2 ^ (7 * (blockSubcube c i).fixed.length) ≤ n := by
      have hlog : Real.logb 2 ((2 : ℝ) ^ (7 * (blockSubcube c i).fixed.length)) ≤ Real.logb 2 (n : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
        push_cast; exact h7w
      have hleR : ((2 : ℝ) ^ (7 * (blockSubcube c i).fixed.length)) ≤ (n : ℝ) := by
        by_contra hlt
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have h2pow_gt : (n : ℝ) < (2 : ℝ) ^ (7 * (blockSubcube c i).fixed.length) := lt_of_not_ge hlt
        have hlt_log := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hn_pos h2pow_gt
        linarith
      exact_mod_cast hleR
    have h34_le_n : ((3 : ℚ) ^ (blockSubcube c i).fixed.length) ^ 4 ≤ (n : ℚ) := by
      have h81 : 81 ≤ 128 := by decide
      have hnat : (3 ^ (blockSubcube c i).fixed.length) ^ 4 ≤ n := by
        calc (3 ^ (blockSubcube c i).fixed.length) ^ 4
            = 81 ^ (blockSubcube c i).fixed.length := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          _ ≤ 128 ^ (blockSubcube c i).fixed.length := Nat.pow_le_pow_left h81 _
          _ = 2 ^ (7 * (blockSubcube c i).fixed.length) := by
              rw [show (128 : Nat) = 2 ^ 7 by decide, ← pow_mul]
          _ ≤ n := hpow2_le_n
      exact_mod_cast hnat
    have hwm : (blockSubcube c i).fixed.length ≤ m / 7 := by
      have h2n_le : n ≤ 2 ^ m := Nat.le_pow_clog (by decide) n |>.trans (Nat.pow_le_pow_right (by decide) hlogm)
      have hpow_le : 2 ^ (7 * (blockSubcube c i).fixed.length) ≤ 2 ^ m := le_trans hpow2_le_n h2n_le
      have h7m : 7 * (blockSubcube c i).fixed.length ≤ m :=
        (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow_le
      omega
    have hrF := fact6_gapMaj_conjunction_ratio hm hdiv (blockSubcube c i) hwm false
    have hrT := fact6_gapMaj_conjunction_ratio hm hdiv (blockSubcube c i) hwm true
    change subcubeProb (gapMajDist m hm hdiv false) (blockSubcube c i) ≤
      (3 : ℝ) ^ (blockSubcube c i).fixed.length *
        subcubeProb (gapMajDist m hm hdiv true) (blockSubcube c i) at hrF
    change subcubeProb (gapMajDist m hm hdiv true) (blockSubcube c i) ≤
      (3 : ℝ) ^ (blockSubcube c i).fixed.length *
        subcubeProb (gapMajDist m hm hdiv false) (blockSubcube c i) at hrT
    have hcGi := hci_pos i
    have hf0 : 0 < ci i false := by
      by_contra hle
      have hnn : 0 ≤ ci i false := hsub_nn _ _
      have heq0 : ci i false = 0 := le_antisymm (le_of_not_gt hle) hnn
      change ci i true ≤ (3 : ℝ) ^ (blockSubcube c i).fixed.length * ci i false at hrT
      rw [heq0, mul_zero] at hrT
      have hnn1 : 0 ≤ ci i true := hsub_nn _ _
      have ht0 : ci i true = 0 := le_antisymm hrT hnn1
      dsimp only [cG] at hcGi; linarith
    have ht0 : 0 < ci i true := by
      by_contra hle
      have hnn : 0 ≤ ci i true := hsub_nn _ _
      have heq0 : ci i true = 0 := le_antisymm (le_of_not_gt hle) hnn
      change ci i false ≤ (3 : ℝ) ^ (blockSubcube c i).fixed.length * ci i true at hrF
      rw [heq0, mul_zero] at hrF
      dsimp only [cG] at hcGi; linarith
    have hne : cG i ≠ 0 := ne_of_gt hcGi
    let K : ℝ := (3 : ℝ) ^ (blockSubcube c i).fixed.length
    have hKge : 1 ≤ K := one_le_pow₀ (by norm_num)
    have hKpos : 0 < K := by positivity
    have hKne : K ≠ 0 := ne_of_gt hKpos
    have hbd1 : (ci i false - ci i true) / (ci i false + ci i true) ≤ 1 - 1 / K := by
      have hsum_pos : 0 < ci i false + ci i true := add_pos hf0 ht0
      rw [div_le_iff₀ hsum_pos]
      have : ci i false ≤ K * ci i true := hrF
      have hmult : (K * (ci i false - ci i true)) ≤ (K - 1) * (ci i false + ci i true) := by
        nlinarith [mul_nonneg (by linarith : 0 ≤ K - 1) (le_of_lt ht0)]
      have hdiv := div_le_div_of_nonneg_right hmult (le_of_lt hKpos)
      have hid1 : (K - 1) * (ci i false + ci i true) / K = (1 - 1 / K) * (ci i false + ci i true) := by
        field_simp
      have hid2 : K * (ci i false - ci i true) / K = ci i false - ci i true :=
        mul_div_cancel_left₀ _ hKne
      linarith
    have hbd2 : -(1 - 1 / K) ≤ (ci i false - ci i true) / (ci i false + ci i true) := by
      have hsum_pos : 0 < ci i false + ci i true := add_pos hf0 ht0
      rw [le_div_iff₀ hsum_pos]
      have : ci i true ≤ K * ci i false := hrT
      have hmult : -((K - 1) * (ci i false + ci i true)) ≤ K * (ci i false - ci i true) := by
        nlinarith [mul_nonneg (by linarith : 0 ≤ K - 1) (le_of_lt hf0)]
      have hdiv := div_le_div_of_nonneg_right hmult (le_of_lt hKpos)
      have hid1 : -((K - 1) * (ci i false + ci i true)) / K = -(1 - 1 / K) * (ci i false + ci i true) := by
        field_simp
      have hid2 : K * (ci i false - ci i true) / K = ci i false - ci i true :=
        mul_div_cancel_left₀ _ hKne
      linarith
    refine ⟨?_, h34_le_n⟩
    simp only [hne, ↓reduceIte]
    have hcastK : ((1 - 1 / ((3 : ℚ) ^ (blockSubcube c i).fixed.length : ℚ) : ℚ) : ℝ) = 1 - 1 / K := by
      push_cast; rfl
    rw [hcastK]
    exact abs_le.mpr ⟨hbd2, hbd1⟩
  have ha_le1 : ∀ i : Fin n,
      |(if cG i = 0 then 0 else (ci i false - ci i true) / (ci i false + ci i true))| ≤ 1 := by
    intro i
    have hne : cG i ≠ 0 := ne_of_gt (hci_pos i)
    simp only [hne, ↓reduceIte]
    have h0 : 0 ≤ ci i false := hsub_nn _ _
    have h1 : 0 ≤ ci i true := hsub_nn _ _
    have hsum_pos : 0 < ci i false + ci i true := by dsimp only [cG] at *; linarith [hci_pos i]
    rw [abs_div, abs_of_pos hsum_pos, div_le_one hsum_pos]
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  let maxExp := good.sup fun i => (blockSubcube c i).fixed.length
  have hex_good : good.Nonempty := Finset.card_pos.mp (by omega)
  have hmax_mem : ∃ i₀ ∈ good, maxExp = (blockSubcube c i₀).fixed.length :=
    Finset.exists_mem_eq_sup good hex_good fun i => (blockSubcube c i).fixed.length
  obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := hmax_mem
  let u₀ : ℚ := (3 : ℚ) ^ maxExp
  have hu₀_ge1 : 1 ≤ u₀ := one_le_pow₀ (by norm_num)
  have hu₀_pow4 : u₀ ^ 4 ≤ (n : ℚ) := by
    dsimp only [u₀]
    rw [hi₀_eq]
    exact (hgood_bound i₀ hi₀_mem).2
  have hdecayQ : (1 - 1 / u₀) ^ ((n + 1) / 2) ≤ 1 / 4 :=
    bgkw20_e2_piecewise_rat_decay hn hu₀_ge1 hu₀_pow4
  have hdecayR : (1 - 1 / (u₀ : ℝ)) ^ ((n + 1) / 2) ≤ 1 / 4 := by
    have hQ : (((1 - 1 / u₀) ^ ((n + 1) / 2) : ℚ) : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := by
      exact_mod_cast hdecayQ
    simpa using hQ
  have hgood_all : ∀ i ∈ good,
      |(if cG i = 0 then 0 else (ci i false - ci i true) / (ci i false + ci i true))| ≤
        1 - 1 / (u₀ : ℝ) := by
    intro i hi
    have hle_sup : (blockSubcube c i).fixed.length ≤ maxExp :=
      Finset.le_sup (f := fun j => (blockSubcube c j).fixed.length) hi
    have hpow_le : (3 : ℝ) ^ (blockSubcube c i).fixed.length ≤ (u₀ : ℝ) := by
      have : (3 : ℚ) ^ (blockSubcube c i).fixed.length ≤ u₀ :=
        pow_le_pow_right₀ (by norm_num) hle_sup
      exact_mod_cast this
    have h1 := (hgood_bound i hi).1
    have hinv : 1 / (u₀ : ℝ) ≤ 1 / ((3 : ℚ) ^ (blockSubcube c i).fixed.length : ℝ) := by
      have hp1 : (0 : ℝ) < (3 : ℝ) ^ (blockSubcube c i).fixed.length := by positivity
      simpa using one_div_le_one_div_of_le hp1 hpow_le
    have hcast : ((1 - 1 / ((3 : ℚ) ^ (blockSubcube c i).fixed.length : ℚ) : ℚ) : ℝ) =
        1 - 1 / ((3 : ℚ) ^ (blockSubcube c i).fixed.length : ℝ) := by
      push_cast; rfl
    linarith [h1, hcast]
  let ai : Fin n → ℝ := fun i =>
    if cG i = 0 then 0 else (ci i false - ci i true) / (ci i false + ci i true)
  have hprod_good : (∏ i ∈ good, |ai i|) ≤ (1 - 1 / (u₀ : ℝ)) ^ good.card := by
    calc ∏ i ∈ good, |ai i| ≤ ∏ _i ∈ good, (1 - 1 / (u₀ : ℝ)) :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => hgood_all i hi
      _ = (1 - 1 / (u₀ : ℝ)) ^ good.card := Finset.prod_const _
  have hprod_bad : (∏ i ∈ Finset.univ \ good, |ai i|) ≤ 1 := by
    calc ∏ i ∈ Finset.univ \ good, |ai i| ≤ ∏ _i ∈ Finset.univ \ good, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ha_le1 i
      _ = 1 := Finset.prod_const_one
  have h1mu_nnR : 0 ≤ 1 - 1 / (u₀ : ℝ) := by
    have : 1 ≤ (u₀ : ℝ) := by exact_mod_cast hu₀_ge1
    have : 1 / (u₀ : ℝ) ≤ 1 := div_le_one_of_le₀ this (by linarith)
    linarith
  have h1mu_le1R : 1 - 1 / (u₀ : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (u₀ : ℝ) := by
      have : 1 ≤ (u₀ : ℝ) := by exact_mod_cast hu₀_ge1
      positivity
    linarith
  have hpow_mono : (1 - 1 / (u₀ : ℝ)) ^ good.card ≤ (1 - 1 / (u₀ : ℝ)) ^ ((n + 1) / 2) :=
    pow_le_pow_of_le_one h1mu_nnR h1mu_le1R hgood_card
  have hprod_abs : |∏ i : Fin n, ai i| ≤ 1 / 4 := by
    rw [Finset.abs_prod, ← Finset.prod_sdiff (Finset.subset_univ good)]
    have htot_le : (∏ i ∈ Finset.univ \ good, |ai i|) * (∏ i ∈ good, |ai i|) ≤
        1 * (1 - 1 / (u₀ : ℝ)) ^ good.card :=
      mul_le_mul hprod_bad hprod_good (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one
    linarith [htot_le, hpow_mono, hdecayR]
  have hD0_lo : (3 / 4 : ℝ) * pD ≤ subcubeProb (xorGapMajDist n m hn1 hm hdiv false) c := by
    rw [hcD_formula false]
    have hle := (abs_le.mp hprod_abs).1
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    nlinarith
  have hD0_hi : subcubeProb (xorGapMajDist n m hn1 hm hdiv false) c ≤ (5 / 4 : ℝ) * pD := by
    rw [hcD_formula false]
    have hle := (abs_le.mp hprod_abs).2
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    nlinarith
  have hD1_lo : (3 / 4 : ℝ) * pD ≤ subcubeProb (xorGapMajDist n m hn1 hm hdiv true) c := by
    rw [hcD_formula true]
    have hle := (abs_le.mp hprod_abs).2
    simp only [↓reduceIte, neg_mul, one_mul]
    nlinarith
  have hD1_hi : subcubeProb (xorGapMajDist n m hn1 hm hdiv true) c ≤ (5 / 4 : ℝ) * pD := by
    rw [hcD_formula true]
    have hle := (abs_le.mp hprod_abs).1
    simp only [↓reduceIte, neg_mul, one_mul]
    nlinarith
  cases z₀ with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hineq
      linarith
  | true =>
      simp only [↓reduceIte] at hineq
      linarith

/-- `Nat.log 2 n` corollary of `theorem3_postBPP_xor_gapMaj_gt_logb`:
`n * Nat.log 2 n < 14 * d` whenever `2 ≤ n`, `0 < m`, `3 ∣ m`, and `Nat.clog 2 n ≤ m`. -/
theorem theorem3_postBPP_xor_gapMaj_gt_natLog {n m d : Nat} (hn : 2 ≤ n) (hm : 0 < m)
    (hdiv : 3 ∣ m) (hlogm : Nat.clog 2 n ≤ m)
    (hpost : HasPostBPPDepth ((PromiseBool.ofTotal (xorFn n)).compose (gapMaj m)) (1 / 3) d) :
    n * Nat.log 2 n < 14 * d := by
  have hreal := theorem3_postBPP_xor_gapMaj_gt_logb hn hm hdiv hlogm hpost
  have hnat_le_logb : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h2pow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2pow
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  have h1 : ((n * Nat.log 2 n : Nat) : ℝ) < ((14 * d : Nat) : ℝ) := by
    push_cast
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  exact_mod_cast h1

private theorem choose_two_mul_drop_lb (r : Nat) :
    ∀ t : Nat, 2 * t ≤ r → (2 * r).choose r ≤ 3 ^ t * ((2 * r - t).choose r)
  | 0, _ => by simp
  | t + 1, ht => by
      have ih := choose_two_mul_drop_lb r t (by omega)
      let M := 2 * r - (t + 1)
      have hr_le : r ≤ M := by omega
      have hpred := mul_choose_pred hr_le
      have hMeq : M + 1 = 2 * r - t := by omega
      have hineq : M + 1 ≤ 3 * (M + 1 - r) := by omega
      have hmul : (M + 1) * ((2 * r).choose r) ≤ (M + 1) * (3 ^ (t + 1) * (M.choose r)) := by
        calc (M + 1) * ((2 * r).choose r)
            ≤ (3 * (M + 1 - r)) * ((2 * r).choose r) := Nat.mul_le_mul_right _ hineq
          _ ≤ (3 * (M + 1 - r)) * (3 ^ t * ((2 * r - t).choose r)) := Nat.mul_le_mul_left _ ih
          _ = 3 ^ (t + 1) * ((M + 1 - r) * (M + 1).choose r) := by
              rw [hMeq, pow_succ']; ring
          _ = 3 ^ (t + 1) * ((M + 1) * M.choose r) := by rw [hpred]
          _ = (M + 1) * (3 ^ (t + 1) * (M.choose r)) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos M)

private def embedWhichBlock {m : Nat} (hm : 0 < m) (z : Bool) (y : Assignment m) :
    Assignment (2 * m) :=
  joinBlocks hm fun i => if i = (if z then 1 else 0) then y else fun _ => false

private theorem embedWhichBlock_blockIdx {m : Nat} (hm : 0 < m) (z : Bool) (y : Assignment m)
    (i : Fin 2) (j : Fin m) :
    embedWhichBlock hm z y (blockIdx i j) =
      if i = (if z then 1 else 0) then y j else false := by
  have := congrFun (blockSlice_joinBlocks hm
    (fun l => if l = (if z then 1 else 0) then y else fun _ => false) i) j
  dsimp only [embedWhichBlock, blockSlice] at this ⊢
  rw [this]
  split_ifs <;> rfl

private noncomputable def whichGapOrDist (m : Nat) (hm : 0 < m) (hdiv : 2 ∣ m) (z : Bool) :
    FinDist (Assignment (2 * m)) :=
  let sup := (Finset.univ.filter fun y : Assignment m => hammingWt y = m / 2).toList
  { entries := sup.map fun y => ((sup.length : ℝ)⁻¹, embedWhichBlock hm z y)
    nonneg := fun e he => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
      exact inv_nonneg.mpr (Nat.cast_nonneg _)
    sum_one := by
      have hne_list : sup ≠ [] := by
        obtain ⟨r, rfl⟩ := hdiv
        have hw_le : (2 * r) / 2 ≤ 2 * r := by omega
        let witness : Assignment (2 * r) := fun i => decide (i.val < (2 * r) / 2)
        have hwt_wit : hammingWt witness = (2 * r) / 2 := by
          dsimp only [hammingWt, witness]
          have hfin : (Finset.univ.filter fun i : Fin (2 * r) =>
                decide (i.val < (2 * r) / 2) = true) =
              Finset.univ.filter fun i : Fin (2 * r) => i.val < (2 * r) / 2 := by ext i; simp
          have hcard : (Finset.univ.filter fun i : Fin (2 * r) =>
              i.val < (2 * r) / 2).card = (2 * r) / 2 := by
            conv_rhs =>
              rw [← Fintype.card_fin ((2 * r) / 2), ← Finset.card_univ (α := Fin ((2 * r) / 2))]
            refine Finset.card_bij (fun (i : Fin (2 * r)) hi =>
                (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin ((2 * r) / 2)))
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
              (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hw_le⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
          simpa [hfin] using hcard
        exact List.ne_nil_of_mem (Finset.mem_toList.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hwt_wit⟩))
      have hlen_pos : 0 < sup.length := List.length_pos_iff.mpr hne_list
      rw [List.map_map]
      have hfl : ∀ (L : List (Assignment m)) (w : ℝ),
          (L.map (Prod.fst ∘ fun y => (w, embedWhichBlock hm z y))).sum = (L.length : ℝ) * w := by
        intro L w
        induction L with
        | nil => simp
        | cons _ xs ih =>
            simp only [List.map_cons, Function.comp_apply, List.sum_cons, List.length_cons, ih]
            push_cast; ring
      rw [hfl sup (sup.length : ℝ)⁻¹]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hlen_pos)) }

private theorem whichGapOrDist_dom_val {m : Nat} (hm : 0 < m) (hdiv : 2 ∣ m) (z : Bool)
    {e : ℝ × Assignment (2 * m)} (he : e ∈ (whichGapOrDist m hm hdiv z).entries) :
    (whichGapOr m).dom e.2 ∧ (whichGapOr m).val e.2 = z := by
  dsimp only [whichGapOrDist] at he
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
  have hwt : hammingWt y = m / 2 := (Finset.mem_filter.mp (Finset.mem_toList.mp hy)).2
  have hwt0 : hammingWt (fun _ : Fin m => false) = 0 := by
    dsimp only [hammingWt]
    simp
  have hg : ∀ i : Fin 2, (gapOr m).dom (blockSlice (embedWhichBlock hm z y) i) := fun i => by
    dsimp only [embedWhichBlock]
    rw [blockSlice_joinBlocks]
    refine ⟨hm, hdiv, ?_⟩
    by_cases hi : i = (if z then 1 else 0)
    · simp [hi, hwt]
    · simp [hi, hwt0]
  have hval_i : ∀ i : Fin 2, (gapOr m).val (blockSlice (embedWhichBlock hm z y) i) =
      if i = (if z then 1 else 0) then true else false := fun i => by
    have hd := hg i
    have hblk : blockSlice (embedWhichBlock hm z y) i =
        if i = (if z then 1 else 0) then y else fun _ => false := by
      dsimp only [embedWhichBlock]
      exact blockSlice_joinBlocks hm _ i
    by_cases hi : i = (if z then 1 else 0)
    · have hblk' : blockSlice (embedWhichBlock hm z y) i = y := by rw [hblk]; simp [hi]
      have hdomy : (gapOr m).dom y := by rwa [hblk'] at hd
      have hty : (gapOr m).val y = true := (gapOr_val_iff hdomy).2.mpr hwt
      rw [← hi, hblk', hty]
      simp
    · have hblk' : blockSlice (embedWhichBlock hm z y) i = fun _ => false := by rw [hblk]; simp [hi]
      have hdom0 : (gapOr m).dom (fun _ : Fin m => false) := by rwa [hblk'] at hd
      have hf0 : (gapOr m).val (fun _ : Fin m => false) = false := (gapOr_val_iff hdom0).1.mpr hwt0
      rw [hblk', hf0]
      simp [hi]
  have hdom_which : whichFn.dom (fun i => (gapOr m).val (blockSlice (embedWhichBlock hm z y) i)) := by
    dsimp only [whichFn, hammingWt]
    simp only [hval_i]
    cases z <;> decide
  refine ⟨⟨hg, hdom_which⟩, ?_⟩
  dsimp only [whichGapOr, PromiseBool.compose, whichFn]
  simp only [hval_i]
  cases z <;> decide

private theorem randDT_bool_expect_eq_subcubes {k : Nat} (T : RandDT k Bool)
    (D : FinDist (Assignment k)) (b : Bool) :
    D.expect (fun x => T.eventProb (fun o => o == b) x) =
      ((T.entries.flatMap fun e =>
          (dtLeafSubcubes e.2).map fun c => (e.1, c)).map fun pc =>
          if pc.2.val = b then pc.1 * subcubeProb D pc.2 else 0).sum := by
  have hsingle : ∀ (x : Assignment k) (e : ℝ × QueryDT k Bool),
      (if (e.2.eval x == b) = true then e.1 else 0) =
      ((dtLeafSubcubes e.2).map fun c =>
        if c.val = b then if c.mem x then e.1 else 0 else 0).sum := by
    intro x e
    let g : Bool → ℝ := fun o => if o == b then e.1 else 0
    have hsum := dtLeafSubcubes_sum_eval e.2 x g
    have hcongr : (dtLeafSubcubes e.2).map (fun c => if c.mem x then g c.val else 0) =
        (dtLeafSubcubes e.2).map fun c =>
          if c.val = b then if c.mem x then e.1 else 0 else 0 := by
      refine List.map_congr_left fun c _ => ?_
      dsimp only [g]
      by_cases hcv : c.val = b <;> by_cases hcm : c.mem x = true <;> simp [hcv, hcm]
    rw [← hcongr, hsum]
  have hswap : ∀ (L : List (ℝ × QueryDT k Bool)),
      D.expect (fun x => (L.map fun e => if (e.2.eval x == b) = true then e.1 else 0).sum) =
      (L.map fun e => D.expect fun x => if (e.2.eval x == b) = true then e.1 else 0).sum := by
    intro L
    induction L with
    | nil => simp only [List.map_nil, List.sum_nil]; exact D.expect_const 0
    | cons e rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have hadd : D.expect (fun x =>
            (if (e.2.eval x == b) = true then e.1 else 0) +
            (rest.map fun e' => if (e'.2.eval x == b) = true then e'.1 else 0).sum) =
            D.expect (fun x => if (e.2.eval x == b) = true then e.1 else 0) +
            D.expect (fun x =>
              (rest.map fun e' => if (e'.2.eval x == b) = true then e'.1 else 0).sum) := by
          dsimp only [FinDist.expect]; clear * -
          induction D.entries with
          | nil => simp
          | cons d ds ihd => simp only [List.map_cons, List.sum_cons, ihd]; ring
        rw [hadd, ih]
  have hswap_sub : ∀ (p : ℝ) (L : List (Subcube k Bool)),
      D.expect (fun x => (L.map fun c => if c.val = b then if c.mem x then p else 0 else 0).sum) =
      (L.map fun c => if c.val = b then p * subcubeProb D c else 0).sum := by
    intro p L
    induction L with
    | nil => simp only [List.map_nil, List.sum_nil]; exact D.expect_const 0
    | cons c cs ih =>
        simp only [List.map_cons, List.sum_cons]
        have hadd : D.expect (fun x =>
            (if c.val = b then if c.mem x then p else 0 else 0) +
            (cs.map fun c' => if c'.val = b then if c'.mem x then p else 0 else 0).sum) =
            D.expect (fun x => if c.val = b then if c.mem x then p else 0 else 0) +
            D.expect (fun x =>
              (cs.map fun c' => if c'.val = b then if c'.mem x then p else 0 else 0).sum) := by
          dsimp only [FinDist.expect]; clear * -
          induction D.entries with
          | nil => simp
          | cons d ds ihd => simp only [List.map_cons, List.sum_cons, ihd]; ring
        rw [hadd, ih]
        congr 1
        by_cases hcv : c.val = b
        · simp only [hcv, ↓reduceIte, subcubeProb]
          rw [← D.expect_const_mul]
          refine D.expect_congr fun ed _ => ?_
          by_cases hmem : c.mem ed.2 = true <;> simp [hmem]
        · simp only [hcv, ↓reduceIte]; exact D.expect_const 0
  have hLHS : D.expect (fun x => T.eventProb (fun o => o == b) x) =
      (T.entries.map fun e => D.expect fun x =>
        if (e.2.eval x == b) = true then e.1 else 0).sum := by
    rw [← hswap]
    refine D.expect_congr fun ed _ => ?_
    dsimp only [RandDT.eventProb, FinDist.prob, FinDist.expect]
    refine congrArg List.sum (List.map_congr_left fun et _ => ?_)
    by_cases he : (et.2.eval ed.2 == b) = true <;> simp [he]
  rw [hLHS, list_sum_flatMap]
  refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
  rw [List.map_map]
  have hrew : D.expect (fun x => if (e.2.eval x == b) = true then e.1 else 0) =
      D.expect (fun x => ((dtLeafSubcubes e.2).map fun c =>
        if c.val = b then if c.mem x then e.1 else 0 else 0).sum) :=
    D.expect_congr fun ed _ => hsingle ed.2 e
  rw [hrew, hswap_sub]
  rfl

/-- Question-A lower bound contrast: unlike `PostBPP_{1/n}(whichGapOr m) = O(1)` and expected-cost
composition `O(BPP(f))`, non-postselected worst-case `BPP_{1/n}(whichGapOr m)` requires
`Ω(log n)` queries (`m / 4 < d ∨ n ≤ 2 * 3 ^ d`). -/
theorem bpp_whichGapOr_inv_n_omega_log {m n d : Nat} (hm : 0 < m) (hdiv : 2 ∣ m) (hn : 4 ≤ n)
    (hbpp : HasPromiseRandDTDepth (whichGapOr m) (1 / (n : ℝ)) d) :
    m / 4 < d ∨ n ≤ 2 * 3 ^ d := by
  classical
  by_cases hdm : m / 4 < d
  · exact Or.inl hdm
  · right
    have hdle : d ≤ m / 4 := Nat.le_of_not_lt hdm
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    obtain ⟨T, hTdep, hTerr⟩ :=
      (hasPromiseRandDTDepth_iff (whichGapOr m) (1 / (n : ℝ)) d (by positivity)).mp hbpp
    let z₀ : Assignment (2 * m) := fun _ => false
    have hsplit_z₀ : T.eventProb (fun b => b == false) z₀ +
        T.eventProb (fun b => b == true) z₀ = 1 := by
      dsimp only [RandDT.eventProb, FinDist.prob]
      have hadd : ∀ g₁ g₂ : QueryDT (2 * m) Bool → ℝ,
          T.expect g₁ + T.expect g₂ = T.expect fun tr => g₁ tr + g₂ tr := by
        intro g₁ g₂
        dsimp only [FinDist.expect]; clear * -
        induction T.entries with
        | nil => simp
        | cons e rest ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; ring
      rw [hadd]
      refine Eq.trans (T.expect_congr fun e _ => ?_) (T.expect_const 1)
      have hbool : ∀ b : Bool,
          (if (b == false) = true then (1 : ℝ) else 0) +
          (if (b == true) = true then 1 else 0) = 1 := fun b => by cases b <;> norm_num
      exact hbool (e.2.eval z₀)
    let bHit : Bool := if 1 / 2 ≤ T.eventProb (fun b => b == true) z₀ then true else false
    have hbHit_ge : 1 / 2 ≤ T.eventProb (fun b => b == bHit) z₀ := by
      dsimp only [bHit]
      split_ifs with hht
      · exact hht
      · have hlt : T.eventProb (fun b => b == true) z₀ < 1 / 2 := lt_of_not_ge hht
        linarith [hsplit_z₀]
    let D := whichGapOrDist m hm hdiv (!bHit)
    have herr_bnd : D.expect (fun x => T.eventProb (fun b => b == bHit) x) ≤ 1 / (n : ℝ) := by
      have hle_pt : ∀ e ∈ D.entries,
          T.eventProb (fun b => b == bHit) e.2 ≤ 1 / (n : ℝ) := fun e he => by
        obtain ⟨hdom, hval⟩ := whichGapOrDist_dom_val hm hdiv (!bHit) he
        have hrew : T.eventProb (fun b => b == bHit) e.2 =
            T.eventProb (fun b => b != (whichGapOr m).val e.2) e.2 := by
          dsimp only [RandDT.eventProb, FinDist.prob]
          refine T.expect_congr fun t _ => ?_
          rw [hval]
          have hbool : ∀ o : Bool, (o == bHit) = (o != !bHit) := fun o => by
            cases o <;> cases bHit <;> rfl
          simp only [hbool]
        rw [hrew]
        exact hTerr e.2 hdom
      exact le_trans (FinDist.expect_le_expect D fun e he => hle_pt e he)
        (le_of_eq (D.expect_const _))
    let pairs := T.entries.flatMap fun e => (dtLeafSubcubes e.2).map fun c => (e.1, c)
    have hsub_lb : ∀ pc ∈ pairs, pc.2.mem z₀ = true →
        ((3 : ℝ) ^ d)⁻¹ ≤ subcubeProb D pc.2 := by
      intro pc hpc hmem0
      obtain ⟨e, he, hcm⟩ := List.mem_flatMap.mp hpc
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcm
      have hcw : c.fixed.length ≤ d :=
        le_trans (dtLeafSubcubes_width_le e.2 hc) (le_trans (T.dtDepth_le_depth e he) hTdep)
      have hallF : ∀ k ∈ c.fixed, c.assign k = false := fun k hk => by
        dsimp only [Subcube.mem] at hmem0
        have hk' := (List.all_eq_true.mp hmem0) k hk
        simpa [z₀] using beq_iff_eq.mp hk'
      let i₀ : Fin 2 := if !bHit then 1 else 0
      let cb : Subcube m Unit := blockSubcube c i₀
      have hcb_pos : subcubePosCount cb = 0 := by
        dsimp only [subcubePosCount, cb, blockSubcube]
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro j hj
        obtain ⟨hj_fix, hj_assign⟩ := Finset.mem_filter.mp hj
        have hblk := (List.mem_filter.mp (List.mem_toFinset.mp hj_fix)).2
        have hfk := hallF (blockIdx i₀ j) (of_decide_eq_true hblk)
        change c.assign (blockIdx i₀ j) = true at hj_assign
        rw [hfk] at hj_assign
        cases hj_assign
      have hcb_wid : cb.fixed.length ≤ c.fixed.length := by
        have hsum := blockSubcube_sum_width_le c
        have hsingle : (blockSubcube c i₀).fixed.length ≤
            ∑ i : Fin 2, (blockSubcube c i).fixed.length :=
          Finset.single_le_sum (f := fun i : Fin 2 => (blockSubcube c i).fixed.length)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
        exact le_trans hsingle hsum
      have hcb_le_m4 : cb.fixed.length ≤ m / 4 := le_trans hcb_wid (le_trans hcw hdle)
      obtain ⟨r, rfl⟩ := hdiv
      have hr_pos : 0 < r := by omega
      let sup := (Finset.univ.filter fun y : Assignment (2 * r) =>
        hammingWt y = (2 * r) / 2).toList
      have hsup_len : sup.length = (2 * r).choose r := by
        have h0 : subcubePosCount (⟨[], List.nodup_nil, fun _ => false, ()⟩ :
            Subcube (2 * r) Unit) = 0 := by simp [subcubePosCount]
        have htri := (subcubeHammingCard
          (⟨[], List.nodup_nil, fun _ => false, ()⟩ : Subcube (2 * r) Unit) r).1 (by omega)
        have hmem_all : ∀ y : Assignment (2 * r),
            (⟨[], List.nodup_nil, fun _ => false, ()⟩ : Subcube (2 * r) Unit).mem y = true :=
          fun _ => rfl
        have hcard : (Finset.univ.filter fun y : Assignment (2 * r) => hammingWt y = r).card =
            (2 * r).choose r := by
          simpa [h0, hmem_all] using htri
        rw [Finset.length_toList, show (2 * r) / 2 = r by omega]
        exact hcard
      have hsub_eq : subcubeProb D c = ((2 * r - cb.fixed.length).choose r : ℝ) /
          ((2 * r).choose r : ℝ) := by
        dsimp only [subcubeProb, D, whichGapOrDist, FinDist.expect]
        rw [List.map_map]
        have hfl : ∀ (l : List (Assignment (2 * r))) (w : ℝ),
            (l.map ((fun ep : ℝ × Assignment (2 * (2 * r)) =>
                ep.1 * if c.mem ep.2 then 1 else 0) ∘
              fun y => (w, embedWhichBlock hm (!bHit) y))).sum =
            ((l.filter fun y => c.mem (embedWhichBlock hm (!bHit) y)).length : ℝ) * w := by
          intro l w
          induction l with
          | nil => simp
          | cons a as ih =>
              simp only [List.map_cons, Function.comp_apply, List.sum_cons, List.filter_cons, ih]
              cases c.mem (embedWhichBlock hm (!bHit) a) <;> (simp; try ring)
        rw [show (Finset.univ.filter fun y : Assignment (2 * r) =>
            hammingWt y = (2 * r) / 2).toList = sup from rfl, hfl sup (sup.length : ℝ)⁻¹,
          hsup_len, div_eq_mul_inv]
        congr 1
        have heqv : ∀ y : Assignment (2 * r),
            c.mem (embedWhichBlock hm (!bHit) y) = true ↔ cb.mem y = true := by
          intro y
          dsimp only [cb, blockSubcube, Subcube.mem]
          rw [List.all_eq_true, List.all_eq_true]
          constructor
          · intro h j hj
            have hbk := h (blockIdx i₀ j) (of_decide_eq_true (List.mem_filter.mp hj).2)
            rw [embedWhichBlock_blockIdx hm (!bHit) y i₀ j] at hbk
            simpa [i₀] using hbk
          · intro h k hk
            have hck : c.assign k = false := hallF k hk
            let fst := unblockFst hm k
            let snd := unblockSnd hm k
            have hidx : embedWhichBlock hm (!bHit) y k =
                if fst = i₀ then y snd else false := by
              conv_lhs => rw [← blockIdx_unblock hm k]
              exact embedWhichBlock_blockIdx hm (!bHit) y fst snd
            rw [hidx]
            by_cases hfst : fst = i₀
            · have hkfix : blockIdx i₀ snd ∈ c.fixed := by
                rw [← hfst]; simpa [fst, snd, blockIdx_unblock hm k] using hk
              have hjmem : snd ∈ (List.finRange (2 * r)).filter fun j =>
                  decide (blockIdx i₀ j ∈ c.fixed) :=
                List.mem_filter.mpr ⟨List.mem_finRange snd, decide_eq_true hkfix⟩
              have hj := h snd hjmem
              have hy := beq_iff_eq.mp hj
              have hc_eq : c.assign k = c.assign (blockIdx i₀ snd) := by
                rw [← hfst]; exact congrArg c.assign (blockIdx_unblock hm k).symm
              simp [hfst, hc_eq, hy]
            · simp [hfst, hck]
        have hto : (sup.filter fun y => c.mem (embedWhichBlock hm (!bHit) y)).toFinset =
            Finset.univ.filter fun y : Assignment (2 * r) => hammingWt y = r ∧ cb.mem y = true := by
          ext y
          simp only [List.mem_toFinset, List.mem_filter, sup, Finset.mem_toList, Finset.mem_filter,
            Finset.mem_univ, true_and, show (2 * r) / 2 = r by omega]
          constructor
          · rintro ⟨hw, hc⟩; exact ⟨hw, (heqv y).mp hc⟩
          · rintro ⟨hw, hcb⟩; exact ⟨hw, (heqv y).mpr hcb⟩
        rw [← List.toFinset_card_of_nodup (Finset.nodup_toList _ |>.filter _), hto,
          (subcubeHammingCard cb r).1 (by omega), hcb_pos, Nat.sub_zero]
      rw [hsub_eq]
      have hdrop := choose_two_mul_drop_lb r cb.fixed.length (by omega)
      have hpow_le : (3 : ℕ) ^ cb.fixed.length ≤ 3 ^ d :=
        Nat.pow_le_pow_right (by decide) (le_trans hcb_wid hcw)
      have hcomb : (2 * r).choose r ≤ 3 ^ d * ((2 * r - cb.fixed.length).choose r) :=
        le_trans hdrop (Nat.mul_le_mul_right _ hpow_le)
      have hden_pos : (0 : ℝ) < ((2 * r).choose r : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have h3d_pos : (0 : ℝ) < (3 : ℝ) ^ d := by positivity
      rw [inv_eq_one_div, div_le_div_iff₀ h3d_pos hden_pos, one_mul]
      rw [Nat.mul_comm (3 ^ d)] at hcomb
      exact_mod_cast hcomb
    rw [randDT_bool_expect_eq_subcubes T D bHit] at herr_bnd
    have hpure : (FinDist.pure z₀).expect (fun x => T.eventProb (fun b => b == bHit) x) =
        T.eventProb (fun b => b == bHit) z₀ := FinDist.expect_pure z₀ _
    rw [randDT_bool_expect_eq_subcubes T (FinDist.pure z₀) bHit] at hpure
    have hsum_le : ((3 : ℝ) ^ d)⁻¹ *
        (pairs.map fun pc => if pc.2.val = bHit then pc.1 * subcubeProb (FinDist.pure z₀) pc.2 else 0).sum ≤
        (pairs.map fun pc => if pc.2.val = bHit then pc.1 * subcubeProb D pc.2 else 0).sum := by
      have hgen : ∀ L : List (ℝ × Subcube (2 * m) Bool),
          (∀ pc ∈ L, 0 ≤ pc.1 ∧ (pc.2.mem z₀ = true → ((3 : ℝ) ^ d)⁻¹ ≤ subcubeProb D pc.2)) →
          ((3 : ℝ) ^ d)⁻¹ *
            (L.map fun pc => if pc.2.val = bHit then pc.1 * subcubeProb (FinDist.pure z₀) pc.2 else 0).sum ≤
            (L.map fun pc => if pc.2.val = bHit then pc.1 * subcubeProb D pc.2 else 0).sum := by
        intro L hL
        induction L with
        | nil => simp
        | cons pc ps ih =>
            have ihs := ih fun p hp => hL p (List.mem_cons_of_mem pc hp)
            obtain ⟨hp_nn, hpc_lb⟩ := hL pc List.mem_cons_self
            simp only [List.map_cons, List.sum_cons, mul_add]
            refine add_le_add ?_ ihs
            by_cases hval : pc.2.val = bHit
            · simp only [hval, ↓reduceIte]
              have hpure_pc : subcubeProb (FinDist.pure z₀) pc.2 =
                  if pc.2.mem z₀ then 1 else 0 := by
                simp [subcubeProb, FinDist.expect_pure]
              rw [hpure_pc]
              by_cases hm0 : pc.2.mem z₀ = true
              · simp only [hm0, ↓reduceIte, mul_one]
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_left (hpc_lb hm0) hp_nn
              · simp only [hm0, Bool.false_eq_true, ↓reduceIte, mul_zero]
                have hprob_nn : 0 ≤ subcubeProb D pc.2 :=
                  list_sum_nonneg_of_all fun r hr => by
                    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
                    exact mul_nonneg (D.nonneg e he)
                      (by by_cases hmm : pc.2.mem e.2 = true <;> simp [hmm])
                exact mul_nonneg hp_nn hprob_nn
            · simp [hval]
      refine hgen pairs fun pc hpc => ?_
      obtain ⟨e, he, hcm⟩ := List.mem_flatMap.mp hpc
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hcm
      exact ⟨T.nonneg e he, hsub_lb _ hpc⟩
    have hcomb : (1 / 2 : ℝ) * ((3 : ℝ) ^ d)⁻¹ ≤ 1 / (n : ℝ) := by
      have h1 : ((3 : ℝ) ^ d)⁻¹ * T.eventProb (fun b => b == bHit) z₀ ≤ 1 / (n : ℝ) := by
        rw [hpure] at hsum_le
        exact le_trans hsum_le herr_bnd
      have h3p : 0 ≤ ((3 : ℝ) ^ d)⁻¹ := by positivity
      nlinarith
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ d := by positivity
    have hfin : (n : ℝ) ≤ 2 * (3 : ℝ) ^ d := by
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 2 * (3 : ℝ) ^ d)) (le_of_lt hnpos)
      have hL : (n : ℝ) * ((2 * (3 : ℝ) ^ d) * ((1 / 2 : ℝ) * ((3 : ℝ) ^ d)⁻¹)) = (n : ℝ) := by
        have h3ne : (3 : ℝ) ^ d ≠ 0 := ne_of_gt h3pos
        field_simp
      have hR : (n : ℝ) * ((2 * (3 : ℝ) ^ d) * (1 / (n : ℝ))) = 2 * (3 : ℝ) ^ d := by
        have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
        field_simp
      rw [hL, hR] at hmul
      exact hmul
    exact_mod_cast hfin

/-- **`Theorem 3` Noisy Corollary (`PostBPP*_{1/3}(Xor_n) > (1/14) n log_2 n`):**
Via `Observation 1` (`obs1_postBPP_compose_le_postBPPStar_mul_bpp`) and `bpp_gapMaj_le_one`,
any two-sided noisy `PostBPP*_{1/3}` tree computing `Xor_n` (`2 ≤ n`) must have depth
strictly greater than `(n : ℝ) * Real.logb 2 (n : ℝ) / 14`. -/
theorem theorem3_postBPPStar_xor_gt_logb {n d : Nat} (hn : 2 ≤ n)
    (hstar : HasNoisyPostBPPDepth (PromiseBool.ofTotal (xorFn n)) (1 / 3) (1 / 3) d) :
    (n : ℝ) * Real.logb 2 (n : ℝ) / 14 < (d : ℝ) := by
  let m := 3 * Nat.clog 2 n
  have hclog_pos : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
  have hm_pos : 0 < m := by omega
  have hdiv : 3 ∣ m := ⟨Nat.clog 2 n, rfl⟩
  have hlogm : Nat.clog 2 n ≤ m := by omega
  have hcomp := obs1_postBPP_compose_le_postBPPStar_mul_bpp hstar
    (bpp_gapMaj_le_one hm_pos hdiv) (by norm_num)
  simpa only [mul_one] using theorem3_postBPP_xor_gapMaj_gt_logb hn hm_pos hdiv hlogm hcomp

/-- `Nat.log 2 n` corollary of `theorem3_postBPPStar_xor_gt_logb`. -/
theorem theorem3_postBPPStar_xor_gt_natLog {n d : Nat} (hn : 2 ≤ n)
    (hstar : HasNoisyPostBPPDepth (PromiseBool.ofTotal (xorFn n)) (1 / 3) (1 / 3) d) :
    n * Nat.log 2 n < 14 * d := by
  have hreal := theorem3_postBPPStar_xor_gt_logb hn hstar
  have hnat_le_logb : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have h2pow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2pow
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  have h1 : ((n * Nat.log 2 n : Nat) : ℝ) < ((14 * d : Nat) : ℝ) := by
    push_cast
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  exact_mod_cast h1

end PNP.BGKW20PostBPPXorGapMajSep
