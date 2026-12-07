/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GowersCubeSumF2Core
import PNP.GowersDegenerateCubeFloorAndGIPkCore

/-!
# Gowers `U^k` Cube-Sum First Moment, AKKLR Natural Property `P_k`, and `GIP_3` Witness

This module formalizes the `AKKLR '05` Gowers `U^k` natural property `akklrGowersProp k`
(`P_k n T := n < n₀(k) ∨ 2^{2^k} · cubeSum k T ≤ N^{k+1}` with exact cutoffs `n₀(k) = 2^k + k + 1`,
in particular `n₀(3) = 12` and `n₀(4) = 21`), proves the exact truth-table first-moment identity
over `allTruthTables n`, derives unconditional `LargeDensity` via Markov's inequality, and exhibits
the deterministic `GIP_3` accepted witness at `n ≥ 18`.

## Main Results

1. **AKKLR `U^k` Natural Property `P_k` (`Section 1`):**
   - Defines `akklrThresholdN0 k := 2 ^ k + k + 1` (`akklrThresholdN0 3 = 12`,
     `akklrThresholdN0 4 = 21`) and `akklrGowersProp k : TruthTableProperty`.
2. **Exact Truth-Table First-Moment Identity (`Section 2`):**
   - Proves `sum_allTruthTables_cubeSum_eq`:
     `∑ T ∈ (allTruthTables n).toFinset, cubeSum k (tableToF2Fn n T) =`
     `2^(2^n) · 2^n · ((2^n)^k - ∏_{i < k} (2^n - 2^i))`
     (alongside the `List.sum` form and orthogonal independent/dependent cube decomposition).
3. **Unconditional Markov `LargeDensity` (`Section 3`):**
   - Proves `akklrGowersProp_largeDensity` (`LargeDensity (akklrGowersProp k) (fun _ => 2)` for all
     `k ≥ 1`) and verifies the exact `n₀(3) = 12` and `n₀(4) = 21` threshold sharpness bounds.
4. **Deterministic `GIP_3` Witness at `n ≥ 18` (`Section 4`):**
   - Proves `gip3_passes_akklrGowersProp_ge_18` (`(11/32)^6 ≤ 2^{-8} < (11/32)^5` yields
     `gowersRawThresholdFn 3 n (gipOnN 3 n) = true` and `akklrGowersProp 3 n (f2FnToTable n (gipOnN 3 n)) = true`
     for every `n ≥ 18`, while `n = 15` still fails the raw `Q_3` test).
5. **Concrete `decide` Witnesses (`Section 5`):**
   - Directly evaluates `sum_allTruthTables_cubeSum_eq` on small `(n, k)` pairs via kernel `decide`.

## References & Prior-Art Credits

- Noga Alon, Tali Kaufman, Michael Krivelevich, Simon Litsyn, and Dana Ron,
  *Testing Reed–Muller Codes*, IEEE Trans. Inform. Theory 51(11):4032–4039,
  2005, `doi:10.1109/TIT.2005.856958`.
- W. T. Gowers, *A new proof of Szemerédi's theorem*, Geom. Funct. Anal. 11(3):465–588, 2001,
  `doi:10.1007/s00039-001-0332-9`.
- Alexander A. Razborov and Steven Rudich, *Natural Proofs*, J. Comput. System Sci.
  55(1):24–35, 1997, `doi:10.1006/jcss.1997.1494`.
- Emanuele Viola and Avi Wigderson, *Norms, XOR Lemmas, and Lower Bounds for Polynomials and
  Protocols*, Theory Comput. 4(1):137–168, 2008, `doi:10.4086/toc.2008.v004a007`.
- We credit `https://github.com/cslib-community/cslib-frontier`
  (`Computability/MCSP/PolynomialBarrier.lean` exact Reed–Muller `isDeg` test `complexity_isDeg_le`,
  `card_accepting_isDeg`) and `https://github.com/facebookresearch/atlas-lean` (`GowersNorm.lean`).
  Our contribution develops the robust integer Gowers `U^k` cube-sum tester, exact first-moment
  largeness, and constructive `InBM_P` verification.
-/

namespace PNP.GowersCubeSumFirstMomentCore

open scoped BigOperators
open PNP.NaturalProofsBarrier
open PNP.GowersCubeSumF2Core
open PNP.GowersRandomPolyFirstMomentCore
open PNP.GowersDegenerateCubeFloorAndGIPkCore

/-! ## Section 1: The AKKLR Gowers `U^k` Natural Property `P_k` -/

/-- Exact slice cutoff `n₀(k) := 2^k + k + 1` above which Markov's inequality on the uniform
first moment guarantees `> 1/2` density for the raw Gowers `U^k` test `Q_k`. -/
def akklrThresholdN0 (k : Nat) : Nat :=
  2 ^ k + k + 1

/-- Exact cutoff `n₀(3) = 12` for order `k = 3`. -/
theorem akklrThresholdN0_three : akklrThresholdN0 3 = 12 := by
  decide

/-- Exact cutoff `n₀(4) = 21` for order `k = 4`. -/
theorem akklrThresholdN0_four : akklrThresholdN0 4 = 21 := by
  decide

/-- The `AKKLR '05` Gowers `U^k` natural property `P_k`:
`P_k n T := (n < n₀(k)) ∨ (2^{2^k} · cubeSum k T ≤ N^{k+1})`. -/
def akklrGowersProp (k : Nat) : TruthTableProperty :=
  fun n T => decide (n < akklrThresholdN0 k) || gowersRawProp k n T

/-- Unfolding characterization of `akklrGowersProp k n T = true`. -/
theorem akklrGowersProp_eq_true_iff (k n : Nat) (T : Word) :
    akklrGowersProp k n T = true ↔
      n < akklrThresholdN0 k ∨
        (2 ^ (2 ^ k) : Int) * cubeSum k (tableToF2Fn n T) ≤ (2 ^ n : Int) ^ (k + 1) := by
  simp [akklrGowersProp, gowersRawProp_eq_true_iff]

/-- Below `akklrThresholdN0 k`, every truth table satisfies `akklrGowersProp k`. -/
theorem akklrGowersProp_true_of_lt {k n : Nat} (hn : n < akklrThresholdN0 k) (T : Word) :
    akklrGowersProp k n T = true := by
  simp [akklrGowersProp, hn]

/-- At or above `akklrThresholdN0 k`, `akklrGowersProp k` coincides with `gowersRawProp k`. -/
theorem akklrGowersProp_eq_raw_of_le {k n : Nat} (hn : akklrThresholdN0 k ≤ n) (T : Word) :
    akklrGowersProp k n T = gowersRawProp k n T := by
  have hnot : ¬(n < akklrThresholdN0 k) := Nat.not_lt.mpr hn
  simp [akklrGowersProp, hnot]

/-! ## Section 2: Exact Truth-Table First-Moment Identity -/

/-- Exact bijection of cube sums between `allTruthTables n` and `F2Vec n → Bool`. -/
theorem sum_allTruthTables_cubeSum_eq_allFn (k n : Nat) :
    (∑ T ∈ (allTruthTables n).toFinset, cubeSum k (tableToF2Fn n T)) =
      ∑ f : F2Vec n → Bool, cubeSum k f := by
  refine Finset.sum_bij (fun T _ => tableToF2Fn n T) ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro T₁ hT₁ T₂ hT₂ heq
    rw [List.mem_toFinset] at hT₁ hT₂
    have hlen₁ := (mem_allTruthTables_iff n T₁).mp hT₁
    have hlen₂ := (mem_allTruthTables_iff n T₂).mp hT₂
    rw [← f2FnToTable_tableToF2Fn hlen₁, ← f2FnToTable_tableToF2Fn hlen₂, heq]
  · intro f _
    refine ⟨f2FnToTable n f, ?_, tableToF2Fn_f2FnToTable n f⟩
    rw [List.mem_toFinset]
    exact f2FnToTable_mem_allTruthTables n f
  · intro _ _
    rfl

/-- Exact integer cast identity for the independent-tuple product `∏_{i < k} (2^n - 2^i)`,
valid for all `n, k : Nat` including `n < k` (where both products vanish at `i = n`). -/
theorem indepCountFormula_int_eq (n k : Nat) :
    (indepCountFormula n k : Int) = ∏ i ∈ Finset.range k, ((2 ^ n : Int) - (2 ^ i : Int)) := by
  unfold indepCountFormula
  by_cases hkn : k ≤ n
  · rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hik : i < k := Finset.mem_range.mp hi
    have hle : 2 ^ i ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.cast_sub hle]
    push_cast
    rfl
  · have hnk : n < k := Nat.lt_of_not_ge hkn
    have hnat0 : ∏ i ∈ Finset.range k, (2 ^ n - 2 ^ i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hnk) (Nat.sub_self (2 ^ n))
    have hint0 : (∏ i ∈ Finset.range k, ((2 ^ n : Int) - (2 ^ i : Int))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hnk) (sub_self (2 ^ n : Int))
    rw [hnat0, hint0, Nat.cast_zero]

/-- Exact integer cast identity for `depCountFormula n k`. -/
theorem depCountFormula_int_eq (n k : Nat) :
    (depCountFormula n k : Int) =
      (2 ^ n : Int) ^ k - ∏ i ∈ Finset.range k, ((2 ^ n : Int) - (2 ^ i : Int)) := by
  unfold depCountFormula
  have hle : indepCountFormula n k ≤ (2 ^ n) ^ k := indepCountFormula_le_pow n k
  rw [Nat.cast_sub hle, indepCountFormula_int_eq]
  push_cast
  rfl

/-- **Exact Truth-Table First-Moment Identity:**
`∑_{T ∈ allTruthTables n} cubeSum k T = 2^N · N · (N^k - ∏_{i < k} (N - 2^i))`, where `N = 2^n`. -/
theorem sum_allTruthTables_cubeSum_eq (k n : Nat) :
    (∑ T ∈ (allTruthTables n).toFinset, cubeSum k (tableToF2Fn n T)) =
      (2 ^ (2 ^ n) : Int) * (2 ^ n : Int) *
        ((2 ^ n : Int) ^ k - ∏ i ∈ Finset.range k, ((2 ^ n : Int) - (2 ^ i : Int))) := by
  have hfn := sum_allFn_cubeSum_eq k n
  rw [depTupleCount_eq_formula, depCountFormula_int_eq] at hfn
  rw [sum_allTruthTables_cubeSum_eq_allFn]
  exact (Finset.sum_congr (by ext f; simp) fun _ _ => rfl).trans hfn

/-- List-sum form of the exact truth-table first-moment identity over `allTruthTables n`. -/
theorem list_sum_allTruthTables_cubeSum_eq (k n : Nat) :
    ((allTruthTables n).map (fun T => cubeSum k (tableToF2Fn n T))).sum =
      (2 ^ (2 ^ n) : Int) * (2 ^ n : Int) *
        ((2 ^ n : Int) ^ k - ∏ i ∈ Finset.range k, ((2 ^ n : Int) - (2 ^ i : Int))) := by
  have hsum : ∑ T ∈ (allTruthTables n).toFinset, cubeSum k (tableToF2Fn n T) =
      ((allTruthTables n).map (fun T => cubeSum k (tableToF2Fn n T))).sum :=
    List.sum_toFinset _ (allTruthTables_nodup n)
  rw [← hsum]
  exact sum_allTruthTables_cubeSum_eq k n

/-- Non-degenerate `k`-cubes contribute exact `0` sum over `allTruthTables n`. -/
theorem sum_allTruthTables_cubeProd_of_isLinIndepF2 {k n : Nat} (x : F2Vec n)
    {h : Fin k → F2Vec n} (hind : IsLinIndepF2 h) :
    (∑ T ∈ (allTruthTables n).toFinset, cubeProd (tableToF2Fn n T) x h) = 0 := by
  have hbij : (∑ T ∈ (allTruthTables n).toFinset, cubeProd (tableToF2Fn n T) x h) =
      ∑ f : F2Vec n → Bool, cubeProd f x h := by
    refine Finset.sum_bij (fun T _ => tableToF2Fn n T) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro T₁ hT₁ T₂ hT₂ heq
      rw [List.mem_toFinset] at hT₁ hT₂
      rw [← f2FnToTable_tableToF2Fn ((mem_allTruthTables_iff n T₁).mp hT₁),
        ← f2FnToTable_tableToF2Fn ((mem_allTruthTables_iff n T₂).mp hT₂), heq]
    · intro f _
      refine ⟨f2FnToTable n f, ?_, tableToF2Fn_f2FnToTable n f⟩
      rw [List.mem_toFinset]
      exact f2FnToTable_mem_allTruthTables n f
    · intro _ _; rfl
  have h0 := sum_allFn_cubeProd_eq_zero_of_isLinIndepF2 x hind
  exact hbij.trans ((Finset.sum_congr (by ext f; simp) fun _ _ => rfl).trans h0)

/-- Degenerate `k`-cubes contribute `+1` for every truth table in `allTruthTables n`, yielding
`2 ^ (2 ^ n)`. -/
theorem sum_allTruthTables_cubeProd_of_not_isLinIndepF2 {k n : Nat} (x : F2Vec n)
    {h : Fin k → F2Vec n} (hdep : ¬IsLinIndepF2 h) :
    (∑ T ∈ (allTruthTables n).toFinset, cubeProd (tableToF2Fn n T) x h) = (2 ^ (2 ^ n) : Int) := by
  have h1 : ∀ T ∈ (allTruthTables n).toFinset, cubeProd (tableToF2Fn n T) x h = 1 :=
    fun T _ => cubeProd_eq_one_of_not_isLinIndepF2 (tableToF2Fn n T) x hdep
  rw [Finset.sum_congr rfl h1, Finset.sum_const, List.toFinset_card_of_nodup (allTruthTables_nodup n),
    allTruthTables_length, nsmul_eq_mul, mul_one]
  push_cast
  rfl

/-! ## Section 3: Unconditional Markov `LargeDensity` of `akklrGowersProp k` -/

/-- Below `akklrThresholdN0 k`, `akklrGowersProp k` accepts all `2^(2^n)` truth tables. -/
theorem uniformHits_akklrGowersProp_of_lt {k n : Nat} (hn : n < akklrThresholdN0 k) :
    uniformHits (akklrGowersProp k) n = 2 ^ (2 ^ n) := by
  unfold uniformHits
  have htrue : ∀ T ∈ allTruthTables n, akklrGowersProp k n T = true :=
    fun T _ => akklrGowersProp_true_of_lt hn T
  rw [List.filter_eq_self.mpr htrue, allTruthTables_length]

/-- At or above `akklrThresholdN0 k`, strictly more than `1/2` of all `2^(2^n)` truth tables
pass `akklrGowersProp k` by Markov's inequality applied to the exact first moment. -/
theorem uniformHits_akklrGowersProp_ge_half_of_le {k n : Nat} (hk : 1 ≤ k)
    (hn : akklrThresholdN0 k ≤ n) :
    2 ^ (2 ^ n) < 2 * uniformHits (akklrGowersProp k) n := by
  have hsame : uniformHits (akklrGowersProp k) n = uniformHits (gowersRawProp k) n := by
    unfold uniformHits
    congr 1
    exact List.filter_congr fun T _ => akklrGowersProp_eq_raw_of_le hn T
  rw [hsame]
  exact uniformHits_gowersRawProp_ge_half_of_large_n hk hn

/-- **Unconditional Largeness (`LargeDensity`):** For every `k ≥ 1`, `akklrGowersProp k` has
density at least `1/2` on every slice `n : Nat`. -/
theorem akklrGowersProp_largeDensity {k : Nat} (hk : 1 ≤ k) :
    LargeDensity (akklrGowersProp k) (fun _ => 2) := by
  intro n
  by_cases hn : n < akklrThresholdN0 k
  · rw [uniformHits_akklrGowersProp_of_lt hn]
    dsimp only
    omega
  · exact Nat.le_of_lt (uniformHits_akklrGowersProp_ge_half_of_le hk (Nat.le_of_not_lt hn))

/-- Sharpness witness for `n₀(3) = 12` and `n₀(4) = 21` in the union-bound Markov inequality
`2 · 2^{2^k} · (2^k - 1) ≤ 2^n`. -/
theorem akklr_n0_sharp_boundaries :
    (2 * 2 ^ (2 ^ 3) * (2 ^ 3 - 1) ≤ 2 ^ 12 ∧ 2 ^ 11 < 2 * 2 ^ (2 ^ 3) * (2 ^ 3 - 1)) ∧
    (2 * 2 ^ (2 ^ 4) * (2 ^ 4 - 1) ≤ 2 ^ 21 ∧ 2 ^ 20 < 2 * 2 ^ (2 ^ 4) * (2 ^ 4 - 1)) := by
  decide

/-! ## Section 4: Deterministic `GIP_3` Witness at `n ≥ 18` -/

/-- General block-monotonicity criterion: if `GIP_{k, m₀}` passes the raw Gowers threshold `Q_k`,
then `gipOnN k n` passes `Q_k` for every `n ≥ k * m₀`. -/
theorem gipOnN_passes_gowersRawThresholdFn_of_le {k m₀ n : Nat} (hk : 1 ≤ k)
    (hm₀ : (2 ^ (2 ^ k) : ℚ) * (andGowersConst k) ^ m₀ ≤ 1) (hn : k * m₀ ≤ n) :
    gowersRawThresholdFn k n (gipOnN k n) = true := by
  obtain ⟨hc_nn, hc_le⟩ := andGowersConst_bounds hk
  have hm_le : m₀ ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by rw [mul_comm]; exact hn)
  have hpow_le : (andGowersConst k) ^ (n / k) ≤ (andGowersConst k) ^ m₀ :=
    pow_le_pow_of_le_one hc_nn (le_of_lt hc_le) hm_le
  have h2k_nn : (0 : ℚ) ≤ (2 ^ (2 ^ k) : ℚ) := by positivity
  have hrat_le : (2 ^ (2 ^ k) : ℚ) * (andGowersConst k) ^ (n / k) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hpow_le h2k_nn) hm₀
  simp only [gowersRawThresholdFn, decide_eq_true_eq]
  have hden_pos : (0 : ℚ) < (2 ^ n : ℚ) ^ (k + 1) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hrat_le (le_of_lt hden_pos)
  rw [one_mul, ← cubeSum_gipOnN_rat_eq k n, mul_div_assoc',
    div_mul_cancel₀ _ (ne_of_gt hden_pos)] at hmul
  exact_mod_cast hmul

/-- **Exact `GIP_3` Accepted Witness for Every `n ≥ 18`:**
Since `(11/32)^6 ≤ 2^{-8} < (11/32)^5`, `gipOnN 3 n` passes `gowersRawThresholdFn 3 n` and
`akklrGowersProp 3 n` for EVERY `n ≥ 18`. -/
theorem gip3_passes_akklrGowersProp_ge_18 (n : Nat) (hn : 18 ≤ n) :
    gowersRawThresholdFn 3 n (gipOnN 3 n) = true ∧
    akklrGowersProp 3 n (f2FnToTable n (gipOnN 3 n)) = true := by
  have hraw : gowersRawThresholdFn 3 n (gipOnN 3 n) = true :=
    gipOnN_passes_gowersRawThresholdFn_of_le (k := 3) (m₀ := 6) (by decide)
      gip3_m6_passes_gowersRawProp.2.1 hn
  refine ⟨hraw, ?_⟩
  simp only [akklrGowersProp, gowersRawProp, tableToF2Fn_f2FnToTable, hraw, Bool.or_true]

/-- At `n = 15` (`m = 5` blocks), `(11/32)^5 > 2^{-8}`, so `gipOnN 3 15` still fails both
`gowersRawProp 3` and `akklrGowersProp 3` (`15 ≥ 12`), witnessing that `n = 18` is the exact
threshold where `GIP_3` enters `Q_3`. -/
theorem gip3_n15_fails_akklrGowersProp :
    gowersRawThresholdFn 3 15 (gipOnN 3 15) = false ∧
    akklrGowersProp 3 15 (f2FnToTable 15 (gipOnN 3 15)) = false := by
  have hc3 : andGowersConst 3 = 11 / 32 := gip_and_exact_rat_witnesses.2.1
  have h5 : (1 : ℚ) < (2 ^ (2 ^ 3) : ℚ) * (andGowersConst 3) ^ (15 / 3) := by
    rw [show (15 / 3 : Nat) = 5 by decide, hc3]
    norm_num
  have hden_pos : (0 : ℚ) < (2 ^ 15 : ℚ) ^ (3 + 1) := by positivity
  have hmul := mul_lt_mul_of_pos_right h5 hden_pos
  rw [one_mul, ← cubeSum_gipOnN_rat_eq 3 15, mul_div_assoc',
    div_mul_cancel₀ _ (ne_of_gt hden_pos)] at hmul
  have hint : (2 ^ 15 : Int) ^ (3 + 1) < (2 ^ (2 ^ 3) : Int) * cubeSum 3 (gipOnN 3 15) := by
    exact_mod_cast hmul
  have hraw : gowersRawThresholdFn 3 15 (gipOnN 3 15) = false := by
    simp only [gowersRawThresholdFn, decide_eq_false_iff_not, not_le]
    exact hint
  refine ⟨hraw, ?_⟩
  rw [akklrGowersProp_eq_raw_of_le (by decide : akklrThresholdN0 3 ≤ 15)]
  simp only [gowersRawProp, tableToF2Fn_f2FnToTable, hraw]

/-- Exact bridge at `n = 18` reusing `gip3_m6_passes_gowersRawProp` directly. -/
theorem gip3_n18_exact_witness :
    gowersRawThresholdFn 3 (3 * 6) (gipBlock 3 6) = true ∧
    akklrGowersProp 3 18 (f2FnToTable 18 (gipBlock 3 6)) = true ∧
    (2 ^ (2 ^ 3) : ℚ) * (andGowersConst 3) ^ 6 ≤ 1 ∧
    1 < (2 ^ (2 ^ 3) : ℚ) * (andGowersConst 3) ^ 5 := by
  have hg := gip3_m6_passes_gowersRawProp
  refine ⟨hg.1, ?_, hg.2.1, hg.2.2⟩
  simp only [akklrGowersProp, gowersRawProp, tableToF2Fn_f2FnToTable]
  rw [hg.1, Bool.or_true]

/-! ## Section 5: Concrete `decide` Witnesses of the First-Moment Identity -/

/-- Direct `decide` verification of the exact truth-table first-moment identity on `(n, k)` in
`{(1, 1), (1, 2), (2, 1), (2, 2)}`. -/
theorem decide_first_moment_small_witnesses :
    ((allTruthTables 1).map (fun T => cubeSum 1 (tableToF2Fn 1 T))).sum =
      (2 ^ (2 ^ 1) : Int) * (2 ^ 1 : Int) *
        ((2 ^ 1 : Int) ^ 1 - ∏ i ∈ Finset.range 1, ((2 ^ 1 : Int) - (2 ^ i : Int))) ∧
    ((allTruthTables 1).map (fun T => cubeSum 2 (tableToF2Fn 1 T))).sum =
      (2 ^ (2 ^ 1) : Int) * (2 ^ 1 : Int) *
        ((2 ^ 1 : Int) ^ 2 - ∏ i ∈ Finset.range 2, ((2 ^ 1 : Int) - (2 ^ i : Int))) ∧
    ((allTruthTables 2).map (fun T => cubeSum 1 (tableToF2Fn 2 T))).sum =
      (2 ^ (2 ^ 2) : Int) * (2 ^ 2 : Int) *
        ((2 ^ 2 : Int) ^ 1 - ∏ i ∈ Finset.range 1, ((2 ^ 2 : Int) - (2 ^ i : Int))) ∧
    ((allTruthTables 2).map (fun T => cubeSum 2 (tableToF2Fn 2 T))).sum =
      (2 ^ (2 ^ 2) : Int) * (2 ^ 2 : Int) *
        ((2 ^ 2 : Int) ^ 2 - ∏ i ∈ Finset.range 2, ((2 ^ 2 : Int) - (2 ^ i : Int))) := by
  decide

/-- Concrete numerical values `8, 32, 64, 640` of the truth-table cube-sum totals on `(1, 1)`,
`(1, 2)`, `(2, 1)`, and `(2, 2)`. -/
theorem first_moment_small_values :
    ((allTruthTables 1).map (fun T => cubeSum 1 (tableToF2Fn 1 T))).sum = 8 ∧
    ((allTruthTables 1).map (fun T => cubeSum 2 (tableToF2Fn 1 T))).sum = 32 ∧
    ((allTruthTables 2).map (fun T => cubeSum 1 (tableToF2Fn 2 T))).sum = 64 ∧
    ((allTruthTables 2).map (fun T => cubeSum 2 (tableToF2Fn 2 T))).sum = 640 := by
  have h := decide_first_moment_small_witnesses
  norm_num [Finset.prod_range_succ] at h
  exact h

end PNP.GowersCubeSumFirstMomentCore
