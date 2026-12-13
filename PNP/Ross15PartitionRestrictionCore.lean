/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Rat.Cast.Order
import PNP.Boppana97DNFInfluenceBoundCore
import PNP.Rossman19CriticalityCore

/-!
# Non-Uniform Interval-Partition Grids, Timestamp Restrictions, and Stopping Times (Rossman 2015)

This module builds the discrete, measure-theory-free probabilistic foundation for Benjamin
Rossman, *The Average Sensitivity of Bounded-Depth Formulas* (FOCS 2015,
`doi:10.1109/focs.2015.33`; *computational complexity* 2018, `doi:10.1007/s00037-017-0156-0`;
ECCC Report TR15-143):

1. **Exact Switching Ratio Sandwich (`Section 1`):**
   - Replaces Håstad's `(5 p k)^ℓ` denominator `14` with `cSw = 45` matching the live
     `widthBase_switching_rp` (`(16 w p)^t`) switching lemma in
     `PNP.Boppana97DNFInfluenceBoundCore`, proving the strict rational sandwich
     `16 / 45 < 5 / 14 < 4320 / 11743 < 1 / e`.
2. **Non-Uniform Ordered Interval-Partition Grids (`Section 2`):**
   - Formalizes `PartitionGrid` (`0 = t₀ < t₁ < ... < t_M = 1`) and `PartitionPMF M`, avoiding
     continuous Lebesgue measure and uniform-grid rounding errors on irrational thresholds.
   - Provides `PartitionGrid.ofFinset`, `PartitionGrid.refine`, and exact grid-refinement
     projection `PartitionGrid.proj`.
3. **Timestamp Restrictions `{R^{σ,τ}_p}` & Conditional Refinement (`Section 3`):**
   - Models `(σ, τ) ∈ (Fin n → Bool) × (Fin n → Fin G.size)` under `gridPMF G`.
   - Proves exact grid-refinement expectation invariance (`gridExpect_proj`, `gridProb_proj`),
     exact marginal agreement `gridRestrict_marginal` with `restrictPMF p` whenever
     `p ∈ Set.range G.pts`, monotonicity `gridRestrict_extends`, and conditional fiber
     factorization `gridProb_cond_refine` for Lemma 9.
4. **Unbounded Fan-In Formulas `UBFormula` & Inductive Stopping Time `q^{σ,τ}(Φ)` (`Section 4`):**
   - Defines unbounded fan-in De Morgan formulas `UBFormula n` (`const`, `lit`, `andList`,
     `orList`), gate size `UBFormula.size`, leaf size `UBFormula.leafSize`, depth `UBFormula.depth`,
     and explicit finite rational threshold sets `rationalThresholds n d` (`Q_d`) with
     `rationalPartitionGrid n d` and `rationalPartitionPMF n d`.
   - Proves `stopTime_pos`, `stopTime_le_one`, `stopTime_mem_rationalThresholds`,
     `stopTime_refine_eq`, and measurability `stopTime_eq_of_agree_above_p` above `p(Φ)`.
-/

set_option autoImplicit false

namespace PNP.Ross15PartitionRestrictionCore

open PNP.Boppana97AverageSensitivityCore
open PNP.Boppana97DNFInfluenceBoundCore
open PNP.Rossman19CriticalityCore

/-! ## Section 1: Exact Switching-Ratio Constant (`cSw = 45`) and Rational Sandwich -/

/-- Stopping-time denominator `45` matching `widthBase_switching_rp`'s factor `16`. -/
def cSw : ℕ := 45

/-- Rational sandwich `16 / 45 < 5 / 14 < 4320 / 11743 < 1 / e`, verifying that
`(16 / 45) * e < 1` so `16 * w * (α / (45 * w)) = (16 / 45) * α ≤ α / e`. -/
theorem switchingRatio_sandwich :
    (16 : ℚ) / 45 < 5 / 14 ∧
    (5 : ℚ) / 14 < 4320 / 11743 ∧
    (4320 : ℝ) / 11743 < (Real.exp 1)⁻¹ := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [← one_div, lt_div_iff₀ he_pos]
  linarith

/-- Corollary: `(16 : ℝ) / 45 * Real.exp 1 < 1`. -/
theorem sixteen_div_45_mul_exp_lt_one : (16 : ℝ) / 45 * Real.exp 1 < 1 := by
  have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  linarith

/-- Corollary: `(16 : ℝ) / 45 ≤ (Real.exp 1)⁻¹`. -/
theorem sixteen_div_45_le_inv_exp : (16 : ℝ) / 45 ≤ (Real.exp 1)⁻¹ := by
  have hs := switchingRatio_sandwich
  have h1 : (16 : ℝ) / 45 < 5 / 14 := by norm_num
  have h2 : (5 : ℝ) / 14 < 4320 / 11743 := by norm_num
  linarith [hs.2.2]

/-- Elementary exponential difference bound: `Real.exp x - 1 ≤ x * Real.exp x` for all `x`. -/
theorem exp_sub_one_le_mul_exp (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  have hpos : 0 < Real.exp x := Real.exp_pos x
  have hmul : (-x + 1) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
    mul_le_mul_of_nonneg_right h hpos.le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  linarith

/-- Monotonicity of `dtDepth (restrictBool f ·)` under `restrExtends`: fixing more coordinates
cannot increase decision-tree depth. -/
theorem dtDepth_restrictBool_mono {n : ℕ} (f : (Fin n → Bool) → Bool) {ρ₂ ρ₁ : Restriction n}
    (hext : restrExtends ρ₂ ρ₁) :
    dtDepth (restrictBool f ρ₁) ≤ dtDepth (restrictBool f ρ₂) := by
  let δ : Restriction n := fun i => if (ρ₂ i).isNone then ρ₁ i else none
  have href : refineRestr ρ₂ δ = ρ₁ := by
    funext i
    cases h2 : ρ₂ i with
    | none => simp [refineRestr, δ, h2]
    | some b =>
        have h1 : ρ₁ i = some b := hext i b h2
        simp [refineRestr, h2, h1]
  have heq : restrictBool f ρ₁ = restrictBool (restrictBool f ρ₂) δ := by
    rw [restrictBool_refineRestr, href]
  rw [heq]
  obtain ⟨t, _, ht, hdep⟩ := exists_dtree_of_dtDepth (restrictBool f ρ₂)
  have htr : (t.restrict δ).eval = restrictBool (restrictBool f ρ₂) δ := by
    funext y
    rw [DTree.eval_restrict, ht]
    rfl
  exact (dtDepth_le_of_eval htr).trans ((DTree.depth_restrict_le δ t).trans hdep)

/-! ## Section 2: Non-Uniform Ordered Interval-Partition Grids and `PartitionPMF` -/

/-- Non-uniform discrete probability mass function over `Fin M` (without Mathlib measure theory). -/
structure PartitionPMF (M : ℕ) where
  -- Probability mass assigned to outcome `r : Fin M`.
  mass : Fin M → ℝ
  -- Nonnegativity of every outcome mass.
  nonneg : ∀ r : Fin M, 0 ≤ mass r
  -- Total mass across `Fin M` sums to `1`.
  sum_one : ∑ r : Fin M, mass r = 1

/-- Ordered finite partition `0 = t₀ < t₁ < ... < t_M = 1` of `[0, 1]` with `M ≥ 1` intervals. -/
structure PartitionGrid where
  -- Number of intervals `M ≥ 1`.
  size : ℕ
  -- Positivity guard ensuring at least one interval.
  hsize : 0 < size
  -- Strictly increasing endpoints indexed by `Fin (size + 1)`.
  pts : Fin (size + 1) → ℝ
  -- Left boundary equals `0`.
  hzero : pts 0 = 0
  -- Right boundary equals `1`.
  hone : pts ⟨size, Nat.lt_succ_self size⟩ = 1
  -- Strict monotonicity of endpoints.
  hmono : StrictMono pts

/-- Right endpoint `t_{r + 1}` of interval `r : Fin G.size`. -/
def PartitionGrid.upper (G : PartitionGrid) (r : Fin G.size) : ℝ :=
  G.pts r.succ

/-- Left endpoint `t_r` of interval `r : Fin G.size`. -/
def PartitionGrid.lower (G : PartitionGrid) (r : Fin G.size) : ℝ :=
  G.pts r.castSucc

/-- Width `w_r = t_{r + 1} - t_r` of interval `r : Fin G.size`. -/
def PartitionGrid.width (G : PartitionGrid) (r : Fin G.size) : ℝ :=
  G.pts r.succ - G.pts r.castSucc

/-- Every grid endpoint lies in `[0, 1]`. -/
theorem PartitionGrid.pts_nonneg (G : PartitionGrid) (k : Fin (G.size + 1)) : 0 ≤ G.pts k := by
  have hk : (0 : Fin (G.size + 1)) ≤ k := Fin.zero_le k
  rw [← G.hzero]
  exact G.hmono.monotone hk

/-- Every grid endpoint is at most `1`. -/
theorem PartitionGrid.pts_le_one (G : PartitionGrid) (k : Fin (G.size + 1)) : G.pts k ≤ 1 := by
  have hk : k ≤ ⟨G.size, Nat.lt_succ_self G.size⟩ := Fin.le_last k
  rw [← G.hone]
  exact G.hmono.monotone hk

/-- Every interval width `G.width r` is strictly positive. -/
theorem PartitionGrid.width_pos (G : PartitionGrid) (r : Fin G.size) : 0 < G.width r := by
  unfold PartitionGrid.width
  have hlt : r.castSucc < r.succ := Fin.castSucc_lt_succ
  linarith [G.hmono hlt]

/-- Every interval width `G.width r` is nonnegative. -/
theorem PartitionGrid.width_nonneg (G : PartitionGrid) (r : Fin G.size) : 0 ≤ G.width r :=
  (G.width_pos r).le

/-- Every interval right endpoint is strictly positive (`0 < G.upper r`). -/
theorem PartitionGrid.upper_pos (G : PartitionGrid) (r : Fin G.size) : 0 < G.upper r := by
  unfold PartitionGrid.upper
  rw [← G.hzero]
  exact G.hmono (Fin.succ_pos r)

/-- Every interval right endpoint is at most `1` (`G.upper r ≤ 1`). -/
theorem PartitionGrid.upper_le_one (G : PartitionGrid) (r : Fin G.size) : G.upper r ≤ 1 :=
  G.pts_le_one r.succ

/-- Telescoping prefix sum of widths up to index `k ≤ G.size` equals `G.pts ⟨k, _⟩`. -/
theorem PartitionGrid.sum_width_prefix (G : PartitionGrid) :
    ∀ k : ℕ, (hk : k ≤ G.size) →
      ∑ r ∈ Finset.univ.filter (fun r : Fin G.size => r.val < k), G.width r =
        G.pts ⟨k, Nat.lt_succ_of_le hk⟩
  | 0, _ => by
      have hf : Finset.univ.filter (fun r : Fin G.size => r.val < 0) = ∅ := by
        ext r; simp
      rw [hf, Finset.sum_empty]
      exact G.hzero.symm
  | k + 1, hk => by
      have hk_le : k ≤ G.size := by omega
      have hlt : k < G.size := by omega
      let r0 : Fin G.size := ⟨k, hlt⟩
      have hsplit :
          Finset.univ.filter (fun r : Fin G.size => r.val < k + 1) =
            insert r0 (Finset.univ.filter (fun r : Fin G.size => r.val < k)) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, r0]
        omega
      have hnot : r0 ∉ Finset.univ.filter (fun r : Fin G.size => r.val < k) := by
        simp [r0]
      rw [hsplit, Finset.sum_insert hnot, G.sum_width_prefix k hk_le]
      unfold PartitionGrid.width
      have heq1 : r0.castSucc = ⟨k, Nat.lt_succ_of_le hk_le⟩ := rfl
      have heq2 : r0.succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
      rw [heq1, heq2]
      ring

/-- Telescoping sub-interval sum: summing `G.width r` over `a ≤ r.val < b` yields
`G.pts ⟨b, _⟩ - G.pts ⟨a, _⟩`. -/
theorem PartitionGrid.sum_width_interval (G : PartitionGrid) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ G.size) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin G.size => a ≤ r.val ∧ r.val < b), G.width r =
      G.pts ⟨b, Nat.lt_succ_of_le hb⟩ - G.pts ⟨a, Nat.lt_succ_of_le (hab.trans hb)⟩ := by
  have ha_le : a ≤ G.size := hab.trans hb
  have hpart :
      Finset.univ.filter (fun r : Fin G.size => r.val < b) =
        Finset.univ.filter (fun r : Fin G.size => r.val < a) ∪
          Finset.univ.filter (fun r : Fin G.size => a ≤ r.val ∧ r.val < b) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  have hdisj :
      Disjoint (Finset.univ.filter (fun r : Fin G.size => r.val < a))
        (Finset.univ.filter (fun r : Fin G.size => a ≤ r.val ∧ r.val < b)) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
    omega
  have hsum := congrArg (Finset.sum · G.width) hpart
  rw [Finset.sum_union hdisj, G.sum_width_prefix b hb, G.sum_width_prefix a ha_le] at hsum
  linarith

/-- Total mass of all intervals in `G` equals `1`. -/
theorem PartitionGrid.sum_width_eq_one (G : PartitionGrid) :
    ∑ r : Fin G.size, G.width r = 1 := by
  have huniv :
      (Finset.univ : Finset (Fin G.size)) =
        Finset.univ.filter (fun r : Fin G.size => r.val < G.size) := by
    ext r; simp
  rw [huniv, G.sum_width_prefix G.size (le_refl _), G.hone]

/-- Canonical `PartitionPMF G.size` induced by the interval widths of `G`. -/
def PartitionGrid.toPMF (G : PartitionGrid) : PartitionPMF G.size where
  mass := G.width
  nonneg := G.width_nonneg
  sum_one := G.sum_width_eq_one

/-- For every grid endpoint `p = G.pts k`, `G.upper r ≤ p` holds iff `r.val < k.val`. -/
theorem PartitionGrid.upper_le_pts_iff (G : PartitionGrid) (r : Fin G.size)
    (k : Fin (G.size + 1)) : G.upper r ≤ G.pts k ↔ r.val < k.val := by
  unfold PartitionGrid.upper
  constructor
  · intro hle
    have hfin : r.succ ≤ k := by
      by_contra hgt
      have hklt : k < r.succ := lt_of_not_ge hgt
      linarith [G.hmono hklt]
    exact Fin.val_le_of_le hfin
  · intro hlt
    have hfin : r.succ ≤ k := by
      change r.val + 1 ≤ k.val
      omega
    exact G.hmono.monotone hfin

/-- Exact prefix probability mass: whenever `p ∈ Set.range G.pts`, summing `G.width r` over
intervals with `G.upper r ≤ p` equals `p` exactly. -/
theorem PartitionGrid.sum_width_upper_le (G : PartitionGrid) {p : ℝ}
    (hp : p ∈ Set.range G.pts) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin G.size => G.upper r ≤ p), G.width r = p := by
  obtain ⟨k, rfl⟩ := hp
  have heq :
      Finset.univ.filter (fun r : Fin G.size => G.upper r ≤ G.pts k) =
        Finset.univ.filter (fun r : Fin G.size => r.val < k.val) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact G.upper_le_pts_iff r k
  rw [heq, G.sum_width_prefix k.val (Nat.le_of_lt_succ k.isLt)]

/-- Construct a `PartitionGrid` whose range contains every point of any finite set `S ⊆ [0, 1]`. -/
noncomputable def PartitionGrid.ofFinset (S : Finset ℝ)
    (hS : ∀ x ∈ S, 0 ≤ x ∧ x ≤ 1) : PartitionGrid := by
  classical
  let T : Finset ℝ := insert 0 (insert 1 S)
  let L : List ℝ := T.sort
  have h0T : (0 : ℝ) ∈ T := Finset.mem_insert_self 0 _
  have h1T : (1 : ℝ) ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self 1 S)
  have hcard2 : 2 ≤ T.card := by
    have hsub : ({0, 1} : Finset ℝ) ⊆ T := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0T
      · exact h1T
    have hc : ({0, 1} : Finset ℝ).card = 2 := by
      rw [Finset.card_pair (by norm_num)]
    exact hc ▸ Finset.card_le_card hsub
  have hlen : L.length = T.card := by simp [L]
  have hpos : 0 < L.length - 1 := by omega
  have hTne : T.Nonempty := ⟨0, h0T⟩
  have hmin : T.min' hTne = 0 := by
    apply le_antisymm (Finset.min'_le _ _ h0T)
    apply Finset.le_min' T hTne 0
    intro x hx
    simp only [T, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hxS
    · exact le_rfl
    · norm_num
    · exact (hS x hxS).1
  have hmax : T.max' hTne = 1 := by
    apply le_antisymm _ (Finset.le_max' T 1 h1T)
    apply Finset.max'_le T hTne 1
    intro x hx
    simp only [T, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hxS
    · norm_num
    · exact le_rfl
    · exact (hS x hxS).2
  have hsortedLT : L.SortedLT := Finset.sortedLT_sort T
  have hLlen_pos : 0 < T.sort.length := by change 0 < L.length; omega
  have hzero : L[0]'(by omega) = 0 := by
    have h := Finset.sorted_zero_eq_min' (s := T) (h := hLlen_pos)
    simpa [L, hmin] using h
  have hlast : L[L.length - 1]'(by omega) = 1 := by
    have h := Finset.sorted_last_eq_max'_aux T (by change L.length - 1 < L.length; omega) hTne
    simpa [L, hmax] using h
  refine
    { size := L.length - 1
      hsize := hpos
      pts := fun i => L[i.val]'(by omega)
      hzero := hzero
      hone := hlast
      hmono := ?_ }
  intro a b hab
  exact hsortedLT.pairwise.rel_get_of_lt (Fin.lt_def.mp hab)

/-- Every element `x ∈ S` belongs to `Set.range (PartitionGrid.ofFinset S hS).pts`. -/
theorem PartitionGrid.mem_range_ofFinset (S : Finset ℝ) (hS : ∀ x ∈ S, 0 ≤ x ∧ x ≤ 1)
    {x : ℝ} (hx : x ∈ S) : x ∈ Set.range (PartitionGrid.ofFinset S hS).pts := by
  classical
  let T : Finset ℝ := insert 0 (insert 1 S)
  let L : List ℝ := T.sort
  have hxT : x ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  have hxL : x ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hxT
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hxL
  have h0T : (0 : ℝ) ∈ T := Finset.mem_insert_self 0 _
  have h1T : (1 : ℝ) ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self 1 S)
  have hcard2 : 2 ≤ T.card := by
    have hsub : ({0, 1} : Finset ℝ) ⊆ T := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    exact (Finset.card_pair (by norm_num : (0 : ℝ) ≠ 1)) ▸ Finset.card_le_card hsub
  have hlen : L.length = T.card := by simp [L]
  have hk' : k < (L.length - 1) + 1 := by omega
  refine ⟨⟨k, hk'⟩, ?_⟩
  simpa [PartitionGrid.ofFinset, T, L] using hget

/-- Refine an existing `PartitionGrid G` by inserting every point of `S ⊆ [0, 1]`. -/
noncomputable def PartitionGrid.refine (G : PartitionGrid) (S : Finset ℝ)
    (hS : ∀ x ∈ S, 0 ≤ x ∧ x ≤ 1) : PartitionGrid :=
  PartitionGrid.ofFinset (S ∪ Finset.univ.image G.pts) (by
    intro x hx
    rcases Finset.mem_union.mp hx with hxS | hxG
    · exact hS x hxS
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hxG
      exact ⟨G.pts_nonneg k, G.pts_le_one k⟩)

/-- Every grid point of `G` remains a grid point of `G.refine S hS`. -/
theorem PartitionGrid.subset_refine (G : PartitionGrid) (S : Finset ℝ)
    (hS : ∀ x ∈ S, 0 ≤ x ∧ x ≤ 1) :
    Set.range G.pts ⊆ Set.range (G.refine S hS).pts := by
  intro x hx
  obtain ⟨k, rfl⟩ := hx
  apply PartitionGrid.mem_range_ofFinset
  exact Finset.mem_union_right S (Finset.mem_image_of_mem G.pts (Finset.mem_univ k))

/-- Every point of `S` belongs to `Set.range (G.refine S hS).pts`. -/
theorem PartitionGrid.mem_refine (G : PartitionGrid) (S : Finset ℝ)
    (hS : ∀ x ∈ S, 0 ≤ x ∧ x ≤ 1) {x : ℝ} (hx : x ∈ S) :
    x ∈ Set.range (G.refine S hS).pts :=
  PartitionGrid.mem_range_ofFinset _ _ (Finset.mem_union_left _ hx)

/-- Project an interval `r₁ : Fin G₁.size` of a finer grid `G₁` onto the unique interval
`r₀ : Fin G₀.size` of `G₀` containing it (`Set.range G₀.pts ⊆ Set.range G₁.pts`). -/
noncomputable def PartitionGrid.proj {G₀ G₁ : PartitionGrid}
    (_hsub : Set.range G₀.pts ⊆ Set.range G₁.pts) (r₁ : Fin G₁.size) : Fin G₀.size := by
  classical
  let A := Finset.univ.filter (fun r₀ : Fin G₀.size => G₀.pts r₀.castSucc ≤ G₁.pts r₁.castSucc)
  have hne : A.Nonempty := by
    refine ⟨⟨0, G₀.hsize⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    change G₀.pts 0 ≤ G₁.pts r₁.castSucc
    rw [G₀.hzero]
    exact G₁.pts_nonneg _
  exact A.max' hne

/-- The projected interval `proj hsub r₁` contains `r₁` (`lower r₀ ≤ lower r₁` and
`upper r₁ ≤ upper r₀`). -/
theorem PartitionGrid.proj_contains {G₀ G₁ : PartitionGrid}
    (hsub : Set.range G₀.pts ⊆ Set.range G₁.pts) (r₁ : Fin G₁.size) :
    G₀.pts (PartitionGrid.proj hsub r₁).castSucc ≤ G₁.pts r₁.castSucc ∧
    G₁.pts r₁.succ ≤ G₀.pts (PartitionGrid.proj hsub r₁).succ := by
  classical
  let A := Finset.univ.filter (fun r₀ : Fin G₀.size => G₀.pts r₀.castSucc ≤ G₁.pts r₁.castSucc)
  have hne : A.Nonempty := by
    refine ⟨⟨0, G₀.hsize⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    change G₀.pts 0 ≤ G₁.pts r₁.castSucc
    rw [G₀.hzero]
    exact G₁.pts_nonneg _
  let r₀ : Fin G₀.size := PartitionGrid.proj hsub r₁
  have hr₀_mem : r₀ ∈ A := Finset.max'_mem A hne
  have hlo : G₀.pts r₀.castSucc ≤ G₁.pts r₁.castSucc := (Finset.mem_filter.mp hr₀_mem).2
  have hlt_succ : G₁.pts r₁.castSucc < G₀.pts r₀.succ := by
    by_contra hnot
    have hle : G₀.pts r₀.succ ≤ G₁.pts r₁.castSucc := le_of_not_gt hnot
    by_cases hlast : r₀.val + 1 < G₀.size
    · let r' : Fin G₀.size := ⟨r₀.val + 1, hlast⟩
      have hr'_mem : r' ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
      have hr'_le : r' ≤ r₀ := Finset.le_max' A r' hr'_mem
      exact absurd hr'_le (by simp [r', Fin.le_def])
    · have heq : r₀.succ = ⟨G₀.size, Nat.lt_succ_self G₀.size⟩ := by
        ext; change r₀.val + 1 = G₀.size; omega
      rw [heq, G₀.hone] at hle
      have hlt1 : G₁.pts r₁.castSucc < G₁.pts r₁.succ := G₁.hmono Fin.castSucc_lt_succ
      have hle1 : G₁.pts r₁.succ ≤ 1 := G₁.pts_le_one r₁.succ
      linarith
  obtain ⟨m, hm⟩ := hsub ⟨r₀.succ, rfl⟩
  have hm_lt : r₁.castSucc < m := by
    by_contra hnot
    have hle := G₁.hmono.monotone (le_of_not_gt hnot)
    linarith
  have hm_le : r₁.succ ≤ m := by
    change r₁.val + 1 ≤ m.val
    exact Fin.lt_def.mp hm_lt
  have hhi : G₁.pts r₁.succ ≤ G₀.pts r₀.succ := by
    rw [← hm]
    exact G₁.hmono.monotone hm_le
  exact ⟨hlo, hhi⟩

/-- Characterization of the fiber `proj hsub r₁ = r₀`. -/
theorem PartitionGrid.proj_eq_iff {G₀ G₁ : PartitionGrid}
    (hsub : Set.range G₀.pts ⊆ Set.range G₁.pts) (r₁ : Fin G₁.size) (r₀ : Fin G₀.size) :
    PartitionGrid.proj hsub r₁ = r₀ ↔
      G₀.pts r₀.castSucc ≤ G₁.pts r₁.castSucc ∧ G₁.pts r₁.succ ≤ G₀.pts r₀.succ := by
  constructor
  · intro heq; subst heq; exact PartitionGrid.proj_contains hsub r₁
  · rintro ⟨hlo, hhi⟩
    obtain ⟨hlo', hhi'⟩ := PartitionGrid.proj_contains hsub r₁
    let r' := PartitionGrid.proj hsub r₁
    have h1 : r'.castSucc < r₀.succ := by
      by_contra hnot
      have hle := G₀.hmono.monotone (le_of_not_gt hnot)
      have hlt1 : G₁.pts r₁.castSucc < G₁.pts r₁.succ := G₁.hmono Fin.castSucc_lt_succ
      linarith
    have h2 : r₀.castSucc < r'.succ := by
      by_contra hnot
      have hle := G₀.hmono.monotone (le_of_not_gt hnot)
      have hlt1 : G₁.pts r₁.castSucc < G₁.pts r₁.succ := G₁.hmono Fin.castSucc_lt_succ
      linarith
    ext
    have h1v : r'.val < r₀.val + 1 := Fin.lt_def.mp h1
    have h2v : r₀.val < r'.val + 1 := Fin.lt_def.mp h2
    omega

/-- Exact fiber width conservation under `PartitionGrid.proj`: summing `G₁.width r₁` over the
fiber of `r₀` equals `G₀.width r₀`. -/
theorem PartitionGrid.sum_width_proj_fiber {G₀ G₁ : PartitionGrid}
    (hsub : Set.range G₀.pts ⊆ Set.range G₁.pts) (r₀ : Fin G₀.size) :
    ∑ r₁ ∈ Finset.univ.filter (fun r₁ : Fin G₁.size => PartitionGrid.proj hsub r₁ = r₀),
        G₁.width r₁ =
      G₀.width r₀ := by
  obtain ⟨k_lo, hk_lo⟩ := hsub ⟨r₀.castSucc, rfl⟩
  obtain ⟨k_hi, hk_hi⟩ := hsub ⟨r₀.succ, rfl⟩
  have hlt_k : k_lo < k_hi := by
    by_contra hnot
    have hle := G₁.hmono.monotone (le_of_not_gt hnot)
    have hlt₀ : G₀.pts r₀.castSucc < G₀.pts r₀.succ := G₀.hmono Fin.castSucc_lt_succ
    linarith
  have hfilt :
      Finset.univ.filter (fun r₁ : Fin G₁.size => PartitionGrid.proj hsub r₁ = r₀) =
        Finset.univ.filter (fun r₁ : Fin G₁.size => k_lo.val ≤ r₁.val ∧ r₁.val < k_hi.val) := by
    ext r₁
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [PartitionGrid.proj_eq_iff, ← hk_lo, ← hk_hi]
    constructor
    · rintro ⟨h1, h2⟩
      have h1f : k_lo ≤ r₁.castSucc := by
        by_contra hnot
        linarith [G₁.hmono (lt_of_not_ge hnot)]
      have h2f : r₁.succ ≤ k_hi := by
        by_contra hnot
        linarith [G₁.hmono (lt_of_not_ge hnot)]
      exact ⟨Fin.val_le_of_le h1f, Fin.val_le_of_le h2f⟩
    · rintro ⟨h1, h2⟩
      have h1f : k_lo ≤ r₁.castSucc := Fin.le_def.mpr h1
      have h2f : r₁.succ ≤ k_hi := Fin.le_def.mpr (by change r₁.val + 1 ≤ k_hi.val; omega)
      exact ⟨G₁.hmono.monotone h1f, G₁.hmono.monotone h2f⟩
  rw [hfilt, G₁.sum_width_interval (a := k_lo.val) (b := k_hi.val)
    (Nat.le_of_lt (Fin.lt_def.mp hlt_k)) (Nat.le_of_lt_succ k_hi.isLt)]
  have h_hi : (⟨k_hi.val, Nat.lt_succ_of_le (Nat.le_of_lt_succ k_hi.isLt)⟩ : Fin (G₁.size + 1)) = k_hi :=
    Fin.ext rfl
  have h_lo :
      (⟨k_lo.val, Nat.lt_succ_of_le
        ((Nat.le_of_lt (Fin.lt_def.mp hlt_k)).trans (Nat.le_of_lt_succ k_hi.isLt))⟩ :
          Fin (G₁.size + 1)) = k_lo :=
    Fin.ext rfl
  rw [h_hi, h_lo, hk_hi, hk_lo]
  rfl

/-- Threshold comparison invariance under `proj`: for every `p ∈ Set.range G₀.pts`,
`G₁.upper r₁ ≤ p ↔ G₀.upper (proj hsub r₁) ≤ p`. -/
theorem PartitionGrid.upper_le_iff_proj {G₀ G₁ : PartitionGrid}
    (hsub : Set.range G₀.pts ⊆ Set.range G₁.pts) (r₁ : Fin G₁.size) {p : ℝ}
    (hp : p ∈ Set.range G₀.pts) :
    G₁.upper r₁ ≤ p ↔ G₀.upper (PartitionGrid.proj hsub r₁) ≤ p := by
  obtain ⟨k, rfl⟩ := hp
  obtain ⟨hlo, hhi⟩ := PartitionGrid.proj_contains hsub r₁
  let r₀ := PartitionGrid.proj hsub r₁
  change G₁.pts r₁.succ ≤ G₀.pts k ↔ G₀.pts r₀.succ ≤ G₀.pts k
  constructor
  · intro h1
    have hlt1 : G₁.pts r₁.castSucc < G₁.pts r₁.succ := G₁.hmono Fin.castSucc_lt_succ
    have hlt0 : G₀.pts r₀.castSucc < G₀.pts k := by linarith
    have hk_lt : r₀.castSucc < k := by
      by_contra hnot
      linarith [G₀.hmono.monotone (le_of_not_gt hnot)]
    have hsucc_le : r₀.succ ≤ k := by
      change r₀.val + 1 ≤ k.val
      exact Fin.lt_def.mp hk_lt
    exact G₀.hmono.monotone hsucc_le
  · intro h0
    exact hhi.trans h0

/-! ## Section 3: Timestamp Restrictions `{R^{σ,τ}_p}`, Marginals, and Conditional Factorization -/

/-- Discrete timestamp sample space `(σ, τ)` over `Fin n` on partition grid `G`. -/
abbrev GridSample (G : PartitionGrid) (n : ℕ) :=
  (Fin n → Bool) × (Fin n → Fin G.size)

/-- Product probability mass function of `(σ, τ)` on `GridSample G n`. -/
noncomputable def gridPMF (G : PartitionGrid) {n : ℕ} (ω : GridSample G n) : ℝ :=
  (2 : ℝ)⁻¹ ^ n * ∏ i : Fin n, G.width (ω.2 i)

/-- `gridPMF G ω` is nonnegative for every sample `ω`. -/
theorem gridPMF_nonneg (G : PartitionGrid) {n : ℕ} (ω : GridSample G n) :
    0 ≤ gridPMF G ω := by
  unfold gridPMF
  exact mul_nonneg (by positivity) (Finset.prod_nonneg (fun i _ => G.width_nonneg (ω.2 i)))

/-- Total probability mass of `gridPMF G` over `GridSample G n` equals `1`. -/
theorem gridPMF_sum_eq_one (G : PartitionGrid) (n : ℕ) :
    ∑ ω : GridSample G n, gridPMF G ω = 1 := by
  rw [Fintype.sum_prod_type]
  unfold gridPMF
  simp_rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, card_boolFun, nsmul_eq_mul]
  have h1 : (2 : ℝ)⁻¹ ^ n * ((2 ^ n : ℕ) : ℝ) = 1 := by
    push_cast
    rw [← mul_pow]
    norm_num
  have h2 : ∑ τ : Fin n → Fin G.size, ∏ i : Fin n, G.width (τ i) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (r : Fin G.size) => G.width r)]
    exact Finset.prod_eq_one (fun _ _ => G.sum_width_eq_one)
  rw [h2, mul_one]
  exact h1

/-- Expectation of `f : GridSample G n → ℝ` under `gridPMF G`. -/
noncomputable def gridExpect (G : PartitionGrid) {n : ℕ} (f : GridSample G n → ℝ) : ℝ :=
  ∑ ω : GridSample G n, gridPMF G ω * f ω

/-- Probability of event `E : GridSample G n → Prop` under `gridPMF G`. -/
noncomputable def gridProb (G : PartitionGrid) {n : ℕ} (E : GridSample G n → Prop) : ℝ :=
  by classical exact ∑ ω : GridSample G n, if E ω then gridPMF G ω else 0

/-- `gridProb G E` is nonnegative. -/
theorem gridProb_nonneg (G : PartitionGrid) {n : ℕ} (E : GridSample G n → Prop) :
    0 ≤ gridProb G E := by
  classical
  unfold gridProb
  apply Finset.sum_nonneg
  intro ω _
  split_ifs
  · exact gridPMF_nonneg G ω
  · exact le_rfl

/-- `gridProb G E ≤ 1`. -/
theorem gridProb_le_one (G : PartitionGrid) {n : ℕ} (E : GridSample G n → Prop) :
    gridProb G E ≤ 1 := by
  classical
  unfold gridProb
  calc
    ∑ ω : GridSample G n, (if E ω then gridPMF G ω else 0)
        ≤ ∑ ω : GridSample G n, gridPMF G ω := by
          apply Finset.sum_le_sum; intro ω _
          split_ifs
          · exact le_rfl
          · exact gridPMF_nonneg G ω
    _ = 1 := gridPMF_sum_eq_one G n

/-- Monotonicity of `gridProb` under pointwise implication. -/
theorem gridProb_mono (G : PartitionGrid) {n : ℕ} {E₁ E₂ : GridSample G n → Prop}
    (h : ∀ ω, E₁ ω → E₂ ω) : gridProb G E₁ ≤ gridProb G E₂ := by
  classical
  unfold gridProb
  apply Finset.sum_le_sum
  intro ω _
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h ω h1) h2
  · exact gridPMF_nonneg G ω
  · exact le_rfl

/-- Two-event union bound under `gridProb`. -/
theorem gridProb_or_le (G : PartitionGrid) {n : ℕ} (E₁ E₂ : GridSample G n → Prop) :
    gridProb G (fun ω => E₁ ω ∨ E₂ ω) ≤ gridProb G E₁ + gridProb G E₂ := by
  classical
  unfold gridProb
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ω _
  have hnn := gridPMF_nonneg G ω
  by_cases h1 : E₁ ω <;> by_cases h2 : E₂ ω
  · simp [h1, h2]; linarith
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- Finite union bound over a `Finset` under `gridProb`. -/
theorem gridProb_exists_le_sum (G : PartitionGrid) {n : ℕ} {ι : Type*}
    (s : Finset ι) (E : ι → GridSample G n → Prop) :
    gridProb G (fun ω => ∃ i ∈ s, E i ω) ≤ ∑ i ∈ s, gridProb G (E i) := by
  classical
  unfold gridProb
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ω _
  by_cases hex : ∃ i ∈ s, E i ω
  · rw [ite_eq_left hex]
    obtain ⟨i₀, hi₀, hE⟩ := hex
    calc
      gridPMF G ω = (if E i₀ ω then gridPMF G ω else 0) := by simp [hE]
      _ ≤ ∑ i ∈ s, (if E i ω then gridPMF G ω else 0) := by
            apply Finset.single_le_sum (fun i _ => ?_) hi₀
            split_ifs
            · exact gridPMF_nonneg G ω
            · exact le_rfl
  · rw [ite_eq_right hex]
    apply Finset.sum_nonneg
    intro i _
    split_ifs
    · exact gridPMF_nonneg G ω
    · exact le_rfl

/-- Partitioning `gridProb` by an arbitrary finite-range value `val : GridSample G n → α`. -/
theorem gridProb_fiberwise {G : PartitionGrid} {n : ℕ} {α : Type*} [DecidableEq α]
    (s : Finset α) (val : GridSample G n → α) (E : GridSample G n → Prop)
    (hs : ∀ ω, E ω → val ω ∈ s) :
    gridProb G E = ∑ a ∈ s, gridProb G (fun ω => val ω = a ∧ E ω) := by
  classical
  unfold gridProb
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hE : E ω
  · rw [ite_eq_left hE, Finset.sum_eq_single (val ω)]
    · simp [hE]
    · intro a _ hne
      simp [Ne.symm hne]
    · intro hnot
      exact absurd (hs ω hE) hnot
  · rw [ite_eq_right hE]
    symm
    apply Finset.sum_eq_zero
    intro a _
    simp [hE]

/-- Exact grid-refinement expectation invariance: if `Set.range G₀.pts ⊆ Set.range G₁.pts`,
then any function factoring through `PartitionGrid.proj` has identical expectation on `G₁` and `G₀`. -/
theorem gridExpect_proj {G₀ G₁ : PartitionGrid} {n : ℕ}
    (hsub : Set.range G₀.pts ⊆ Set.range G₁.pts)
    (F₀ : GridSample G₀ n → ℝ) (F₁ : GridSample G₁ n → ℝ)
    (hF : ∀ ω : GridSample G₁ n, F₁ ω = F₀ (ω.1, fun i => PartitionGrid.proj hsub (ω.2 i))) :
    gridExpect G₁ F₁ = gridExpect G₀ F₀ := by
  unfold gridExpect
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro σ _
  have hfib :
      ∑ τ₁ : Fin n → Fin G₁.size, gridPMF G₁ (σ, τ₁) * F₁ (σ, τ₁) =
        ∑ τ₀ : Fin n → Fin G₀.size,
          ∑ τ₁ ∈ Finset.univ.filter (fun τ₁ : Fin n → Fin G₁.size =>
              (fun i => PartitionGrid.proj hsub (τ₁ i)) = τ₀),
            gridPMF G₁ (σ, τ₁) * F₀ (σ, τ₀) := by
    have hfw := Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin n → Fin G₁.size)))
      (g := fun τ₁ i => PartitionGrid.proj hsub (τ₁ i))
      (f := fun τ₁ => gridPMF G₁ (σ, τ₁) * F₁ (σ, τ₁))
    rw [← hfw]
    apply Finset.sum_congr rfl
    intro τ₀ _
    apply Finset.sum_congr rfl
    intro τ₁ hτ₁
    have heq : (fun i => PartitionGrid.proj hsub (τ₁ i)) = τ₀ :=
      (Finset.mem_filter.mp hτ₁).2
    rw [hF (σ, τ₁), heq]
  rw [hfib]
  apply Finset.sum_congr rfl
  intro τ₀ _
  rw [← Finset.sum_mul]
  congr 1
  unfold gridPMF
  rw [← Finset.mul_sum]
  congr 1
  have hrew :
      ∑ τ₁ ∈ Finset.univ.filter (fun τ₁ : Fin n → Fin G₁.size =>
          (fun i => PartitionGrid.proj hsub (τ₁ i)) = τ₀),
          ∏ i : Fin n, G₁.width (τ₁ i) =
        ∑ τ₁ : Fin n → Fin G₁.size,
          ∏ i : Fin n, if PartitionGrid.proj hsub (τ₁ i) = τ₀ i then G₁.width (τ₁ i) else 0 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro τ₁ _
    by_cases hc : (fun i => PartitionGrid.proj hsub (τ₁ i)) = τ₀
    · rw [ite_eq_left hc]
      exact Finset.prod_congr rfl (fun i _ => by rw [ite_eq_left (congrFun hc i)])
    · rw [ite_eq_right hc]
      have hex : ∃ i : Fin n, PartitionGrid.proj hsub (τ₁ i) ≠ τ₀ i := by
        by_contra hnot
        push Not at hnot
        exact hc (funext hnot)
      obtain ⟨i, hi⟩ := hex
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ite_eq_right hi])
  rw [hrew, ← Fintype.prod_sum (fun (i : Fin n) (r₁ : Fin G₁.size) =>
    if PartitionGrid.proj hsub r₁ = τ₀ i then G₁.width r₁ else 0)]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.sum_filter]
  exact PartitionGrid.sum_width_proj_fiber hsub (τ₀ i)

/-- Exact grid-refinement probability invariance for events factoring through
`PartitionGrid.proj`. -/
theorem gridProb_proj {G₀ G₁ : PartitionGrid} {n : ℕ}
    (hsub : Set.range G₀.pts ⊆ Set.range G₁.pts)
    (E₀ : GridSample G₀ n → Prop) (E₁ : GridSample G₁ n → Prop)
    (hE : ∀ ω : GridSample G₁ n, E₁ ω ↔ E₀ (ω.1, fun i => PartitionGrid.proj hsub (ω.2 i))) :
    gridProb G₁ E₁ = gridProb G₀ E₀ := by
  classical
  have heq := gridExpect_proj hsub
    (fun ω => if E₀ ω then (1 : ℝ) else 0)
    (fun ω => if E₁ ω then (1 : ℝ) else 0)
    (fun ω => by
      by_cases h : E₁ ω
      · simp [h, (hE ω).mp h]
      · simp [h, mt (hE ω).mpr h])
  have hlhs :
      gridExpect G₁ (fun ω => if E₁ ω then (1 : ℝ) else 0) = gridProb G₁ E₁ := by
    unfold gridExpect gridProb
    apply Finset.sum_congr rfl
    intro ω _
    by_cases h : E₁ ω <;> simp [h]
  have hrhs :
      gridExpect G₀ (fun ω => if E₀ ω then (1 : ℝ) else 0) = gridProb G₀ E₀ := by
    unfold gridExpect gridProb
    apply Finset.sum_congr rfl
    intro ω _
    by_cases h : E₀ ω <;> simp [h]
  rw [← hlhs, ← hrhs]
  exact heq

/-- Discrete timestamp restriction `R^{σ,τ}_p` on `PartitionGrid G`: keeps coordinate `i` as `*`
(`none`) when `G.upper (ω.2 i) ≤ p`, and fixes it to `ω.1 i` otherwise. -/
noncomputable def gridRestrict (G : PartitionGrid) {n : ℕ} (ω : GridSample G n)
    (p : ℝ) : Restriction n :=
  fun i => if G.upper (ω.2 i) ≤ p then none else some (ω.1 i)

/-- Monotonicity of `gridRestrict` in time `p`: if `p ≤ q`, then `R_q` is refined by `R_p`
(`restrExtends (R_q) (R_p)`). -/
theorem gridRestrict_extends (G : PartitionGrid) {n : ℕ} (ω : GridSample G n)
    {p q : ℝ} (hpq : p ≤ q) :
    restrExtends (gridRestrict G ω q) (gridRestrict G ω p) := by
  intro i b hq
  unfold gridRestrict at hq ⊢
  by_cases h1 : G.upper (ω.2 i) ≤ q
  · simp [h1] at hq
  · have h2 : ¬ G.upper (ω.2 i) ≤ p := fun hle => h1 (hle.trans hpq)
    simp only [h1, ↓reduceIte] at hq
    simp [h2, hq]

/-- Grid-refinement invariance of `gridRestrict`: for every `p ∈ Set.range G₀.pts`,
`gridRestrict G₁ ω p = gridRestrict G₀ (ω.1, proj ∘ ω.2) p`. -/
theorem gridRestrict_proj {G₀ G₁ : PartitionGrid} {n : ℕ}
    (hsub : Set.range G₀.pts ⊆ Set.range G₁.pts) (ω : GridSample G₁ n)
    {p : ℝ} (hp : p ∈ Set.range G₀.pts) :
    gridRestrict G₁ ω p =
      gridRestrict G₀ (ω.1, fun i => PartitionGrid.proj hsub (ω.2 i)) p := by
  funext i
  unfold gridRestrict
  simp only [PartitionGrid.upper_le_iff_proj hsub (ω.2 i) hp]

/-- Exact marginal law of `gridRestrict G · p`: whenever `p ∈ Set.range G.pts`,
`Pr[gridRestrict G ω p = ρ] = restrictPMF p ρ` for every `ρ : Restriction n`. -/
theorem gridRestrict_marginal (G : PartitionGrid) {n : ℕ} {p : ℝ} (hp : p ∈ Set.range G.pts)
    (ρ : Restriction n) :
    gridProb G (fun ω => gridRestrict G ω p = ρ) = restrictPMF p ρ := by
  classical
  unfold gridProb gridPMF restrictPMF
  let e : (Fin n → Bool) × (Fin n → Fin G.size) ≃ (Fin n → Bool × Fin G.size) :=
    { toFun := fun q i => (q.1 i, q.2 i)
      invFun := fun z => (fun i => (z i).1, fun i => (z i).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  have hrew :
      (∑ σ : Fin n → Bool, ∑ τ : Fin n → Fin G.size,
          if gridRestrict G (σ, τ) p = ρ then (2 : ℝ)⁻¹ ^ n * ∏ i : Fin n, G.width (τ i) else 0) =
        ∑ z : Fin n → Bool × Fin G.size,
          ∏ i : Fin n,
            if (if G.upper (z i).2 ≤ p then none else some (z i).1) = ρ i then
              (2 : ℝ)⁻¹ * G.width (z i).2
            else 0 := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ (fun ⟨σ, τ⟩ => ?_)
    have hpow : (2 : ℝ)⁻¹ ^ n = ∏ _i : Fin n, (2 : ℝ)⁻¹ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hcond :
        gridRestrict G (σ, τ) p = ρ ↔
          ∀ i : Fin n, (if G.upper (τ i) ≤ p then none else some (σ i)) = ρ i := by
      constructor
      · intro h i; exact congrFun h i
      · intro h; exact funext h
    by_cases hc : gridRestrict G (σ, τ) p = ρ
    · rw [ite_eq_left hc, hpow, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      have hi := (hcond.mp hc) i
      simp only [e, Equiv.coe_fn_mk]
      rw [ite_eq_left hi]
    · rw [ite_eq_right hc]
      have hnot : ¬ ∀ i : Fin n, (if G.upper (τ i) ≤ p then none else some (σ i)) = ρ i :=
        fun h => hc (hcond.mpr h)
      push Not at hnot
      obtain ⟨i, hi⟩ := hnot
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp only [e, Equiv.coe_fn_mk]
      rw [ite_eq_right hi]
  trans (∑ z : Fin n → Bool × Fin G.size,
      ∏ i : Fin n,
        if (if G.upper (z i).2 ≤ p then none else some (z i).1) = ρ i then
          (2 : ℝ)⁻¹ * G.width (z i).2
        else 0)
  · rw [Fintype.sum_prod_type]
    refine Eq.trans ?_ hrew
    apply Finset.sum_congr rfl; intro σ _
    apply Finset.sum_congr rfl; intro τ _
    by_cases hc : gridRestrict G (σ, τ) p = ρ <;> simp [hc]
  rw [← Fintype.prod_sum (fun (i : Fin n) (br : Bool × Fin G.size) =>
    if (if G.upper br.2 ≤ p then none else some br.1) = ρ i then
      (2 : ℝ)⁻¹ * G.width br.2
    else 0)]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  cases hρ : ρ i with
  | none =>
      have hsub :
          ∑ b : Bool, ∑ r : Fin G.size,
              (if (if G.upper r ≤ p then none else some b) = (none : Option Bool) then
                (2 : ℝ)⁻¹ * G.width r
              else 0) =
            ∑ _b : Bool, (2 : ℝ)⁻¹ *
              ∑ r ∈ Finset.univ.filter (fun r : Fin G.size => G.upper r ≤ p), G.width r := by
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.mul_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro r _
        by_cases hr : G.upper r ≤ p <;> simp [hr]
      rw [hsub, PartitionGrid.sum_width_upper_le G hp, Fintype.sum_bool]
      simp [coordPMF]
      ring
  | some b₀ =>
      have hsub :
          ∑ b : Bool, ∑ r : Fin G.size,
              (if (if G.upper r ≤ p then none else some b) = some b₀ then
                (2 : ℝ)⁻¹ * G.width r
              else 0) =
            (2 : ℝ)⁻¹ *
              ∑ r ∈ Finset.univ.filter (fun r : Fin G.size => ¬ G.upper r ≤ p), G.width r := by
        rw [Fintype.sum_bool]
        have hfalse : ∀ b : Bool, b ≠ b₀ →
            ∑ r : Fin G.size,
              (if (if G.upper r ≤ p then none else some b) = some b₀ then
                (2 : ℝ)⁻¹ * G.width r
              else 0) = 0 := by
          intro b hne
          apply Finset.sum_eq_zero
          intro r _
          by_cases hr : G.upper r ≤ p <;> simp [hr, hne]
        have htrue :
            ∑ r : Fin G.size,
              (if (if G.upper r ≤ p then none else some b₀) = some b₀ then
                (2 : ℝ)⁻¹ * G.width r
              else 0) =
              (2 : ℝ)⁻¹ *
                ∑ r ∈ Finset.univ.filter (fun r : Fin G.size => ¬ G.upper r ≤ p), G.width r := by
          rw [Finset.mul_sum, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro r _
          by_cases hr : G.upper r ≤ p <;> simp [hr]
        cases b₀
        · rw [hfalse true (by decide), htrue, zero_add]
        · rw [hfalse false (by decide), htrue, add_zero]
      have hcompl :
          ∑ r ∈ Finset.univ.filter (fun r : Fin G.size => ¬ G.upper r ≤ p), G.width r = 1 - p := by
        have hadd := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin G.size)))
          (p := fun r => G.upper r ≤ p) G.width
        rw [PartitionGrid.sum_width_upper_le G hp, G.sum_width_eq_one] at hadd
        linarith
      rw [hsub, hcompl]
      simp [coordPMF]
      ring

/-- Expectation bridge: for `p ∈ Set.range G.pts`, `𝔼[g(R_p)] = restrictExpect p g`. -/
theorem gridExpect_gridRestrict (G : PartitionGrid) {n : ℕ} {p : ℝ} (hp : p ∈ Set.range G.pts)
    (g : Restriction n → ℝ) :
    gridExpect G (fun ω => g (gridRestrict G ω p)) = restrictExpect p g := by
  classical
  unfold gridExpect restrictExpect
  have hfib := Finset.sum_fiberwise (s := (Finset.univ : Finset (GridSample G n)))
    (g := fun ω => gridRestrict G ω p) (f := fun ω => gridPMF G ω * g (gridRestrict G ω p))
  rw [← hfib]
  have hsub :
      ∑ ρ : Restriction n,
          ∑ ω ∈ Finset.univ.filter (fun ω => gridRestrict G ω p = ρ),
            gridPMF G ω * g (gridRestrict G ω p) =
        ∑ ρ : Restriction n,
          ∑ ω ∈ Finset.univ.filter (fun ω => gridRestrict G ω p = ρ),
            gridPMF G ω * g ρ := by
    apply Finset.sum_congr rfl
    intro ρ _
    apply Finset.sum_congr rfl
    intro ω hω
    rw [(Finset.mem_filter.mp hω).2]
  rw [hsub]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [← Finset.sum_mul]
  congr 1
  have hm := gridRestrict_marginal G hp ρ
  unfold gridProb at hm
  rw [Finset.sum_filter, ← hm]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hc : gridRestrict G ω p = ρ <;> simp [hc]

/-- Probability bridge: for `p ∈ Set.range G.pts`, `Pr[E(R_p)] = restrictProb p E`. -/
theorem gridProb_gridRestrict (G : PartitionGrid) {n : ℕ} {p : ℝ} (hp : p ∈ Set.range G.pts)
    (E : Restriction n → Prop) :
    gridProb G (fun ω => E (gridRestrict G ω p)) = restrictProb p E := by
  classical
  have h := gridExpect_gridRestrict G hp (fun ρ => if E ρ then (1 : ℝ) else 0)
  have hlhs :
      gridExpect G (fun ω => if E (gridRestrict G ω p) then (1 : ℝ) else 0) =
        gridProb G (fun ω => E (gridRestrict G ω p)) := by
    unfold gridExpect gridProb
    apply Finset.sum_congr rfl
    intro ω _
    by_cases hE : E (gridRestrict G ω p) <;> simp [hE]
  have hrhs :
      restrictExpect p (fun ρ => if E ρ then (1 : ℝ) else 0) = restrictProb p E := by
    unfold restrictExpect restrictProb
    apply Finset.sum_congr rfl
    intro ρ _
    by_cases hE : E ρ <;> simp [hE]
  rw [← hlhs, ← hrhs]
  exact h

/-- **Conditional Refinement Factorization (Core of Lemma 9):**
Suppose `0 < p`, `0 ≤ q' ≤ p`, both `p, q' ∈ Set.range G.pts`, and `P_out : GridSample G n → Prop`
is invariant under modifying `(ω.1 i, ω.2 i)` on coordinates `i` where `ρ i = none` while
preserving `G.upper (ω.2 i) ≤ p`. Then conditioning on `{R_p = ρ ∧ P_out}` renders `R_{q'}`
an independent `R_{q'/p}` refinement of `ρ`. -/
theorem gridProb_cond_refine (G : PartitionGrid) {n : ℕ} {p q' : ℝ}
    (hp_pos : 0 < p) (hp : p ∈ Set.range G.pts)
    (_hq0 : 0 ≤ q') (hqp : q' ≤ p) (hq : q' ∈ Set.range G.pts)
    (ρ : Restriction n) (P_out : GridSample G n → Prop)
    (hP : ∀ ω ω' : GridSample G n,
      (∀ i, ρ i ≠ none → ω'.1 i = ω.1 i ∧ ω'.2 i = ω.2 i) →
      (∀ i, ρ i = none → G.upper (ω'.2 i) ≤ p) →
      gridRestrict G ω p = ρ → (P_out ω ↔ P_out ω'))
    (Q : Restriction n → Prop) :
    gridProb G (fun ω => gridRestrict G ω p = ρ ∧ P_out ω ∧ Q (gridRestrict G ω q')) =
      gridProb G (fun ω => gridRestrict G ω p = ρ ∧ P_out ω) *
        restrictProb (q' / p) (fun θ => Q (refineRestr ρ θ)) := by
  classical
  -- Construct canonical interval `r₀ : Fin G.size` with `G.upper r₀ ≤ p`.
  let r₀ : Fin G.size := ⟨0, G.hsize⟩
  have hr₀_le : G.upper r₀ ≤ p := by
    obtain ⟨k, hk⟩ := hp
    have hk_pos : 0 < k.val := by
      by_contra h0
      have hk0 : k = 0 := Fin.ext (by simpa using h0)
      rw [hk0, G.hzero] at hk
      linarith
    have hsucc : r₀.succ ≤ k := by change 1 ≤ k.val; omega
    unfold PartitionGrid.upper
    rw [← hk]
    exact G.hmono.monotone hsucc
  -- Decompose coordinates into `B` (`ρ i ≠ none`) and `F` (`ρ i = none`).
  let B := {i : Fin n // ρ i ≠ none}
  let F := {i : Fin n // ρ i = none}
  let split : (Fin n → Bool × Fin G.size) ≃ (B → Bool × Fin G.size) × (F → Bool × Fin G.size) :=
    { toFun := fun z => (fun i => z i.1, fun i => z i.1)
      invFun := fun uv i => if h : ρ i = none then uv.2 ⟨i, h⟩ else uv.1 ⟨i, h⟩
      left_inv := fun z => by funext i; by_cases h : ρ i = none <;> simp [h]
      right_inv := fun ⟨u, v⟩ => by
        ext i <;> simp [i.2] }
  let pairToSample : (Fin n → Bool × Fin G.size) ≃ GridSample G n :=
    { toFun := fun z => (fun i => (z i).1, fun i => (z i).2)
      invFun := fun ω i => (ω.1 i, ω.2 i)
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let e : GridSample G n ≃ (B → Bool × Fin G.size) × (F → Bool × Fin G.size) :=
    pairToSample.symm.trans split
  let mkSample (u : B → Bool × Fin G.size) (v : F → Bool × Fin G.size) : GridSample G n :=
    e.symm (u, v)
  let v₀ : F → Bool × Fin G.size := fun _ => (false, r₀)
  -- Helper lemmas on `mkSample`.
  have hmk_B : ∀ u v (i : B),
      (mkSample u v).1 i.1 = (u i).1 ∧ (mkSample u v).2 i.1 = (u i).2 := by
    intro u v i
    have hi : ρ i.1 ≠ none := i.2
    simp [mkSample, e, pairToSample, split, hi]
  have hmk_F : ∀ u v (i : F),
      (mkSample u v).1 i.1 = (v i).1 ∧ (mkSample u v).2 i.1 = (v i).2 := by
    intro u v i
    have hi : ρ i.1 = none := i.2
    simp [mkSample, e, pairToSample, split, hi]
  let goodB (u : B → Bool × Fin G.size) : Prop :=
    (∀ i : B, ¬ G.upper (u i).2 ≤ p ∧ some (u i).1 = ρ i.1) ∧
    P_out (mkSample u v₀)
  let goodF (v : F → Bool × Fin G.size) : Prop :=
    ∀ i : F, G.upper (v i).2 ≤ p
  have hcond_split : ∀ u v,
      (gridRestrict G (mkSample u v) p = ρ ∧ P_out (mkSample u v)) ↔ goodB u ∧ goodF v := by
    intro u v
    constructor
    · rintro ⟨hR, hPo⟩
      have hu1 : ∀ i : B, ¬ G.upper (u i).2 ≤ p ∧ some (u i).1 = ρ i.1 := by
        intro i
        have hi := congrFun hR i.1
        rw [gridRestrict, (hmk_B u v i).1, (hmk_B u v i).2] at hi
        by_cases hle : G.upper (u i).2 ≤ p
        · simp only [hle, ↓reduceIte] at hi
          exact absurd hi.symm i.2
        · simp only [hle, ↓reduceIte] at hi
          exact ⟨hle, hi⟩
      have hv1 : goodF v := by
        intro i
        have hi := congrFun hR i.1
        rw [gridRestrict, (hmk_F u v i).2] at hi
        by_cases hle : G.upper (v i).2 ≤ p
        · exact hle
        · simp only [hle, ↓reduceIte] at hi
          rw [i.2] at hi
          cases hi
      have hP0 := (hP (mkSample u v) (mkSample u v₀)
        (fun i hi => by
          rw [(hmk_B u v ⟨i, hi⟩).1, (hmk_B u v ⟨i, hi⟩).2,
            (hmk_B u v₀ ⟨i, hi⟩).1, (hmk_B u v₀ ⟨i, hi⟩).2]; exact ⟨rfl, rfl⟩)
        (fun i hi => by
          rw [(hmk_F u v₀ ⟨i, hi⟩).2]; exact hr₀_le)
        hR).mp hPo
      exact ⟨⟨hu1, hP0⟩, hv1⟩
    · rintro ⟨⟨hu1, hP0⟩, hv1⟩
      have hR : gridRestrict G (mkSample u v) p = ρ := by
        funext i
        unfold gridRestrict
        by_cases hi : ρ i = none
        · rw [(hmk_F u v ⟨i, hi⟩).2, ite_eq_left (hv1 ⟨i, hi⟩), hi]
        · obtain ⟨hnot, heqs⟩ := hu1 ⟨i, hi⟩
          rw [(hmk_B u v ⟨i, hi⟩).1, (hmk_B u v ⟨i, hi⟩).2, ite_eq_right hnot, heqs]
      have hPo := (hP (mkSample u v₀) (mkSample u v)
        (fun i hi => by
          rw [(hmk_B u v ⟨i, hi⟩).1, (hmk_B u v ⟨i, hi⟩).2,
            (hmk_B u v₀ ⟨i, hi⟩).1, (hmk_B u v₀ ⟨i, hi⟩).2]; exact ⟨rfl, rfl⟩)
        (fun i hi => by
          rw [(hmk_F u v ⟨i, hi⟩).2]; exact hv1 ⟨i, hi⟩)
        (by
          funext i; unfold gridRestrict
          by_cases hi : ρ i = none
          · rw [(hmk_F u v₀ ⟨i, hi⟩).2, ite_eq_left hr₀_le, hi]
          · obtain ⟨hnot, heqs⟩ := hu1 ⟨i, hi⟩
            rw [(hmk_B u v₀ ⟨i, hi⟩).1, (hmk_B u v₀ ⟨i, hi⟩).2, ite_eq_right hnot, heqs])).mp hP0
      exact ⟨hR, hPo⟩
  -- Factor `gridPMF G (mkSample u v)` into `wB u * wF v`.
  let wB (u : B → Bool × Fin G.size) : ℝ := ∏ i : B, (2 : ℝ)⁻¹ * G.width (u i).2
  let wF (v : F → Bool × Fin G.size) : ℝ := ∏ i : F, (2 : ℝ)⁻¹ * G.width (v i).2
  have hpmf_split : ∀ u v, gridPMF G (mkSample u v) = wB u * wF v := by
    intro u v
    unfold gridPMF
    have hpow : (2 : ℝ)⁻¹ ^ n = ∏ _i : Fin n, (2 : ℝ)⁻¹ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpow, ← Finset.prod_mul_distrib]
    let eBF : B ⊕ F ≃ Fin n :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun i => if h : ρ i = none then Sum.inr ⟨i, h⟩ else Sum.inl ⟨i, h⟩
        left_inv := fun x => by cases x with
          | inl i => simp [i.2]
          | inr i => simp [i.2]
        right_inv := fun i => by by_cases h : ρ i = none <;> simp [h] }
    rw [← Fintype.prod_equiv eBF _ _ (fun x => by rfl)]
    rw [Fintype.prod_sum_type]
    congr 1
    · apply Finset.prod_congr rfl; intro i _; simp [eBF, hmk_B]
    · apply Finset.prod_congr rfl; intro i _; simp [eBF, hmk_F]
  -- Evaluate `∑ v, if goodF v then wF v else 0 = p ^ Fintype.card F`.
  have hsum_v :
      (∑ v : F → Bool × Fin G.size, if goodF v then wF v else 0) = p ^ Fintype.card F := by
    have hrew :
        ∑ v : F → Bool × Fin G.size, (if goodF v then wF v else 0) =
          ∑ v : F → Bool × Fin G.size,
            ∏ i : F, if G.upper (v i).2 ≤ p then (2 : ℝ)⁻¹ * G.width (v i).2 else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : goodF v
      · rw [ite_eq_left hv]
        exact Finset.prod_congr rfl (fun i _ => by rw [ite_eq_left (hv i)])
      · rw [ite_eq_right hv]
        have hex : ∃ i : F, ¬ G.upper (v i).2 ≤ p := not_forall.mp hv
        obtain ⟨i, hi⟩ := hex
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ite_eq_right hi])
    rw [hrew, ← Fintype.prod_sum (fun (_ : F) (br : Bool × Fin G.size) =>
      if G.upper br.2 ≤ p then (2 : ℝ)⁻¹ * G.width br.2 else 0)]
    have hterm :
        (∑ br : Bool × Fin G.size, if G.upper br.2 ≤ p then (2 : ℝ)⁻¹ * G.width br.2 else 0) = p := by
      rw [Fintype.sum_prod_type]
      have h1 : ∀ b : Bool,
          ∑ r : Fin G.size, (if G.upper r ≤ p then (2 : ℝ)⁻¹ * G.width r else 0) =
            (2 : ℝ)⁻¹ * p := by
        intro b
        rw [← Finset.sum_filter, ← Finset.mul_sum, PartitionGrid.sum_width_upper_le G hp]
      rw [Fintype.sum_bool, h1 true]
      ring
    simp_rw [hterm, Finset.prod_const, Finset.card_univ]
  -- Express `restrictProb (q' / p)` over `F → Option Bool`.
  let extF (v : F → Bool × Fin G.size) : Restriction n :=
    fun i => if h : ρ i = none then
      (if G.upper (v ⟨i, h⟩).2 ≤ q' then none else some (v ⟨i, h⟩).1)
    else ρ i
  have hrestrict_eq : ∀ u v, goodB u → goodF v →
      gridRestrict G (mkSample u v) q' = extF v := by
    intro u v ⟨hu1, _⟩ _
    funext i
    unfold gridRestrict extF
    by_cases hi : ρ i = none
    · simp only [hi, ↓reduceDIte]
      rw [(hmk_F u v ⟨i, hi⟩).1, (hmk_F u v ⟨i, hi⟩).2]
    · simp only [hi, ↓reduceDIte]
      obtain ⟨hnot_p, heqs⟩ := hu1 ⟨i, hi⟩
      have hnot_q : ¬ G.upper (u ⟨i, hi⟩).2 ≤ q' := fun hle => hnot_p (hle.trans hqp)
      rw [(hmk_B u v ⟨i, hi⟩).1, (hmk_B u v ⟨i, hi⟩).2, ite_eq_right hnot_q, heqs]
  have hsum_v_Q :
      ∑ v : F → Bool × Fin G.size,
          (if goodF v ∧ Q (extF v) then wF v else 0) =
        p ^ Fintype.card F * restrictProb (q' / p) (fun θ => Q (refineRestr ρ θ)) := by
    -- Fiber over `θ_F : F → Option Bool`.
    let resF (v : F → Bool × Fin G.size) (i : F) : Option Bool :=
      if G.upper (v i).2 ≤ q' then none else some (v i).1
    let liftθ (θF : F → Option Bool) : Restriction n :=
      fun i => if h : ρ i = none then θF ⟨i, h⟩ else ρ i
    have hext_eq : ∀ v, extF v = liftθ (resF v) := by
      intro v; funext i; by_cases h : ρ i = none <;> simp [extF, liftθ, resF, h]
    have hfib_v :
        ∑ v : F → Bool × Fin G.size, (if goodF v ∧ Q (extF v) then wF v else 0) =
          ∑ θF : F → Option Bool,
            if Q (liftθ θF) then
              ∑ v : F → Bool × Fin G.size, if goodF v ∧ resF v = θF then wF v else 0
            else 0 := by
      have hfw := Finset.sum_fiberwise (s := (Finset.univ : Finset (F → Bool × Fin G.size)))
        (g := resF) (f := fun v => if goodF v ∧ Q (extF v) then wF v else 0)
      rw [← hfw]
      apply Finset.sum_congr rfl; intro θF _
      by_cases hQ : Q (liftθ θF)
      · rw [ite_eq_left hQ, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro v _
        by_cases hr : resF v = θF
        · have heq : extF v = liftθ θF := by rw [hext_eq v, hr]
          by_cases hv : goodF v <;> simp [hv, hr, heq, hQ]
        · simp [hr]
      · rw [ite_eq_right hQ]
        apply Finset.sum_eq_zero; intro v hv
        have hr : resF v = θF := (Finset.mem_filter.mp hv).2
        have heq : extF v = liftθ θF := by rw [hext_eq v, hr]
        simp [heq, hQ]
    have hmass_θF : ∀ θF : F → Option Bool,
        (∑ v : F → Bool × Fin G.size, if goodF v ∧ resF v = θF then wF v else 0) =
          p ^ Fintype.card F * ∏ i : F, coordPMF (q' / p) (θF i) := by
      intro θF
      have hrew :
          (∑ v : F → Bool × Fin G.size, if goodF v ∧ resF v = θF then wF v else 0) =
            ∑ v : F → Bool × Fin G.size,
              ∏ i : F,
                if G.upper (v i).2 ≤ p ∧
                    (if G.upper (v i).2 ≤ q' then none else some (v i).1) = θF i then
                  (2 : ℝ)⁻¹ * G.width (v i).2
                else 0 := by
        apply Finset.sum_congr rfl; intro v _
        have hiff : (goodF v ∧ resF v = θF) ↔
            ∀ i : F, G.upper (v i).2 ≤ p ∧
              (if G.upper (v i).2 ≤ q' then none else some (v i).1) = θF i := by
          constructor
          · rintro ⟨hv, hr⟩ i; exact ⟨hv i, congrFun hr i⟩
          · intro hall; exact ⟨fun i => (hall i).1, funext (fun i => (hall i).2)⟩
        by_cases hc : goodF v ∧ resF v = θF
        · rw [ite_eq_left hc]
          exact Finset.prod_congr rfl (fun i _ => by rw [ite_eq_left (hiff.mp hc i)])
        · rw [ite_eq_right hc]
          obtain ⟨i, hi⟩ := not_forall.mp (fun h => hc (hiff.mpr h))
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [ite_eq_right hi])
      rw [hrew, ← Fintype.prod_sum (fun (i : F) (br : Bool × Fin G.size) =>
        if G.upper br.2 ≤ p ∧
            (if G.upper br.2 ≤ q' then none else some br.1) = θF i then
          (2 : ℝ)⁻¹ * G.width br.2
        else 0)]
      have hpow_p : p ^ Fintype.card F = ∏ _i : F, p := by
        rw [Finset.prod_const, Finset.card_univ]
      rw [hpow_p, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro i _
      rw [Fintype.sum_prod_type]
      cases hθ : θF i with
      | none =>
          have hsub :
              ∑ b : Bool, ∑ r : Fin G.size,
                  (if G.upper r ≤ p ∧ (if G.upper r ≤ q' then none else some b) =
                      (none : Option Bool) then
                    (2 : ℝ)⁻¹ * G.width r else 0) =
                ∑ _b : Bool, (2 : ℝ)⁻¹ *
                  ∑ r ∈ Finset.univ.filter (fun r : Fin G.size => G.upper r ≤ q'), G.width r := by
            apply Finset.sum_congr rfl; intro b _
            rw [Finset.mul_sum, Finset.sum_filter]
            apply Finset.sum_congr rfl; intro r _
            by_cases h1 : G.upper r ≤ q'
            · simp [h1, h1.trans hqp]
            · simp [h1]
          rw [hsub, PartitionGrid.sum_width_upper_le G hq, Fintype.sum_bool]
          simp [coordPMF]
          have hpne : p ≠ 0 := ne_of_gt hp_pos
          field_simp [hpne]
          ring
      | some b₀ =>
          have hsub :
              ∑ b : Bool, ∑ r : Fin G.size,
                  (if G.upper r ≤ p ∧ (if G.upper r ≤ q' then none else some b) = some b₀ then
                    (2 : ℝ)⁻¹ * G.width r else 0) =
                (2 : ℝ)⁻¹ *
                  ∑ r ∈ Finset.univ.filter (fun r : Fin G.size =>
                    ¬ G.upper r ≤ q' ∧ G.upper r ≤ p), G.width r := by
            rw [Fintype.sum_bool]
            have hfalse : ∀ b : Bool, b ≠ b₀ →
                ∑ r : Fin G.size,
                  (if G.upper r ≤ p ∧ (if G.upper r ≤ q' then none else some b) = some b₀ then
                    (2 : ℝ)⁻¹ * G.width r else 0) = 0 := by
              intro b hne
              apply Finset.sum_eq_zero; intro r _
              by_cases h1 : G.upper r ≤ p <;> by_cases h2 : G.upper r ≤ q' <;>
                simp [h1, h2, hne]
            have htrue :
                ∑ r : Fin G.size,
                  (if G.upper r ≤ p ∧ (if G.upper r ≤ q' then none else some b₀) = some b₀ then
                    (2 : ℝ)⁻¹ * G.width r else 0) =
                  (2 : ℝ)⁻¹ *
                    ∑ r ∈ Finset.univ.filter (fun r : Fin G.size =>
                      ¬ G.upper r ≤ q' ∧ G.upper r ≤ p), G.width r := by
              rw [Finset.mul_sum, Finset.sum_filter]
              apply Finset.sum_congr rfl; intro r _
              by_cases h1 : G.upper r ≤ p <;> by_cases h2 : G.upper r ≤ q' <;>
                simp [h1, h2, and_comm]
            cases b₀
            · rw [hfalse true (by decide), zero_add, htrue]
            · rw [htrue, hfalse false (by decide), add_zero]
          have hdiff :
              ∑ r ∈ Finset.univ.filter (fun r : Fin G.size =>
                  ¬ G.upper r ≤ q' ∧ G.upper r ≤ p), G.width r = p - q' := by
            have hpart := Finset.sum_filter_add_sum_filter_not
              (s := Finset.univ.filter (fun r : Fin G.size => G.upper r ≤ p))
              (p := fun r => G.upper r ≤ q') G.width
            have h1 :
                (Finset.univ.filter (fun r : Fin G.size => G.upper r ≤ p)).filter
                    (fun r => G.upper r ≤ q') =
                  Finset.univ.filter (fun r : Fin G.size => G.upper r ≤ q') := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun h => h.2, fun h => ⟨h.trans hqp, h⟩⟩
            have h2 :
                (Finset.univ.filter (fun r : Fin G.size => G.upper r ≤ p)).filter
                    (fun r => ¬ G.upper r ≤ q') =
                  Finset.univ.filter (fun r : Fin G.size => ¬ G.upper r ≤ q' ∧ G.upper r ≤ p) := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
            rw [h1, h2, PartitionGrid.sum_width_upper_le G hq,
              PartitionGrid.sum_width_upper_le G hp] at hpart
            linarith
          rw [hsub, hdiff]
          simp [coordPMF]
          have hpne : p ≠ 0 := ne_of_gt hp_pos
          field_simp [hpne]
    rw [hfib_v]
    simp_rw [hmass_θF]
    have hpull : ∀ θF : F → Option Bool,
        (if Q (liftθ θF) then p ^ Fintype.card F * ∏ i : F, coordPMF (q' / p) (θF i) else 0) =
          p ^ Fintype.card F * (if Q (liftθ θF) then ∏ i : F, coordPMF (q' / p) (θF i) else 0) :=
      fun θF => by by_cases hQ : Q (liftθ θF) <;> simp [hQ]
    simp_rw [hpull, ← Finset.mul_sum]
    congr 1
    -- Match `∑ θF, if Q (liftθ θF) then ∏ i : F, coordPMF (q'/p) (θF i)` with `restrictProb`.
    unfold restrictProb restrictPMF
    let splitθ : Restriction n ≃ (B → Option Bool) × (F → Option Bool) :=
      { toFun := fun θ => (fun i => θ i.1, fun i => θ i.1)
        invFun := fun uv i => if h : ρ i = none then uv.2 ⟨i, h⟩ else uv.1 ⟨i, h⟩
        left_inv := fun θ => by funext i; by_cases h : ρ i = none <;> simp [h]
        right_inv := fun ⟨u, v⟩ => by ext i <;> simp [i.2] }
    rw [← Fintype.sum_equiv splitθ.symm _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro θF _
    have href : ∀ θB : B → Option Bool, refineRestr ρ (splitθ.symm (θB, θF)) = liftθ θF := by
      intro θB; funext i
      by_cases hi : ρ i = none
      · simp [refineRestr, liftθ, splitθ, hi]
      · cases hρi : ρ i with
        | none => exact absurd hρi hi
        | some b => simp [refineRestr, liftθ, hρi]
    have hpmf_θ : ∀ θB : B → Option Bool,
        (∏ i : Fin n, coordPMF (q' / p) (splitθ.symm (θB, θF) i)) =
          (∏ i : B, coordPMF (q' / p) (θB i)) * (∏ i : F, coordPMF (q' / p) (θF i)) := by
      intro θB
      let eBF : B ⊕ F ≃ Fin n :=
        { toFun := Sum.elim Subtype.val Subtype.val
          invFun := fun i => if h : ρ i = none then Sum.inr ⟨i, h⟩ else Sum.inl ⟨i, h⟩
          left_inv := fun x => by cases x with
            | inl i => simp [i.2]
            | inr i => simp [i.2]
          right_inv := fun i => by by_cases h : ρ i = none <;> simp [h] }
      rw [← Fintype.prod_equiv eBF _ _ (fun _ => rfl), Fintype.prod_sum_type]
      congr 1
      · apply Finset.prod_congr rfl; intro i _; simp [eBF, splitθ, i.2]
      · apply Finset.prod_congr rfl; intro i _; simp [eBF, splitθ, i.2]
    simp_rw [href, hpmf_θ]
    by_cases hQ : Q (liftθ θF)
    · simp only [hQ, ↓reduceIte]
      rw [← Finset.sum_mul]
      have hB1 : ∑ θB : B → Option Bool, ∏ i : B, coordPMF (q' / p) (θB i) = 1 := by
        rw [← Fintype.prod_sum (fun (_ : B) (o : Option Bool) => coordPMF (q' / p) o)]
        exact Finset.prod_eq_one (fun _ _ => sum_coordPMF _)
      rw [hB1, one_mul]
    · simp [hQ]
  -- Combine both sides via `e`.
  unfold gridProb
  rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl),
    ← Fintype.sum_equiv e.symm _ _ (fun _ => rfl),
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hLHS :
      ∑ u : B → Bool × Fin G.size, ∑ v : F → Bool × Fin G.size,
          (if gridRestrict G (mkSample u v) p = ρ ∧ P_out (mkSample u v) ∧
              Q (gridRestrict G (mkSample u v) q') then
            gridPMF G (mkSample u v) else 0) =
        (∑ u : B → Bool × Fin G.size, if goodB u then wB u else 0) *
          (∑ v : F → Bool × Fin G.size, if goodF v ∧ Q (extF v) then wF v else 0) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro u _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro v _
    by_cases hu : goodB u <;> by_cases hv : goodF v
    · have hc := (hcond_split u v).mpr ⟨hu, hv⟩
      rw [hrestrict_eq u v hu hv, hpmf_split u v]
      by_cases hQ : Q (extF v) <;> simp [hc, hu, hv, hQ]
    · have hnc : ¬ (gridRestrict G (mkSample u v) p = ρ ∧ P_out (mkSample u v) ∧
          Q (gridRestrict G (mkSample u v) q')) :=
        fun h => hv ((hcond_split u v).mp ⟨h.1, h.2.1⟩).2
      simp [hnc, hv]
    · have hnc : ¬ (gridRestrict G (mkSample u v) p = ρ ∧ P_out (mkSample u v) ∧
          Q (gridRestrict G (mkSample u v) q')) :=
        fun h => hu ((hcond_split u v).mp ⟨h.1, h.2.1⟩).1
      simp [hnc, hu]
    · have hnc : ¬ (gridRestrict G (mkSample u v) p = ρ ∧ P_out (mkSample u v) ∧
          Q (gridRestrict G (mkSample u v) q')) :=
        fun h => hu ((hcond_split u v).mp ⟨h.1, h.2.1⟩).1
      simp [hnc, hu]
  have hRHS :
      ∑ u : B → Bool × Fin G.size, ∑ v : F → Bool × Fin G.size,
          (if gridRestrict G (mkSample u v) p = ρ ∧ P_out (mkSample u v) then
            gridPMF G (mkSample u v) else 0) =
        (∑ u : B → Bool × Fin G.size, if goodB u then wB u else 0) *
          (∑ v : F → Bool × Fin G.size, if goodF v then wF v else 0) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro u _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro v _
    by_cases hu : goodB u <;> by_cases hv : goodF v
    · have hc := (hcond_split u v).mpr ⟨hu, hv⟩
      rw [hpmf_split u v]
      simp [hc, hu, hv]
    · have hnc : ¬ (gridRestrict G (mkSample u v) p = ρ ∧ P_out (mkSample u v)) :=
        fun h => hv ((hcond_split u v).mp h).2
      simp [hnc, hv]
    · have hnc : ¬ (gridRestrict G (mkSample u v) p = ρ ∧ P_out (mkSample u v)) :=
        fun h => hu ((hcond_split u v).mp h).1
      simp [hnc, hu]
    · have hnc : ¬ (gridRestrict G (mkSample u v) p = ρ ∧ P_out (mkSample u v)) :=
        fun h => hu ((hcond_split u v).mp h).1
      simp [hnc, hu]
  trans (∑ u : B → Bool × Fin G.size, if goodB u then wB u else 0) *
      (∑ v : F → Bool × Fin G.size, if goodF v ∧ Q (extF v) then wF v else 0)
  · rw [← hLHS]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    dsimp only [mkSample]
    by_cases hc : gridRestrict G (e.symm (u, v)) p = ρ ∧ P_out (e.symm (u, v)) ∧
        Q (gridRestrict G (e.symm (u, v)) q') <;> simp [hc]
  rw [hsum_v_Q, ← mul_assoc, ← hsum_v]
  symm
  congr 1
  rw [← hRHS]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  dsimp only [mkSample]
  by_cases hc : gridRestrict G (e.symm (u, v)) p = ρ ∧ P_out (e.symm (u, v)) <;> simp [hc]

/-! ## Section 4: Unbounded Fan-In Formulas `UBFormula` & Inductive Stopping Time `q^{σ,τ}(Φ)` -/

/-- Unbounded fan-in De Morgan Boolean formula over `Fin n` (constants and literals at leaves,
unbounded fan-in `AND`/`OR` at internal gates). -/
inductive UBFormula (n : ℕ) : Type
  | const (b : Bool) : UBFormula n
  | lit (l : Lit n) : UBFormula n
  | andList (cs : List (UBFormula n)) : UBFormula n
  | orList (cs : List (UBFormula n)) : UBFormula n
  deriving Repr

/-- Structural induction principle for `UBFormula n`. -/
@[elab_as_elim]
theorem UBFormula.ind {n : ℕ} {P : UBFormula n → Prop}
    (hconst : ∀ b, P (.const b))
    (hlit : ∀ l, P (.lit l))
    (hand : ∀ cs, (∀ c ∈ cs, P c) → P (.andList cs))
    (hor : ∀ cs, (∀ c ∈ cs, P c) → P (.orList cs)) :
    ∀ φ : UBFormula n, P φ
  | .const b => hconst b
  | .lit l => hlit l
  | .andList cs => hand cs (fun c _ => UBFormula.ind hconst hlit hand hor c)
  | .orList cs => hor cs (fun c _ => UBFormula.ind hconst hlit hand hor c)

mutual
  /-- Evaluate an unbounded fan-in formula `UBFormula n` on Boolean assignment `x`. -/
  def UBFormula.eval {n : ℕ} : UBFormula n → (Fin n → Bool) → Bool
    | .const b, _ => b
    | .lit l, x => l.eval x
    | .andList cs, x => UBFormula.evalAll cs x
    | .orList cs, x => UBFormula.evalAny cs x

  /-- Conjunction evaluation over a child list. -/
  def UBFormula.evalAll {n : ℕ} : List (UBFormula n) → (Fin n → Bool) → Bool
    | [], _ => true
    | c :: cs, x => c.eval x && UBFormula.evalAll cs x

  /-- Disjunction evaluation over a child list. -/
  def UBFormula.evalAny {n : ℕ} : List (UBFormula n) → (Fin n → Bool) → Bool
    | [], _ => false
    | c :: cs, x => c.eval x || UBFormula.evalAny cs x
end

/-- `evalAll cs x = cs.all (fun c => c.eval x)`. -/
theorem UBFormula.evalAll_eq_all {n : ℕ} (cs : List (UBFormula n)) (x : Fin n → Bool) :
    UBFormula.evalAll cs x = cs.all (fun c => c.eval x) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [UBFormula.evalAll, List.all_cons, ih]

/-- `evalAny cs x = cs.any (fun c => c.eval x)`. -/
theorem UBFormula.evalAny_eq_any {n : ℕ} (cs : List (UBFormula n)) (x : Fin n → Bool) :
    UBFormula.evalAny cs x = cs.any (fun c => c.eval x) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [UBFormula.evalAny, List.any_cons, ih]

mutual
  /-- Gate count `|Φ|` of an unbounded fan-in formula (number of `AND`/`OR` gates). -/
  def UBFormula.size {n : ℕ} : UBFormula n → ℕ
    | .const _ => 0
    | .lit _ => 0
    | .andList cs => 1 + UBFormula.sizeSum cs
    | .orList cs => 1 + UBFormula.sizeSum cs

  /-- Sum of gate counts across a child list. -/
  def UBFormula.sizeSum {n : ℕ} : List (UBFormula n) → ℕ
    | [] => 0
    | c :: cs => c.size + UBFormula.sizeSum cs
end

/-- `sizeSum cs = (cs.map UBFormula.size).sum`. -/
theorem UBFormula.sizeSum_eq {n : ℕ} (cs : List (UBFormula n)) :
    UBFormula.sizeSum cs = (cs.map UBFormula.size).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [UBFormula.sizeSum, ih]

mutual
  /-- Maximum gate depth of an unbounded fan-in formula (depth `0` on leaves). -/
  def UBFormula.depth {n : ℕ} : UBFormula n → ℕ
    | .const _ => 0
    | .lit _ => 0
    | .andList cs => 1 + UBFormula.depthMax cs
    | .orList cs => 1 + UBFormula.depthMax cs

  /-- Maximum depth across a child list. -/
  def UBFormula.depthMax {n : ℕ} : List (UBFormula n) → ℕ
    | [] => 0
    | c :: cs => max c.depth (UBFormula.depthMax cs)
end

/-- Every child `c ∈ cs` satisfies `c.depth ≤ UBFormula.depthMax cs`. -/
theorem UBFormula.depth_le_depthMax {n : ℕ} :
    ∀ {cs : List (UBFormula n)} {c : UBFormula n}, c ∈ cs → c.depth ≤ UBFormula.depthMax cs
  | [], _, h => by cases h
  | c' :: cs, c, h => by
      rcases List.mem_cons.mp h with rfl | hmem
      · exact Nat.le_max_left _ _
      · exact (UBFormula.depth_le_depthMax hmem).trans (Nat.le_max_right _ _)

/-- A formula has `1 ≤ Φ.depth` iff `1 ≤ Φ.size`. -/
theorem UBFormula.one_le_depth_iff_one_le_size {n : ℕ} (Φ : UBFormula n) :
    1 ≤ Φ.depth ↔ 1 ≤ Φ.size := by
  cases Φ <;> simp [UBFormula.depth, UBFormula.size]

/-- Negate a `UBFormula n` by De Morgan duality without increasing size or depth. -/
def UBFormula.negate {n : ℕ} : UBFormula n → UBFormula n
  | .const b => .const (!b)
  | .lit l => .lit l.neg
  | .andList cs => .orList (cs.map UBFormula.negate)
  | .orList cs => .andList (cs.map UBFormula.negate)

/-- `UBFormula.negate` negates evaluation. -/
theorem UBFormula.eval_negate {n : ℕ} (Φ : UBFormula n) (x : Fin n → Bool) :
    Φ.negate.eval x = !(Φ.eval x) := by
  induction Φ using UBFormula.ind with
  | hconst b => simp [UBFormula.negate, UBFormula.eval]
  | hlit l => simp [UBFormula.negate, UBFormula.eval]
  | hand cs ih =>
      simp only [UBFormula.negate, UBFormula.eval, UBFormula.evalAny_eq_any,
        UBFormula.evalAll_eq_all, List.any_map]
      induction cs with
      | nil => rfl
      | cons c cs ihs =>
          simp only [List.any_cons, List.all_cons, Function.comp_apply, Bool.not_and]
          rw [ih c List.mem_cons_self,
            ihs (fun c' hc' => ih c' (List.mem_cons_of_mem c hc'))]
  | hor cs ih =>
      simp only [UBFormula.negate, UBFormula.eval, UBFormula.evalAll_eq_all,
        UBFormula.evalAny_eq_any, List.all_map]
      induction cs with
      | nil => rfl
      | cons c cs ihs =>
          simp only [List.all_cons, List.any_cons, Function.comp_apply, Bool.not_or]
          rw [ih c List.mem_cons_self,
            ihs (fun c' hc' => ih c' (List.mem_cons_of_mem c hc'))]

/-- `UBFormula.negate` preserves `size`. -/
theorem UBFormula.size_negate {n : ℕ} (Φ : UBFormula n) : Φ.negate.size = Φ.size := by
  induction Φ using UBFormula.ind with
  | hconst _ => simp [UBFormula.negate, UBFormula.size]
  | hlit _ => simp [UBFormula.negate, UBFormula.size]
  | hand cs ih =>
      simp only [UBFormula.negate, UBFormula.size, UBFormula.sizeSum_eq, List.map_map]
      congr 1; congr 1
      exact List.map_congr_left (fun c hc => ih c hc)
  | hor cs ih =>
      simp only [UBFormula.negate, UBFormula.size, UBFormula.sizeSum_eq, List.map_map]
      congr 1; congr 1
      exact List.map_congr_left (fun c hc => ih c hc)

/-- `UBFormula.negate` preserves `depth`. -/
theorem UBFormula.depth_negate {n : ℕ} (Φ : UBFormula n) : Φ.negate.depth = Φ.depth := by
  induction Φ using UBFormula.ind with
  | hconst _ => simp [UBFormula.negate, UBFormula.depth]
  | hlit _ => simp [UBFormula.negate, UBFormula.depth]
  | hand cs ih =>
      simp only [UBFormula.negate, UBFormula.depth]
      congr 1
      induction cs with
      | nil => rfl
      | cons c cs ihs =>
          simp only [List.map_cons, UBFormula.depthMax]
          rw [ih c List.mem_cons_self, ihs (fun c' hc' => ih c' (List.mem_cons_of_mem c hc'))]
  | hor cs ih =>
      simp only [UBFormula.negate, UBFormula.depth]
      congr 1
      induction cs with
      | nil => rfl
      | cons c cs ihs =>
          simp only [List.map_cons, UBFormula.depthMax]
          rw [ih c List.mem_cons_self, ihs (fun c' hc' => ih c' (List.mem_cons_of_mem c hc'))]

/-- Finite set `Q_d` of rational stopping-time values reachable by formulas of depth `≤ d` over
`n` variables (`Q_0 = {1}`, `Q_{r+1} = Q_r ∪ {q / (45 * m) | q ∈ Q_r, 1 ≤ m ≤ max 1 n}`). -/
def rationalThresholds (n : ℕ) : ℕ → Finset ℚ
  | 0 => {1}
  | d + 1 =>
      let prev := rationalThresholds n d
      prev ∪ prev.biUnion (fun q =>
        (Finset.Icc 1 (max 1 n)).image (fun m => q / ((cSw * m : ℕ) : ℚ)))

/-- `1 ∈ rationalThresholds n d` for every `d`. -/
theorem one_mem_rationalThresholds (n : ℕ) : ∀ d : ℕ, (1 : ℚ) ∈ rationalThresholds n d
  | 0 => Finset.mem_singleton_self 1
  | d + 1 => Finset.mem_union_left _ (one_mem_rationalThresholds n d)

/-- Monotonicity of `rationalThresholds` in depth `d`. -/
theorem rationalThresholds_mono (n : ℕ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    rationalThresholds n d₁ ⊆ rationalThresholds n d₂ := by
  induction hd with
  | refl => exact Finset.Subset.rfl
  | @step m _ ih => exact ih.trans Finset.subset_union_left

/-- Every threshold `q ∈ rationalThresholds n d` satisfies `0 < q ∧ q ≤ 1`. -/
theorem rationalThresholds_pos_le_one (n : ℕ) :
    ∀ (d : ℕ) {q : ℚ}, q ∈ rationalThresholds n d → 0 < q ∧ q ≤ 1
  | 0, _, hq => by
      rw [rationalThresholds, Finset.mem_singleton] at hq
      subst hq; exact ⟨by norm_num, le_rfl⟩
  | d + 1, q, hq => by
      rcases Finset.mem_union.mp hq with h1 | h2
      · exact rationalThresholds_pos_le_one n d h1
      · obtain ⟨q₀, hq₀, himg⟩ := Finset.mem_biUnion.mp h2
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp himg
        obtain ⟨hq₀_pos, hq₀_le⟩ := rationalThresholds_pos_le_one n d hq₀
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hden : (1 : ℚ) ≤ ((cSw * m : ℕ) : ℚ) := by
          exact_mod_cast (show 1 ≤ cSw * m by simp [cSw]; omega)
        refine ⟨div_pos hq₀_pos (by linarith), ?_⟩
        exact (div_le_self hq₀_pos.le hden).trans hq₀_le

/-- Cardinality bound `(rationalThresholds n d).card ≤ (max 1 n + 1) ^ d`. -/
theorem rationalThresholds_card_le (n : ℕ) :
    ∀ d : ℕ, (rationalThresholds n d).card ≤ (max 1 n + 1) ^ d
  | 0 => by simp [rationalThresholds]
  | d + 1 => by
      have ih := rationalThresholds_card_le n d
      let prev := rationalThresholds n d
      have hbi :
          (prev.biUnion (fun q =>
            (Finset.Icc 1 (max 1 n)).image (fun m => q / ((cSw * m : ℕ) : ℚ)))).card ≤
              prev.card * max 1 n := by
        calc
          (prev.biUnion _).card
              ≤ ∑ q ∈ prev, ((Finset.Icc 1 (max 1 n)).image
                  (fun m => q / ((cSw * m : ℕ) : ℚ))).card := Finset.card_biUnion_le
          _ ≤ ∑ _q ∈ prev, (Finset.Icc 1 (max 1 n)).card :=
                Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
          _ = prev.card * max 1 n := by
                simp [Finset.sum_const, smul_eq_mul, Nat.card_Icc]
      calc
        (rationalThresholds n (d + 1)).card
            ≤ prev.card + (prev.biUnion _).card := Finset.card_union_le _ _
        _ ≤ prev.card + prev.card * max 1 n := Nat.add_le_add_left hbi _
        _ = prev.card * (max 1 n + 1) := by ring
        _ ≤ (max 1 n + 1) ^ d * (max 1 n + 1) := Nat.mul_le_mul_right _ ih
        _ = (max 1 n + 1) ^ (d + 1) := by rw [pow_succ]

/-- Sorted list of rational thresholds in `Q_d` (with `0` prepended as left endpoint). -/
def sortedRationalThresholds (n d : ℕ) : List ℚ :=
  0 :: (rationalThresholds n d).sort

/-- Canonical non-uniform `PartitionGrid` induced by `rationalThresholds n d`. -/
noncomputable def rationalPartitionGrid (n d : ℕ) : PartitionGrid :=
  PartitionGrid.ofFinset ((rationalThresholds n d).image (fun q : ℚ => (q : ℝ))) (by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨h0, h1⟩ := rationalThresholds_pos_le_one n d hq
    exact ⟨by exact_mod_cast h0.le, by exact_mod_cast h1⟩)

/-- Canonical `PartitionPMF` over `rationalPartitionGrid n d`. -/
noncomputable def rationalPartitionPMF (n d : ℕ) :
    PartitionPMF (rationalPartitionGrid n d).size :=
  (rationalPartitionGrid n d).toPMF

/-- Every threshold `q ∈ rationalThresholds n d` casts into `Set.range (rationalPartitionGrid n d).pts`. -/
theorem mem_range_rationalPartitionGrid (n d : ℕ) {q : ℚ}
    (hq : q ∈ rationalThresholds n d) :
    (q : ℝ) ∈ Set.range (rationalPartitionGrid n d).pts := by
  apply PartitionGrid.mem_range_ofFinset
  exact Finset.mem_image_of_mem _ hq

/-- Minimum over a list of rationals with default `1`. -/
def ratListMin : List ℚ → ℚ
  | [] => 1
  | [q] => q
  | q :: qs => min q (ratListMin qs)

/-- `ratListMin qs ≤ q` for every `q ∈ qs`. -/
theorem ratListMin_le_of_mem : ∀ {qs : List ℚ} {q : ℚ}, q ∈ qs → ratListMin qs ≤ q
  | [], _, h => by cases h
  | [q'], q, h => by simp only [List.mem_singleton] at h; subst h; rfl
  | q' :: a :: qs, q, h => by
      rcases List.mem_cons.mp h with rfl | hmem
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ratListMin_le_of_mem hmem)

/-- `ratListMin qs` belongs to `qs` whenever `qs ≠ []`. -/
theorem ratListMin_mem : ∀ {qs : List ℚ}, qs ≠ [] → ratListMin qs ∈ qs
  | [], h => absurd rfl h
  | [q], _ => List.mem_singleton_self q
  | q :: a :: qs, _ => by
      have hne : (a :: qs) ≠ [] := by simp
      have ih := ratListMin_mem hne
      dsimp only [ratListMin]
      rcases min_cases q (ratListMin (a :: qs)) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; exact List.mem_cons_self
      · rw [h]; exact List.mem_cons_of_mem q ih

/-- Maximum over a list of natural numbers with default `0`. -/
def natListMax : List ℕ → ℕ
  | [] => 0
  | k :: ks => max k (natListMax ks)

/-- `k ≤ natListMax ks` for every `k ∈ ks`. -/
theorem le_natListMax_of_mem : ∀ {ks : List ℕ} {k : ℕ}, k ∈ ks → k ≤ natListMax ks
  | [], _, h => by cases h
  | k' :: ks, k, h => by
      rcases List.mem_cons.mp h with rfl | hmem
      · exact Nat.le_max_left _ _
      · exact (le_natListMax_of_mem hmem).trans (Nat.le_max_right _ _)

/-- If `1 ≤ natListMax ks`, some `k ∈ ks` equals `natListMax ks`. -/
theorem natListMax_mem_of_pos : ∀ {ks : List ℕ}, 0 < natListMax ks → natListMax ks ∈ ks
  | [], h => by simp [natListMax] at h
  | k :: ks, h => by
      dsimp only [natListMax] at h ⊢
      by_cases hle : k ≤ natListMax ks
      · rw [max_eq_right hle]
        have hpos : 0 < natListMax ks := by omega
        exact List.mem_cons_of_mem k (natListMax_mem_of_pos hpos)
      · rw [max_eq_left (Nat.le_of_not_ge hle)]
        exact List.mem_cons_self

/-- **Definition 8 (Rossman 2015, exact rational `cSw = 45` stopping time):**
Inductive stopping time `q^{σ,τ}(Φ) ∈ (0, 1] ∩ ℚ`:
- `q(const b) = q(lit l) = 1`,
- `q(Φ) = p(Φ) / (45 * k(Φ))` where `p(Φ) = min_i q(Ψ_i)` and
  `k(Φ) = max(1, max_i dtDepth(Ψ_i |_{R_{p(Φ)}}))`. -/
noncomputable def stopTime (G : PartitionGrid) {n : ℕ} (ω : GridSample G n) :
    UBFormula n → ℚ
  | .const _ => 1
  | .lit _ => 1
  | .andList cs =>
      let p := ratListMin (cs.map (stopTime G ω))
      let k := max 1 (natListMax (cs.map (fun ψ =>
        dtDepth (restrictBool ψ.eval (gridRestrict G ω (p : ℝ))))))
      p / ((cSw * k : ℕ) : ℚ)
  | .orList cs =>
      let p := ratListMin (cs.map (stopTime G ω))
      let k := max 1 (natListMax (cs.map (fun ψ =>
        dtDepth (restrictBool ψ.eval (gridRestrict G ω (p : ℝ))))))
      p / ((cSw * k : ℕ) : ℚ)

/-- Auxiliary minimum child stopping time `p^{σ,τ}(Φ)`. -/
noncomputable def stopMinP (G : PartitionGrid) {n : ℕ} (ω : GridSample G n) :
    UBFormula n → ℚ
  | .const _ => 1
  | .lit _ => 1
  | .andList cs => ratListMin (cs.map (stopTime G ω))
  | .orList cs => ratListMin (cs.map (stopTime G ω))

/-- Auxiliary maximum child restricted decision-tree depth `k^{σ,τ}(Φ) ≥ 1`. -/
noncomputable def stopMaxK (G : PartitionGrid) {n : ℕ} (ω : GridSample G n) :
    UBFormula n → ℕ
  | .const _ => 1
  | .lit _ => 1
  | .andList cs =>
      let p := ratListMin (cs.map (stopTime G ω))
      max 1 (natListMax (cs.map (fun ψ =>
        dtDepth (restrictBool ψ.eval (gridRestrict G ω (p : ℝ))))))
  | .orList cs =>
      let p := ratListMin (cs.map (stopTime G ω))
      max 1 (natListMax (cs.map (fun ψ =>
        dtDepth (restrictBool ψ.eval (gridRestrict G ω (p : ℝ))))))

/-- For any gate formula `Φ` (`andList`/`orList`), `stopTime = stopMinP / (45 * stopMaxK)`. -/
theorem stopTime_eq_div (G : PartitionGrid) {n : ℕ} (ω : GridSample G n) (Φ : UBFormula n)
    (hdep : 1 ≤ Φ.depth) :
    stopTime G ω Φ = stopMinP G ω Φ / ((cSw * stopMaxK G ω Φ : ℕ) : ℚ) := by
  cases Φ with
  | const _ | lit _ => simp [UBFormula.depth] at hdep
  | andList cs | orList cs => simp [stopTime, stopMinP, stopMaxK]

/-- `1 ≤ stopMaxK G ω Φ` and `stopMaxK G ω Φ ≤ max 1 n`. -/
theorem stopMaxK_bounds (G : PartitionGrid) {n : ℕ} (ω : GridSample G n) (Φ : UBFormula n) :
    1 ≤ stopMaxK G ω Φ ∧ stopMaxK G ω Φ ≤ max 1 n := by
  cases Φ with
  | const _ | lit _ => simp [stopMaxK]
  | andList cs | orList cs =>
      refine ⟨le_max_left _ _, max_le (le_max_left _ _) ?_⟩
      by_cases h0 : natListMax (cs.map (fun ψ =>
          dtDepth (restrictBool ψ.eval (gridRestrict G ω (ratListMin (cs.map (stopTime G ω)) : ℝ))))) = 0
      · omega
      · have hmem := natListMax_mem_of_pos (Nat.pos_of_ne_zero h0)
        obtain ⟨ψ, _, heq⟩ := List.mem_map.mp hmem
        rw [← heq]
        exact (dtDepth_le_n _).trans (le_max_right 1 n)

/-- Every `stopTime G ω Φ` belongs to `rationalThresholds n Φ.depth`. -/
theorem stopTime_mem_rationalThresholds (G : PartitionGrid) {n : ℕ} (ω : GridSample G n)
    (Φ : UBFormula n) :
    stopTime G ω Φ ∈ rationalThresholds n Φ.depth := by
  induction Φ using UBFormula.ind with
  | hconst _ => simpa [stopTime, UBFormula.depth] using one_mem_rationalThresholds n 0
  | hlit _ => simpa [stopTime, UBFormula.depth] using one_mem_rationalThresholds n 0
  | hand cs ih =>
      have hsub : ∀ c ∈ cs, stopTime G ω c ∈ rationalThresholds n (UBFormula.depthMax cs) :=
        fun c hc => rationalThresholds_mono n (UBFormula.depth_le_depthMax hc) (ih c hc)
      let p := ratListMin (cs.map (stopTime G ω))
      have hp : p ∈ rationalThresholds n (UBFormula.depthMax cs) := by
        by_cases hcs : cs = []
        · subst hcs; simp [p, ratListMin, one_mem_rationalThresholds]
        · have hne : (cs.map (stopTime G ω)) ≠ [] := by simp [hcs]
          obtain ⟨c', hc', heq⟩ := List.mem_map.mp (ratListMin_mem hne)
          dsimp only [p]
          rw [← heq]
          exact hsub c' hc'
      let k := max 1 (natListMax (cs.map (fun ψ =>
        dtDepth (restrictBool ψ.eval (gridRestrict G ω (p : ℝ))))))
      have hk1 : 1 ≤ k := le_max_left _ _
      have hk2 : k ≤ max 1 n := (stopMaxK_bounds G ω (.andList cs)).2
      unfold stopTime UBFormula.depth
      rw [add_comm 1 _]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp,
        Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk2⟩, rfl⟩⟩)
  | hor cs ih =>
      have hsub : ∀ c ∈ cs, stopTime G ω c ∈ rationalThresholds n (UBFormula.depthMax cs) :=
        fun c hc => rationalThresholds_mono n (UBFormula.depth_le_depthMax hc) (ih c hc)
      let p := ratListMin (cs.map (stopTime G ω))
      have hp : p ∈ rationalThresholds n (UBFormula.depthMax cs) := by
        by_cases hcs : cs = []
        · subst hcs; simp [p, ratListMin, one_mem_rationalThresholds]
        · have hne : (cs.map (stopTime G ω)) ≠ [] := by simp [hcs]
          obtain ⟨c', hc', heq⟩ := List.mem_map.mp (ratListMin_mem hne)
          dsimp only [p]
          rw [← heq]
          exact hsub c' hc'
      let k := max 1 (natListMax (cs.map (fun ψ =>
        dtDepth (restrictBool ψ.eval (gridRestrict G ω (p : ℝ))))))
      have hk1 : 1 ≤ k := le_max_left _ _
      have hk2 : k ≤ max 1 n := (stopMaxK_bounds G ω (.orList cs)).2
      unfold stopTime UBFormula.depth
      rw [add_comm 1 _]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp,
        Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk2⟩, rfl⟩⟩)

/-- `0 < stopTime G ω Φ` and `stopTime G ω Φ ≤ 1`. -/
theorem stopTime_pos_le_one (G : PartitionGrid) {n : ℕ} (ω : GridSample G n) (Φ : UBFormula n) :
    0 < stopTime G ω Φ ∧ stopTime G ω Φ ≤ 1 :=
  rationalThresholds_pos_le_one n Φ.depth (stopTime_mem_rationalThresholds G ω Φ)

/-- `stopMinP G ω Φ ∈ rationalThresholds n Φ.depth` and `0 < stopMinP G ω Φ ≤ 1`. -/
theorem stopMinP_mem_and_bounds (G : PartitionGrid) {n : ℕ} (ω : GridSample G n)
    (Φ : UBFormula n) :
    stopMinP G ω Φ ∈ rationalThresholds n Φ.depth ∧
    0 < stopMinP G ω Φ ∧ stopMinP G ω Φ ≤ 1 := by
  have hmem : stopMinP G ω Φ ∈ rationalThresholds n Φ.depth := by
    cases Φ with
    | const _ | lit _ => simpa [stopMinP, UBFormula.depth] using one_mem_rationalThresholds n 0
    | andList cs =>
        by_cases hcs : cs = []
        · subst hcs; simp [stopMinP, ratListMin, one_mem_rationalThresholds]
        · have hne : (cs.map (stopTime G ω)) ≠ [] := by simp [hcs]
          obtain ⟨c', hc', heq⟩ := List.mem_map.mp (ratListMin_mem hne)
          have hq := stopTime_mem_rationalThresholds G ω c'
          have hd : c'.depth ≤ (UBFormula.andList cs).depth :=
            (UBFormula.depth_le_depthMax hc').trans (by simp [UBFormula.depth])
          dsimp only [stopMinP]
          rw [← heq]
          exact rationalThresholds_mono n hd hq
    | orList cs =>
        by_cases hcs : cs = []
        · subst hcs; simp [stopMinP, ratListMin, one_mem_rationalThresholds]
        · have hne : (cs.map (stopTime G ω)) ≠ [] := by simp [hcs]
          obtain ⟨c', hc', heq⟩ := List.mem_map.mp (ratListMin_mem hne)
          have hq := stopTime_mem_rationalThresholds G ω c'
          have hd : c'.depth ≤ (UBFormula.orList cs).depth :=
            (UBFormula.depth_le_depthMax hc').trans (by simp [UBFormula.depth])
          dsimp only [stopMinP]
          rw [← heq]
          exact rationalThresholds_mono n hd hq
  exact ⟨hmem, rationalThresholds_pos_le_one n Φ.depth hmem⟩

/-- Monotonicity along the formula tree: `stopTime Φ ≤ stopMinP Φ` and for every child `ψ`,
`stopMinP Φ ≤ stopTime ψ`. -/
theorem stopTime_le_stopMinP (G : PartitionGrid) {n : ℕ} (ω : GridSample G n) (Φ : UBFormula n) :
    stopTime G ω Φ ≤ stopMinP G ω Φ := by
  cases Φ with
  | const _ | lit _ => simp [stopTime, stopMinP]
  | andList cs =>
      have hp := (stopMinP_mem_and_bounds G ω (.andList cs)).2.1
      have hk := (stopMaxK_bounds G ω (.andList cs)).1
      have hden : (1 : ℚ) ≤ ((cSw * stopMaxK G ω (.andList cs) : ℕ) : ℚ) := by
        exact_mod_cast (show 1 ≤ cSw * stopMaxK G ω (.andList cs) by simp [cSw]; omega)
      simp only [stopTime, stopMinP, stopMaxK] at hp hden ⊢
      exact div_le_self hp.le hden
  | orList cs =>
      have hp := (stopMinP_mem_and_bounds G ω (.orList cs)).2.1
      have hk := (stopMaxK_bounds G ω (.orList cs)).1
      have hden : (1 : ℚ) ≤ ((cSw * stopMaxK G ω (.orList cs) : ℕ) : ℚ) := by
        exact_mod_cast (show 1 ≤ cSw * stopMaxK G ω (.orList cs) by simp [cSw]; omega)
      simp only [stopTime, stopMinP, stopMaxK] at hp hden ⊢
      exact div_le_self hp.le hden

/-- For every child `ψ` of `Φ = andList cs` or `orList cs`, `stopMinP Φ ≤ stopTime ψ`. -/
theorem stopMinP_le_child (G : PartitionGrid) {n : ℕ} (ω : GridSample G n) :
    ∀ {cs : List (UBFormula n)} {ψ : UBFormula n}, ψ ∈ cs →
      stopMinP G ω (.andList cs) ≤ stopTime G ω ψ := by
  intro cs ψ hψ
  exact ratListMin_le_of_mem (List.mem_map_of_mem hψ)

/-- Grid-refinement invariance of `stopTime` whenever `Q_{Φ.depth} ⊆ Set.range G₀.pts`. -/
theorem stopTime_proj {G₀ G₁ : PartitionGrid} {n : ℕ}
    (hsub : Set.range G₀.pts ⊆ Set.range G₁.pts)
    (Φ : UBFormula n) (ω : GridSample G₁ n)
    (hQ : ∀ q ∈ rationalThresholds n Φ.depth, (q : ℝ) ∈ Set.range G₀.pts) :
    stopTime G₁ ω Φ = stopTime G₀ (ω.1, fun i => PartitionGrid.proj hsub (ω.2 i)) Φ := by
  let ω₀ : GridSample G₀ n := (ω.1, fun i => PartitionGrid.proj hsub (ω.2 i))
  induction Φ using UBFormula.ind with
  | hconst _ => simp [stopTime]
  | hlit _ => simp [stopTime]
  | hand cs ih =>
      have ihc : ∀ c ∈ cs, stopTime G₁ ω c = stopTime G₀ ω₀ c := by
        intro c hc
        apply ih c hc
        intro q hq
        apply hQ
        exact rationalThresholds_mono n
          ((UBFormula.depth_le_depthMax hc).trans (by simp [UBFormula.depth])) hq
      have hcs_eq : cs.map (stopTime G₁ ω) = cs.map (stopTime G₀ ω₀) :=
        List.map_congr_left ihc
      let p : ℚ := ratListMin (cs.map (stopTime G₀ ω₀))
      have hp_mem : p ∈ rationalThresholds n (UBFormula.andList cs).depth := by
        have := (stopMinP_mem_and_bounds G₀ ω₀ (.andList cs)).1
        simpa [stopMinP] using this
      have hp_range : (p : ℝ) ∈ Set.range G₀.pts := hQ p hp_mem
      have hr_eq : gridRestrict G₁ ω (p : ℝ) = gridRestrict G₀ ω₀ (p : ℝ) :=
        gridRestrict_proj hsub ω hp_range
      simp only [stopTime, hcs_eq]
      congr 2
      rw [hr_eq]
  | hor cs ih =>
      have ihc : ∀ c ∈ cs, stopTime G₁ ω c = stopTime G₀ ω₀ c := by
        intro c hc
        apply ih c hc
        intro q hq
        apply hQ
        exact rationalThresholds_mono n
          ((UBFormula.depth_le_depthMax hc).trans (by simp [UBFormula.depth])) hq
      have hcs_eq : cs.map (stopTime G₁ ω) = cs.map (stopTime G₀ ω₀) :=
        List.map_congr_left ihc
      let p : ℚ := ratListMin (cs.map (stopTime G₀ ω₀))
      have hp_mem : p ∈ rationalThresholds n (UBFormula.orList cs).depth := by
        have := (stopMinP_mem_and_bounds G₀ ω₀ (.orList cs)).1
        simpa [stopMinP] using this
      have hp_range : (p : ℝ) ∈ Set.range G₀.pts := hQ p hp_mem
      have hr_eq : gridRestrict G₁ ω (p : ℝ) = gridRestrict G₀ ω₀ (p : ℝ) :=
        gridRestrict_proj hsub ω hp_range
      simp only [stopTime, hcs_eq]
      congr 2
      rw [hr_eq]

/-- **Measurability above `p(Φ)` (for Lemma 9):**
If `(ω, ω')` agree on all coordinates fixed by `R^{ω}_t` and `ω'` also leaves all `R^{ω}_t`-stars
as stars at time `t`, then for any formula `Ψ` with `t ≤ stopTime G ω Ψ`, we have
`stopTime G ω' Ψ = stopTime G ω Ψ`. -/
theorem stopTime_eq_of_agree_above (G : PartitionGrid) {n : ℕ} {t : ℝ}
    (ω ω' : GridSample G n)
    (hagree : ∀ i, gridRestrict G ω t i ≠ none → ω'.1 i = ω.1 i ∧ ω'.2 i = ω.2 i)
    (hfree : ∀ i, gridRestrict G ω t i = none → G.upper (ω'.2 i) ≤ t) :
    ∀ Ψ : UBFormula n, t ≤ (stopTime G ω Ψ : ℝ) → stopTime G ω' Ψ = stopTime G ω Ψ := by
  intro Ψ
  induction Ψ using UBFormula.ind with
  | hconst _ => intro _; simp [stopTime]
  | hlit _ => intro _; simp [stopTime]
  | hand cs ih =>
      intro htle
      have hle_p : t ≤ (stopMinP G ω (.andList cs) : ℝ) :=
        htle.trans (by exact_mod_cast stopTime_le_stopMinP G ω (.andList cs))
      have ihc : ∀ c ∈ cs, stopTime G ω' c = stopTime G ω c := by
        intro c hc
        apply ih c hc
        exact hle_p.trans (by exact_mod_cast stopMinP_le_child G ω hc)
      have hcs_eq : cs.map (stopTime G ω') = cs.map (stopTime G ω) :=
        List.map_congr_left ihc
      let p : ℚ := ratListMin (cs.map (stopTime G ω))
      have hp_ge : t ≤ (p : ℝ) := hle_p
      have hreq : gridRestrict G ω' (p : ℝ) = gridRestrict G ω (p : ℝ) := by
        funext i
        unfold gridRestrict
        by_cases hi : G.upper (ω.2 i) ≤ t
        · have hi' : G.upper (ω'.2 i) ≤ t := hfree i (by simp [gridRestrict, hi])
          have h1 : G.upper (ω.2 i) ≤ (p : ℝ) := hi.trans hp_ge
          have h2 : G.upper (ω'.2 i) ≤ (p : ℝ) := hi'.trans hp_ge
          simp [h1, h2]
        · obtain ⟨h1, h2⟩ := hagree i (by simp [gridRestrict, hi])
          simp [h1, h2]
      simp only [stopTime, hcs_eq]
      congr 2
      rw [hreq]
  | hor cs ih =>
      intro htle
      have hle_p : t ≤ (stopMinP G ω (.orList cs) : ℝ) :=
        htle.trans (by exact_mod_cast stopTime_le_stopMinP G ω (.orList cs))
      have ihc : ∀ c ∈ cs, stopTime G ω' c = stopTime G ω c := by
        intro c hc
        apply ih c hc
        exact hle_p.trans (by exact_mod_cast stopMinP_le_child G ω hc)
      have hcs_eq : cs.map (stopTime G ω') = cs.map (stopTime G ω) :=
        List.map_congr_left ihc
      let p : ℚ := ratListMin (cs.map (stopTime G ω))
      have hp_ge : t ≤ (p : ℝ) := hle_p
      have hreq : gridRestrict G ω' (p : ℝ) = gridRestrict G ω (p : ℝ) := by
        funext i
        unfold gridRestrict
        by_cases hi : G.upper (ω.2 i) ≤ t
        · have hi' : G.upper (ω'.2 i) ≤ t := hfree i (by simp [gridRestrict, hi])
          have h1 : G.upper (ω.2 i) ≤ (p : ℝ) := hi.trans hp_ge
          have h2 : G.upper (ω'.2 i) ≤ (p : ℝ) := hi'.trans hp_ge
          simp [h1, h2]
        · obtain ⟨h1, h2⟩ := hagree i (by simp [gridRestrict, hi])
          simp [h1, h2]
      simp only [stopTime, hcs_eq]
      congr 2
      rw [hreq]

/-- Measurability invariance for `(stopMinP Φ, gridRestrict p, stopMaxK Φ)` on `{R_p = ρ}`
(direct hypothesis for `gridProb_cond_refine` in Lemma 9). -/
theorem stopTriple_invariant_under_free_resample (G : PartitionGrid) {n : ℕ}
    (Φ : UBFormula n) (hdep : 1 ≤ Φ.depth)
    (p : ℚ) (ρ : Restriction n) (k : ℕ)
    (ω ω' : GridSample G n)
    (hagree : ∀ i, ρ i ≠ none → ω'.1 i = ω.1 i ∧ ω'.2 i = ω.2 i)
    (hfree : ∀ i, ρ i = none → G.upper (ω'.2 i) ≤ (p : ℝ))
    (hR : gridRestrict G ω (p : ℝ) = ρ) :
    (stopMinP G ω Φ = p ∧ stopMaxK G ω Φ = k) ↔
      (stopMinP G ω' Φ = p ∧ stopMaxK G ω' Φ = k) := by
  have hagree' : ∀ i, gridRestrict G ω (p : ℝ) i ≠ none → ω'.1 i = ω.1 i ∧ ω'.2 i = ω.2 i :=
    fun i hi => hagree i (hR ▸ hi)
  have hfree' : ∀ i, gridRestrict G ω (p : ℝ) i = none → G.upper (ω'.2 i) ≤ (p : ℝ) :=
    fun i hi => hfree i (hR ▸ hi)
  have hR' : gridRestrict G ω' (p : ℝ) = ρ := by
    funext i
    unfold gridRestrict
    by_cases hi : ρ i = none
    · simp [hfree i hi, hi]
    · have hi' : gridRestrict G ω (p : ℝ) i ≠ none := hR ▸ hi
      obtain ⟨h1, h2⟩ := hagree i hi
      have hωi := congrFun hR i
      rw [gridRestrict] at hωi
      have hnot : ¬ G.upper (ω.2 i) ≤ (p : ℝ) := by
        by_contra hle; simp [hle] at hωi; exact hi hωi.symm
      rw [h1, h2, ite_eq_right hnot]
      simpa [hnot] using hωi
  have haux : ∀ (cs : List (UBFormula n)),
      (stopMinP G ω (.andList cs) = p →
        stopMinP G ω' (.andList cs) = p ∧ stopMaxK G ω' (.andList cs) = stopMaxK G ω (.andList cs)) := by
    intro cs hp
    have ihc : ∀ c ∈ cs, stopTime G ω' c = stopTime G ω c := by
      intro c hc
      apply stopTime_eq_of_agree_above G ω ω' hagree' hfree' c
      have hle : p ≤ stopTime G ω c := hp ▸ stopMinP_le_child G ω hc
      exact_mod_cast hle
    have hcs_eq : cs.map (stopTime G ω') = cs.map (stopTime G ω) := List.map_congr_left ihc
    have hp' : stopMinP G ω' (.andList cs) = p := by simpa [stopMinP, hcs_eq] using hp
    refine ⟨hp', ?_⟩
    simp only [stopMaxK, show ratListMin (cs.map (stopTime G ω')) = p from hp',
      show ratListMin (cs.map (stopTime G ω)) = p from hp, hR, hR']
  have haux_rev : ∀ (cs : List (UBFormula n)),
      (stopMinP G ω' (.andList cs) = p →
        stopMinP G ω (.andList cs) = p ∧ stopMaxK G ω (.andList cs) = stopMaxK G ω' (.andList cs)) := by
    intro cs hp'
    have hagree_rev : ∀ i, gridRestrict G ω' (p : ℝ) i ≠ none → ω.1 i = ω'.1 i ∧ ω.2 i = ω'.2 i :=
      fun i hi => let ⟨h1, h2⟩ := hagree i (hR' ▸ hi); ⟨h1.symm, h2.symm⟩
    have hfree_rev : ∀ i, gridRestrict G ω' (p : ℝ) i = none → G.upper (ω.2 i) ≤ (p : ℝ) := by
      intro i hi
      have hri : ρ i = none := hR' ▸ hi
      have hωi := congrFun hR i
      rw [gridRestrict] at hωi
      by_contra hnot
      rw [ite_eq_right hnot, hri] at hωi
      cases hωi
    have ihc : ∀ c ∈ cs, stopTime G ω c = stopTime G ω' c := by
      intro c hc
      apply stopTime_eq_of_agree_above G ω' ω hagree_rev hfree_rev c
      have hle : p ≤ stopTime G ω' c := hp' ▸ stopMinP_le_child G ω' hc
      exact_mod_cast hle
    have hcs_eq : cs.map (stopTime G ω) = cs.map (stopTime G ω') := List.map_congr_left ihc
    have hp : stopMinP G ω (.andList cs) = p := by simpa [stopMinP, hcs_eq] using hp'
    refine ⟨hp, ?_⟩
    simp only [stopMaxK, show ratListMin (cs.map (stopTime G ω)) = p from hp,
      show ratListMin (cs.map (stopTime G ω')) = p from hp', hR, hR']
  cases Φ with
  | const _ | lit _ => simp [UBFormula.depth] at hdep
  | andList cs =>
      constructor
      · rintro ⟨hp, hk⟩; obtain ⟨hp', hk'⟩ := haux cs hp; exact ⟨hp', hk' ▸ hk⟩
      · rintro ⟨hp', hk'⟩; obtain ⟨hp, hk⟩ := haux_rev cs hp'; exact ⟨hp, hk ▸ hk'⟩
  | orList cs =>
      constructor
      · rintro ⟨hp, hk⟩; obtain ⟨hp', hk'⟩ := haux cs hp; exact ⟨hp', hk' ▸ hk⟩
      · rintro ⟨hp', hk'⟩; obtain ⟨hp, hk⟩ := haux_rev cs hp'; exact ⟨hp, hk ▸ hk'⟩

/-! ## Section 5: Formula Variable Supports & Universal Gate-Literal Deduplication / Truncation -/

mutual
  /-- Set of variable indices occurring syntactically in `Φ : UBFormula n`. -/
  def ubVars {n : ℕ} : UBFormula n → Finset (Fin n)
    | .const _ => ∅
    | .lit l => {l.var}
    | .andList cs => ubVarsList cs
    | .orList cs => ubVarsList cs

  /-- Union of syntactic variable sets across a child list. -/
  def ubVarsList {n : ℕ} : List (UBFormula n) → Finset (Fin n)
    | [] => ∅
    | c :: cs => (ubVars c) ∪ ubVarsList cs
end

/-- `v ∈ ubVarsList cs` iff some child `c ∈ cs` satisfies `v ∈ (ubVars c)`. -/
theorem mem_ubVarsList_iff {n : ℕ} {cs : List (UBFormula n)} {v : Fin n} :
    v ∈ ubVarsList cs ↔ ∃ c ∈ cs, v ∈ (ubVars c) := by
  induction cs with
  | nil => simp [ubVarsList]
  | cons a as ih =>
      simp only [ubVarsList, Finset.mem_union, ih, List.mem_cons]
      constructor
      · rintro (h | ⟨c, hc, hvc⟩)
        · exact ⟨a, Or.inl rfl, h⟩
        · exact ⟨c, Or.inr hc, hvc⟩
      · rintro ⟨c, rfl | hc, hvc⟩
        · exact Or.inl hvc
        · exact Or.inr ⟨c, hc, hvc⟩

/-- Evaluation of `Φ : UBFormula n` does not depend on coordinates `i ∉ (ubVars Φ)`. -/
theorem ubEval_flipBit_of_not_mem_vars {n : ℕ} (Φ : UBFormula n)
    (x : Fin n → Bool) {i : Fin n} (hi : i ∉ (ubVars Φ)) :
    Φ.eval (flipBit x i) = Φ.eval x := by
  induction Φ using UBFormula.ind with
  | hconst _ => rfl
  | hlit l =>
      have hne : l.var ≠ i := fun h => hi (h ▸ Finset.mem_singleton_self _)
      simp [UBFormula.eval, Lit.eval, flipBit_ne x hne]
  | hand cs ih =>
      simp only [UBFormula.eval, UBFormula.evalAll_eq_all]
      induction cs with
      | nil => rfl
      | cons a as ihas =>
          simp only [List.all_cons]
          have ha : i ∉ ubVars a := fun hm =>
            hi (mem_ubVarsList_iff.mpr ⟨a, List.mem_cons_self, hm⟩)
          have has : i ∉ ubVarsList as := fun hm => by
            obtain ⟨c, hc, hvc⟩ := mem_ubVarsList_iff.mp hm
            exact hi (mem_ubVarsList_iff.mpr ⟨c, List.mem_cons_of_mem a hc, hvc⟩)
          rw [ih a List.mem_cons_self ha,
            ihas (fun c hc => ih c (List.mem_cons_of_mem a hc)) has]
  | hor cs ih =>
      simp only [UBFormula.eval, UBFormula.evalAny_eq_any]
      induction cs with
      | nil => rfl
      | cons a as ihas =>
          simp only [List.any_cons]
          have ha : i ∉ ubVars a := fun hm =>
            hi (mem_ubVarsList_iff.mpr ⟨a, List.mem_cons_self, hm⟩)
          have has : i ∉ ubVarsList as := fun hm => by
            obtain ⟨c, hc, hvc⟩ := mem_ubVarsList_iff.mp hm
            exact hi (mem_ubVarsList_iff.mpr ⟨c, List.mem_cons_of_mem a hc, hvc⟩)
          rw [ih a List.mem_cons_self ha,
            ihas (fun c hc => ih c (List.mem_cons_of_mem a hc)) has]

/-- Any coordinate `i ∉ ubVars Φ` has zero coordinate influence `coordInf Φ.eval i = 0`. -/
theorem ubCoordInf_eq_zero_of_not_mem_vars {n : ℕ} (Φ : UBFormula n)
    {i : Fin n} (hi : i ∉ ubVars Φ) : coordInf Φ.eval i = 0 := by
  unfold coordInf
  have hall : Finset.univ.filter (fun x : Fin n → Bool =>
      Φ.eval (flipBit x i) ≠ Φ.eval x) = ∅ := by
    ext x
    simp [ubEval_flipBit_of_not_mem_vars Φ x hi]
  rw [hall, Finset.card_empty, Nat.cast_zero, mul_zero]

/-- Average sensitivity of `Φ : UBFormula n` is bounded by `(ubVars Φ).card`. -/
theorem ubAvgSens_le_vars_card {n : ℕ} (Φ : UBFormula n) :
    avgSens Φ.eval ≤ ((ubVars Φ).card : ℝ) := by
  rw [avgSens_eq_sum_inf]
  have hsplit : ∑ i : Fin n, coordInf Φ.eval i =
      ∑ i ∈ (ubVars Φ), coordInf Φ.eval i := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ubCoordInf_eq_zero_of_not_mem_vars Φ hi)
  rw [hsplit]
  calc
    ∑ i ∈ (ubVars Φ), coordInf Φ.eval i ≤ ∑ _i ∈ (ubVars Φ), (1 : ℝ) :=
      Finset.sum_le_sum (fun i _ => coordInf_le_one Φ.eval i)
    _ = ((ubVars Φ).card : ℝ) := by simp

/-- Restricting a Boolean function preserves zero coordinate influence. -/
theorem coordInf_restrictBool_eq_zero_of_coordInf_zero {n : ℕ}
    {f : (Fin n → Bool) → Bool} {i : Fin n} (hf : coordInf f i = 0) (ρ : Restriction n) :
    coordInf (restrictBool f ρ) i = 0 := by
  have hall : ∀ x : Fin n → Bool, f (flipBit x i) = f x := by
    intro x
    by_contra hne
    have hpos : 0 < (Finset.univ.filter (fun y : Fin n → Bool => f (flipBit y i) ≠ f y)).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
    unfold coordInf at hf
    have hmul_pos : 0 < ((Finset.univ.filter (fun y : Fin n → Bool =>
        f (flipBit y i) ≠ f y)).card : ℝ) * (2 : ℝ)⁻¹ ^ n := by positivity
    linarith
  unfold coordInf restrictBool
  have hempty : Finset.univ.filter (fun y : Fin n → Bool =>
      f (completeAssign ρ (flipBit y i)) ≠ f (completeAssign ρ y)) = ∅ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_not]
    cases hρi : ρ i with
    | none =>
        have hcomp : completeAssign ρ (flipBit y i) = flipBit (completeAssign ρ y) i := by
          funext j
          by_cases hj : j = i
          · subst hj; simp [completeAssign, hρi, flipBit]
          · simp [completeAssign, flipBit, hj]
        rw [hcomp, hall]
    | some b =>
        have hcomp : completeAssign ρ (flipBit y i) = completeAssign ρ y := by
          funext j
          by_cases hj : j = i
          · subst hj; simp [completeAssign, hρi]
          · simp [completeAssign, flipBit, hj]
        rw [hcomp]
  rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]

/-- Average sensitivity of `restrictBool Φ.eval ρ` is at most `(ubVars Φ).card`. -/
theorem ubAvgSens_restrictBool_le_vars_card {n : ℕ} (Φ : UBFormula n)
    (ρ : Restriction n) : avgSens (restrictBool Φ.eval ρ) ≤ ((ubVars Φ).card : ℝ) := by
  rw [avgSens_eq_sum_inf]
  have hsplit : ∑ i : Fin n, coordInf (restrictBool Φ.eval ρ) i =
      ∑ i ∈ (ubVars Φ), coordInf (restrictBool Φ.eval ρ) i := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi =>
      coordInf_restrictBool_eq_zero_of_coordInf_zero (ubCoordInf_eq_zero_of_not_mem_vars Φ hi) ρ)
  rw [hsplit]
  calc
    ∑ i ∈ (ubVars Φ), coordInf (restrictBool Φ.eval ρ) i ≤ ∑ _i ∈ (ubVars Φ), (1 : ℝ) :=
      Finset.sum_le_sum (fun i _ => coordInf_le_one _ i)
    _ = ((ubVars Φ).card : ℝ) := by simp

/-- Gate literal deduplication & annihilation collapse helper. Given annihilator `ann : Bool`
(`false` for `AND`, `true` for `OR`) and child list `cs`, returns `none` if an annihilating
constant `.const ann` or complementary literal pair `{x_i, ¬x_i}` occurs directly among children,
and otherwise `some (lits, nonLit)` where `(lits.map Lit.var).Nodup` and every `c ∈ nonLit`
has `1 ≤ c.depth`. -/
def cleanGateChildren {n : ℕ} (ann : Bool) :
    List (UBFormula n) → Option (List (Lit n) × List (UBFormula n))
  | [] => some ([], [])
  | c :: cs =>
      match c with
      | .const b => if b == ann then none else cleanGateChildren ann cs
      | .lit l =>
          match cleanGateChildren ann cs with
          | none => none
          | some (lits, nonLit) =>
              match lits.find? (fun m => m.var == l.var) with
              | none => some (l :: lits, nonLit)
              | some m => if m.pos == l.pos then some (lits, nonLit) else none
      | _ =>
          match cleanGateChildren ann cs with
          | none => none
          | some (lits, nonLit) => some (lits, c :: nonLit)

/-- Gate-level evaluation helper parameterized by `isAnd : Bool`. -/
def gateEval {n : ℕ} (isAnd : Bool) (cs : List (UBFormula n)) (x : Fin n → Bool) : Bool :=
  if isAnd then UBFormula.evalAll cs x else UBFormula.evalAny cs x

/-- Construct the truncated gate formula after deduplicating and collapsing direct children. -/
def truncateGate {n : ℕ} (isAnd : Bool) (w : ℕ) (cs' : List (UBFormula n)) : UBFormula n :=
  match cleanGateChildren (!isAnd) cs' with
  | none => .const (!isAnd)
  | some (lits, nonLit) =>
      if w < lits.length then .const (!isAnd)
      else if isAnd then .andList (lits.map .lit ++ nonLit)
      else .orList (lits.map .lit ++ nonLit)

mutual
  /-- Bottom-up universal literal deduplication and `> w` gate truncation (`[Ross15-Fix]`).
  At each gate, direct literals are deduplicated, complementary pairs / annihilating constants
  collapse to the gate annihilator, and any gate retaining `> w` distinct direct literals
  collapses to `.const (!isAnd)`. -/
  def ubTruncate {n : ℕ} (w : ℕ) : UBFormula n → UBFormula n
    | .const b => .const b
    | .lit l => .lit l
    | .andList cs => truncateGate true w (ubTruncateList w cs)
    | .orList cs => truncateGate false w (ubTruncateList w cs)

  /-- Map `ubTruncate w` across a child list. -/
  def ubTruncateList {n : ℕ} (w : ℕ) : List (UBFormula n) → List (UBFormula n)
    | [] => []
    | c :: cs => (ubTruncate w c) :: ubTruncateList w cs
end

/-- `ubTruncateList w cs` equals `cs.map (ubTruncate w)`. -/
theorem ubTruncateList_eq_map {n : ℕ} (w : ℕ) (cs : List (UBFormula n)) :
    ubTruncateList w cs = cs.map (ubTruncate w) := by
  induction cs with
  | nil => rfl
  | cons a as ih => simp [ubTruncateList, ih]

/-- `gateEval` unfolds across cons. -/
theorem gateEval_cons {n : ℕ} (isAnd : Bool) (c : UBFormula n) (cs : List (UBFormula n))
    (x : Fin n → Bool) :
    gateEval isAnd (c :: cs) x =
      if isAnd then c.eval x && gateEval isAnd cs x else c.eval x || gateEval isAnd cs x := by
  cases isAnd <;> simp [gateEval, UBFormula.evalAll, UBFormula.evalAny]

/-- `gateEval` distributes across list append. -/
theorem gateEval_append {n : ℕ} (isAnd : Bool) (as bs : List (UBFormula n))
    (x : Fin n → Bool) :
    gateEval isAnd (as ++ bs) x =
      if isAnd then gateEval true as x && gateEval true bs x
      else gateEval false as x || gateEval false bs x := by
  cases isAnd
  · simp only [Bool.false_eq_true, ↓reduceIte]
    induction as with
    | nil => simp [gateEval, UBFormula.evalAny]
    | cons a as ih =>
        rw [List.cons_append, gateEval_cons, gateEval_cons, ih]
        simp [Bool.or_assoc]
  · simp only [↓reduceIte]
    induction as with
    | nil => simp [gateEval, UBFormula.evalAll]
    | cons a as ih =>
        rw [List.cons_append, gateEval_cons, gateEval_cons, ih]
        simp [Bool.and_assoc]

/-- A child equal to the annihilator forces `gateEval` to the annihilator. -/
theorem gateEval_eq_of_mem_ann {n : ℕ} (isAnd : Bool) {cs : List (UBFormula n)}
    {c : UBFormula n} (hc : c ∈ cs) {x : Fin n → Bool} (hval : c.eval x = !isAnd) :
    gateEval isAnd cs x = !isAnd := by
  induction cs with
  | nil => cases hc
  | cons a as ih =>
      rw [gateEval_cons]
      rcases List.mem_cons.mp hc with rfl | hmem
      · cases isAnd <;> simp [hval]
      · cases isAnd <;> simp [ih hmem]

/-- Specification of `cleanGateChildren` when returning deduplicated children. -/
theorem cleanGateChildren_some_spec {n : ℕ} (ann : Bool) (cs : List (UBFormula n))
    {lits : List (Lit n)} {nonLit : List (UBFormula n)}
    (h : cleanGateChildren ann cs = some (lits, nonLit)) :
    (lits.map Lit.var).Nodup ∧
      nonLit.Sublist cs ∧
      (∀ c ∈ nonLit, 1 ≤ c.depth) ∧
      (∀ l ∈ lits, UBFormula.lit l ∈ cs) ∧
      (∀ c ∈ cs,
        (∃ b, c = .const b ∧ b = !ann) ∨
        (∃ l ∈ lits, c = .lit l) ∨
        c ∈ nonLit) ∧
      (∀ x : Fin n → Bool,
        gateEval (!ann) cs x = gateEval (!ann) (lits.map .lit ++ nonLit) x) := by
  induction cs generalizing lits nonLit with
  | nil =>
      simp only [cleanGateChildren, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by simp, List.Sublist.slnil, fun _ h => ?_, fun _ h => ?_,
        fun _ h => ?_, fun _ => rfl⟩ <;> cases h
  | cons c cs ih =>
      dsimp only [cleanGateChildren] at h
      cases c
      · next b =>
          dsimp only at h
          by_cases hb : (b == ann) = true
          · simp [hb] at h
          · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨hnod, hsub, hdep, hmemL, hpart, hev⟩ := ih h
            have hba : b = !ann := by
              have hne : b ≠ ann := fun he => hb (beq_iff_eq.mpr he)
              cases b <;> cases ann <;> simp_all
            refine ⟨hnod, hsub.trans (List.sublist_cons_self _ _), hdep,
              fun l hl => List.mem_cons_of_mem _ (hmemL l hl), ?_, ?_⟩
            · intro c' hc'
              rcases List.mem_cons.mp hc' with rfl | hcs
              · exact Or.inl ⟨b, rfl, hba⟩
              · rcases hpart c' hcs with ⟨b', hb'⟩ | ⟨l, hl, hl'⟩ | hnl
                · exact Or.inl ⟨b', hb'⟩
                · exact Or.inr (Or.inl ⟨l, hl, hl'⟩)
                · exact Or.inr (Or.inr hnl)
            · intro x
              rw [gateEval_cons, hev x]
              cases ann <;> cases hba <;> simp [UBFormula.eval]
      · next l =>
          dsimp only at h
          cases hrec : cleanGateChildren ann cs with
          | none => simp [hrec] at h
          | some p =>
              rcases p with ⟨lits₀, nonLit₀⟩
              simp only [hrec] at h
              obtain ⟨hnod₀, hsub₀, hdep₀, hmemL₀, hpart₀, hev₀⟩ := ih hrec
              cases hfind : lits₀.find? (fun m => m.var == l.var) with
              | none =>
                  simp only [hfind, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  have hnot : l.var ∉ lits₀.map Lit.var := by
                    intro hm
                    obtain ⟨m, hm₀, hmv⟩ := List.mem_map.mp hm
                    have hs := List.find?_eq_none.mp hfind m hm₀
                    simp [hmv] at hs
                  refine ⟨List.nodup_cons.mpr ⟨hnot, hnod₀⟩,
                    hsub₀.trans (List.sublist_cons_self _ _), hdep₀, ?_, ?_, ?_⟩
                  · intro l' hl'
                    rcases List.mem_cons.mp hl' with rfl | hmem
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (hmemL₀ l' hmem)
                  · intro c' hc'
                    rcases List.mem_cons.mp hc' with rfl | hcs
                    · exact Or.inr (Or.inl ⟨l, List.mem_cons_self, rfl⟩)
                    · rcases hpart₀ c' hcs with h0 | ⟨m, hm, hm'⟩ | hnl
                      · exact Or.inl h0
                      · exact Or.inr (Or.inl ⟨m, List.mem_cons_of_mem _ hm, hm'⟩)
                      · exact Or.inr (Or.inr hnl)
                  · intro x
                    rw [gateEval_cons, hev₀ x]
                    simp only [List.map_cons, List.cons_append]
                    rw [gateEval_cons]
              | some m =>
                  simp only [hfind] at h
                  by_cases hpos : (m.pos == l.pos) = true
                  · simp only [hpos, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    have hm_mem : m ∈ lits₀ := List.mem_of_find?_eq_some hfind
                    have hmv : m.var = l.var := by
                      have := List.find?_some hfind; exact beq_iff_eq.mp this
                    have hml : m = l := by
                      cases m; cases l
                      simp only [Lit.mk.injEq]
                      exact ⟨hmv, beq_iff_eq.mp hpos⟩
                    subst hml
                    refine ⟨hnod₀, hsub₀.trans (List.sublist_cons_self _ _), hdep₀,
                      fun l' hl' => List.mem_cons_of_mem _ (hmemL₀ l' hl'), ?_, ?_⟩
                    · intro c' hc'
                      rcases List.mem_cons.mp hc' with rfl | hcs
                      · exact Or.inr (Or.inl ⟨m, hm_mem, rfl⟩)
                      · exact hpart₀ c' hcs
                    · intro x
                      rw [gateEval_cons, hev₀ x]
                      have hm_eval : UBFormula.lit m ∈ lits₀.map UBFormula.lit ++ nonLit₀ :=
                        List.mem_append_left _ (List.mem_map_of_mem hm_mem)
                      cases hb : (UBFormula.lit m).eval x with
                      | true =>
                          cases ann
                          · simp only [Bool.not_false, ↓reduceIte, Bool.true_and]
                          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                              Bool.true_or]
                            have hgate := @gateEval_eq_of_mem_ann _ false _ _ hm_eval x
                              (by simp [hb])
                            simp only [Bool.not_false] at hgate
                            rw [hgate]
                      | false =>
                          cases ann
                          · simp only [Bool.not_false, ↓reduceIte, Bool.false_and]
                            have hgate := @gateEval_eq_of_mem_ann _ true _ _ hm_eval x
                              (by simp [hb])
                            simp only [Bool.not_true] at hgate
                            rw [hgate]
                          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                              Bool.false_or]
                  · simp [hpos] at h
      · next cs_in =>
          dsimp only at h
          cases hrec : cleanGateChildren ann cs with
          | none => simp [hrec] at h
          | some p =>
              rcases p with ⟨lits₀, nonLit₀⟩
              simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨hnod₀, hsub₀, hdep₀, hmemL₀, hpart₀, hev₀⟩ := ih hrec
              refine ⟨hnod₀, List.Sublist.cons_cons _ hsub₀, ?_,
                fun l hl => List.mem_cons_of_mem _ (hmemL₀ l hl), ?_, ?_⟩
              · intro c' hc'
                rcases List.mem_cons.mp hc' with rfl | hmem
                · simp [UBFormula.depth]
                · exact hdep₀ c' hmem
              · intro c' hc'
                rcases List.mem_cons.mp hc' with rfl | hcs
                · exact Or.inr (Or.inr List.mem_cons_self)
                · rcases hpart₀ c' hcs with h0 | h1 | h2
                  · exact Or.inl h0
                  · exact Or.inr (Or.inl h1)
                  · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h2))
              · intro x
                rw [gateEval_cons, hev₀ x]
                cases ann
                · simp only [Bool.not_false, gateEval_append, gateEval_cons, ↓reduceIte,
                    Bool.and_left_comm]
                · simp only [Bool.not_true, gateEval_append, gateEval_cons, ↓reduceIte,
                    Bool.false_eq_true, Bool.or_left_comm]
      · next cs_in =>
          dsimp only at h
          cases hrec : cleanGateChildren ann cs with
          | none => simp [hrec] at h
          | some p =>
              rcases p with ⟨lits₀, nonLit₀⟩
              simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨hnod₀, hsub₀, hdep₀, hmemL₀, hpart₀, hev₀⟩ := ih hrec
              refine ⟨hnod₀, List.Sublist.cons_cons _ hsub₀, ?_,
                fun l hl => List.mem_cons_of_mem _ (hmemL₀ l hl), ?_, ?_⟩
              · intro c' hc'
                rcases List.mem_cons.mp hc' with rfl | hmem
                · simp [UBFormula.depth]
                · exact hdep₀ c' hmem
              · intro c' hc'
                rcases List.mem_cons.mp hc' with rfl | hcs
                · exact Or.inr (Or.inr List.mem_cons_self)
                · rcases hpart₀ c' hcs with h0 | h1 | h2
                  · exact Or.inl h0
                  · exact Or.inr (Or.inl h1)
                  · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h2))
              · intro x
                rw [gateEval_cons, hev₀ x]
                cases ann
                · simp only [Bool.not_false, gateEval_append, gateEval_cons, ↓reduceIte,
                    Bool.and_left_comm]
                · simp only [Bool.not_true, gateEval_append, gateEval_cons, ↓reduceIte,
                    Bool.false_eq_true, Bool.or_left_comm]

/-- Specification of `cleanGateChildren` when collapsing to the annihilator. -/
theorem cleanGateChildren_none_spec {n : ℕ} (ann : Bool) (cs : List (UBFormula n))
    (h : cleanGateChildren ann cs = none) :
    (∃ (_hc : UBFormula.const ann ∈ cs), True) ∨
      (∃ l : Lit n, UBFormula.lit l ∈ cs ∧ UBFormula.lit l.neg ∈ cs) := by
  induction cs with
  | nil => simp [cleanGateChildren] at h
  | cons c cs ih =>
      dsimp only [cleanGateChildren] at h
      cases c
      · next b =>
          dsimp only at h
          by_cases hb : (b == ann) = true
          · obtain rfl := beq_iff_eq.mp hb
            exact Or.inl ⟨List.mem_cons_self, trivial⟩
          · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
            rcases ih h with ⟨hc, _⟩ | ⟨l, h1, h2⟩
            · exact Or.inl ⟨List.mem_cons_of_mem _ hc, trivial⟩
            · exact Or.inr ⟨l, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
      · next l =>
          dsimp only at h
          cases hrec : cleanGateChildren ann cs with
          | none =>
              rcases ih hrec with ⟨hc, _⟩ | ⟨l', h1, h2⟩
              · exact Or.inl ⟨List.mem_cons_of_mem _ hc, trivial⟩
              · exact Or.inr ⟨l', List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
          | some p =>
              rcases p with ⟨lits₀, nonLit₀⟩
              simp only [hrec] at h
              obtain ⟨_, _, _, hmemL₀, _, _⟩ := cleanGateChildren_some_spec ann cs hrec
              cases hfind : lits₀.find? (fun m => m.var == l.var) with
              | none => simp [hfind] at h
              | some m =>
                  simp only [hfind] at h
                  by_cases hpos : (m.pos == l.pos) = true
                  · simp [hpos] at h
                  · have hm_mem : m ∈ lits₀ := List.mem_of_find?_eq_some hfind
                    have hs_eq := List.find?_some hfind
                    have hmv : m.var = l.var := beq_iff_eq.mp hs_eq
                    have hne : m.pos ≠ l.pos := fun he => hpos (beq_iff_eq.mpr he)
                    have hm_neg : m = l.neg := by
                      cases m; cases l
                      simp only [Lit.neg, Lit.mk.injEq] at hmv hne ⊢
                      cases ‹Bool› <;> cases ‹Bool› <;> simp_all
                    subst hm_neg
                    exact Or.inr ⟨l, List.mem_cons_self, List.mem_cons_of_mem _ (hmemL₀ _ hm_mem)⟩
      · next cs_in =>
          dsimp only at h
          cases hrec : cleanGateChildren ann cs with
          | none =>
              rcases ih hrec with ⟨hc, _⟩ | ⟨l, h1, h2⟩
              · exact Or.inl ⟨List.mem_cons_of_mem _ hc, trivial⟩
              · exact Or.inr ⟨l, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
          | some _ => simp [hrec] at h
      · next cs_in =>
          dsimp only at h
          cases hrec : cleanGateChildren ann cs with
          | none =>
              rcases ih hrec with ⟨hc, _⟩ | ⟨l, h1, h2⟩
              · exact Or.inl ⟨List.mem_cons_of_mem _ hc, trivial⟩
              · exact Or.inr ⟨l, List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
          | some _ => simp [hrec] at h

/-- Evaluation equality when `cleanGateChildren` collapses to the annihilator. -/
theorem cleanGateChildren_none_eval {n : ℕ} (isAnd : Bool) (cs : List (UBFormula n))
    (h : cleanGateChildren (!isAnd) cs = none) (x : Fin n → Bool) :
    gateEval isAnd cs x = !isAnd := by
  rcases cleanGateChildren_none_spec (!isAnd) cs h with ⟨hc, _⟩ | ⟨l, h1, h2⟩
  · exact gateEval_eq_of_mem_ann isAnd hc rfl
  · have h12 : l.eval x = !isAnd ∨ l.neg.eval x = !isAnd := by
      cases isAnd <;> cases hx : x l.var <;> cases l.pos <;> simp [Lit.eval, Lit.neg, hx]
    rcases h12 with h1' | h2'
    · exact gateEval_eq_of_mem_ann isAnd h1 h1'
    · exact gateEval_eq_of_mem_ann isAnd h2 h2'

/-- `depthMax cs ≤ k` iff every child `c ∈ cs` has `c.depth ≤ k`. -/
theorem depthMax_le_iff {n : ℕ} (cs : List (UBFormula n)) (k : ℕ) :
    UBFormula.depthMax cs ≤ k ↔ ∀ c ∈ cs, c.depth ≤ k := by
  induction cs with
  | nil => simp [UBFormula.depthMax]
  | cons a as ih =>
      simp only [UBFormula.depthMax, max_le_iff, List.mem_cons, forall_eq_or_imp, ih]

/-- Depth does not increase under `ubTruncate w`. -/
theorem depth_ubTruncate_le {n : ℕ} (w : ℕ) (Φ : UBFormula n) :
    (ubTruncate w Φ).depth ≤ Φ.depth := by
  induction Φ using UBFormula.ind with
  | hconst _ | hlit _ => simp [ubTruncate]
  | hand cs ih =>
      simp only [ubTruncate, truncateGate, Bool.not_true, ubTruncateList_eq_map]
      cases hclean : cleanGateChildren false (cs.map (ubTruncate w)) with
      | none => simp [UBFormula.depth]
      | some p =>
          rcases p with ⟨lits, nonLit⟩
          dsimp only
          by_cases hlen : w < lits.length
          · simp [hlen, UBFormula.depth]
          · obtain ⟨_, hsub, _, _, _, _⟩ := cleanGateChildren_some_spec false _ hclean
            simp only [hlen, ↓reduceIte, UBFormula.depth]
            refine Nat.add_le_add_left ?_ 1
            rw [depthMax_le_iff]
            intro c hc
            rcases List.mem_append.mp hc with hL | hNL
            · obtain ⟨l, _, rfl⟩ := List.mem_map.mp hL; simp [UBFormula.depth]
            · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (hsub.subset hNL)
              exact (ih g hg).trans (UBFormula.depth_le_depthMax hg)
  | hor cs ih =>
      simp only [ubTruncate, truncateGate, Bool.not_false, ubTruncateList_eq_map]
      cases hclean : cleanGateChildren true (cs.map (ubTruncate w)) with
      | none => simp [UBFormula.depth]
      | some p =>
          rcases p with ⟨lits, nonLit⟩
          dsimp only
          by_cases hlen : w < lits.length
          · simp [hlen, UBFormula.depth]
          · obtain ⟨_, hsub, _, _, _, _⟩ := cleanGateChildren_some_spec true _ hclean
            simp only [hlen, ↓reduceIte, Bool.false_eq_true, UBFormula.depth]
            refine Nat.add_le_add_left ?_ 1
            rw [depthMax_le_iff]
            intro c hc
            rcases List.mem_append.mp hc with hL | hNL
            · obtain ⟨l, _, rfl⟩ := List.mem_map.mp hL; simp [UBFormula.depth]
            · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (hsub.subset hNL)
              exact (ih g hg).trans (UBFormula.depth_le_depthMax hg)

/-- Size (`UBFormula.size`) does not increase under `ubTruncate w`. -/
theorem size_ubTruncate_le {n : ℕ} (w : ℕ) (Φ : UBFormula n) :
    (ubTruncate w Φ).size ≤ Φ.size := by
  have hsub_sum : ∀ {as bs : List (UBFormula n)}, as.Sublist bs →
      UBFormula.sizeSum as ≤ UBFormula.sizeSum bs := by
    intro as bs hsub
    induction hsub with
    | slnil => exact le_rfl
    | cons _ _ ih => simp only [UBFormula.sizeSum]; omega
    | cons_cons a _ ih => simp only [UBFormula.sizeSum]; omega
  have hmap_sum : ∀ cs : List (UBFormula n),
      (∀ c ∈ cs, ((ubTruncate w c)).size ≤ c.size) →
      UBFormula.sizeSum (cs.map (ubTruncate w)) ≤ UBFormula.sizeSum cs := by
    intro cs hcs
    induction cs with
    | nil => simp [UBFormula.sizeSum]
    | cons a as ih =>
        simp only [List.map_cons, UBFormula.sizeSum]
        exact Nat.add_le_add (hcs a List.mem_cons_self)
          (ih (fun c hc => hcs c (List.mem_cons_of_mem _ hc)))
  have hlits_zero : ∀ lits : List (Lit n),
      UBFormula.sizeSum (lits.map (UBFormula.lit : Lit n → UBFormula n)) = 0 := by
    intro lits; induction lits with
    | nil => rfl
    | cons _ _ ih => simp [UBFormula.sizeSum, UBFormula.size, ih]
  have happ_sum : ∀ as bs : List (UBFormula n),
      UBFormula.sizeSum (as ++ bs) = UBFormula.sizeSum as + UBFormula.sizeSum bs := by
    intro as bs; induction as with
    | nil => simp [UBFormula.sizeSum]
    | cons _ _ ih => simp [UBFormula.sizeSum, ih, Nat.add_assoc]
  induction Φ using UBFormula.ind with
  | hconst _ | hlit _ => simp [ubTruncate]
  | hand cs ih =>
      simp only [ubTruncate, truncateGate, Bool.not_true, ubTruncateList_eq_map]
      cases hclean : cleanGateChildren false (cs.map (ubTruncate w)) with
      | none => simp [UBFormula.size]
      | some p =>
          rcases p with ⟨lits, nonLit⟩
          dsimp only
          by_cases hlen : w < lits.length
          · simp [hlen, UBFormula.size]
          · obtain ⟨_, hsub, _, _, _, _⟩ := cleanGateChildren_some_spec false _ hclean
            simp only [hlen, ↓reduceIte, UBFormula.size, happ_sum, hlits_zero, zero_add]
            exact Nat.add_le_add_left ((hsub_sum hsub).trans (hmap_sum cs ih)) 1
  | hor cs ih =>
      simp only [ubTruncate, truncateGate, Bool.not_false, ubTruncateList_eq_map]
      cases hclean : cleanGateChildren true (cs.map (ubTruncate w)) with
      | none => simp [UBFormula.size]
      | some p =>
          rcases p with ⟨lits, nonLit⟩
          dsimp only
          by_cases hlen : w < lits.length
          · simp [hlen, UBFormula.size]
          · obtain ⟨_, hsub, _, _, _, _⟩ := cleanGateChildren_some_spec true _ hclean
            simp only [hlen, ↓reduceIte, Bool.false_eq_true, UBFormula.size, happ_sum, hlits_zero, zero_add]
            exact Nat.add_le_add_left ((hsub_sum hsub).trans (hmap_sum cs ih)) 1

/-- When the truncation width satisfies `n ≤ w`, deduplicated gate truncation `ubTruncate w`
never truncates any gate and preserves `Φ.eval` identically. -/
theorem eval_ubTruncate_ge_n {n w : ℕ} (hw : n ≤ w) (Φ : UBFormula n) (x : Fin n → Bool) :
    (ubTruncate w Φ).eval x = Φ.eval x := by
  induction Φ using UBFormula.ind with
  | hconst _ => rfl
  | hlit _ => rfl
  | hand cs ih =>
      have hcs : gateEval true (cs.map (ubTruncate w)) x = gateEval true cs x := by
        induction cs with
        | nil => rfl
        | cons c cs ihs =>
            simp only [List.map_cons, gateEval_cons]
            rw [ih c List.mem_cons_self, ihs (fun c' hc' => ih c' (List.mem_cons_of_mem c hc'))]
      have hgate : (truncateGate true w (cs.map (ubTruncate w))).eval x =
          gateEval true (cs.map (ubTruncate w)) x := by
        unfold truncateGate
        cases hclean : cleanGateChildren (!true) (cs.map (ubTruncate w)) with
        | none =>
            rcases cleanGateChildren_none_spec (!true) _ hclean with ⟨hc, _⟩ | ⟨l, h1, h2⟩
            · exact (@gateEval_eq_of_mem_ann _ true _ _ hc x rfl).symm
            · have hor : l.eval x = false ∨ l.neg.eval x = false := by
                cases hx : x l.var <;> cases hp : l.pos <;> simp [Lit.eval, Lit.neg, hx, hp]
              rcases hor with hl1 | hl2
              · exact (@gateEval_eq_of_mem_ann _ true _ _ h1 x hl1).symm
              · exact (@gateEval_eq_of_mem_ann _ true _ _ h2 x hl2).symm
        | some p =>
            rcases p with ⟨lits, nonLit⟩
            obtain ⟨hnod, _, _, _, _, hev⟩ := cleanGateChildren_some_spec (!true) _ hclean
            have hlen : lits.length ≤ w := by
              have hle : lits.length ≤ n := by
                calc lits.length = (lits.map Lit.var).length := (List.length_map _).symm
                _ = (lits.map Lit.var).toFinset.card := (List.toFinset_card_of_nodup hnod).symm
                _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
                _ = n := Finset.card_fin n
              omega
            have hnot : ¬ w < lits.length := by omega
            dsimp only; rw [ite_eq_right hnot]; simpa [UBFormula.eval, gateEval] using (hev x).symm
      simpa [ubTruncate, ubTruncateList_eq_map, UBFormula.eval, gateEval] using hgate.trans hcs
  | hor cs ih =>
      have hcs : gateEval false (cs.map (ubTruncate w)) x = gateEval false cs x := by
        induction cs with
        | nil => rfl
        | cons c cs ihs =>
            simp only [List.map_cons, gateEval_cons]
            rw [ih c List.mem_cons_self, ihs (fun c' hc' => ih c' (List.mem_cons_of_mem c hc'))]
      have hgate : (truncateGate false w (cs.map (ubTruncate w))).eval x =
          gateEval false (cs.map (ubTruncate w)) x := by
        unfold truncateGate
        cases hclean : cleanGateChildren (!false) (cs.map (ubTruncate w)) with
        | none =>
            rcases cleanGateChildren_none_spec (!false) _ hclean with ⟨hc, _⟩ | ⟨l, h1, h2⟩
            · exact (@gateEval_eq_of_mem_ann _ false _ _ hc x rfl).symm
            · have hor : l.eval x = true ∨ l.neg.eval x = true := by
                cases hx : x l.var <;> cases hp : l.pos <;> simp [Lit.eval, Lit.neg, hx, hp]
              rcases hor with hl1 | hl2
              · exact (@gateEval_eq_of_mem_ann _ false _ _ h1 x hl1).symm
              · exact (@gateEval_eq_of_mem_ann _ false _ _ h2 x hl2).symm
        | some p =>
            rcases p with ⟨lits, nonLit⟩
            obtain ⟨hnod, _, _, _, _, hev⟩ := cleanGateChildren_some_spec (!false) _ hclean
            have hlen : lits.length ≤ w := by
              have hle : lits.length ≤ n := by
                calc lits.length = (lits.map Lit.var).length := (List.length_map _).symm
                _ = (lits.map Lit.var).toFinset.card := (List.toFinset_card_of_nodup hnod).symm
                _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
                _ = n := Finset.card_fin n
              omega
            have hnot : ¬ w < lits.length := by omega
            dsimp only; rw [ite_eq_right hnot]; simpa [UBFormula.eval, gateEval] using (hev x).symm
      simpa [ubTruncate, ubTruncateList_eq_map, UBFormula.eval, gateEval] using hgate.trans hcs

end PNP.Ross15PartitionRestrictionCore
