/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.JVV86SelfReducibleTreeCore

/-!
# Direction 1 (`FPAUS → FPRAS`): Approximate Counting From Almost-Uniform Sampling (`JVV86ApproxCountFromSamplerCore`)

This module proves Direction 1 of Mark R. Jerrum, Leslie G. Valiant, and Vijay V. Vazirani,
*Random generation of combinatorial structures from a uniform distribution* (*Theoretical Computer
Science* 43:169–188, 1986, `doi:10.1016/0304-3975(86)90174-x`, Theorem 5.1): given an
almost-uniform sampler (`FPAUS` oracle) for a self-reducible witness tree `T` of depth `d` and
branching `b`, one can construct a `(1 ± ε)`-multiplicative approximate counter (`FPRAS`) with
success probability `≥ 3 / 4` (boosted to `≥ 1 - δ` in `O(log(1 / δ))` rounds by median-of-means).

## Proof Architecture

1. **Heavy-Child Selection (`Section 1`):**
   - `empiricalHeaviestChild`: selects the child `j* : Fin T.branch` with the highest empirical
     hit count across `M` independent samples from `S(x)`. Using Chebyshev concentration for the
     true heaviest child (`p_{j_max} ≥ 1 / b`) together with the exact rational Chernoff bound
     (`iid_bernoulli_chernoff_upper`) against all light children (`p_j < 1 / (5 * b)`),
     `empirical_argmax_finds_heavy_child` proves that `p_{j*} ≥ 1 / (5 * b)` with failure
     probability at most `1 / (8 * d)`.
   - `singleSampleChild`: selects the child containing a single sample from `S(x)`. By a direct
     total-variation bound, `single_sample_finds_heavy_child` proves that
     `p_{j*} ≥ 1 / (16 * b * d)` with failure probability at most `1 / (8 * d)`.
2. **Adaptive Telescoping Tree-Walk Estimator (`Section 2`):**
   - Parameterized over any heavy-child selector `(M, pickChild, θ)` and fresh Stage-B sample size
     `N`, defines the finite recursive walk space `WalkSpace`, the adaptive Markov distribution
     `jvvWalkDist`, the empirical branch-probability product `jvvFreqProd`, and the reciprocal
     count estimator `jvvCountEst`.
   - Proves exact unit expectation (`expect_qRatio_eq_one`) and exponential second-moment bound
     (`expect_qRatio_sq_le`) for the `q`-normalized guarded martingale `qRatio`, then combines
     Chebyshev concentration, telescoping bias stability (`goodPath_rel_factor`), and a union
     bound to prove `jvv_walk_success_ge_three_fourths`: success probability `≥ 3 / 4` for
     `MultClose ε |W(x)| (jvvCountEst ...)`.
   - Instantiates both the empirical-heaviest-child estimator (`jvv_fpaus_to_fpras_heavy_child`,
     guaranteeing `p_{i, j*} ≥ 1 / (5 * b)` with `O(b * d^2 / ε^2 + b * d * log(b * d))` calls)
     and the single-sample path estimator (`jvv_fpaus_to_fpras_poly_calls`, using strictly
     `O(b * d^3 / ε^2)` calls with zero `log b` overhead).
3. **Median-of-Means Amplification (`Section 3`):**
   - Defines `ratMedian` via `List.mergeSort`, proves `ratMedian_in_interval` (whenever at most
     `m` of `2 * m + 1` samples fall outside `[L, U]`, the median lies in `[L, U]`), and proves
     `median_of_means_amplification` boosting `3 / 4 → 1 - δ` in `2 * m + 1 = O(log(1 / δ))`
     independent rounds.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.JVV86ApproxCountFromSamplerCore

open scoped BigOperators
open PNP.JVV86SelfReducibleTreeCore

/-! ## Section 1: Empirical Frequencies and Heavy-Child Selection -/

section HeavyChildSelection

variable {Node Witness : Type} [Fintype Witness] [DecidableEq Witness]

/-- Empirical frequency of child `j`'s witness set across `N` samples `v : Fin N → Witness`. -/
def empiricalChildFreq (T : SelfReducibleTree Node Witness) (x : Node)
    (j : Fin T.branch) (N : Nat) (v : Fin N → Witness) : ℚ :=
  sampleMean (indBool (T.inChild x j)) N v

/-- Total-variation closeness bounds the bias of child-membership probability under `S`. -/
theorem abs_sampler_childProb_sub_le (T : SelfReducibleTree Node Witness) {ε' : ℚ}
    (S : AlmostUniformSampler T ε') {x : Node} (hd : 0 < T.depth x) (hc : 0 < T.count x)
    (j : Fin T.branch) :
    |probEvent (S.sample x hc) (T.inChild x j) - T.branchProb x j| ≤ ε' := by
  rw [← T.probEvent_unifWitness_inChild hd hc j]
  exact le_trans (abs_probEvent_sub_le_tvDist (S.sample x hc) (T.unifWitness x hc) (T.inChild x j))
    (S.tv_le x hc)

private def argmaxFinAux {n : Nat} (score : Fin n → Nat) :
    List (Fin n) → Fin n → Fin n
  | [], best => best
  | j :: js, best =>
      if score best < score j then argmaxFinAux score js j
      else argmaxFinAux score js best

private theorem argmaxFinAux_ge {n : Nat} (score : Fin n → Nat)
    (js : List (Fin n)) (best : Fin n) :
    score best ≤ score (argmaxFinAux score js best) ∧
      ∀ j ∈ js, score j ≤ score (argmaxFinAux score js best) := by
  induction js generalizing best with
  | nil => exact ⟨le_rfl, fun _ h => nomatch h⟩
  | cons a rest ih =>
    dsimp only [argmaxFinAux]
    split_ifs with hlt
    · obtain ⟨h1, h2⟩ := ih a
      refine ⟨le_trans (le_of_lt hlt) h1, fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hmem
      · exact h1
      · exact h2 j hmem
    · obtain ⟨h1, h2⟩ := ih best
      refine ⟨h1, fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with rfl | hmem
      · exact le_trans (Nat.le_of_not_lt hlt) h1
      · exact h2 j hmem

/-- Empirically heaviest child `j* : Fin T.branch` maximizing hit count across `M` samples. -/
def empiricalHeaviestChild (T : SelfReducibleTree Node Witness) (x : Node)
    (M : Nat) (v : Fin M → Witness) : Fin T.branch :=
  argmaxFinAux (fun j => hitCount (T.inChild x j) M v)
    (List.finRange T.branch) ⟨0, T.branch_pos⟩

/-- The empirical heaviest child maximizes `hitCount` over all children `j : Fin T.branch`. -/
theorem hitCount_le_empiricalHeaviestChild (T : SelfReducibleTree Node Witness) (x : Node)
    (M : Nat) (v : Fin M → Witness) (j : Fin T.branch) :
    hitCount (T.inChild x j) M v ≤
      hitCount (T.inChild x (empiricalHeaviestChild T x M v)) M v :=
  (argmaxFinAux_ge (fun r => hitCount (T.inChild x r) M v)
    (List.finRange T.branch) ⟨0, T.branch_pos⟩).2 j (List.mem_finRange j)

/-- The empirical heaviest child maximizes `empiricalChildFreq` over all children. -/
theorem empiricalChildFreq_le_heaviest (T : SelfReducibleTree Node Witness) (x : Node)
    (M : Nat) (v : Fin M → Witness) (j : Fin T.branch) :
    empiricalChildFreq T x j M v ≤
      empiricalChildFreq T x (empiricalHeaviestChild T x M v) M v := by
  unfold empiricalChildFreq
  rw [sampleMean_indBool_eq_hitCount_div, sampleMean_indBool_eq_hitCount_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg M)
  exact Nat.cast_le.mpr (hitCount_le_empiricalHeaviestChild T x M v j)

/-- Number of `2 * b`-sample blocks used in Stage A to identify a child with `p_{j*} ≥ 1 / (5 * b)`. -/
def stageABlocks (b d : Nat) : Nat :=
  max (64 * d) (5 * (Nat.log 2 (16 * b * d) + 1))

/-- Stage-A sample count `M = 2 * b * stageABlocks b d` for empirical heaviest-child selection. -/
def stageASamples (b d : Nat) : Nat :=
  2 * b * stageABlocks b d

/-- `stageASamples b d` is strictly positive whenever `0 < b`. -/
theorem stageASamples_pos {b d : Nat} (hb : 0 < b) : 0 < stageASamples b d := by
  unfold stageASamples stageABlocks
  have h1 : 0 < max (64 * d) (5 * (Nat.log 2 (16 * b * d) + 1)) := by omega
  exact Nat.mul_pos (Nat.mul_pos (by omega) hb) h1

private theorem probEvent_anyFin_le_sum {α : Type} [Fintype α] {n : Nat}
    (D : RatDist α) (E : Fin n → α → Bool) :
    probEvent D (fun x => (List.finRange n).any (fun i => E i x)) ≤
      ∑ i : Fin n, probEvent D (E i) := by
  unfold probEvent
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h : (List.finRange n).any (fun i => E i x) = true
  · simp only [h, ↓reduceIte]
    rw [List.any_eq_true] at h
    obtain ⟨i₀, _, hi₀⟩ := h
    calc
      D.p x = (if E i₀ x = true then D.p x else 0) := by simp [hi₀]
      _ ≤ ∑ i : Fin n, (if E i x = true then D.p x else 0) :=
            Finset.single_le_sum (f := fun i => if E i x = true then D.p x else 0)
              (fun i _ => by split_ifs <;> [exact D.nonneg x; exact le_rfl])
              (Finset.mem_univ i₀)
  · have hf : (List.finRange n).any (fun i => E i x) = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> [exact D.nonneg x; exact le_rfl]

/-- **Stage-A Heavy-Child Concentration (`empirical_argmax_finds_heavy_child`):**
Given an `ε'`-almost-uniform sampler `S` with `ε' ≤ 1 / (160 * b)` and `M = stageASamples b d`,
the empirically heaviest child `j* = empiricalHeaviestChild T x M v` satisfies
`branchProb T x j* ≥ 1 / (5 * b)` with failure probability at most `1 / (8 * d)`. -/
theorem empirical_argmax_finds_heavy_child (T : SelfReducibleTree Node Witness) {ε' : ℚ}
    (S : AlmostUniformSampler T ε') {x : Node} (hd : 0 < T.depth x) (hc : 0 < T.count x)
    {d : Nat} (hd1 : 1 ≤ d) (hε' : ε' ≤ 1 / (160 * (T.branch : ℚ))) :
    let M := stageASamples T.branch d
    probEvent (iidDist (S.sample x hc) M)
      (fun v => decide (T.branchProb x (empiricalHeaviestChild T x M v) <
        1 / (5 * (T.branch : ℚ)))) ≤
      1 / (8 * (d : ℚ)) := by
  dsimp only
  generalize hM_def : stageASamples T.branch d = M
  generalize hK_def : stageABlocks T.branch d = K
  have hM_nat : M = 2 * T.branch * K := by rw [← hM_def, ← hK_def]; rfl
  have hb_pos : 0 < T.branch := T.branch_pos
  have hb_q : (0 : ℚ) < (T.branch : ℚ) := Nat.cast_pos.mpr hb_pos
  have hd_q : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : 0 < M := by rw [← hM_def]; exact stageASamples_pos hb_pos
  have hM_q : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM_pos
  have hM_eq : (M : ℚ) = 2 * (T.branch : ℚ) * (K : ℚ) := by
    rw [hM_nat]; push_cast; ring
  have hK_ge1 : 64 * d ≤ K := by rw [← hK_def]; exact le_max_left _ _
  have hK_ge2 : 5 * (Nat.log 2 (16 * T.branch * d) + 1) ≤ K := by rw [← hK_def]; exact le_max_right _ _
  -- Step 1: pick a true heaviest child `jMax` with `branchProb ≥ 1 / b`.
  obtain ⟨jMax, hjMax⟩ := T.exists_heavy_child hd hc
  let D := S.sample x hc
  let badMax : (Fin M → Witness) → Bool :=
    fun v => decide (empiricalChildFreq T x jMax M v < 1 / (2 * (T.branch : ℚ)))
  let badLight : Fin T.branch → (Fin M → Witness) → Bool := fun j v =>
    decide (T.branchProb x j < 1 / (5 * (T.branch : ℚ)) ∧
      1 / (2 * (T.branch : ℚ)) ≤ empiricalChildFreq T x j M v)
  let anyLight : (Fin M → Witness) → Bool :=
    fun v => (List.finRange T.branch).any (fun j => badLight j v)
  -- Step 2: if `j*` is light, then either `badMax` or `anyLight` holds.
  have hsub :
      probEvent (iidDist D M)
        (fun v => decide (T.branchProb x (empiricalHeaviestChild T x M v) <
          1 / (5 * (T.branch : ℚ)))) ≤
      probEvent (iidDist D M) (fun v => badMax v || anyLight v) := by
    refine probEvent_mono (iidDist D M) fun v hv => ?_
    have hlt : T.branchProb x (empiricalHeaviestChild T x M v) < 1 / (5 * (T.branch : ℚ)) :=
      of_decide_eq_true hv
    by_cases hm : empiricalChildFreq T x jMax M v < 1 / (2 * (T.branch : ℚ))
    · have : badMax v = true := decide_eq_true hm
      simp [this]
    · have hm_ge : 1 / (2 * (T.branch : ℚ)) ≤ empiricalChildFreq T x jMax M v := le_of_not_gt hm
      have hstar_ge : 1 / (2 * (T.branch : ℚ)) ≤
          empiricalChildFreq T x (empiricalHeaviestChild T x M v) M v :=
        le_trans hm_ge (empiricalChildFreq_le_heaviest T x M v jMax)
      have ha : anyLight v = true := List.any_eq_true.mpr
        ⟨empiricalHeaviestChild T x M v, List.mem_finRange _, decide_eq_true ⟨hlt, hstar_ge⟩⟩
      simp [ha]
  -- Step 3: bound `Pr[badMax] ≤ 1 / (16 * d)` via Chebyshev.
  have hqMax_ge : 7 / (8 * (T.branch : ℚ)) ≤ probEvent D (T.inChild x jMax) := by
    have hbias := abs_sampler_childProb_sub_le T S hd hc jMax
    have hlow := (abs_le.mp hbias).1
    have h1 : 1 / (T.branch : ℚ) - 1 / (160 * (T.branch : ℚ)) ≤ probEvent D (T.inChild x jMax) := by
      linarith
    have h2 : 7 / (8 * (T.branch : ℚ)) ≤ 1 / (T.branch : ℚ) - 1 / (160 * (T.branch : ℚ)) := by
      have : 1 / (T.branch : ℚ) - 1 / (160 * (T.branch : ℚ)) - 7 / (8 * (T.branch : ℚ)) =
          19 / (160 * (T.branch : ℚ)) := by field_simp [ne_of_gt hb_q]; ring
      linarith [show (0 : ℚ) ≤ 19 / (160 * (T.branch : ℚ)) by positivity]
    linarith
  have hqMax_pos : 0 < probEvent D (T.inChild x jMax) :=
    lt_of_lt_of_le (by positivity) hqMax_ge
  have hbadMax_le : probEvent (iidDist D M) badMax ≤ 1 / (16 * (d : ℚ)) := by
    let q := probEvent D (T.inChild x jMax)
    let t := (3 / 7 : ℚ) * q
    have ht_pos : 0 < t := mul_pos (by norm_num) hqMax_pos
    have hstep_t : 1 / (2 * (T.branch : ℚ)) ≤ q - t := by
      have h47 : 1 / (2 * (T.branch : ℚ)) = (4 / 7 : ℚ) * (7 / (8 * (T.branch : ℚ))) := by
        field_simp [ne_of_gt hb_q]; ring
      have hq47 : (4 / 7 : ℚ) * (7 / (8 * (T.branch : ℚ))) ≤ (4 / 7 : ℚ) * q :=
        mul_le_mul_of_nonneg_left hqMax_ge (by norm_num)
      change 1 / (2 * (T.branch : ℚ)) ≤ q - (3 / 7 : ℚ) * q
      linarith
    have hmono : probEvent (iidDist D M) badMax ≤
        probEvent (iidDist D M)
          (fun v => decide (t ≤ |sampleMean (indBool (T.inChild x jMax)) M v - q|)) := by
      refine probEvent_mono (iidDist D M) fun v hv => ?_
      have hlt : sampleMean (indBool (T.inChild x jMax)) M v < 1 / (2 * (T.branch : ℚ)) :=
        of_decide_eq_true hv
      have hgap : t ≤ q - sampleMean (indBool (T.inChild x jMax)) M v := by linarith
      have habs : t ≤ |sampleMean (indBool (T.inChild x jMax)) M v - q| := by
        rw [abs_sub_comm]
        exact le_trans hgap (le_abs_self _)
      exact decide_eq_true habs
    have hcheb := iid_bernoulli_chebyshev_le_prob D (T.inChild x jMax) hM_pos ht_pos
    have hM_ge : 128 * (T.branch : ℚ) * (d : ℚ) ≤ (M : ℚ) := by
      have hK_q : (64 : ℚ) * (d : ℚ) ≤ (K : ℚ) := by exact_mod_cast hK_ge1
      rw [hM_eq]
      nlinarith
    have hbound : q / ((M : ℚ) * t ^ 2) ≤ 1 / (16 * (d : ℚ)) := by
      have hden_pos : 0 < (M : ℚ) * t ^ 2 := mul_pos hM_q (sq_pos_of_pos ht_pos)
      rw [div_le_div_iff₀ hden_pos (by positivity)]
      have ht_eq : t = (3 / 7 : ℚ) * q := rfl
      rw [ht_eq]
      have hmul : (16 : ℚ) * (d : ℚ) * q ≤ (M : ℚ) * ((3 / 7 : ℚ) * q) ^ 2 := by
        have h1 : (128 : ℚ) * (T.branch : ℚ) * (d : ℚ) * (7 / (8 * (T.branch : ℚ))) =
            112 * (d : ℚ) := by
          field_simp [ne_of_gt hb_q]; ring
        have h2 : (112 : ℚ) * (d : ℚ) ≤ (M : ℚ) * q := by
          calc
            112 * (d : ℚ) = (128 * (T.branch : ℚ) * (d : ℚ)) * (7 / (8 * (T.branch : ℚ))) := h1.symm
            _ ≤ (M : ℚ) * q := mul_le_mul hM_ge hqMax_ge (by positivity) (le_of_lt hM_q)
        have h3 : (16 : ℚ) * (d : ℚ) ≤ (M : ℚ) * q * (9 / 49 : ℚ) := by nlinarith
        have h4 : (16 : ℚ) * (d : ℚ) * q ≤ ((M : ℚ) * q * (9 / 49 : ℚ)) * q :=
          mul_le_mul_of_nonneg_right h3 (le_of_lt hqMax_pos)
        linarith
      linarith
    exact le_trans hmono (le_trans hcheb hbound)
  -- Step 4: bound `Pr[badLight j] ≤ 1 / (16 * b * d)` for every `j` via rational Chernoff.
  have hlight_each : ∀ j : Fin T.branch,
      probEvent (iidDist D M) (badLight j) ≤ 1 / (16 * (T.branch : ℚ) * (d : ℚ)) := by
    intro j
    by_cases hlj : T.branchProb x j < 1 / (5 * (T.branch : ℚ))
    · have hbias := abs_sampler_childProb_sub_le T S hd hc j
      have hqj_le : probEvent D (T.inChild x j) ≤ 33 / (160 * (T.branch : ℚ)) := by
        have hhi := (abs_le.mp hbias).2
        have hsum : 1 / (5 * (T.branch : ℚ)) + 1 / (160 * (T.branch : ℚ)) =
            33 / (160 * (T.branch : ℚ)) := by
          field_simp [ne_of_gt hb_q]; ring
        linarith
      have hmono_k : probEvent (iidDist D M) (badLight j) ≤
          probEvent (iidDist D M) (fun v => decide (K ≤ hitCount (T.inChild x j) M v)) := by
        refine probEvent_mono (iidDist D M) fun v hv => ?_
        have hge : 1 / (2 * (T.branch : ℚ)) ≤ empiricalChildFreq T x j M v := (of_decide_eq_true hv).2
        unfold empiricalChildFreq at hge
        rw [sampleMean_indBool_eq_hitCount_div, le_div_iff₀ hM_q, hM_eq] at hge
        have hKq : (K : ℚ) ≤ (hitCount (T.inChild x j) M v : ℚ) := by
          have : 1 / (2 * (T.branch : ℚ)) * (2 * (T.branch : ℚ) * (K : ℚ)) = (K : ℚ) := by
            field_simp [ne_of_gt hb_q]
          linarith
        exact decide_eq_true (Nat.cast_le.mp hKq)
      have hch := iid_bernoulli_chernoff_upper D (T.inChild x j) M K (r := 2) (by norm_num)
      have h2bq : ((2 * T.branch : Nat) : ℚ) * probEvent D (T.inChild x j) ≤ 33 / 80 := by
        have hcast : ((2 * T.branch : Nat) : ℚ) = 2 * (T.branch : ℚ) := by push_cast; ring
        rw [hcast]
        have hprod : 2 * (T.branch : ℚ) * (33 / (160 * (T.branch : ℚ))) = 33 / 80 := by
          field_simp [ne_of_gt hb_q]; ring
        calc
          2 * (T.branch : ℚ) * probEvent D (T.inChild x j)
              ≤ 2 * (T.branch : ℚ) * (33 / (160 * (T.branch : ℚ))) :=
                mul_le_mul_of_nonneg_left hqj_le (by positivity)
          _ = 33 / 80 := hprod
      have hblock : (1 + probEvent D (T.inChild x j)) ^ (2 * T.branch) ≤ 80 / 47 := by
        have hinv := one_add_pow_le_inv (probEvent_nonneg D (T.inChild x j)) (2 * T.branch) (by linarith)
        have hden : (47 / 80 : ℚ) ≤ 1 - ((2 * T.branch : Nat) : ℚ) * probEvent D (T.inChild x j) := by
          linarith
        have h1 : 1 / (1 - ((2 * T.branch : Nat) : ℚ) * probEvent D (T.inChild x j)) ≤
            1 / (47 / 80 : ℚ) :=
          one_div_le_one_div_of_le (by norm_num) hden
        have h2 : 1 / (47 / 80 : ℚ) = 80 / 47 := by norm_num
        linarith
      have hratio : (1 + ((2 : ℚ) - 1) * probEvent D (T.inChild x j)) ^ M / (2 : ℚ) ^ K ≤
          (40 / 47 : ℚ) ^ K := by
        rw [show (1 + ((2 : ℚ) - 1) * probEvent D (T.inChild x j)) =
            1 + probEvent D (T.inChild x j) by ring, hM_nat, pow_mul, ← div_pow]
        have hnn : 0 ≤ (1 + probEvent D (T.inChild x j)) ^ (2 * T.branch) / 2 :=
          div_nonneg (pow_nonneg (by linarith [probEvent_nonneg D (T.inChild x j)]) _) (by norm_num)
        refine pow_le_pow_left₀ hnn ?_ K
        linarith
      set L := Nat.log 2 (16 * T.branch * d) + 1
      have hpow_le : (40 / 47 : ℚ) ^ K ≤ (40 / 47 : ℚ) ^ (5 * L) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hK_ge2
      have h5 : (40 / 47 : ℚ) ^ (5 * L) ≤ (1 / 2 : ℚ) ^ L := by
        rw [pow_mul]
        refine pow_le_pow_left₀ (by positivity) (by norm_num) L
      have hlog : 16 * T.branch * d < 2 ^ L := Nat.lt_pow_succ_log_self (by omega) (16 * T.branch * d)
      have hlog_q : 16 * (T.branch : ℚ) * (d : ℚ) ≤ (2 : ℚ) ^ L := by
        have hle : 16 * T.branch * d ≤ 2 ^ L := le_of_lt hlog
        exact_mod_cast hle
      have hhalf : (1 / 2 : ℚ) ^ L ≤ 1 / (16 * (T.branch : ℚ) * (d : ℚ)) := by
        rw [one_div_pow]
        exact one_div_le_one_div_of_le (by positivity) hlog_q
      exact le_trans hmono_k (le_trans hch (le_trans hratio (le_trans hpow_le (le_trans h5 hhalf))))
    · have hzero : badLight j = fun _ => false := by
        funext v
        exact decide_eq_false (fun h => hlj h.1)
      rw [hzero, probEvent_false]
      positivity
  -- Step 5: union bound over `badMax` and all `b` children in `anyLight`.
  have hany_le : probEvent (iidDist D M) anyLight ≤ 1 / (16 * (d : ℚ)) := by
    calc
      probEvent (iidDist D M) anyLight
          ≤ ∑ j : Fin T.branch, probEvent (iidDist D M) (badLight j) :=
            probEvent_anyFin_le_sum (iidDist D M) badLight
      _ ≤ ∑ _j : Fin T.branch, (1 / (16 * (T.branch : ℚ) * (d : ℚ))) :=
            Finset.sum_le_sum fun j _ => hlight_each j
      _ = (T.branch : ℚ) * (1 / (16 * (T.branch : ℚ) * (d : ℚ))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = 1 / (16 * (d : ℚ)) := by field_simp [ne_of_gt hb_q, ne_of_gt hd_q]
  calc
    probEvent (iidDist D M)
        (fun v => decide (T.branchProb x (empiricalHeaviestChild T x M v) < 1 / (5 * (T.branch : ℚ))))
        ≤ probEvent (iidDist D M) (fun v => badMax v || anyLight v) := hsub
    _ ≤ probEvent (iidDist D M) badMax + probEvent (iidDist D M) anyLight :=
          probEvent_or_le (iidDist D M) badMax anyLight
    _ ≤ 1 / (16 * (d : ℚ)) + 1 / (16 * (d : ℚ)) := add_le_add hbadMax_le hany_le
    _ = 1 / (8 * (d : ℚ)) := by ring

/-- Child index containing witness `w` at node `x` (defaulting to `0` if `w ∉ W(x)`). -/
def childOfWitness (T : SelfReducibleTree Node Witness) (x : Node) (w : Witness) : Fin T.branch :=
  ((List.finRange T.branch).find? (fun j => T.inChild x j w)).getD ⟨0, T.branch_pos⟩

/-- If `w ∈ W(child x j)` at an internal node `x`, then `childOfWitness T x w = j`. -/
theorem childOfWitness_eq_of_mem (T : SelfReducibleTree Node Witness) {x : Node}
    (hd : 0 < T.depth x) {j : Fin T.branch} {w : Witness}
    (hw : w ∈ T.witnesses (T.child x j)) :
    childOfWitness T x w = j := by
  unfold childOfWitness
  cases hf : (List.finRange T.branch).find? (fun r => T.inChild x r w) with
  | none =>
    exfalso
    have hall := List.find?_eq_none.mp hf j (List.mem_finRange j)
    have htrue : T.inChild x j w = true := decide_eq_true hw
    exact hall htrue
  | some j' =>
    have hj' : T.inChild x j' w = true := List.find?_some (p := fun r => T.inChild x r w) hf
    have hw' : w ∈ T.witnesses (T.child x j') := of_decide_eq_true hj'
    by_contra hne
    have hdisj := T.child_disjoint x hd j' j hne
    exact Finset.disjoint_left.mp hdisj hw' hw

/-- Single-sample child selector from a `1`-element sample vector `v : Fin 1 → Witness`. -/
def singleSampleChild (T : SelfReducibleTree Node Witness) (x : Node)
    (v : Fin 1 → Witness) : Fin T.branch :=
  childOfWitness T x (v ⟨0, Nat.zero_lt_one⟩)

/-- **Single-Sample Heavy-Path Lemma (`single_sample_finds_heavy_child`):**
A single sample from an `ε'`-almost-uniform sampler (`ε' ≤ 1 / (16 * d)`) lands in a child
`j*` with `branchProb T x j* ≥ 1 / (16 * b * d)` with failure probability at most `1 / (8 * d)`. -/
theorem single_sample_finds_heavy_child (T : SelfReducibleTree Node Witness) {ε' : ℚ}
    (S : AlmostUniformSampler T ε') {x : Node} (hd : 0 < T.depth x) (hc : 0 < T.count x)
    {d : Nat} (hd1 : 1 ≤ d) (hε' : ε' ≤ 1 / (16 * (d : ℚ))) :
    probEvent (iidDist (S.sample x hc) 1)
      (fun v => decide (T.branchProb x (singleSampleChild T x v) <
        1 / (16 * (T.branch : ℚ) * (d : ℚ)))) ≤
      1 / (8 * (d : ℚ)) := by
  set b := T.branch
  have hb_q : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr T.branch_pos
  have hd_q : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr (by omega)
  let E : Witness → Bool :=
    fun w => decide (T.branchProb x (childOfWitness T x w) < 1 / (16 * (b : ℚ) * (d : ℚ)))
  -- Step 1: reduce `iidDist D 1` to single-sample `probEvent D E`.
  have hiid : probEvent (iidDist (S.sample x hc) 1)
      (fun v => decide (T.branchProb x (singleSampleChild T x v) <
        1 / (16 * (b : ℚ) * (d : ℚ)))) =
      probEvent (S.sample x hc) E := by
    rw [← expect_indBool, ← expect_indBool]
    exact expect_iid_coord (S.sample x hc) ⟨0, Nat.zero_lt_one⟩ (indBool E)
  rw [hiid]
  -- Step 2: compute `probEvent (unifWitness T x hc) E ≤ 1 / (16 * d)`.
  let light : Finset (Fin b) :=
    Finset.univ.filter (fun j : Fin b => T.branchProb x j < 1 / (16 * (b : ℚ) * (d : ℚ)))
  let lightSet : Finset Witness := light.biUnion (fun j => T.witnesses (T.child x j))
  have hlight_sub : lightSet ⊆ T.witnesses x := by
    intro w hw
    rw [Finset.mem_biUnion] at hw
    obtain ⟨j, _, hwj⟩ := hw
    exact T.child_witnesses_subset hd j hwj
  have hunif_le : probEvent (T.unifWitness x hc) E ≤ 1 / (16 * (d : ℚ)) := by
    have hmono : probEvent (T.unifWitness x hc) E ≤
        probEvent (T.unifWitness x hc) (fun w => decide (w ∈ lightSet)) := by
      unfold probEvent
      refine Finset.sum_le_sum fun w _ => ?_
      by_cases hwx : w ∈ T.witnesses x
      · by_cases hEw : E w = true
        · have hbi := T.child_biUnion x hd
          rw [hbi, Finset.mem_biUnion] at hwx
          obtain ⟨j, _, hwj⟩ := hwx
          have hcj : childOfWitness T x w = j := childOfWitness_eq_of_mem T hd hwj
          have hlt : T.branchProb x j < 1 / (16 * (b : ℚ) * (d : ℚ)) := by
            have := of_decide_eq_true hEw; rwa [hcj] at this
          have hmem : w ∈ lightSet :=
            Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩, hwj⟩
          simp [hEw, hmem]
        · have hEf : E w = false := Bool.eq_false_iff.mpr hEw
          simp only [hEf, Bool.false_eq_true, ↓reduceIte]
          split_ifs
          · exact (T.unifWitness x hc).nonneg w
          · exact le_rfl
      · have hp0 : (T.unifWitness x hc).p w = 0 := by simp [SelfReducibleTree.unifWitness, hwx]
        simp [hp0]
    have hprob_light : probEvent (T.unifWitness x hc) (fun w => decide (w ∈ lightSet)) =
        ∑ j ∈ light, T.branchProb x j := by
      unfold SelfReducibleTree.unifWitness
      rw [probEvent_unifOn_subset (T.witnesses x) lightSet (Finset.card_pos.mp hc) hlight_sub]
      have hcard : lightSet.card = ∑ j ∈ light, T.count (T.child x j) := by
        unfold lightSet SelfReducibleTree.count
        rw [Finset.card_biUnion]
        intro j₁ _ j₂ _ hne
        exact T.child_disjoint x hd j₁ j₂ hne
      rw [hcard, Nat.cast_sum, Finset.sum_div]
      rfl
    have hsum_le : ∑ j ∈ light, T.branchProb x j ≤ 1 / (16 * (d : ℚ)) := by
      calc
        ∑ j ∈ light, T.branchProb x j
            ≤ ∑ _j ∈ light, (1 / (16 * (b : ℚ) * (d : ℚ))) :=
              Finset.sum_le_sum fun j hj => le_of_lt (Finset.mem_filter.mp hj).2
        _ = (light.card : ℚ) * (1 / (16 * (b : ℚ) * (d : ℚ))) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (b : ℚ) * (1 / (16 * (b : ℚ) * (d : ℚ))) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hcl : light.card ≤ b := by
                have := Finset.card_le_univ light
                simpa [Fintype.card_fin] using this
              exact_mod_cast hcl
        _ = 1 / (16 * (d : ℚ)) := by field_simp [ne_of_gt hb_q, ne_of_gt hd_q]
    exact le_trans hmono (hprob_light ▸ hsum_le)
  -- Step 3: apply TV distance bound.
  have htv := le_trans (abs_probEvent_sub_le_tvDist (S.sample x hc) (T.unifWitness x hc) E)
    (S.tv_le x hc)
  have hdiff := (abs_le.mp htv).2
  have h16 : 1 / (16 * (d : ℚ)) + 1 / (16 * (d : ℚ)) = 1 / (8 * (d : ℚ)) := by ring
  linarith

end HeavyChildSelection

/-! ## Section 2: Adaptive Telescoping Tree-Walk Estimator (`FPAUS → FPRAS`) -/

section AdaptiveWalk

variable {Node Witness : Type} [Fintype Witness] [DecidableEq Witness]

/-- Recursive finite sample space for a `k`-step adaptive randomized walk. -/
def WalkSpace (α : Type) : Nat → Type
  | 0 => Unit
  | k + 1 => α × WalkSpace α k

/-- `Fintype` instance for `WalkSpace α k`. -/
instance instFintypeWalkSpace {α : Type} [Fintype α] : (k : Nat) → Fintype (WalkSpace α k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => @instFintypeProd α (WalkSpace α k) _ (instFintypeWalkSpace k)

/-- Per-step randomness: `M` Stage-A samples (child choice) and `N` Stage-B samples (frequency). -/
abbrev StepRand (Witness : Type) (M N : Nat) : Type :=
  (Fin M → Witness) × (Fin N → Witness)

/-- Safe sampler wrapper returning `S.sample x` when `0 < T.count x` and `unifDist Witness`
otherwise (used only on zero-measure or bad off-support branches). -/
def safeSample [Nonempty Witness] (T : SelfReducibleTree Node Witness) {ε' : ℚ}
    (S : AlmostUniformSampler T ε') (x : Node) : RatDist Witness :=
  if h : 0 < T.count x then S.sample x h else unifDist Witness

/-- At every nonempty node `x`, `safeSample T S x` equals `S.sample x hc`. -/
@[simp] theorem safeSample_of_pos [Nonempty Witness] (T : SelfReducibleTree Node Witness) {ε' : ℚ}
    (S : AlmostUniformSampler T ε') {x : Node} (hc : 0 < T.count x) :
    safeSample T S x = S.sample x hc := by
  unfold safeSample
  simp [hc]

/-- Adaptive Markov distribution `jvvWalkDist` over `WalkSpace (StepRand Witness M N) k`
starting from node `x`, using child selector `pickChild`. -/
def jvvWalkDist [Nonempty Witness] (T : SelfReducibleTree Node Witness) {ε' : ℚ}
    (S : AlmostUniformSampler T ε') (M N : Nat)
    (pickChild : Node → (Fin M → Witness) → Fin T.branch) :
    (k : Nat) → Node → RatDist (WalkSpace (StepRand Witness M N) k)
  | 0, _ => unifDist Unit
  | k + 1, x =>
      let stepD : RatDist (StepRand Witness M N) :=
        prodDist (iidDist (safeSample T S x) M) (iidDist (safeSample T S x) N)
      bindDist stepD fun sr =>
        if T.depth x = 0 then
          jvvWalkDist T S M N pickChild k x
        else
          jvvWalkDist T S M N pickChild k (T.child x (pickChild x sr.1))

/-- Empirical telescoping frequency product `∏ p̂_i` along the adaptive walk. -/
def jvvFreqProd (T : SelfReducibleTree Node Witness) (M N : Nat)
    (pickChild : Node → (Fin M → Witness) → Fin T.branch) :
    (k : Nat) → Node → WalkSpace (StepRand Witness M N) k → ℚ
  | 0, _, _ => 1
  | k + 1, x, (sr, rest) =>
      if T.depth x = 0 then 1
      else
        let j := pickChild x sr.1
        empiricalChildFreq T x j N sr.2 * jvvFreqProd T M N pickChild k (T.child x j) rest

/-- Final reciprocal count estimator `1 / jvvFreqProd` (handling empty leaves as `0`). -/
def jvvCountEst (T : SelfReducibleTree Node Witness) (M N : Nat)
    (pickChild : Node → (Fin M → Witness) → Fin T.branch) (k : Nat) (x : Node)
    (ω : WalkSpace (StepRand Witness M N) k) : ℚ :=
  if T.depth x = 0 then
    if (T.leafWitness x).isSome then 1 else 0
  else
    let prod := jvvFreqProd T M N pickChild k x ω
    if 0 < prod then 1 / prod else 0

/-- `jvvCountEst` is always nonnegative. -/
theorem jvvCountEst_nonneg (T : SelfReducibleTree Node Witness) (M N : Nat)
    (pickChild : Node → (Fin M → Witness) → Fin T.branch) (k : Nat) (x : Node)
    (ω : WalkSpace (StepRand Witness M N) k) :
    0 ≤ jvvCountEst T M N pickChild k x ω := by
  unfold jvvCountEst
  by_cases h1 : T.depth x = 0
  · simp only [h1, ↓reduceIte]
    split_ifs <;> norm_num
  · simp only [h1, ↓reduceIte]
    split_ifs with hpos
    · exact div_nonneg (by norm_num) (le_of_lt hpos)
    · norm_num

/-- Boolean event that every Stage-A choice along the walk picks a child with
`branchProb T x j ≥ θ`. -/
def goodPath (T : SelfReducibleTree Node Witness) (M N : Nat)
    (pickChild : Node → (Fin M → Witness) → Fin T.branch) (θ : ℚ) :
    (k : Nat) → Node → WalkSpace (StepRand Witness M N) k → Bool
  | 0, _, _ => true
  | k + 1, x, (sr, rest) =>
      if T.depth x = 0 then true
      else
        let j := pickChild x sr.1
        decide (θ ≤ T.branchProb x j) && goodPath T M N pickChild θ k (T.child x j) rest

/-- `q`-normalized guarded martingale ratio: multiplies by `p̂(vB) / q_{x, j}` on heavy steps and
stops at `1` if Stage A ever picks a light child. -/
def qRatio [Nonempty Witness] (T : SelfReducibleTree Node Witness) {ε' : ℚ}
    (S : AlmostUniformSampler T ε') (M N : Nat)
    (pickChild : Node → (Fin M → Witness) → Fin T.branch) (θ : ℚ) :
    (k : Nat) → Node → WalkSpace (StepRand Witness M N) k → ℚ
  | 0, _, _ => 1
  | k + 1, x, (sr, rest) =>
      if T.depth x = 0 then 1
      else
        let j := pickChild x sr.1
        if θ ≤ T.branchProb x j then
          let q := probEvent (safeSample T S x) (T.inChild x j)
          (empiricalChildFreq T x j N sr.2 / q) *
            qRatio T S M N pickChild θ k (T.child x j) rest
        else 1

/-- Deterministic bias product `∏ (q_{x_i, j_i} / p_{x_i, j_i})` along heavy steps. -/
def biasProd [Nonempty Witness] (T : SelfReducibleTree Node Witness) {ε' : ℚ}
    (S : AlmostUniformSampler T ε') (M N : Nat)
    (pickChild : Node → (Fin M → Witness) → Fin T.branch) (θ : ℚ) :
    (k : Nat) → Node → WalkSpace (StepRand Witness M N) k → ℚ
  | 0, _, _ => 1
  | k + 1, x, (sr, rest) =>
      if T.depth x = 0 then 1
      else
        let j := pickChild x sr.1
        if θ ≤ T.branchProb x j then
          let q := probEvent (safeSample T S x) (T.inChild x j)
          (q / T.branchProb x j) * biasProd T S M N pickChild θ k (T.child x j) rest
        else 1

private theorem child_count_pos_of_branchProb_pos (T : SelfReducibleTree Node Witness)
    {x : Node} (hc : 0 < T.count x) {j : Fin T.branch} {θ : ℚ}
    (hθ : 0 < θ) (hbp : θ ≤ T.branchProb x j) :
    0 < T.count (T.child x j) := by
  have hpos : 0 < T.branchProb x j := lt_of_lt_of_le hθ hbp
  unfold SelfReducibleTree.branchProb at hpos
  have hcx : (0 : ℚ) < (T.count x : ℚ) := Nat.cast_pos.mpr hc
  have hnum : (0 : ℚ) < (T.count (T.child x j) : ℚ) := (div_pos_iff_of_pos_right hcx).mp hpos
  exact Nat.cast_pos.mp hnum

private theorem expect_prodDist {α β : Type} [Fintype α] [Fintype β]
    (D₁ : RatDist α) (D₂ : RatDist β) (f : α × β → ℚ) :
    expect (prodDist D₁ D₂) f = expect D₁ (fun a => expect D₂ (fun b => f (a, b))) := by
  exact expect_bindDist D₁ (fun _ => D₂) f

private theorem expect_jvvWalkDist_succ [Nonempty Witness]
    (T : SelfReducibleTree Node Witness) {ε' : ℚ}
    (S : AlmostUniformSampler T ε') (M N : Nat)
    (pickChild : Node → (Fin M → Witness) → Fin T.branch)
    (k : Nat) (x : Node) (h0 : T.depth x ≠ 0)
    (f : WalkSpace (StepRand Witness M N) (k + 1) → ℚ) :
    expect (jvvWalkDist T S M N pickChild (k + 1) x) f =
      expect (iidDist (safeSample T S x) M) (fun vA =>
        expect (iidDist (safeSample T S x) N) (fun vB =>
          expect (jvvWalkDist T S M N pickChild k (T.child x (pickChild x vA)))
            (fun rest => f ((vA, vB), rest)))) := by
  have h1 := expect_bindDist
    (prodDist (iidDist (safeSample T S x) M) (iidDist (safeSample T S x) N))
    (fun sr =>
      if T.depth x = 0 then jvvWalkDist T S M N pickChild k x
      else jvvWalkDist T S M N pickChild k (T.child x (pickChild x sr.1)))
    f
  change expect (jvvWalkDist T S M N pickChild (k + 1) x) f = _ at h1
  rw [h1]
  simp only [h0, ↓reduceIte]
  exact expect_prodDist _ _ _

private theorem probEvent_jvvWalkDist_succ [Nonempty Witness]
    (T : SelfReducibleTree Node Witness) {ε' : ℚ}
    (S : AlmostUniformSampler T ε') (M N : Nat)
    (pickChild : Node → (Fin M → Witness) → Fin T.branch)
    (k : Nat) (x : Node) (h0 : T.depth x ≠ 0)
    (E : WalkSpace (StepRand Witness M N) (k + 1) → Bool) :
    probEvent (jvvWalkDist T S M N pickChild (k + 1) x) E =
      expect (iidDist (safeSample T S x) M) (fun vA =>
        expect (iidDist (safeSample T S x) N) (fun vB =>
          probEvent (jvvWalkDist T S M N pickChild k (T.child x (pickChild x vA)))
            (fun rest => E ((vA, vB), rest)))) := by
  rw [← expect_indBool, expect_jvvWalkDist_succ T S M N pickChild k x h0]
  refine Finset.sum_congr rfl fun vA _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun vB _ => ?_
  congr 1
  exact expect_indBool _ _

/-- Failure probability of `goodPath` accumulates additively across at most `depth x` levels. -/
theorem prob_not_goodPath_le [Nonempty Witness] (T : SelfReducibleTree Node Witness) {ε' : ℚ}
    (S : AlmostUniformSampler T ε') (M N : Nat)
    (pickChild : Node → (Fin M → Witness) → Fin T.branch) {θ ηFail : ℚ}
    (hθ : 0 < θ) (hη0 : 0 ≤ ηFail)
    (hstep : ∀ (x : Node) (_ : 0 < T.depth x) (hc : 0 < T.count x),
      probEvent (iidDist (S.sample x hc) M)
        (fun v => decide (T.branchProb x (pickChild x v) < θ)) ≤ ηFail) :
    ∀ (k : Nat) (x : Node), T.depth x ≤ k → 0 < T.count x →
      probEvent (jvvWalkDist T S M N pickChild k x)
        (fun ω => !goodPath T M N pickChild θ k x ω) ≤ (T.depth x : ℚ) * ηFail := by
  intro k
  induction k with
  | zero =>
    intro x hdk _
    have h0 : T.depth x = 0 := by omega
    simp [goodPath, h0]
  | succ k ih =>
    intro x hdk hc
    by_cases h0 : T.depth x = 0
    · have hfun : (fun ω => !goodPath T M N pickChild θ (k + 1) x ω) = fun _ => false := by
        funext ⟨sr, rest⟩; simp [goodPath, h0]
      rw [hfun, probEvent_false, h0]
      simp
    · have hd : 0 < T.depth x := by omega
      rw [probEvent_jvvWalkDist_succ T S M N pickChild k x h0]
      let stepBad : (Fin M → Witness) → Bool := fun v => decide (T.branchProb x (pickChild x v) < θ)
      have hinner : ∀ vA : Fin M → Witness,
          expect (iidDist (safeSample T S x) N)
            (fun vB => probEvent (jvvWalkDist T S M N pickChild k (T.child x (pickChild x vA)))
              (fun rest => !goodPath T M N pickChild θ (k + 1) x ((vA, vB), rest))) ≤
          indBool stepBad vA + (1 - indBool stepBad vA) * ((T.depth x - 1 : Nat) : ℚ) * ηFail := by
        intro vA
        by_cases hgood : θ ≤ T.branchProb x (pickChild x vA)
        · have hsb : stepBad vA = false := decide_eq_false (not_lt.mpr hgood)
          have hcc : 0 < T.count (T.child x (pickChild x vA)) :=
            child_count_pos_of_branchProb_pos T hc hθ hgood
          have hcd : T.depth (T.child x (pickChild x vA)) < T.depth x :=
            T.child_depth x hd (pickChild x vA)
          have hcd_le : T.depth (T.child x (pickChild x vA)) ≤ T.depth x - 1 := by omega
          have hih := ih (T.child x (pickChild x vA)) (by omega) hcc
          have hle : probEvent (jvvWalkDist T S M N pickChild k (T.child x (pickChild x vA)))
              (fun rest => !goodPath T M N pickChild θ k (T.child x (pickChild x vA)) rest) ≤
              ((T.depth x - 1 : Nat) : ℚ) * ηFail := by
            have hcast : (T.depth (T.child x (pickChild x vA)) : ℚ) ≤ ((T.depth x - 1 : Nat) : ℚ) :=
              Nat.cast_le.mpr hcd_le
            exact le_trans hih (mul_le_mul_of_nonneg_right hcast hη0)
          have hev : ∀ vB rest,
              (!goodPath T M N pickChild θ (k + 1) x ((vA, vB), rest)) =
                !goodPath T M N pickChild θ k (T.child x (pickChild x vA)) rest := fun vB rest => by
            simp [goodPath, h0, hgood]
          simp_rw [hev]
          rw [expect_const]
          simp only [indBool, hsb, Bool.false_eq_true, ↓reduceIte, zero_add, sub_zero, one_mul]
          exact hle
        · have hlt : T.branchProb x (pickChild x vA) < θ := lt_of_not_ge hgood
          have hsb : stepBad vA = true := decide_eq_true hlt
          have hev : ∀ vB rest,
              (!goodPath T M N pickChild θ (k + 1) x ((vA, vB), rest)) = true := fun vB rest => by
            simp [goodPath, h0, hgood]
          simp_rw [hev, probEvent_true, expect_const]
          simp [indBool, hsb]
      calc
        expect (iidDist (safeSample T S x) M) (fun vA =>
            expect (iidDist (safeSample T S x) N)
              (fun vB => probEvent (jvvWalkDist T S M N pickChild k (T.child x (pickChild x vA)))
                (fun rest => !goodPath T M N pickChild θ (k + 1) x ((vA, vB), rest))))
            ≤ expect (iidDist (safeSample T S x) M) (fun vA =>
                indBool stepBad vA + (1 - indBool stepBad vA) * ((T.depth x - 1 : Nat) : ℚ) * ηFail) :=
              expect_mono _ hinner
        _ ≤ expect (iidDist (safeSample T S x) M) (fun vA =>
              indBool stepBad vA + ((T.depth x - 1 : Nat) : ℚ) * ηFail) := by
              refine expect_mono _ fun vA => ?_
              have h1m : 1 - indBool stepBad vA ≤ 1 := by unfold indBool; split_ifs <;> norm_num
              have hnn : 0 ≤ ((T.depth x - 1 : Nat) : ℚ) * ηFail :=
                mul_nonneg (Nat.cast_nonneg _) hη0
              nlinarith
        _ = probEvent (iidDist (S.sample x hc) M) stepBad + ((T.depth x - 1 : Nat) : ℚ) * ηFail := by
              rw [expect_add, expect_indBool, expect_const, safeSample_of_pos T S hc]
        _ ≤ ηFail + ((T.depth x - 1 : Nat) : ℚ) * ηFail := by
              have hst : probEvent (iidDist (S.sample x hc) M) stepBad ≤ ηFail := hstep x hd hc
              linarith
        _ = (T.depth x : ℚ) * ηFail := by
              have hsub1 : ((T.depth x - 1 : Nat) : ℚ) = (T.depth x : ℚ) - 1 := by
                have h1 : 1 ≤ T.depth x := hd
                rw [Nat.cast_sub h1]; simp
              rw [hsub1]; ring

/-- **Exact Unit Expectation of `qRatio`:** whenever `ε' ≤ θ / 2` and `0 < N`,
`E[qRatio k x] = 1` identically across the adaptive walk. -/
theorem expect_qRatio_eq_one [Nonempty Witness] (T : SelfReducibleTree Node Witness) {ε' : ℚ}
    (S : AlmostUniformSampler T ε') (M : Nat) {N : Nat} (hN : 0 < N)
    (pickChild : Node → (Fin M → Witness) → Fin T.branch) {θ : ℚ}
    (hθ : 0 < θ) (hε' : ε' ≤ θ / 2) :
    ∀ (k : Nat) (x : Node), T.depth x ≤ k → 0 < T.count x →
      expect (jvvWalkDist T S M N pickChild k x) (qRatio T S M N pickChild θ k x) = 1 := by
  intro k
  induction k with
  | zero =>
    intro x _ _
    simp [qRatio]
  | succ k ih =>
    intro x hdk hc
    by_cases h0 : T.depth x = 0
    · have hfun : qRatio T S M N pickChild θ (k + 1) x = fun _ => 1 := by
        funext ⟨sr, rest⟩; simp [qRatio, h0]
      rw [hfun, expect_const]
    · have hd : 0 < T.depth x := by omega
      rw [expect_jvvWalkDist_succ T S M N pickChild k x h0]
      have houter : ∀ vA : Fin M → Witness,
          expect (iidDist (safeSample T S x) N) (fun vB =>
            expect (jvvWalkDist T S M N pickChild k (T.child x (pickChild x vA)))
              (fun rest => qRatio T S M N pickChild θ (k + 1) x ((vA, vB), rest))) = 1 := by
        intro vA
        by_cases hgood : θ ≤ T.branchProb x (pickChild x vA)
        · have hcc : 0 < T.count (T.child x (pickChild x vA)) :=
            child_count_pos_of_branchProb_pos T hc hθ hgood
          have hcd : T.depth (T.child x (pickChild x vA)) < T.depth x :=
            T.child_depth x hd (pickChild x vA)
          have hih := ih (T.child x (pickChild x vA)) (by omega) hcc
          have hq_pos : 0 < probEvent (safeSample T S x) (T.inChild x (pickChild x vA)) := by
            rw [safeSample_of_pos T S hc]
            have hbias := abs_sampler_childProb_sub_le T S hd hc (pickChild x vA)
            have hlow := (abs_le.mp hbias).1
            linarith
          have hq_ne : probEvent (safeSample T S x) (T.inChild x (pickChild x vA)) ≠ 0 :=
            ne_of_gt hq_pos
          have hstep : ∀ vB : Fin N → Witness,
              expect (jvvWalkDist T S M N pickChild k (T.child x (pickChild x vA)))
                (fun rest => qRatio T S M N pickChild θ (k + 1) x ((vA, vB), rest)) =
              empiricalChildFreq T x (pickChild x vA) N vB /
                probEvent (safeSample T S x) (T.inChild x (pickChild x vA)) := fun vB => by
            have hfun : (fun rest => qRatio T S M N pickChild θ (k + 1) x ((vA, vB), rest)) =
                fun rest => (empiricalChildFreq T x (pickChild x vA) N vB /
                  probEvent (safeSample T S x) (T.inChild x (pickChild x vA))) *
                  qRatio T S M N pickChild θ k (T.child x (pickChild x vA)) rest := by
              funext rest; simp [qRatio, h0, hgood]
            rw [hfun, expect_mul_left, hih, mul_one]
          simp_rw [hstep, div_eq_mul_inv]
          rw [expect_mul_right]
          unfold empiricalChildFreq
          rw [expect_iid_sampleMean _ _ hN, expect_indBool, mul_inv_cancel₀ hq_ne]
        · have hfun : ∀ vB rest, qRatio T S M N pickChild θ (k + 1) x ((vA, vB), rest) = 1 :=
            fun vB rest => by simp [qRatio, h0, hgood]
          simp_rw [hfun, expect_const]
      simp_rw [houter, expect_const]

/-- **Exact Second-Moment Upper Bound for `qRatio`:** whenever `ε' ≤ θ / 2` and `0 < N`,
`E[(qRatio k x) ^ 2] ≤ (1 + 2 / (N * θ)) ^ (depth x)`. -/
theorem expect_qRatio_sq_le [Nonempty Witness] (T : SelfReducibleTree Node Witness) {ε' : ℚ}
    (S : AlmostUniformSampler T ε') (M : Nat) {N : Nat} (hN : 0 < N)
    (pickChild : Node → (Fin M → Witness) → Fin T.branch) {θ : ℚ}
    (hθ : 0 < θ) (hε' : ε' ≤ θ / 2) :
    ∀ (k : Nat) (x : Node), T.depth x ≤ k → 0 < T.count x →
      expect (jvvWalkDist T S M N pickChild k x)
        (fun ω => (qRatio T S M N pickChild θ k x ω) ^ 2) ≤
      (1 + 2 / ((N : ℚ) * θ)) ^ (T.depth x) := by
  have hN_q : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
  have hbase_ge : (1 : ℚ) ≤ 1 + 2 / ((N : ℚ) * θ) := by
    have : (0 : ℚ) ≤ 2 / ((N : ℚ) * θ) := by positivity
    linarith
  intro k
  induction k with
  | zero =>
    intro x hdk _
    have h0 : T.depth x = 0 := by omega
    simp [qRatio, h0]
  | succ k ih =>
    intro x hdk hc
    by_cases h0 : T.depth x = 0
    · have hfun : (fun ω => (qRatio T S M N pickChild θ (k + 1) x ω) ^ 2) = fun _ => 1 := by
        funext ⟨sr, rest⟩; simp [qRatio, h0]
      rw [hfun, expect_const, h0, pow_zero]
    · have hd : 0 < T.depth x := by omega
      rw [expect_jvvWalkDist_succ T S M N pickChild k x h0]
      have houter : ∀ vA : Fin M → Witness,
          expect (iidDist (safeSample T S x) N) (fun vB =>
            expect (jvvWalkDist T S M N pickChild k (T.child x (pickChild x vA)))
              (fun rest => (qRatio T S M N pickChild θ (k + 1) x ((vA, vB), rest)) ^ 2)) ≤
          (1 + 2 / ((N : ℚ) * θ)) ^ (T.depth x) := by
        intro vA
        by_cases hgood : θ ≤ T.branchProb x (pickChild x vA)
        · have hcc : 0 < T.count (T.child x (pickChild x vA)) :=
            child_count_pos_of_branchProb_pos T hc hθ hgood
          have hcd : T.depth (T.child x (pickChild x vA)) < T.depth x :=
            T.child_depth x hd (pickChild x vA)
          have hih := ih (T.child x (pickChild x vA)) (by omega) hcc
          have hih_d : expect (jvvWalkDist T S M N pickChild k (T.child x (pickChild x vA)))
              (fun rest => (qRatio T S M N pickChild θ k (T.child x (pickChild x vA)) rest) ^ 2) ≤
              (1 + 2 / ((N : ℚ) * θ)) ^ (T.depth x - 1) :=
            le_trans hih (pow_le_pow_right₀ hbase_ge (by omega))
          let D := safeSample T S x
          let j := pickChild x vA
          let q := probEvent D (T.inChild x j)
          have hq_ge : θ / 2 ≤ q := by
            change θ / 2 ≤ probEvent (safeSample T S x) (T.inChild x j)
            rw [safeSample_of_pos T S hc]
            have hbias := abs_sampler_childProb_sub_le T S hd hc j
            have hlow := (abs_le.mp hbias).1
            linarith
          have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hq_ge
          have hq_ne : q ≠ 0 := ne_of_gt hq_pos
          have hstep : ∀ vB : Fin N → Witness,
              expect (jvvWalkDist T S M N pickChild k (T.child x j))
                (fun rest => (qRatio T S M N pickChild θ (k + 1) x ((vA, vB), rest)) ^ 2) =
              (empiricalChildFreq T x j N vB / q) ^ 2 *
                expect (jvvWalkDist T S M N pickChild k (T.child x j))
                  (fun rest => (qRatio T S M N pickChild θ k (T.child x j) rest) ^ 2) := fun vB => by
            have hfun : (fun rest => (qRatio T S M N pickChild θ (k + 1) x ((vA, vB), rest)) ^ 2) =
                fun rest => (empiricalChildFreq T x j N vB / q) ^ 2 *
                  (qRatio T S M N pickChild θ k (T.child x j) rest) ^ 2 := by
              funext rest; simp only [qRatio, h0, ↓reduceIte, hgood, mul_pow]; rfl
            rw [hfun, expect_mul_left]
          have houter_eq :
              (fun vB =>
                expect (jvvWalkDist T S M N pickChild k (T.child x (pickChild x vA)))
                  (fun rest => (qRatio T S M N pickChild θ (k + 1) x ((vA, vB), rest)) ^ 2)) =
              fun vB =>
                (empiricalChildFreq T x j N vB / q) ^ 2 *
                  expect (jvvWalkDist T S M N pickChild k (T.child x j))
                    (fun rest => (qRatio T S M N pickChild θ k (T.child x j) rest) ^ 2) :=
            funext hstep
          rw [houter_eq, expect_mul_right]
          have hsq_mean : expect (iidDist D N) (fun vB => (empiricalChildFreq T x j N vB / q) ^ 2) ≤
              1 + 2 / ((N : ℚ) * θ) := by
            have hvar := variance_eq_expect_sq_sub_sq (iidDist D N) (empiricalChildFreq T x j N)
            have hexp : expect (iidDist D N) (empiricalChildFreq T x j N) = q := by
              unfold empiricalChildFreq
              rw [expect_iid_sampleMean D _ hN, expect_indBool]
            have hvar_eq : variance (iidDist D N) (empiricalChildFreq T x j N) =
                q * (1 - q) / (N : ℚ) := by
              unfold empiricalChildFreq
              rw [variance_iid_sampleMean D _ hN, variance_indBool]
            have hesq : expect (iidDist D N) (fun vB => (empiricalChildFreq T x j N vB) ^ 2) =
                q ^ 2 + q * (1 - q) / (N : ℚ) := by
              rw [hexp, hvar_eq] at hvar
              linarith
            have hdiv : (fun vB => (empiricalChildFreq T x j N vB / q) ^ 2) =
                fun vB => (q ^ 2)⁻¹ * (empiricalChildFreq T x j N vB) ^ 2 := by
              funext vB; rw [div_pow, div_eq_inv_mul]
            rw [hdiv, expect_mul_left, hesq]
            have h1 : (q ^ 2)⁻¹ * (q ^ 2 + q * (1 - q) / (N : ℚ)) =
                1 + (1 - q) / ((N : ℚ) * q) := by
              field_simp [hq_ne, ne_of_gt hN_q]
            rw [h1]
            have h2 : (1 - q) / ((N : ℚ) * q) ≤ 1 / ((N : ℚ) * q) := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              linarith
            have h3 : 1 / ((N : ℚ) * q) ≤ 2 / ((N : ℚ) * θ) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            linarith
          have hsq_nn : 0 ≤ expect (iidDist D N) (fun vB => (empiricalChildFreq T x j N vB / q) ^ 2) :=
            expect_nonneg _ fun _ => sq_nonneg _
          calc
            expect (iidDist D N) (fun vB => (empiricalChildFreq T x j N vB / q) ^ 2) *
                expect (jvvWalkDist T S M N pickChild k (T.child x j))
                  (fun rest => (qRatio T S M N pickChild θ k (T.child x j) rest) ^ 2)
                ≤ (1 + 2 / ((N : ℚ) * θ)) * (1 + 2 / ((N : ℚ) * θ)) ^ (T.depth x - 1) :=
                  mul_le_mul hsq_mean hih_d (expect_nonneg _ fun _ => sq_nonneg _) (by linarith)
            _ = (1 + 2 / ((N : ℚ) * θ)) ^ (T.depth x) := by
                  rw [mul_comm, ← pow_succ]
                  congr 1; omega
        · have hfun : ∀ vB rest,
              (qRatio T S M N pickChild θ (k + 1) x ((vA, vB), rest)) ^ 2 = 1 :=
            fun vB rest => by simp [qRatio, h0, hgood]
          simp_rw [hfun, expect_const]
          exact one_le_pow₀ hbase_ge
      calc
        expect (iidDist (safeSample T S x) M) (fun vA =>
            expect (iidDist (safeSample T S x) N) (fun vB =>
              expect (jvvWalkDist T S M N pickChild k (T.child x (pickChild x vA)))
                (fun rest => (qRatio T S M N pickChild θ (k + 1) x ((vA, vB), rest)) ^ 2)))
            ≤ expect (iidDist (safeSample T S x) M)
                (fun _ => (1 + 2 / ((N : ℚ) * θ)) ^ (T.depth x)) :=
              expect_mono _ houter
        _ = (1 + 2 / ((N : ℚ) * θ)) ^ (T.depth x) := expect_const _ _

/-- **Telescoping Factorization and Bias Stability on `goodPath`:**
Whenever `goodPath k x ω = true`, `(count x : ℚ) * jvvFreqProd = biasProd * qRatio`, and
`biasProd` lies in `[(1 - ε' / θ) ^ (depth x), (1 + ε' / θ) ^ (depth x)]`. -/
theorem goodPath_rel_factor [Nonempty Witness] (T : SelfReducibleTree Node Witness) {ε' : ℚ}
    (S : AlmostUniformSampler T ε') (M N : Nat)
    (pickChild : Node → (Fin M → Witness) → Fin T.branch) {θ : ℚ}
    (hθ : 0 < θ) (hε'0 : 0 ≤ ε') (hε' : ε' ≤ θ / 2) :
    ∀ (k : Nat) (x : Node) (ω : WalkSpace (StepRand Witness M N) k),
      T.depth x ≤ k → 0 < T.count x → goodPath T M N pickChild θ k x ω = true →
      (T.count x : ℚ) * jvvFreqProd T M N pickChild k x ω =
          biasProd T S M N pickChild θ k x ω * qRatio T S M N pickChild θ k x ω ∧
        (1 - ε' / θ) ^ (T.depth x) ≤ biasProd T S M N pickChild θ k x ω ∧
        biasProd T S M N pickChild θ k x ω ≤ (1 + ε' / θ) ^ (T.depth x) := by
  have hβ0 : 0 ≤ ε' / θ := div_nonneg hε'0 (le_of_lt hθ)
  have hβ1 : ε' / θ ≤ 1 / 2 := (div_le_iff₀ hθ).mpr (by linarith)
  have h1m_nn : 0 ≤ 1 - ε' / θ := by linarith
  have h1m_le1 : 1 - ε' / θ ≤ 1 := by linarith
  have h1p_ge1 : 1 ≤ 1 + ε' / θ := by linarith
  intro k
  induction k with
  | zero =>
    intro x ω hdk hc _
    have h0 : T.depth x = 0 := by omega
    obtain ⟨_, _, _, hc1⟩ := T.leaf_unique_of_pos h0 hc
    simp [jvvFreqProd, biasProd, qRatio, h0, hc1]
  | succ k ih =>
    intro x ⟨sr, rest⟩ hdk hc hgp
    by_cases h0 : T.depth x = 0
    · obtain ⟨_, _, _, hc1⟩ := T.leaf_unique_of_pos h0 hc
      simp [jvvFreqProd, biasProd, qRatio, h0, hc1]
    · have hd : 0 < T.depth x := by omega
      simp only [goodPath, h0, ↓reduceIte, Bool.and_eq_true] at hgp
      rcases hgp with ⟨hstep_dec, hrest⟩
      have hgood : θ ≤ T.branchProb x (pickChild x sr.1) := of_decide_eq_true hstep_dec
      set j := pickChild x sr.1
      have hcc : 0 < T.count (T.child x j) := child_count_pos_of_branchProb_pos T hc hθ hgood
      have hcd : T.depth (T.child x j) < T.depth x := T.child_depth x hd j
      obtain ⟨hfact, hbl, hbu⟩ := ih (T.child x j) rest (by omega) hcc hrest
      let q := probEvent (safeSample T S x) (T.inChild x j)
      have hbias : |q - T.branchProb x j| ≤ ε' := by
        change |probEvent (safeSample T S x) (T.inChild x j) - T.branchProb x j| ≤ ε'
        rw [safeSample_of_pos T S hc]
        exact abs_sampler_childProb_sub_le T S hd hc j
      have hq_pos : 0 < q := by
        have hlow := (abs_le.mp hbias).1
        linarith
      have hbp_pos : 0 < T.branchProb x j := lt_of_lt_of_le hθ hgood
      have hbp_ne : T.branchProb x j ≠ 0 := ne_of_gt hbp_pos
      have hq_ne : q ≠ 0 := ne_of_gt hq_pos
      have hqp_low : 1 - ε' / θ ≤ q / T.branchProb x j := by
        rw [le_div_iff₀ hbp_pos]
        have hlow := (abs_le.mp hbias).1
        have hdiv : ε' ≤ (ε' / θ) * T.branchProb x j := by
          have := mul_le_mul_of_nonneg_left hgood hβ0
          rwa [div_mul_cancel₀ _ (ne_of_gt hθ)] at this
        linarith
      have hqp_hi : q / T.branchProb x j ≤ 1 + ε' / θ := by
        rw [div_le_iff₀ hbp_pos]
        have hhi := (abs_le.mp hbias).2
        have hdiv : ε' ≤ (ε' / θ) * T.branchProb x j := by
          have := mul_le_mul_of_nonneg_left hgood hβ0
          rwa [div_mul_cancel₀ _ (ne_of_gt hθ)] at this
        linarith
      have hcount_rel : (T.count x : ℚ) * T.branchProb x j = (T.count (T.child x j) : ℚ) := by
        unfold SelfReducibleTree.branchProb
        field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc)]
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [jvvFreqProd, biasProd, qRatio]
        simp only [h0, ↓reduceIte]
        have hgood' : θ ≤ T.branchProb x (pickChild x sr.1) := hgood
        simp only [hgood', ↓reduceIte]
        change (T.count x : ℚ) *
            (empiricalChildFreq T x j N sr.2 * jvvFreqProd T M N pickChild k (T.child x j) rest) =
          (q / T.branchProb x j * biasProd T S M N pickChild θ k (T.child x j) rest) *
            (empiricalChildFreq T x j N sr.2 / q *
              qRatio T S M N pickChild θ k (T.child x j) rest)
        calc
          (T.count x : ℚ) *
              (empiricalChildFreq T x j N sr.2 * jvvFreqProd T M N pickChild k (T.child x j) rest)
              = (empiricalChildFreq T x j N sr.2 / T.branchProb x j) *
                  ((T.count x : ℚ) * T.branchProb x j *
                    jvvFreqProd T M N pickChild k (T.child x j) rest) := by
                field_simp [hbp_ne]
          _ = (empiricalChildFreq T x j N sr.2 / T.branchProb x j) *
                ((T.count (T.child x j) : ℚ) *
                  jvvFreqProd T M N pickChild k (T.child x j) rest) := by
                rw [hcount_rel]
          _ = (empiricalChildFreq T x j N sr.2 / T.branchProb x j) *
                (biasProd T S M N pickChild θ k (T.child x j) rest *
                  qRatio T S M N pickChild θ k (T.child x j) rest) := by
                rw [hfact]
          _ = (q / T.branchProb x j * biasProd T S M N pickChild θ k (T.child x j) rest) *
                (empiricalChildFreq T x j N sr.2 / q *
                  qRatio T S M N pickChild θ k (T.child x j) rest) := by
                field_simp [hbp_ne, hq_ne]
      · dsimp only [biasProd]
        have hgood' : θ ≤ T.branchProb x (pickChild x sr.1) := hgood
        simp only [h0, hgood', ↓reduceIte]
        change (1 - ε' / θ) ^ (T.depth x) ≤
          (q / T.branchProb x j) * biasProd T S M N pickChild θ k (T.child x j) rest
        have hpow_le : (1 - ε' / θ) ^ (T.depth x - 1) ≤ (1 - ε' / θ) ^ (T.depth (T.child x j)) :=
          pow_le_pow_of_le_one h1m_nn h1m_le1 (by omega)
        have hbl' : (1 - ε' / θ) ^ (T.depth x - 1) ≤
            biasProd T S M N pickChild θ k (T.child x j) rest := le_trans hpow_le hbl
        calc
          (1 - ε' / θ) ^ (T.depth x)
              = (1 - ε' / θ) * (1 - ε' / θ) ^ (T.depth x - 1) := by
                rw [mul_comm, ← pow_succ]; congr 1; omega
          _ ≤ (q / T.branchProb x j) * biasProd T S M N pickChild θ k (T.child x j) rest :=
                mul_le_mul hqp_low hbl' (pow_nonneg h1m_nn _) (div_nonneg (le_of_lt hq_pos) (le_of_lt hbp_pos))
      · dsimp only [biasProd]
        have hgood' : θ ≤ T.branchProb x (pickChild x sr.1) := hgood
        simp only [h0, hgood', ↓reduceIte]
        change (q / T.branchProb x j) * biasProd T S M N pickChild θ k (T.child x j) rest ≤
          (1 + ε' / θ) ^ (T.depth x)
        have hbu' : biasProd T S M N pickChild θ k (T.child x j) rest ≤
            (1 + ε' / θ) ^ (T.depth x - 1) :=
          le_trans hbu (pow_le_pow_right₀ h1p_ge1 (by omega))
        have hbp_nn : 0 ≤ biasProd T S M N pickChild θ k (T.child x j) rest :=
          le_trans (pow_nonneg h1m_nn _) hbl
        calc
          (q / T.branchProb x j) * biasProd T S M N pickChild θ k (T.child x j) rest
              ≤ (1 + ε' / θ) * (1 + ε' / θ) ^ (T.depth x - 1) :=
                mul_le_mul hqp_hi hbu' hbp_nn (by linarith)
          _ = (1 + ε' / θ) ^ (T.depth x) := by
                rw [mul_comm, ← pow_succ]; congr 1; omega

/-- **Unified Adaptive Counting Theorem (`jvv_walk_success_ge_three_fourths`):**
For any heavy-child selector `(M, pickChild, θ)` with per-level failure `≤ 1 / (8 * d)`,
sampler TV error `ε' ≤ θ * ε / (32 * d)`, and Stage-B sample count `N ≥ 2048 * d / (θ * ε ^ 2)`,
the estimator `jvvCountEst` lies in `[(1 - ε) |W(x)|, (1 + ε) |W(x)|]` with probability `≥ 3 / 4`. -/
theorem jvv_walk_success_ge_three_fourths [Nonempty Witness]
    (T : SelfReducibleTree Node Witness) {ε ε' θ : ℚ}
    (S : AlmostUniformSampler T ε') (M N d : Nat)
    (pickChild : Node → (Fin M → Witness) → Fin T.branch)
    (hd1 : 1 ≤ d) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hθ : 0 < θ)
    (hε'0 : 0 ≤ ε') (hε'_le : ε' ≤ θ * ε / (32 * (d : ℚ)))
    (hN_ge : 2048 * (d : ℚ) / (θ * ε ^ 2) ≤ (N : ℚ))
    (hstep : ∀ (x : Node) (_ : 0 < T.depth x) (hc : 0 < T.count x),
      probEvent (iidDist (S.sample x hc) M)
        (fun v => decide (T.branchProb x (pickChild x v) < θ)) ≤ 1 / (8 * (d : ℚ)))
    (x : Node) (hdx : T.depth x ≤ d) (hc : 0 < T.count x) :
    (3 / 4 : ℚ) ≤
      probEvent (jvvWalkDist T S M N pickChild d x)
        (fun ω => decide (MultClose ε (T.count x : ℚ)
          (jvvCountEst T M N pickChild d x ω))) := by
  have hd_q : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr (by omega)
  have hN_q : (0 : ℚ) < (N : ℚ) := lt_of_lt_of_le (by positivity) hN_ge
  have hN_pos : 0 < N := Nat.cast_pos.mp hN_q
  have hε'_half : ε' ≤ θ / 2 := by
    have h1 : θ * ε / (32 * (d : ℚ)) ≤ θ / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hd1_q : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd1
      nlinarith
    exact le_trans hε'_le h1
  by_cases h0 : T.depth x = 0
  · obtain ⟨w, hlw, _, hc1⟩ := T.leaf_unique_of_pos h0 hc
    have hok : ∀ ω, decide (MultClose ε (T.count x : ℚ)
        (jvvCountEst T M N pickChild d x ω)) = true := fun ω => by
      have hest : jvvCountEst T M N pickChild d x ω = (T.count x : ℚ) := by
        simp [jvvCountEst, h0, hlw, hc1]
      rw [hest]
      exact decide_eq_true (multClose_refl (le_of_lt hε0) (Nat.cast_nonneg _))
    simp_rw [hok, probEvent_true]
    norm_num
  · let D := jvvWalkDist T S M N pickChild d x
    -- Step 1: bound `Pr[!goodPath] ≤ 1 / 8`.
    have hgp_fail : probEvent D (fun ω => !goodPath T M N pickChild θ d x ω) ≤ 1 / 8 := by
      have h1 := prob_not_goodPath_le T S M N pickChild hθ (by positivity) hstep d x hdx hc
      have h2 : (T.depth x : ℚ) * (1 / (8 * (d : ℚ))) ≤ (d : ℚ) * (1 / (8 * (d : ℚ))) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdx) (by positivity)
      have h3 : (d : ℚ) * (1 / (8 * (d : ℚ))) = 1 / 8 := by field_simp [ne_of_gt hd_q]
      linarith
    -- Step 2: bound `Pr[ε / 8 ≤ |qRatio - 1|] ≤ 1 / 8` via Chebyshev.
    let badQ : WalkSpace (StepRand Witness M N) d → Bool :=
      fun ω => decide (ε / 8 ≤ |qRatio T S M N pickChild θ d x ω - 1|)
    have hq_fail : probEvent D badQ ≤ 1 / 8 := by
      have hmean := expect_qRatio_eq_one T S M hN_pos pickChild hθ hε'_half d x hdx hc
      have hsq := expect_qRatio_sq_le T S M hN_pos pickChild hθ hε'_half d x hdx hc
      have hvar_eq := variance_eq_expect_sq_sub_sq D (qRatio T S M N pickChild θ d x)
      rw [hmean] at hvar_eq
      have hsmall : (d : ℚ) * (2 / ((N : ℚ) * θ)) ≤ 1 / 2 := by
        have hN_mul : 2048 * (d : ℚ) ≤ (N : ℚ) * θ * ε ^ 2 := by
          have := (div_le_iff₀ (show (0 : ℚ) < θ * ε ^ 2 by positivity)).mp hN_ge
          linarith
        have hε2 : ε ^ 2 ≤ 1 := by nlinarith
        have hNθ : 2048 * (d : ℚ) ≤ (N : ℚ) * θ := by nlinarith [mul_pos hN_q hθ]
        rw [mul_div_assoc', div_le_iff₀ (mul_pos hN_q hθ)]
        linarith
      have hpow_le : (1 + 2 / ((N : ℚ) * θ)) ^ (T.depth x) ≤ 1 + 4 * (d : ℚ) / ((N : ℚ) * θ) := by
        have h1ge : (1 : ℚ) ≤ 1 + 2 / ((N : ℚ) * θ) :=
          le_add_of_nonneg_right (by positivity)
        have h1 : (1 + 2 / ((N : ℚ) * θ)) ^ (T.depth x) ≤ (1 + 2 / ((N : ℚ) * θ)) ^ d :=
          pow_le_pow_right₀ h1ge hdx
        have h2 := one_add_pow_le (by positivity) d hsmall
        have h3 : 1 + 2 * (d : ℚ) * (2 / ((N : ℚ) * θ)) = 1 + 4 * (d : ℚ) / ((N : ℚ) * θ) := by
          ring
        linarith
      have hvar_le : variance D (qRatio T S M N pickChild θ d x) ≤
          4 * (d : ℚ) / ((N : ℚ) * θ) := by linarith
      have hcheb := chebyshev_ineq_div D (qRatio T S M N pickChild θ d x)
        (show (0 : ℚ) < ε / 8 by positivity)
      rw [hmean] at hcheb
      have hfinal : (4 * (d : ℚ) / ((N : ℚ) * θ)) / (ε / 8) ^ 2 ≤ 1 / 8 := by
        have hrew : (4 * (d : ℚ) / ((N : ℚ) * θ)) / (ε / 8) ^ 2 =
            256 * (d : ℚ) / ((N : ℚ) * θ * ε ^ 2) := by
          field_simp [ne_of_gt hN_q, ne_of_gt hθ, ne_of_gt hε0]; ring
        rw [hrew, div_le_iff₀ (by positivity)]
        have hN_mul : 2048 * (d : ℚ) ≤ (N : ℚ) * θ * ε ^ 2 := by
          have := (div_le_iff₀ (show (0 : ℚ) < θ * ε ^ 2 by positivity)).mp hN_ge
          linarith
        linarith
      exact le_trans hcheb (le_trans (div_le_div_of_nonneg_right hvar_le (by positivity)) hfinal)
    -- Step 3: when `goodPath` holds and `|qRatio - 1| < ε / 8`, `jvvCountEst` is `MultClose ε`.
    have hbad_sub :
        probEvent D (fun ω => !decide (MultClose ε (T.count x : ℚ)
          (jvvCountEst T M N pickChild d x ω))) ≤
        probEvent D (fun ω => (!goodPath T M N pickChild θ d x ω) || badQ ω) := by
      refine probEvent_mono D fun ω hfail => ?_
      by_cases hgp : goodPath T M N pickChild θ d x ω = true
      · by_cases hbq : badQ ω = true
        · simp [hbq]
        · exfalso
          have hq_lt : |qRatio T S M N pickChild θ d x ω - 1| < ε / 8 :=
            lt_of_not_ge (of_decide_eq_false (Bool.eq_false_iff.mpr hbq))
          obtain ⟨hfact, hbl, hbu⟩ :=
            goodPath_rel_factor T S M N pickChild hθ hε'0 hε'_half d x ω hdx hc hgp
          set β := ε' / θ
          have hβ0 : 0 ≤ β := div_nonneg hε'0 (le_of_lt hθ)
          have hdβ : (d : ℚ) * β ≤ ε / 32 := by
            have h1 : β ≤ ε / (32 * (d : ℚ)) := (div_le_iff₀ hθ).mpr (by
              have : ε / (32 * (d : ℚ)) * θ = θ * ε / (32 * (d : ℚ)) := by ring
              linarith)
            calc
              (d : ℚ) * β ≤ (d : ℚ) * (ε / (32 * (d : ℚ))) :=
                mul_le_mul_of_nonneg_left h1 (le_of_lt hd_q)
              _ = ε / 32 := by field_simp [ne_of_gt hd_q]
          have hβ1 : β ≤ 1 := by
            have hd1_q : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd1
            nlinarith
          have hb_low : 1 - ε / 16 ≤ biasProd T S M N pickChild θ d x ω := by
            have h1 := one_sub_pow_ge hβ1 (T.depth x)
            have h2 : (T.depth x : ℚ) * β ≤ (d : ℚ) * β :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdx) hβ0
            linarith
          have hb_hi : biasProd T S M N pickChild θ d x ω ≤ 1 + ε / 16 := by
            have h1 : (1 + β) ^ (T.depth x) ≤ (1 + β) ^ d := pow_le_pow_right₀ (by linarith) hdx
            have h2 := one_add_pow_le hβ0 d (by linarith)
            linarith
          have hq_low : 1 - ε / 8 ≤ qRatio T S M N pickChild θ d x ω := by
            linarith [(abs_lt.mp hq_lt).1]
          have hq_hi : qRatio T S M N pickChild θ d x ω ≤ 1 + ε / 8 := by
            linarith [(abs_lt.mp hq_lt).2]
          have hprod_low : 1 - ε / 2 ≤ (T.count x : ℚ) * jvvFreqProd T M N pickChild d x ω := by
            rw [hfact]
            have hmul : (1 - ε / 16) * (1 - ε / 8) ≤
                biasProd T S M N pickChild θ d x ω * qRatio T S M N pickChild θ d x ω :=
              mul_le_mul hb_low hq_low (by linarith) (by linarith)
            nlinarith
          have hprod_hi : (T.count x : ℚ) * jvvFreqProd T M N pickChild d x ω ≤ 1 + ε / 2 := by
            rw [hfact]
            have hmul : biasProd T S M N pickChild θ d x ω * qRatio T S M N pickChild θ d x ω ≤
                (1 + ε / 16) * (1 + ε / 8) :=
              mul_le_mul hb_hi hq_hi (by linarith) (by linarith)
            nlinarith
          have hcx_pos : (0 : ℚ) < (T.count x : ℚ) := Nat.cast_pos.mpr hc
          have hfp_close : MultClose (ε / 2) (1 / (T.count x : ℚ))
              (jvvFreqProd T M N pickChild d x ω) := by
            constructor
            · rw [show (1 - ε / 2) * (1 / (T.count x : ℚ)) = (1 - ε / 2) / (T.count x : ℚ) by ring,
                div_le_iff₀ hcx_pos, mul_comm]
              exact hprod_low
            · rw [show (1 + ε / 2) * (1 / (T.count x : ℚ)) = (1 + ε / 2) / (T.count x : ℚ) by ring,
                le_div_iff₀ hcx_pos, mul_comm]
              exact hprod_hi
          obtain ⟨hfp_pos, hinv_close⟩ := multClose_inv (by linarith) (by linarith)
            (one_div_pos.mpr hcx_pos) hfp_close
          have hinv_simp : 1 / (1 / (T.count x : ℚ)) = (T.count x : ℚ) := one_div_one_div _
          rw [show 2 * (ε / 2) = ε by ring, hinv_simp] at hinv_close
          have hest_eq : jvvCountEst T M N pickChild d x ω =
              1 / jvvFreqProd T M N pickChild d x ω := by
            simp [jvvCountEst, h0, hfp_pos]
          rw [← hest_eq] at hinv_close
          have htrue : decide (MultClose ε (T.count x : ℚ)
              (jvvCountEst T M N pickChild d x ω)) = true := decide_eq_true hinv_close
          simp [htrue] at hfail
      · have hgf : goodPath T M N pickChild θ d x ω = false := Bool.eq_false_iff.mpr hgp
        simp [hgf]
    have hfail_le : probEvent D (fun ω => !decide (MultClose ε (T.count x : ℚ)
        (jvvCountEst T M N pickChild d x ω))) ≤ 1 / 4 := by
      calc
        probEvent D (fun ω => !decide (MultClose ε (T.count x : ℚ)
            (jvvCountEst T M N pickChild d x ω)))
            ≤ probEvent D (fun ω => (!goodPath T M N pickChild θ d x ω) || badQ ω) := hbad_sub
        _ ≤ probEvent D (fun ω => !goodPath T M N pickChild θ d x ω) + probEvent D badQ :=
              probEvent_or_le D _ _
        _ ≤ 1 / 8 + 1 / 8 := add_le_add hgp_fail hq_fail
        _ = 1 / 4 := by norm_num
    have hcompl := probEvent_compl D
      (fun ω => decide (MultClose ε (T.count x : ℚ) (jvvCountEst T M N pickChild d x ω)))
    linarith

/-- Concrete rational ceiling helper: for `0 < q`, `q.num.toNat / q.den + 1` upper-bounds `q`
(and for positive `ε = num / den`, `ε.den` upper-bounds `1 / ε`). -/
def invRatUpper (q : ℚ) : Nat :=
  q.den

/-- For every `0 < q : ℚ`, `1 / q ≤ (invRatUpper q : ℚ)`. -/
theorem one_div_le_invRatUpper {q : ℚ} (hq : 0 < q) : 1 / q ≤ (invRatUpper q : ℚ) := by
  unfold invRatUpper
  have hnum_pos : (0 : Int) < q.num := Rat.num_pos.mpr hq
  have hnum_ge : (1 : ℚ) ≤ (q.num : ℚ) := by
    have : (1 : Int) ≤ q.num := hnum_pos
    exact_mod_cast this
  have hden_pos : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.den_pos
  have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  conv_lhs => rw [hq_eq]
  rw [one_div_div, div_le_iff₀ (by linarith)]
  nlinarith

/-- Stage-B sample size `N = 10240 * b * d * (invRatUpper ε) ^ 2` for the empirical heaviest-child
estimator (`O(b * d / ε^2)` per node). -/
def heavyChildStageBSamples (b d : Nat) (ε : ℚ) : Nat :=
  10240 * b * d * (invRatUpper ε) ^ 2

/-- **JVV86 Theorem 5.1 (Direction 1 — Empirical Heaviest Child):**
Using empirical heaviest-child selection (`p_{i, j*} ≥ 1 / (5 * b)`) at every node, an
`ε'`-almost-uniform sampler (`ε' ≤ ε / (160 * b * d)`) yields a `(1 ± ε)`-multiplicative
approximate counter succeeding with probability `≥ 3 / 4` using
`d * (stageASamples b d + heavyChildStageBSamples b d ε)` sampler calls. -/
theorem jvv_fpaus_to_fpras_heavy_child [Nonempty Witness]
    (T : SelfReducibleTree Node Witness) {ε ε' : ℚ}
    (S : AlmostUniformSampler T ε') (d : Nat)
    (hd1 : 1 ≤ d) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hε'0 : 0 ≤ ε') (hε'_le : ε' ≤ ε / (160 * (T.branch : ℚ) * (d : ℚ)))
    (x : Node) (hdx : T.depth x ≤ d) (hc : 0 < T.count x) :
    let M := stageASamples T.branch d
    let N := heavyChildStageBSamples T.branch d ε
    (3 / 4 : ℚ) ≤
      probEvent (jvvWalkDist T S M N (fun y v => empiricalHeaviestChild T y M v) d x)
        (fun ω => decide (MultClose ε (T.count x : ℚ)
          (jvvCountEst T M N (fun y v => empiricalHeaviestChild T y M v) d x ω))) := by
  intro M N
  set b := T.branch
  have hb_q : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr T.branch_pos
  have hd_q : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr (by omega)
  let θ : ℚ := 1 / (5 * (b : ℚ))
  have hθ : 0 < θ := by positivity
  have hε'_θ : ε' ≤ θ * ε / (32 * (d : ℚ)) := by
    have heq : θ * ε / (32 * (d : ℚ)) = ε / (160 * (b : ℚ) * (d : ℚ)) := by
      dsimp only [θ]; field_simp [ne_of_gt hb_q, ne_of_gt hd_q]; ring
    rw [heq]; exact hε'_le
  have hε'_stageA : ε' ≤ 1 / (160 * (b : ℚ)) := by
    have hd1_q : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd1
    have h1 : ε / (160 * (b : ℚ) * (d : ℚ)) ≤ 1 / (160 * (b : ℚ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact le_trans hε'_le h1
  have hN_ge : 2048 * (d : ℚ) / (θ * ε ^ 2) ≤ (N : ℚ) := by
    have hinv : 1 / ε ≤ (invRatUpper ε : ℚ) := one_div_le_invRatUpper hε0
    have hinv_sq : 1 / ε ^ 2 ≤ ((invRatUpper ε : ℚ)) ^ 2 := by
      rw [← one_div_pow]
      exact pow_le_pow_left₀ (by positivity) hinv 2
    have hrew : 2048 * (d : ℚ) / (θ * ε ^ 2) = 10240 * (b : ℚ) * (d : ℚ) * (1 / ε ^ 2) := by
      dsimp only [θ]; field_simp [ne_of_gt hb_q, ne_of_gt hε0]; ring
    rw [hrew]
    have hcast : (N : ℚ) = 10240 * (b : ℚ) * (d : ℚ) * ((invRatUpper ε : ℚ)) ^ 2 := by
      dsimp only [N, heavyChildStageBSamples]; push_cast; ring
    rw [hcast]
    exact mul_le_mul_of_nonneg_left hinv_sq (by positivity)
  exact jvv_walk_success_ge_three_fourths T S M N d
    (fun y v => empiricalHeaviestChild T y M v) hd1 hε0 hε1 hθ hε'0 hε'_θ hN_ge
    (fun y hdy hcy => empirical_argmax_finds_heavy_child T S hdy hcy hd1 hε'_stageA)
    x hdx hc

/-- Stage-B sample size `N = 32768 * b * d ^ 2 * (invRatUpper ε) ^ 2` for the single-sample path
estimator (`O(b * d^2 / ε^2)` per node, `O(b * d^3 / ε^2)` total across `d` levels). -/
def polyPathStageBSamples (b d : Nat) (ε : ℚ) : Nat :=
  32768 * b * d ^ 2 * (invRatUpper ε) ^ 2

/-- Exact total sampler call budget `d * (1 + polyPathStageBSamples b d ε)` (`O(b * d^3 / ε^2)`). -/
def polyPathTotalCalls (b d : Nat) (ε : ℚ) : Nat :=
  d * (1 + polyPathStageBSamples b d ε)

/-- **JVV86 Theorem 5.1 (Direction 1 — Pure `O(b * d^3 / ε^2)` Sampler Calls):**
Using `singleSampleChild` (`M = 1`, `p_{i, j*} ≥ 1 / (16 * b * d)`) and
`N = polyPathStageBSamples b d ε` (`O(b * d^2 / ε^2)` per node), an `ε'`-almost-uniform sampler
with `ε' ≤ ε / (512 * b * d ^ 2)` yields a `(1 ± ε)`-approximate counter succeeding with
probability `≥ 3 / 4` using strictly `polyPathTotalCalls b d ε = O(b * d^3 / ε^2)` calls. -/
theorem jvv_fpaus_to_fpras_poly_calls [Nonempty Witness]
    (T : SelfReducibleTree Node Witness) {ε ε' : ℚ}
    (S : AlmostUniformSampler T ε') (d : Nat)
    (hd1 : 1 ≤ d) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hε'0 : 0 ≤ ε') (hε'_le : ε' ≤ ε / (512 * (T.branch : ℚ) * (d : ℚ) ^ 2))
    (x : Node) (hdx : T.depth x ≤ d) (hc : 0 < T.count x) :
    let N := polyPathStageBSamples T.branch d ε
    (3 / 4 : ℚ) ≤
      probEvent (jvvWalkDist T S 1 N (singleSampleChild T) d x)
        (fun ω => decide (MultClose ε (T.count x : ℚ)
          (jvvCountEst T 1 N (singleSampleChild T) d x ω))) := by
  intro N
  set b := T.branch
  have hb_q : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr T.branch_pos
  have hd_q : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr (by omega)
  let θ : ℚ := 1 / (16 * (b : ℚ) * (d : ℚ))
  have hθ : 0 < θ := by positivity
  have hε'_θ : ε' ≤ θ * ε / (32 * (d : ℚ)) := by
    have heq : θ * ε / (32 * (d : ℚ)) = ε / (512 * (b : ℚ) * (d : ℚ) ^ 2) := by
      dsimp only [θ]; field_simp [ne_of_gt hb_q, ne_of_gt hd_q]; ring
    rw [heq]; exact hε'_le
  have hε'_stageA : ε' ≤ 1 / (16 * (d : ℚ)) := by
    have hb1 : (1 : ℚ) ≤ (b : ℚ) := by exact_mod_cast T.branch_pos
    have hd1_q : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd1
    have h1 : ε / (512 * (b : ℚ) * (d : ℚ) ^ 2) ≤ 1 / (16 * (d : ℚ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hbd : (1 : ℚ) ≤ (b : ℚ) * (d : ℚ) := by nlinarith
      nlinarith
    exact le_trans hε'_le h1
  have hN_ge : 2048 * (d : ℚ) / (θ * ε ^ 2) ≤ (N : ℚ) := by
    have hinv : 1 / ε ≤ (invRatUpper ε : ℚ) := one_div_le_invRatUpper hε0
    have hinv_sq : 1 / ε ^ 2 ≤ ((invRatUpper ε : ℚ)) ^ 2 := by
      rw [← one_div_pow]
      exact pow_le_pow_left₀ (by positivity) hinv 2
    have hrew : 2048 * (d : ℚ) / (θ * ε ^ 2) =
        32768 * (b : ℚ) * (d : ℚ) ^ 2 * (1 / ε ^ 2) := by
      dsimp only [θ]; field_simp [ne_of_gt hb_q, ne_of_gt hd_q, ne_of_gt hε0]; ring
    rw [hrew]
    have hcast : (N : ℚ) = 32768 * (b : ℚ) * (d : ℚ) ^ 2 * ((invRatUpper ε : ℚ)) ^ 2 := by
      dsimp only [N, polyPathStageBSamples]; push_cast; ring
    rw [hcast]
    exact mul_le_mul_of_nonneg_left hinv_sq (by positivity)
  exact jvv_walk_success_ge_three_fourths T S 1 N d (singleSampleChild T)
    hd1 hε0 hε1 hθ hε'0 hε'_θ hN_ge
    (fun y hdy hcy => single_sample_finds_heavy_child T S hdy hcy hd1 hε'_stageA)
    x hdx hc

/-- Package the `3 / 4`-success single-sample JVV counting estimator as a full `ApproxCounter`
for all nodes of depth at most `d` (handling empty nodes by returning `0` deterministically
when combined with an emptiness test, or directly on trees with nonempty nodes). -/
def jvvCounterFromSampler [Nonempty Witness]
    (T : SelfReducibleTree Node Witness) {ε ε' : ℚ}
    (S : AlmostUniformSampler T ε') (d : Nat)
    (hd1 : 1 ≤ d) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hε'0 : 0 ≤ ε') (hε'_le : ε' ≤ ε / (512 * (T.branch : ℚ) * (d : ℚ) ^ 2))
    (hdepth : ∀ x, T.depth x ≤ d) (hnonempty : ∀ x, 0 < T.count x) :
    ApproxCounter T ε (1 / 4) where
  Ω _ := WalkSpace (StepRand Witness 1 (polyPathStageBSamples T.branch d ε)) d
  fintypeΩ _ := inferInstance
  dist x := jvvWalkDist T S 1 (polyPathStageBSamples T.branch d ε) (singleSampleChild T) d x
  est x ω := jvvCountEst T 1 (polyPathStageBSamples T.branch d ε) (singleSampleChild T) d x ω
  est_nonneg x ω := jvvCountEst_nonneg T 1 _ (singleSampleChild T) d x ω
  prob_good x := by
    have h := jvv_fpaus_to_fpras_poly_calls T S d hd1 hε0 hε1 hε'0 hε'_le x (hdepth x) (hnonempty x)
    linarith

end AdaptiveWalk

/-! ## Section 3: Median-of-Means Amplification (`3 / 4 → 1 - δ` in `O(log(1 / δ))` Rounds) -/

section MedianAmplification

/-- Median of `2 * m + 1` rationals `vals : Fin (2 * m + 1) → ℚ`, defined as the `m`-th entry
(0-indexed) of the sorted list `mergeSort (· ≤ ·)`. -/
def ratMedian (m : Nat) (vals : Fin (2 * m + 1) → ℚ) : ℚ :=
  let sorted := ((List.finRange (2 * m + 1)).map vals).mergeSort (fun a b => decide (a ≤ b))
  sorted.getD m 0

private theorem countP_ge_of_forall_le {α : Type} (xs : List α) (p : α → Bool) (k : Nat)
    (hk : k ≤ xs.length) (h : ∀ i : Nat, (hi : i < k) → p (xs[i]'(Nat.lt_of_lt_of_le hi hk)) = true) :
    k ≤ xs.countP p := by
  induction xs generalizing k with
  | nil =>
    simp only [List.length_nil] at hk
    have : k = 0 := by omega
    subst this; simp
  | cons a tl ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k' =>
      have hk' : k' ≤ tl.length := by simp only [List.length_cons] at hk; omega
      have h0 : p a = true := h 0 (Nat.zero_lt_succ k')
      have htl : ∀ i : Nat, (hi : i < k') →
          p (tl[i]'(Nat.lt_of_lt_of_le hi hk')) = true := fun i hi => by
        have hsucc := h (i + 1) (Nat.succ_lt_succ hi)
        simpa using hsucc
      rw [List.countP_cons, h0]
      simp only [↓reduceIte]
      have := ih k' hk' htl
      omega

private theorem countP_ge_of_forall_ge {α : Type} (xs : List α) (p : α → Bool) (m : Nat)
    (hxs : xs.length = 2 * m + 1)
    (h : ∀ i : Nat, (hi : i < xs.length) → m ≤ i → p xs[i] = true) :
    m + 1 ≤ xs.countP p := by
  have hrev_len : xs.reverse.length = 2 * m + 1 := by simp [hxs]
  have hcnt : xs.reverse.countP p = xs.countP p := List.countP_reverse
  rw [← hcnt]
  refine countP_ge_of_forall_le xs.reverse p (m + 1) (by omega) fun i hi => ?_
  have hlt : i < xs.reverse.length := by omega
  rw [List.getElem_reverse]
  exact h (xs.length - 1 - i) (by omega) (by omega)

/-- **Interval Preservation of the Median:** if `L ≤ U` and at most `m` of `2 * m + 1` values
fall outside `[L, U]`, then `L ≤ ratMedian m vals ≤ U`. -/
theorem ratMedian_in_interval {m : Nat} {vals : Fin (2 * m + 1) → ℚ} {L U : ℚ}
    (hfail : (Finset.univ.filter (fun i : Fin (2 * m + 1) =>
        !(decide (L ≤ vals i ∧ vals i ≤ U)))).card ≤ m) :
    L ≤ ratMedian m vals ∧ ratMedian m vals ≤ U := by
  let raw := (List.finRange (2 * m + 1)).map vals
  let leB : ℚ → ℚ → Bool := fun a b => decide (a ≤ b)
  let sorted := raw.mergeSort leB
  have hperm : sorted.Perm raw := List.mergeSort_perm raw leB
  have hlen : sorted.length = 2 * m + 1 := by
    rw [hperm.length_eq]
    simp [raw]
  have hsorted : sorted.Pairwise (fun a b => leB a b = true) :=
    List.pairwise_mergeSort (le := leB)
      (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b => by
        rcases le_total a b with h | h
        · rw [Bool.or_eq_true]; left; exact decide_eq_true h
        · rw [Bool.or_eq_true]; right; exact decide_eq_true h)
      raw
  have hm_lt : m < sorted.length := by omega
  have hmed_eq : ratMedian m vals = sorted[m] := by
    unfold ratMedian
    change sorted.getD m 0 = sorted[m]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_lt]
  rw [hmed_eq]
  have hcount_bad : raw.countP (fun y => !decide (L ≤ y ∧ y ≤ U)) ≤ m := by
    have hfin : (List.finRange (2 * m + 1)).countP
        (fun i => !decide (L ≤ vals i ∧ vals i ≤ U)) =
        (Finset.univ.filter (fun i : Fin (2 * m + 1) =>
          !decide (L ≤ vals i ∧ vals i ≤ U))).card := by
      have hnd : (List.finRange (2 * m + 1)).Nodup := List.nodup_finRange _
      rw [List.countP_eq_length_filter]
      have htoF : ((List.finRange (2 * m + 1)).filter
          (fun i => !decide (L ≤ vals i ∧ vals i ≤ U))).toFinset =
          Finset.univ.filter (fun i : Fin (2 * m + 1) =>
            !decide (L ≤ vals i ∧ vals i ≤ U)) := by
        ext i; simp [List.mem_finRange]
      rw [← htoF, List.toFinset_card_of_nodup (hnd.filter _)]
    rw [← hfin] at hfail
    change ((List.finRange (2 * m + 1)).map vals).countP (fun y => !decide (L ≤ y ∧ y ≤ U)) ≤ m
    rw [List.countP_map]
    exact hfail
  constructor
  · by_contra hlt
    have hlt' : sorted[m] < L := lt_of_not_ge hlt
    have hge_cnt : m + 1 ≤ sorted.countP (fun y => !decide (L ≤ y ∧ y ≤ U)) := by
      refine countP_ge_of_forall_le sorted _ (m + 1) (by omega) fun i hi => ?_
      have hle_m : sorted[i]'(Nat.lt_of_lt_of_le hi (by omega)) ≤ sorted[m] := by
        by_cases him : i = m
        · subst him; exact le_rfl
        · have hil : i < m := by omega
          exact of_decide_eq_true (List.pairwise_iff_getElem.mp hsorted i m
            (Nat.lt_of_lt_of_le hi (by omega)) hm_lt hil)
      have hnot : ¬(L ≤ sorted[i]'(Nat.lt_of_lt_of_le hi (by omega)) ∧
          sorted[i]'(Nat.lt_of_lt_of_le hi (by omega)) ≤ U) := fun h => by linarith
      simp [decide_eq_false hnot]
    rw [hperm.countP_eq] at hge_cnt
    omega
  · by_contra hgt
    have hgt' : U < sorted[m] := lt_of_not_ge hgt
    have hge_cnt : m + 1 ≤ sorted.countP (fun y => !decide (L ≤ y ∧ y ≤ U)) := by
      refine countP_ge_of_forall_ge sorted _ m hlen fun i hi him => ?_
      have hm_le : sorted[m] ≤ sorted[i] := by
        by_cases him' : m = i
        · subst him'; exact le_rfl
        · have hmi : m < i := by omega
          exact of_decide_eq_true (List.pairwise_iff_getElem.mp hsorted m i hm_lt hi hmi)
      have hnot : ¬(L ≤ sorted[i] ∧ sorted[i] ≤ U) := fun h => by linarith
      simp [decide_eq_false hnot]
    rw [hperm.countP_eq] at hge_cnt
    omega

/-- Number of half-rounds `m = 3 * (Nat.log 2 (invRatUpper δ) + 1)` sufficient to boost
failure probability `1 / 4` to `≤ δ` (`2 * m + 1 = O(log(1 / δ))` total trials). -/
def medianAmplifyHalfRounds (δ : ℚ) : Nat :=
  3 * (Nat.log 2 (invRatUpper δ) + 1)

/-- `(1 / 2) * (3 / 4) ^ (medianAmplifyHalfRounds δ) ≤ δ` for every `0 < δ : ℚ`. -/
theorem medianAmplifyHalfRounds_spec {δ : ℚ} (hδ : 0 < δ) :
    (1 / 2 : ℚ) * (3 / 4 : ℚ) ^ (medianAmplifyHalfRounds δ) ≤ δ := by
  set L := Nat.log 2 (invRatUpper δ) + 1
  have h1 : (3 / 4 : ℚ) ^ (3 * L) ≤ (1 / 2 : ℚ) ^ L := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) L
  have hlog : invRatUpper δ < 2 ^ L := Nat.lt_pow_succ_log_self (by omega) (invRatUpper δ)
  have hlog_q : (invRatUpper δ : ℚ) ≤ (2 : ℚ) ^ L := by exact_mod_cast le_of_lt hlog
  have hinv : 1 / δ ≤ (invRatUpper δ : ℚ) := one_div_le_invRatUpper hδ
  have h2 : (1 / 2 : ℚ) ^ L ≤ δ := by
    rw [one_div_pow]
    have h3 : (1 : ℚ) / (2 : ℚ) ^ L ≤ 1 / (1 / δ) :=
      one_div_le_one_div_of_le (by positivity) (le_trans hinv hlog_q)
    rwa [one_div_one_div] at h3
  have hhalf : (1 / 2 : ℚ) * (3 / 4 : ℚ) ^ (3 * L) ≤ (3 / 4 : ℚ) ^ (3 * L) := by
    have : (0 : ℚ) ≤ (3 / 4 : ℚ) ^ (3 * L) := by positivity
    linarith
  exact le_trans hhalf (le_trans h1 h2)

/-- `ratMedian` of nonnegative values is nonnegative. -/
theorem ratMedian_nonneg {m : Nat} {vals : Fin (2 * m + 1) → ℚ}
    (hnn : ∀ i, 0 ≤ vals i) : 0 ≤ ratMedian m vals := by
  let raw := (List.finRange (2 * m + 1)).map vals
  let leB : ℚ → ℚ → Bool := fun a b => decide (a ≤ b)
  let sorted := raw.mergeSort leB
  have hperm : sorted.Perm raw := List.mergeSort_perm raw leB
  have hlen : sorted.length = 2 * m + 1 := by rw [hperm.length_eq]; simp [raw]
  have hm_lt : m < sorted.length := by omega
  have hmem : sorted[m] ∈ raw := hperm.subset (List.getElem_mem hm_lt)
  rw [List.mem_map] at hmem
  obtain ⟨i, _, hi⟩ := hmem
  have hmed_eq : ratMedian m vals = sorted[m] := by
    unfold ratMedian
    change sorted.getD m 0 = sorted[m]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_lt]
  rw [hmed_eq, ← hi]
  exact hnn i

/-- **Median-of-Means Amplification (`median_of_means_amplification`):**
Taking the median of `2 * m + 1` independent runs of any `(ε, 1 / 4)`-approximate counter boosts
the failure probability from `1 / 4` to at most `(1 / 2) * (3 / 4) ^ m`. -/
theorem median_of_means_amplification {Node Witness : Type} [Fintype Witness] [DecidableEq Witness]
    {T : SelfReducibleTree Node Witness} {ε : ℚ}
    (C : ApproxCounter T ε (1 / 4)) (m : Nat) (x : Node) :
    1 - (1 / 2 : ℚ) * (3 / 4 : ℚ) ^ m ≤
      @probEvent (Fin (2 * m + 1) → C.Ω x)
        (@Pi.instFintype (Fin (2 * m + 1)) (fun _ => C.Ω x) _ _ (fun _ => C.fintypeΩ x))
        (@iidDist (C.Ω x) (C.fintypeΩ x) (C.dist x) (2 * m + 1))
        (fun v => decide (MultClose ε (T.count x : ℚ)
          (ratMedian m (fun i => C.est x (v i))))) := by
  let _ : Fintype (C.Ω x) := C.fintypeΩ x
  let bad : C.Ω x → Bool := fun ω => !decide (MultClose ε (T.count x : ℚ) (C.est x ω))
  have hbad_le : probEvent (C.dist x) bad ≤ 1 / 4 := C.prob_bad_le x
  have htail := iid_bernoulli_majority_tail (C.dist x) bad m hbad_le
  have hsub :
      probEvent (iidDist (C.dist x) (2 * m + 1))
        (fun v => !decide (MultClose ε (T.count x : ℚ) (ratMedian m (fun i => C.est x (v i))))) ≤
      probEvent (iidDist (C.dist x) (2 * m + 1))
        (fun v => decide (m + 1 ≤ hitCount bad (2 * m + 1) v)) := by
    refine probEvent_mono (iidDist (C.dist x) (2 * m + 1)) fun v hv => ?_
    by_contra hnot
    have hle : hitCount bad (2 * m + 1) v ≤ m := by
      have := of_decide_eq_false (Bool.eq_false_iff.mpr hnot)
      omega
    have hmed := ratMedian_in_interval (m := m) (vals := fun i => C.est x (v i))
      (L := (1 - ε) * (T.count x : ℚ)) (U := (1 + ε) * (T.count x : ℚ)) hle
    have hok : decide (MultClose ε (T.count x : ℚ)
        (ratMedian m (fun i => C.est x (v i)))) = true := decide_eq_true hmed
    simp [hok] at hv
  have hcompl := probEvent_compl (iidDist (C.dist x) (2 * m + 1))
    (fun v => decide (MultClose ε (T.count x : ℚ) (ratMedian m (fun i => C.est x (v i)))))
  linarith

/-- Boosted `(ε, δ)`-`ApproxCounter` constructed from any `(ε, 1 / 4)`-`ApproxCounter` via
`2 * medianAmplifyHalfRounds δ + 1 = O(log(1 / δ))` independent median-of-means rounds. -/
def amplifyApproxCounter {Node Witness : Type} [Fintype Witness] [DecidableEq Witness]
    {T : SelfReducibleTree Node Witness} {ε δ : ℚ}
    (C : ApproxCounter T ε (1 / 4)) (hδ : 0 < δ) :
    ApproxCounter T ε δ where
  Ω x := Fin (2 * medianAmplifyHalfRounds δ + 1) → C.Ω x
  fintypeΩ x :=
    @Pi.instFintype (Fin (2 * medianAmplifyHalfRounds δ + 1)) (fun _ => C.Ω x) _ _
      (fun _ => C.fintypeΩ x)
  dist x := @iidDist (C.Ω x) (C.fintypeΩ x) (C.dist x) (2 * medianAmplifyHalfRounds δ + 1)
  est x v := ratMedian (medianAmplifyHalfRounds δ) (fun i => C.est x (v i))
  est_nonneg x v := ratMedian_nonneg fun i => C.est_nonneg x (v i)
  prob_good x := by
    have h1 := median_of_means_amplification C (medianAmplifyHalfRounds δ) x
    have h2 := medianAmplifyHalfRounds_spec hδ
    linarith

/-- **Headline Direction 1 (`jvv86_fpaus_to_fpras`):**
From an `ε'`-almost-uniform sampler `S` (`ε' ≤ ε / (512 * b * d ^ 2)`), constructs an explicit
`(ε, δ)`-approximate counter `ApproxCounter T ε δ` using at most
`(2 * medianAmplifyHalfRounds δ + 1) * polyPathTotalCalls b d ε = O(b * d^3 / ε^2 * log(1 / δ))`
sampler calls per instance. -/
def jvv86_fpaus_to_fpras {Node Witness : Type} [Fintype Witness] [DecidableEq Witness]
    [Nonempty Witness] (T : SelfReducibleTree Node Witness) {ε ε' δ : ℚ}
    (S : AlmostUniformSampler T ε') (d : Nat)
    (hd1 : 1 ≤ d) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hε'0 : 0 ≤ ε') (hε'_le : ε' ≤ ε / (512 * (T.branch : ℚ) * (d : ℚ) ^ 2))
    (hdepth : ∀ x, T.depth x ≤ d) (hnonempty : ∀ x, 0 < T.count x) :
    ApproxCounter T ε δ :=
  amplifyApproxCounter
    (jvvCounterFromSampler T S d hd1 hε0 hε1 hε'0 hε'_le hdepth hnonempty) hδ

end MedianAmplification

end PNP.JVV86ApproxCountFromSamplerCore
