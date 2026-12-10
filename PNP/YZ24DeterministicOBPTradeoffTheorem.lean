/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.YZ24NOERandomizedOBPCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis
import PNP.Incompleteness

/-!
# `(n, p)-NOE` Deterministic `OBP` Lower Bound (`Lemma 7`) & `Theorem 2` Separation (Yu–Zhan, ITCS 2024)

This module completes the formalization of **Section 2** and **Section 3** (`Definition 1`,
`Theorem 2`, and `Lemmas 5–7`) of Huacheng Yu and Wei Zhan, *Randomized vs. Deterministic
Separation in Time-Space Tradeoffs of Multi-Output Functions*, ITCS 2024
(`https://doi.org/10.4230/LIPIcs.ITCS.2024.99`, `https://arxiv.org/abs/2306.15817`,
`https://eccc.weizmann.ac.il/report/2023/096/`).

Main contents:

1. **Minimum Time Lower Bound (`detOBP_time_gt_n_sub_p`):**
   - Proves that every deterministic `ObliviousMultiOutBP` computing `noeSet n p` for `2 ≤ p ≤ n / 2`
     (`p ∣ n`) must satisfy `n - p < T` (hence `n / 2 < T`, `n < 2 * T`, `3 ≤ T`, and
     `2 ≤ Nat.clog 2 T`). If `T ≤ n - p`, `≥ p` coordinates remain unqueried and altering all of
     them from symbol `0` to symbol `1` produces two valid `mod p` inputs indistinguishable to the
     branching program yet having distinct `noeSet n p` outputs.

2. **Repaired Stage-Adaptive Partition & Stage Counting (`Lemma 7`):**
   - Divides `T` into `l = (T + s_stage - 1) / s_stage` contiguous stages of length `s_stage = n / 2`,
     allocates `r = (n - s_stage) / (l * p)` disjoint size-`p` parts outside each stage's query
     set `Q_k` (so `l * r * p + s_stage ≤ n` holds unconditionally without divisibility slack), and
     completes the remaining `n - l * r * p` coordinates into `n / p` size-`p` parts.
   - Using stage counting + pigeonhole + free-parts counting via `Fintype.piFinset` and
     `rat_bernoulli`, proves `lemma7_det_obp_lower_bound`:
     `n ^ 3 ≤ 64 * p * T ^ 2 * (S + Nat.clog 2 T + 2)`.

3. **Randomized vs. Deterministic `Theorem 2` Polynomial Separation:**
   - Combines `noe_randomized_upper_bound_square` (from `PNP.YZ24NOERandomizedOBPCore`) with
     `lemma7_det_obp_lower_bound` at `n = p ^ 2` (`p ≥ 97` prime): `1`-way randomized oblivious
     branching programs achieve `S ≤ 8 * Nat.clog 2 n`, `T ≤ 13 * n * (Nat.clog 2 n + 1)`, and
     error `≤ 2 / n`, whereas every deterministic oblivious branching program requires
     `n ^ 3 ≤ 64 * p * T ^ 2 * (S + Nat.clog 2 T + 2)`.

4. **Complexity-Barrier & Bounded-Arithmetic Synthesis (with Explicit Scope Boundary):**
   - Connects `Theorem 2` and `Lemma 7` cleanly to the repository's formal barriers (Baker–Gill–
     Solovay relativization, Aaronson–Wigderson algebrization, Razborov–Rudich natural proofs, and
     `V⁰` / `VTC⁰` / `VNC¹` bounded-arithmetic witnessing separations) in a Peano-free unified
     theorem plus an isolated `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
     incompleteness capstone.
   - **Scope Boundary:** **Section 4.1** (`Proposition 9`, `Theorems 11, 13` via GUV expanders) and
     **Section 4.2** (`Theorems 16, 19` reductions from `ElementDistinctness`/`ListDisjointness`) of
     Yu–Zhan are explicitly scoped out of this two-module formalization.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.YZ24DeterministicOBPTradeoffTheorem

open scoped BigOperators
open PNP.YZ24NOERandomizedOBPCore
open PNP.NisanZuckermanExtractorCore

/-! ## Section 1: Minimum Time Lower Bound `T > n - p` & Stage Parameters -/

section MinimumTimeAndStageParameters

/-- Left set difference `(A \ B)` is disjoint from `B`. -/
theorem disjoint_sdiff_left {α : Type} [DecidableEq α] (A B : Finset α) :
    Disjoint (A \ B) B :=
  Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp hx).2

/-- `B` is disjoint from right set difference `(A \ B)`. -/
theorem disjoint_sdiff_right {α : Type} [DecidableEq α] (A B : Finset α) :
    Disjoint B (A \ B) :=
  (disjoint_sdiff_left A B).symm

/-- Elementary inductive construction of a subset `A ⊆ U` of exact cardinality `k ≤ U.card`. -/
theorem exists_finset_subset_card {α : Type} [DecidableEq α]
    (k : Nat) (U : Finset α) (hk : k ≤ U.card) :
    ∃ A : Finset α, A ⊆ U ∧ A.card = k := by
  induction U using Finset.induction_on generalizing k with
  | empty =>
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero (by simpa using hk)
      subst hk0
      exact ⟨∅, Finset.Subset.refl _, rfl⟩
  | insert x s hx ih =>
      have hcard : (insert x s).card = s.card + 1 := Finset.card_insert_of_notMem hx
      rw [hcard] at hk
      by_cases hks : k ≤ s.card
      · obtain ⟨A, hsub, hc⟩ := ih k hks
        exact ⟨A, Finset.Subset.trans hsub (Finset.subset_insert x s), hc⟩
      · have hkeq : k = s.card + 1 := by omega
        subst hkeq
        exact ⟨insert x s, Finset.Subset.refl _, hcard⟩

/-- Any deterministic `ObliviousMultiOutBP` computing `noeSet n p` for `2 ≤ p ≤ n / 2` (`p ∣ n`)
must query more than `n - p` coordinates (`n - p < T`). -/
theorem detOBP_time_gt_n_sub_p {n p T S : Nat} (hp : 2 ≤ p) (hpn : p ≤ n / 2) (hdiv : p ∣ n)
    (bp : ObliviousMultiOutBP n (Fin n) (Fin n) T S)
    (hcorrect : ∀ X : Fin n → Fin n, bp.eval X = noeSet n p X) :
    n - p < T := by
  have hn4 : 4 ≤ n := by omega
  have hnpos : 0 < n := by omega
  by_contra hle
  have hT : T ≤ n - p := Nat.le_of_not_lt hle
  let Q : Finset (Fin n) := Finset.univ.image bp.queryIdx
  have hQ_le : Q.card ≤ n - p := by
    calc
      Q.card ≤ (Finset.univ : Finset (Fin T)).card := Finset.card_image_le
      _ = T := Fintype.card_fin T
      _ ≤ n - p := hT
  have hunion : (Finset.univ \ Q) ∪ Q = Finset.univ :=
    Finset.sdiff_union_of_subset (Finset.subset_univ Q)
  have hsum_card : (Finset.univ \ Q).card + Q.card = n := by
    have hdisj : Disjoint (Finset.univ \ Q) Q := disjoint_sdiff_left _ _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hcomp_ge : p ≤ (Finset.univ \ Q).card := by omega
  obtain ⟨A, hA_sub, hA_card⟩ := exists_finset_subset_card p (Finset.univ \ Q) hcomp_ge
  let c0 : Fin n := ⟨0, hnpos⟩
  let c1 : Fin n := ⟨1, by omega⟩
  have hc_ne : c1 ≠ c0 := by
    intro h
    have := congrArg Fin.val h
    simp [c0, c1] at this
  let X1 : Fin n → Fin n := fun _ => c0
  let X2 : Fin n → Fin n := fun i => if i ∈ A then c1 else c0
  have hagree : ∀ t : Fin T, X1 (bp.queryIdx t) = X2 (bp.queryIdx t) := by
    intro t
    have hq_mem : bp.queryIdx t ∈ Q := Finset.mem_image_of_mem _ (Finset.mem_univ t)
    have hnotA : bp.queryIdx t ∉ A := fun hA =>
      (Finset.mem_sdiff.mp (hA_sub hA)).2 hq_mem
    simp [X1, X2, hnotA]
  have heval_eq : bp.eval X1 = bp.eval X2 := eval_congr_on_queries bp X1 X2 hagree
  have hfreq1_c0 : freq X1 c0 = n := by
    simp [freq, X1]
  have hfreq1_other : ∀ c : Fin n, c ≠ c0 → freq X1 c = 0 := by
    intro c hc
    have : (Finset.univ.filter fun i : Fin n => X1 i = c) = ∅ := by
      ext i
      simp [X1, hc.symm]
    simp [freq, this]
  have hmult1 : allFreqMultipleOf p X1 := by
    intro c
    by_cases hc : c = c0
    · subst hc; rw [hfreq1_c0]; exact hdiv
    · rw [hfreq1_other c hc]; exact dvd_zero p
  have hfreq2_c1 : freq X2 c1 = p := by
    have hfilt : (Finset.univ.filter fun i : Fin n => X2 i = c1) = A := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, X2]
      by_cases hi : i ∈ A
      · simp [hi]
      · simp [hi, hc_ne.symm]
    rw [freq, hfilt, hA_card]
  have hfreq2_c0 : freq X2 c0 = n - p := by
    have hfilt : (Finset.univ.filter fun i : Fin n => X2 i = c0) = Finset.univ \ A := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, X2]
      by_cases hi : i ∈ A
      · simp [hi, hc_ne]
      · simp [hi]
    rw [freq, hfilt]
    have hunionA : (Finset.univ \ A) ∪ A = Finset.univ :=
      Finset.sdiff_union_of_subset (Finset.subset_univ A)
    have hsumA : (Finset.univ \ A).card + A.card = n := by
      rw [← Finset.card_union_of_disjoint (disjoint_sdiff_left _ _), hunionA,
        Finset.card_univ, Fintype.card_fin]
    omega
  have hfreq2_other : ∀ c : Fin n, c ≠ c0 → c ≠ c1 → freq X2 c = 0 := by
    intro c hc0 hc1
    have hfilt : (Finset.univ.filter fun i : Fin n => X2 i = c) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, X2]
      split_ifs
      · exact hc1.symm
      · exact hc0.symm
    rw [freq, hfilt, Finset.card_empty]
  have hmult2 : allFreqMultipleOf p X2 := by
    intro c
    by_cases hc0 : c = c0
    · subst hc0; rw [hfreq2_c0]; exact Nat.dvd_sub hdiv dvd_rfl
    · by_cases hc1 : c = c1
      · subst hc1; rw [hfreq2_c1]
      · rw [hfreq2_other c hc0 hc1]; exact dvd_zero p
  have hmem1 : c1 ∈ noeSet n p X1 := by
    rw [mem_noeSet_iff_of_mult hmult1]
    exact hfreq1_other c1 hc_ne
  have hmem2 : c1 ∈ noeSet n p X2 := by
    rw [← hcorrect X2, ← heval_eq, hcorrect X1]
    exact hmem1
  rw [mem_noeSet_iff_of_mult hmult2, hfreq2_c1] at hmem2
  omega

/-- Basic arithmetic consequences of `2 ≤ p ≤ n / 2` and `n - p < T`. -/
theorem detOBP_time_facts {n p T : Nat} (hp : 2 ≤ p) (hpn : p ≤ n / 2) (hT : n - p < T) :
    4 ≤ n ∧ n / 2 < T ∧ n < 2 * T ∧ 3 ≤ T ∧ 2 ≤ Nat.clog 2 T := by
  have hn4 : 4 ≤ n := by omega
  have hhalf : n / 2 < T := by omega
  have h2T : n < 2 * T := by omega
  have hT3 : 3 ≤ T := by omega
  have hclog2 : 2 ≤ Nat.clog 2 T := by
    by_contra hlt
    have hle1 : Nat.clog 2 T ≤ 1 := Nat.le_of_not_lt hlt
    have hpow := Nat.le_pow_clog (by decide : 1 < 2) T
    have h2 : T ≤ 2 ^ 1 := le_trans hpow (Nat.pow_le_pow_right (by decide) hle1)
    omega
  exact ⟨hn4, hhalf, h2T, hT3, hclog2⟩

/-- Stage query budget `s_stage = n / 2`. -/
def stageLen (n : Nat) : Nat := n / 2

/-- Number of contiguous stages `l = ⌈T / (n / 2)⌉` covering `T` layers. -/
def numStages (n T : Nat) : Nat := (T + stageLen n - 1) / stageLen n

/-- Number of free size-`p` parts guaranteed per stage: `r = ⌊(n - n / 2) / (l * p)⌋`. -/
def freePartsPerStage (n p T : Nat) : Nat :=
  (n - stageLen n) / (numStages n T * p)

/-- Per-stage distinct-output threshold `m = ⌈(n - n / p) / l⌉`. -/
def stageOutThreshold (n p T : Nat) : Nat :=
  (n - n / p + numStages n T - 1) / numStages n T

/-- `stageLen n ≥ 2` whenever `4 ≤ n`. -/
theorem stageLen_ge_two {n : Nat} (hn4 : 4 ≤ n) : 2 ≤ stageLen n := by
  unfold stageLen; omega

/-- `2 ≤ numStages n T` whenever `4 ≤ n` and `n / 2 < T`. -/
theorem numStages_ge_two {n T : Nat} (hn4 : 4 ≤ n) (hhalf : n / 2 < T) :
    2 ≤ numStages n T := by
  unfold numStages stageLen
  have hs_pos : 0 < n / 2 := by omega
  refine (Nat.le_div_iff_mul_le hs_pos).mpr ?_
  omega

/-- Total stage horizon covers `T`: `T ≤ numStages n T * stageLen n`. -/
theorem time_le_numStages_mul_stageLen {n T : Nat} (hn4 : 4 ≤ n) :
    T ≤ numStages n T * stageLen n := by
  unfold numStages stageLen
  have hs_pos : 0 < n / 2 := by omega
  have hdiv := Nat.div_add_mod (T + n / 2 - 1) (n / 2)
  have hmod := Nat.mod_lt (T + n / 2 - 1) hs_pos
  rw [Nat.mul_comm] at hdiv
  omega

/-- Strict lower bound `(numStages n T - 1) * stageLen n < T` whenever `1 ≤ T`. -/
theorem numStages_pred_mul_stageLen_lt {n T : Nat} (hn4 : 4 ≤ n) (hT : 1 ≤ T) :
    (numStages n T - 1) * stageLen n < T := by
  unfold numStages stageLen
  have hs_pos : 0 < n / 2 := by omega
  have hdiv_le : (T + n / 2 - 1) / (n / 2) * (n / 2) ≤ T + n / 2 - 1 := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_le (T + n / 2 - 1) (n / 2)
  by_cases hq0 : (T + n / 2 - 1) / (n / 2) = 0
  · rw [hq0, Nat.zero_sub, Nat.zero_mul]; exact hT
  · have hpos : 1 ≤ (T + n / 2 - 1) / (n / 2) := Nat.pos_of_ne_zero hq0
    have hmul : ((T + n / 2 - 1) / (n / 2) - 1) * (n / 2) + n / 2 =
        (T + n / 2 - 1) / (n / 2) * (n / 2) := by
      have h1 : (T + n / 2 - 1) / (n / 2) - 1 + 1 = (T + n / 2 - 1) / (n / 2) :=
        Nat.sub_add_cancel hpos
      nth_rw 2 [← h1]
      rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Key feasibility bound: `numStages * freePartsPerStage * p + stageLen ≤ n`. -/
theorem freeParts_mul_numStages_mul_p_add_stageLen_le (n p T : Nat) :
    numStages n T * freePartsPerStage n p T * p + stageLen n ≤ n := by
  unfold freePartsPerStage
  by_cases hlp : numStages n T * p = 0
  · rw [show numStages n T * ((n - stageLen n) / (numStages n T * p)) * p =
        ((n - stageLen n) / (numStages n T * p)) * (numStages n T * p) by ring, hlp]
    simp only [Nat.div_zero, Nat.mul_zero, Nat.zero_add]
    exact Nat.div_le_self n 2
  · have hlp_pos : 0 < numStages n T * p := Nat.pos_of_ne_zero hlp
    have hmul : numStages n T * ((n - stageLen n) / (numStages n T * p)) * p =
        (numStages n T * p) * ((n - stageLen n) / (numStages n T * p)) := by ring
    have hdiv_le : numStages n T * ((n - stageLen n) / (numStages n T * p)) * p ≤ n - stageLen n := by
      rw [hmul]
      exact Nat.mul_div_le (n - stageLen n) (numStages n T * p)
    have hs_le : stageLen n ≤ n := by unfold stageLen; exact Nat.div_le_self n 2
    omega

/-- Upper bound `numStages * freePartsPerStage ≤ n / p`. -/
theorem numStages_mul_freeParts_le_div {n p : Nat} (hp : 0 < p) (T : Nat) :
    numStages n T * freePartsPerStage n p T ≤ n / p := by
  refine (Nat.le_div_iff_mul_le hp).mpr ?_
  have hfeas := freeParts_mul_numStages_mul_p_add_stageLen_le n p T
  omega

/-- Strict stage-threshold bound: `numStages * (stageOutThreshold - 1) < n - n / p`. -/
theorem numStages_mul_pred_threshold_lt {n p T : Nat} (hn4 : 4 ≤ n) (hp : 2 ≤ p)
    (_hpn : p ≤ n / 2) (hhalf : n / 2 < T) :
    numStages n T * (stageOutThreshold n p T - 1) < n - n / p := by
  have hl2 : 2 ≤ numStages n T := numStages_ge_two hn4 hhalf
  have hl_pos : 0 < numStages n T := by omega
  have hnp_le : n / p ≤ n / 2 := Nat.div_le_div_left hp (by decide : 0 < 2)
  have hrem_pos : 1 ≤ n - n / p := by omega
  unfold stageOutThreshold
  have hm_pos : 1 ≤ (n - n / p + numStages n T - 1) / numStages n T := by
    refine (Nat.le_div_iff_mul_le hl_pos).mpr ?_
    omega
  have hdiv_le : ((n - n / p + numStages n T - 1) / numStages n T) * numStages n T ≤
      n - n / p + numStages n T - 1 := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_le _ _
  have hsplit : numStages n T * ((n - n / p + numStages n T - 1) / numStages n T - 1) +
      numStages n T = numStages n T * ((n - n / p + numStages n T - 1) / numStages n T) := by
    have h1 : (n - n / p + numStages n T - 1) / numStages n T - 1 + 1 =
        (n - n / p + numStages n T - 1) / numStages n T := Nat.sub_add_cancel hm_pos
    nth_rw 2 [← h1]
    rw [Nat.mul_add, Nat.mul_one]
  rw [Nat.mul_comm] at hdiv_le
  omega

/-- `2 * numStages n T * stageOutThreshold n p T ≥ n` under `2 ≤ p ≤ n / 2`. -/
theorem two_mul_numStages_mul_threshold_ge_n {n p T : Nat} (hn4 : 4 ≤ n) (hp : 2 ≤ p)
    (hpn : p ≤ n / 2) (hhalf : n / 2 < T) :
    n ≤ 2 * numStages n T * stageOutThreshold n p T := by
  have hl_pos : 0 < numStages n T := by have := numStages_ge_two hn4 hhalf; omega
  have hnp_le : n / p ≤ n / 2 := Nat.div_le_div_left hp (by decide : 0 < 2)
  have hm_ge : n - n / p ≤ numStages n T * stageOutThreshold n p T := by
    unfold stageOutThreshold
    have hdiv := Nat.div_add_mod (n - n / p + numStages n T - 1) (numStages n T)
    have hmod := Nat.mod_lt (n - n / p + numStages n T - 1) hl_pos
    omega
  have hn_half : n ≤ 2 * (n - n / 2) := by omega
  have hsum : n - n / 2 ≤ numStages n T * stageOutThreshold n p T := by omega
  calc
    n ≤ 2 * (n - n / 2) := hn_half
    _ ≤ 2 * (numStages n T * stageOutThreshold n p T) := Nat.mul_le_mul_left 2 hsum
    _ = 2 * numStages n T * stageOutThreshold n p T := by ring

/-- Strict half-size threshold bound `2 * stageOutThreshold n p T < n`. -/
theorem two_mul_threshold_lt_n {n p T : Nat} (hn4 : 4 ≤ n) (hp : 2 ≤ p)
    (hpn : p ≤ n / 2) (hhalf : n / 2 < T) :
    2 * stageOutThreshold n p T < n := by
  have hlt := numStages_mul_pred_threshold_lt hn4 hp hpn hhalf
  have hl2 : 2 ≤ numStages n T := numStages_ge_two hn4 hhalf
  have hnp_ge2 : 2 ≤ n / p := by
    have hp_le_half : 2 * p ≤ n := by omega
    exact (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr hp_le_half
  have hm_pred : numStages n T * (stageOutThreshold n p T - 1) ≤ n - 3 := by omega
  by_cases hl2_eq : numStages n T = 2
  · rw [hl2_eq] at hm_pred
    omega
  · have hl3 : 3 ≤ numStages n T := by omega
    by_contra hbad
    have hn_le : n ≤ 2 * stageOutThreshold n p T := Nat.le_of_not_lt hbad
    have hstep1 : 3 * (n - 2) ≤ 3 * (2 * (stageOutThreshold n p T - 1)) := by omega
    have hstep2 : 3 * (2 * (stageOutThreshold n p T - 1)) ≤
        2 * (numStages n T * (stageOutThreshold n p T - 1)) := by
      calc
        3 * (2 * (stageOutThreshold n p T - 1)) = 2 * (3 * (stageOutThreshold n p T - 1)) := by ring
        _ ≤ 2 * (numStages n T * (stageOutThreshold n p T - 1)) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hl3)
    omega

/-- `1 ≤ stageOutThreshold n p T` whenever `4 ≤ n`, `2 ≤ p ≤ n / 2`, `n / 2 < T`. -/
theorem stageOutThreshold_pos {n p T : Nat} (hn4 : 4 ≤ n) (hp : 2 ≤ p)
    (hpn : p ≤ n / 2) (hhalf : n / 2 < T) :
    1 ≤ stageOutThreshold n p T := by
  have h := two_mul_numStages_mul_threshold_ge_n hn4 hp hpn hhalf
  by_contra hzero
  have hm0 : stageOutThreshold n p T = 0 := Nat.eq_zero_of_not_pos hzero
  rw [hm0, Nat.mul_zero] at h
  omega

/-- Universal stage-length bound: `numStages n T * n < 4 * T`. -/
theorem numStages_mul_n_lt_four_mul_time {n T : Nat} (hn4 : 4 ≤ n) (hhalf : n / 2 < T) :
    numStages n T * n < 4 * T := by
  have hs2 : 2 ≤ stageLen n := stageLen_ge_two hn4
  have hl2 : 2 ≤ numStages n T := numStages_ge_two hn4 hhalf
  have hpred : (numStages n T - 1) * stageLen n + 1 ≤ T :=
    numStages_pred_mul_stageLen_lt hn4 (by omega)
  have hn_le : n ≤ 2 * stageLen n + 1 := by unfold stageLen; omega
  have h1 : numStages n T * n ≤ numStages n T * (2 * stageLen n + 1) :=
    Nat.mul_le_mul_left _ hn_le
  have h2 : numStages n T * (2 * stageLen n + 1) <
      4 * ((numStages n T - 1) * stageLen n + 1) := by
    have hsplit : numStages n T * stageLen n =
        (numStages n T - 1) * stageLen n + stageLen n := by
      have hl1 : 1 ≤ numStages n T := by omega
      have hsub : numStages n T - 1 + 1 = numStages n T := Nat.sub_add_cancel hl1
      nth_rw 1 [← hsub]
      rw [Nat.add_mul, Nat.one_mul]
    by_cases hl2_eq : numStages n T = 2
    · rw [hl2_eq] at hsplit ⊢
      omega
    · have hl3 : 3 ≤ numStages n T := by omega
      nlinarith
  omega

/-- Sharper bound whenever `1 ≤ freePartsPerStage n p T`: `numStages n T * n ≤ 3 * T`. -/
theorem numStages_mul_n_le_three_mul_time_of_freeParts_pos {n p T : Nat}
    (hn4 : 4 ≤ n) (hhalf : n / 2 < T) (hT_gt : n - p < T)
    (hr_pos : 1 ≤ freePartsPerStage n p T) :
    numStages n T * n ≤ 3 * T := by
  have hs2 : 2 ≤ stageLen n := stageLen_ge_two hn4
  have hl2 : 2 ≤ numStages n T := numStages_ge_two hn4 hhalf
  by_cases hl2_eq : numStages n T = 2
  · have hfeas := freeParts_mul_numStages_mul_p_add_stageLen_le n p T
    have hp_le : 2 * p ≤ n - stageLen n := by
      have h1 : 1 * (2 * p) ≤ freePartsPerStage n p T * (2 * p) :=
        Nat.mul_le_mul_right (2 * p) hr_pos
      have h2 : freePartsPerStage n p T * (2 * p) =
          numStages n T * freePartsPerStage n p T * p := by rw [hl2_eq]; ring
      omega
    have h4p : 4 * p ≤ n + 1 := by
      have hs_eq : 2 * stageLen n ≥ n - 1 := by unfold stageLen; omega
      omega
    have hT4 : 4 * n - 4 * p + 4 ≤ 4 * T := by omega
    rw [hl2_eq]
    omega
  · have hl3 : 3 ≤ numStages n T := by omega
    have hpred : (numStages n T - 1) * stageLen n + 1 ≤ T :=
      numStages_pred_mul_stageLen_lt hn4 (by omega)
    have hn_le : n ≤ 2 * stageLen n + 1 := by unfold stageLen; omega
    have hsplit : numStages n T * stageLen n =
        (numStages n T - 1) * stageLen n + stageLen n := by
      have hsub : numStages n T - 1 + 1 = numStages n T := Nat.sub_add_cancel (by omega)
      nth_rw 1 [← hsub]
      rw [Nat.add_mul, Nat.one_mul]
    have h3T : numStages n T * (2 * stageLen n + 1) ≤
        3 * ((numStages n T - 1) * stageLen n + 1) := by
      nlinarith
    exact le_trans (Nat.mul_le_mul_left _ hn_le) (le_trans h3T (Nat.mul_le_mul_left 3 hpred))

end MinimumTimeAndStageParameters

/-! ## Section 2: Stage-Adaptive `p`-Part Partition Construction (`Lemma 7`, `[E-YZ-3]`) -/

section StageAdaptivePartition

/-- Set of coordinates in `Fin n` queried by `bp` during `[k * s_stage, k * s_stage + s_stage)`. -/
def stageQuerySet {n T S : Nat} (hn : 0 < n)
    (bp : ObliviousMultiOutBP n (Fin n) (Fin n) T S)
    (s_stage k : Nat) : Finset (Fin n) :=
  ((Finset.univ : Finset (Fin s_stage)).filter fun j => k * s_stage + j.1 < T).image
    fun j => if h : k * s_stage + j.1 < T then bp.queryIdx ⟨k * s_stage + j.1, h⟩ else ⟨0, hn⟩

/-- Every step `t` in stage `k` queries an index belonging to `stageQuerySet hn bp s_stage k`. -/
theorem queryIdx_mem_stageQuerySet {n T S : Nat} (hn : 0 < n)
    (bp : ObliviousMultiOutBP n (Fin n) (Fin n) T S)
    (s_stage k t : Nat) (ht : t < T) (hlo : k * s_stage ≤ t) (hhi : t < k * s_stage + s_stage) :
    bp.queryIdx ⟨t, ht⟩ ∈ stageQuerySet hn bp s_stage k := by
  unfold stageQuerySet
  refine Finset.mem_image.mpr ⟨⟨t - k * s_stage, by omega⟩, ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · have hadd : k * s_stage + (t - k * s_stage) = t := by omega
    have hlt : k * s_stage + (t - k * s_stage) < T := by omega
    simp only [hlt, ↓reduceDIte]
    congr 1
    exact Fin.ext hadd

/-- `stageQuerySet` has cardinality at most `s_stage`. -/
theorem card_stageQuerySet_le {n T S : Nat} (hn : 0 < n)
    (bp : ObliviousMultiOutBP n (Fin n) (Fin n) T S)
    (s_stage k : Nat) :
    (stageQuerySet hn bp s_stage k).card ≤ s_stage := by
  unfold stageQuerySet
  exact le_trans Finset.card_image_le
    (le_trans (Finset.card_filter_le _ _) (by simp))

/-- Partition `k * p` elements inside `U : Finset (Fin n)` into `k` disjoint size-`p` parts. -/
theorem partitionRemainder {n : Nat} (p k : Nat) (U : Finset (Fin n)) (hcard : k * p ≤ U.card) :
    ∃ P : Fin k → Finset (Fin n),
      (∀ j, P j ⊆ U) ∧
      (∀ j, (P j).card = p) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂)) := by
  induction k generalizing U with
  | zero =>
      exact ⟨Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | succ k' ih =>
      have hp_le : p ≤ U.card := by
        have hstep : k' * p + p ≤ U.card := by
          simpa [Nat.add_mul, Nat.one_mul] using hcard
        omega
      obtain ⟨A, hA_sub, hA_card⟩ := exists_finset_subset_card p U hp_le
      have hrest_card : k' * p ≤ (U \ A).card := by
        have hunion : (U \ A) ∪ A = U := Finset.sdiff_union_of_subset hA_sub
        have hsum : (U \ A).card + A.card = U.card := by
          rw [← Finset.card_union_of_disjoint (disjoint_sdiff_left _ _), hunion]
        have hstep : k' * p + p ≤ U.card := by
          simpa [Nat.add_mul, Nat.one_mul] using hcard
        omega
      obtain ⟨P', hP'_sub, hP'_card, hP'_disj⟩ := ih (U \ A) hrest_card
      refine ⟨Fin.cases A P', ?_, ?_, ?_⟩
      · intro j
        refine Fin.cases hA_sub (fun j' => Finset.Subset.trans (hP'_sub j') Finset.sdiff_subset) j
      · intro j
        refine Fin.cases hA_card hP'_card j
      · intro j₁ j₂ hne
        cases j₁ using Fin.cases with
        | zero =>
            cases j₂ using Fin.cases with
            | zero => exact False.elim (hne rfl)
            | succ j₂' =>
                exact Finset.disjoint_of_subset_right (hP'_sub j₂')
                  (disjoint_sdiff_right _ _)
        | succ j₁' =>
            cases j₂ using Fin.cases with
            | zero =>
                exact Finset.disjoint_of_subset_left (hP'_sub j₁')
                  (disjoint_sdiff_left _ _)
            | succ j₂' =>
                exact hP'_disj j₁' j₂' (fun heq => hne (congrArg Fin.succ heq))

/-- Inductive prefix construction across stages `0 .. t - 1` (`t ≤ l`), building `t * r` pairwise
disjoint size-`p` parts such that stage `k < t` has `r` dedicated free parts disjoint from `Q k`. -/
theorem stageAdaptivePrefix {n p l r s_stage : Nat} (Q : Fin l → Finset (Fin n))
    (hQ : ∀ k : Fin l, (Q k).card ≤ s_stage) (hfeas : l * r * p + s_stage ≤ n) :
    ∀ t : Nat, t ≤ l →
      ∃ P : Fin (t * r) → Finset (Fin n),
        (∀ j, (P j).card = p) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂)) ∧
        (∀ (k : Fin l) (hk : k.1 < t),
          ∀ q : Fin r, Disjoint (P ⟨k.1 * r + q.1, by
            calc
              k.1 * r + q.1 < k.1 * r + r := Nat.add_lt_add_left q.isLt _
              _ = (k.1 + 1) * r := by rw [Nat.succ_mul]
              _ ≤ t * r := Nat.mul_le_mul_right r hk⟩) (Q k)) := by
  intro t ht
  induction t with
  | zero =>
      refine ⟨fun j => Fin.elim0 (Fin.cast (Nat.zero_mul r) j),
        fun j => Fin.elim0 (Fin.cast (Nat.zero_mul r) j),
        fun j => Fin.elim0 (Fin.cast (Nat.zero_mul r) j), ?_⟩
      intro k hk; omega
  | succ t' ih =>
      obtain ⟨P', hP'_card, hP'_disj, hP'_free⟩ := ih (Nat.le_of_lt ht)
      let k₀ : Fin l := ⟨t', ht⟩
      let already : Finset (Fin n) := Finset.univ.biUnion P'
      have halready_card : already.card ≤ t' * r * p := by
        calc
          already.card ≤ ∑ j : Fin (t' * r), (P' j).card := Finset.card_biUnion_le
          _ = ∑ _j : Fin (t' * r), p := Finset.sum_congr rfl fun j _ => hP'_card j
          _ = (t' * r) * p := by simp [Finset.sum_const, nsmul_eq_mul]
      let forb : Finset (Fin n) := already ∪ Q k₀
      have hforb_card : forb.card ≤ t' * r * p + s_stage := by
        calc
          forb.card ≤ already.card + (Q k₀).card := Finset.card_union_le already (Q k₀)
          _ ≤ t' * r * p + s_stage := Nat.add_le_add halready_card (hQ k₀)
      have hunion_comp : (Finset.univ \ forb) ∪ forb = Finset.univ :=
        Finset.sdiff_union_of_subset (Finset.subset_univ forb)
      have hsum_comp : (Finset.univ \ forb).card + forb.card = n := by
        rw [← Finset.card_union_of_disjoint (disjoint_sdiff_left _ _), hunion_comp,
          Finset.card_univ, Fintype.card_fin]
      have hstep_le : (t' + 1) * r * p + s_stage ≤ l * r * p + s_stage := by
        have hmul : (t' + 1) * r * p ≤ l * r * p :=
          Nat.mul_le_mul_right p (Nat.mul_le_mul_right r ht)
        exact Nat.add_le_add_right hmul s_stage
      have hcomp_ge : r * p ≤ (Finset.univ \ forb).card := by
        have hstep : t' * r * p + r * p + s_stage ≤ n := by
          calc
            t' * r * p + r * p + s_stage = (t' + 1) * r * p + s_stage := by ring
            _ ≤ l * r * p + s_stage := hstep_le
            _ ≤ n := hfeas
        omega
      obtain ⟨Pnew, hPnew_sub, hPnew_card, hPnew_disj⟩ :=
        partitionRemainder p r (Finset.univ \ forb) hcomp_ge
      let P : Fin ((t' + 1) * r) → Finset (Fin n) := fun j =>
        if hj : j.1 < t' * r then P' ⟨j.1, hj⟩
        else Pnew ⟨j.1 - t' * r, by
          have hj_lt : j.1 < t' * r + r := by
            simpa [Nat.add_mul, Nat.one_mul] using j.isLt
          omega⟩
      refine ⟨P, ?_, ?_, ?_⟩
      · intro j
        dsimp only [P]
        split_ifs with hj
        · exact hP'_card ⟨j.1, hj⟩
        · exact hPnew_card _
      · intro j₁ j₂ hne
        have hnew_disj_already : ∀ q : Fin r, ∀ j' : Fin (t' * r), Disjoint (Pnew q) (P' j') := by
          intro q j'
          have hsub_forb : P' j' ⊆ forb :=
            Finset.Subset.trans (Finset.subset_biUnion_of_mem P' (Finset.mem_univ j'))
              Finset.subset_union_left
          have hsub_comp : Pnew q ⊆ Finset.univ \ forb := hPnew_sub q
          exact Finset.disjoint_of_subset_right hsub_forb
            (Finset.disjoint_of_subset_left hsub_comp (disjoint_sdiff_left _ _))
        dsimp only [P]
        by_cases h1 : j₁.1 < t' * r <;> by_cases h2 : j₂.1 < t' * r
        · simp only [h1, h2, ↓reduceDIte]
          exact hP'_disj _ _ fun heq => hne (Fin.ext (congrArg (fun z : Fin (t' * r) => z.1) heq))
        · simp only [h1, h2, ↓reduceDIte]
          exact (hnew_disj_already _ ⟨j₁.1, h1⟩).symm
        · simp only [h1, h2, ↓reduceDIte]
          exact hnew_disj_already _ ⟨j₂.1, h2⟩
        · simp only [h1, h2, ↓reduceDIte]
          exact hPnew_disj _ _ fun heq => by
            apply hne; apply Fin.ext
            have := congrArg (fun z : Fin r => z.1) heq
            dsimp only at this
            omega
      · intro k hk_lt q
        by_cases hkt : k.1 < t'
        · have hj_lt : k.1 * r + q.1 < t' * r := by
            calc
              k.1 * r + q.1 < k.1 * r + r := Nat.add_lt_add_left q.isLt _
              _ = (k.1 + 1) * r := by rw [Nat.succ_mul]
              _ ≤ t' * r := Nat.mul_le_mul_right r hkt
          dsimp only [P]
          simp only [hj_lt, ↓reduceDIte]
          exact hP'_free k hkt q
        · have hk_eq : k.1 = t' := by omega
          have hnot_lt : ¬ (k.1 * r + q.1 < t' * r) := by rw [hk_eq]; omega
          dsimp only [P]
          simp only [hnot_lt, ↓reduceDIte]
          have hsub_comp : Pnew ⟨k.1 * r + q.1 - t' * r, by
              rw [hk_eq, Nat.add_sub_cancel_left]; exact q.isLt⟩ ⊆ Finset.univ \ forb := hPnew_sub _
          have hk_eq_fin : k = k₀ := Fin.ext hk_eq
          have hQ_sub : Q k ⊆ forb := by
            rw [hk_eq_fin]
            exact Finset.subset_union_right
          exact Finset.disjoint_of_subset_right hQ_sub
            (Finset.disjoint_of_subset_left hsub_comp (disjoint_sdiff_left _ _))

/-- Full `n / p`-part stage-adaptive partition of `Fin n`: all parts have cardinality `p`, are
pairwise disjoint, cover `Finset.univ`, and for every stage `k : Fin l` provide `r` distinct
part indices `free : Fin r → Fin (n / p)` disjoint from `Q k`. -/
theorem stageAdaptivePartition {n p l r s_stage : Nat} (hp : 0 < p) (hdiv : p ∣ n)
    (Q : Fin l → Finset (Fin n)) (hQ : ∀ k : Fin l, (Q k).card ≤ s_stage)
    (hfeas : l * r * p + s_stage ≤ n) :
    ∃ P : Fin (n / p) → Finset (Fin n),
      (∀ j, (P j).card = p) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂)) ∧
      (Finset.univ.biUnion P = Finset.univ) ∧
      (∀ k : Fin l, ∃ free : Fin r → Fin (n / p),
        Function.Injective free ∧ ∀ q : Fin r, Disjoint (P (free q)) (Q k)) := by
  obtain ⟨Pst, hPst_card, hPst_disj, hPst_free⟩ :=
    stageAdaptivePrefix Q hQ hfeas l (le_refl l)
  let used : Finset (Fin n) := Finset.univ.biUnion Pst
  have hused_card : used.card = (l * r) * p := by
    rw [Finset.card_biUnion (fun a _ b _ hab => hPst_disj a b hab)]
    simp [hPst_card, nsmul_eq_mul]
  have hlr_le_div : l * r ≤ n / p := by
    refine (Nat.le_div_iff_mul_le hp).mpr ?_
    omega
  have hn_eq_mul : (n / p) * p = n := Nat.div_mul_cancel hdiv
  have hunion_comp : (Finset.univ \ used) ∪ used = Finset.univ :=
    Finset.sdiff_union_of_subset (Finset.subset_univ used)
  have hsum_comp : (Finset.univ \ used).card + used.card = n := by
    rw [← Finset.card_union_of_disjoint (disjoint_sdiff_left _ _), hunion_comp,
      Finset.card_univ, Fintype.card_fin]
  have hrem_card : (n / p - l * r) * p ≤ (Finset.univ \ used).card := by
    rw [hused_card] at hsum_comp
    rw [Nat.sub_mul, hn_eq_mul]
    omega
  obtain ⟨Prem, hPrem_sub, hPrem_card, hPrem_disj⟩ :=
    partitionRemainder p (n / p - l * r) (Finset.univ \ used) hrem_card
  let P : Fin (n / p) → Finset (Fin n) := fun j =>
    if hj : j.1 < l * r then Pst ⟨j.1, hj⟩
    else Prem ⟨j.1 - l * r, by omega⟩
  have hP_card : ∀ j, (P j).card = p := by
    intro j; dsimp only [P]; split_ifs
    · exact hPst_card _
    · exact hPrem_card _
  have hP_disj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂) := by
    intro j₁ j₂ hne
    have hrem_disj_st : ∀ idx : Fin (n / p - l * r), ∀ j' : Fin (l * r),
        Disjoint (Prem idx) (Pst j') := by
      intro idx j'
      have hsub_u : Pst j' ⊆ used := Finset.subset_biUnion_of_mem Pst (Finset.mem_univ j')
      exact Finset.disjoint_of_subset_right hsub_u
        (Finset.disjoint_of_subset_left (hPrem_sub idx) (disjoint_sdiff_left _ _))
    dsimp only [P]
    by_cases h1 : j₁.1 < l * r <;> by_cases h2 : j₂.1 < l * r
    · simp only [h1, h2, ↓reduceDIte]
      exact hPst_disj _ _ fun heq => hne (Fin.ext (congrArg (fun z : Fin (l * r) => z.1) heq))
    · simp only [h1, h2, ↓reduceDIte]
      exact (hrem_disj_st _ ⟨j₁.1, h1⟩).symm
    · simp only [h1, h2, ↓reduceDIte]
      exact hrem_disj_st _ ⟨j₂.1, h2⟩
    · simp only [h1, h2, ↓reduceDIte]
      exact hPrem_disj _ _ fun heq => by
        apply hne; apply Fin.ext
        have := congrArg Fin.val heq
        dsimp only at this
        omega
  have hcov : Finset.univ.biUnion P = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_biUnion (fun a _ b _ hab => hP_disj a b hab)]
    simp [hP_card, nsmul_eq_mul, hn_eq_mul]
  refine ⟨P, hP_card, hP_disj, hcov, ?_⟩
  intro k
  let free : Fin r → Fin (n / p) := fun q =>
    ⟨k.1 * r + q.1, by
      have hk_mul : (k.1 + 1) * r ≤ l * r := Nat.mul_le_mul_right r k.isLt
      have hlt : k.1 * r + q.1 < l * r := by
        calc
          k.1 * r + q.1 < k.1 * r + r := Nat.add_lt_add_left q.isLt _
          _ = (k.1 + 1) * r := by rw [Nat.succ_mul]
          _ ≤ l * r := hk_mul
      exact lt_of_lt_of_le hlt hlr_le_div⟩
  refine ⟨free, ?_, ?_⟩
  · intro q₁ q₂ heq
    apply Fin.ext
    have := congrArg Fin.val heq
    dsimp only [free] at this
    omega
  · intro q
    have hlt : (free q).1 < l * r := by
      have hk_mul : (k.1 + 1) * r ≤ l * r := Nat.mul_le_mul_right r k.isLt
      change k.1 * r + q.1 < l * r
      calc
        k.1 * r + q.1 < k.1 * r + r := Nat.add_lt_add_left q.isLt _
        _ = (k.1 + 1) * r := by rw [Nat.succ_mul]
        _ ≤ l * r := hk_mul
    dsimp only [P]
    simp only [hlt, ↓reduceDIte]
    exact hPst_free k k.isLt q

end StageAdaptivePartition

/-! ## Section 3: Adversarial `p`-Part Distribution & Stage Counting (`Lemma 7`) -/

section AdversarialInputAndStageCounting

/-- Index `j : Fin K` of the unique partition part containing `i : Fin n`. -/
noncomputable def partOf {n K : Nat} (P : Fin K → Finset (Fin n))
    (hcov : Finset.univ.biUnion P = Finset.univ) (i : Fin n) : Fin K :=
  Classical.choose (Finset.mem_biUnion.mp (by rw [hcov]; exact Finset.mem_univ i))

/-- `i ∈ P (partOf P hcov i)` holds by choice. -/
theorem mem_partOf {n K : Nat} (P : Fin K → Finset (Fin n))
    (hcov : Finset.univ.biUnion P = Finset.univ) (i : Fin n) :
    i ∈ P (partOf P hcov i) :=
  (Classical.choose_spec (Finset.mem_biUnion.mp (by rw [hcov]; exact Finset.mem_univ i))).2

/-- Uniqueness: if `i ∈ P j` and `P` is pairwise disjoint, then `partOf P hcov i = j`. -/
theorem partOf_eq_of_mem {n K : Nat} (P : Fin K → Finset (Fin n))
    (hcov : Finset.univ.biUnion P = Finset.univ)
    (hdisj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂))
    {i : Fin n} {j : Fin K} (hi : i ∈ P j) :
    partOf P hcov i = j := by
  by_contra hne
  exact Finset.disjoint_left.mp (hdisj _ _ hne) (mem_partOf P hcov i) hi

/-- Construct an input `X : Fin n → Fin n` assigning color `c j` constantly on each part `P j`. -/
noncomputable def buildInput {n K : Nat} (P : Fin K → Finset (Fin n))
    (hcov : Finset.univ.biUnion P = Finset.univ)
    (c : Fin K → Fin n) (i : Fin n) : Fin n :=
  c (partOf P hcov i)

/-- Every input `buildInput P hcov c` satisfies the `mod p` multiplicity promise `allFreqMultipleOf p`. -/
theorem buildInput_allFreqMultipleOf {n p K : Nat} (P : Fin K → Finset (Fin n))
    (hcard : ∀ j, (P j).card = p)
    (hdisj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂))
    (hcov : Finset.univ.biUnion P = Finset.univ)
    (c : Fin K → Fin n) :
    allFreqMultipleOf p (buildInput P hcov c) := by
  intro a
  let J : Finset (Fin K) := Finset.univ.filter fun j : Fin K => c j = a
  have hfilt : (Finset.univ.filter fun i : Fin n => buildInput P hcov c i = a) = J.biUnion P := by
    ext i
    rw [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨_, heq⟩
      exact ⟨partOf P hcov i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩, mem_partOf P hcov i⟩
    · rintro ⟨j, hj, hi⟩
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [buildInput]
      rw [partOf_eq_of_mem P hcov hdisj hi]
      exact (Finset.mem_filter.mp hj).2
  rw [freq, hfilt, Finset.card_biUnion (fun j₁ _ j₂ _ hne => hdisj j₁ j₂ hne)]
  simp only [hcard, Finset.sum_const, nsmul_eq_mul]
  exact dvd_mul_left p J.card

/-- Every non-occurring element `a ∈ noeSet n p (buildInput P hcov c)` differs from all `c j`. -/
theorem buildInput_mem_not_eq {n p K : Nat} (hp : 0 < p) (P : Fin K → Finset (Fin n))
    (hcard : ∀ j, (P j).card = p)
    (hdisj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂))
    (hcov : Finset.univ.biUnion P = Finset.univ)
    (c : Fin K → Fin n) {a : Fin n} (ha : a ∈ noeSet n p (buildInput P hcov c)) (j : Fin K) :
    c j ≠ a := by
  have hmult := buildInput_allFreqMultipleOf P hcard hdisj hcov c
  rw [mem_noeSet_iff_of_mult hmult] at ha
  intro heq
  have hne : (P j).Nonempty := Finset.card_pos.mp (by rw [hcard j]; exact hp)
  obtain ⟨i, hi⟩ := hne
  have hmem : i ∈ Finset.univ.filter fun i' : Fin n => buildInput P hcov c i' = a := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [buildInput]
    rw [partOf_eq_of_mem P hcov hdisj hi, heq]
  have hpos : 0 < freq (buildInput P hcov c) a := Finset.card_pos.mpr ⟨i, hmem⟩
  omega

/-- Event that stage `k` emits at least `m` distinct elements on `buildInput P hcov c`. -/
noncomputable def stageGoodPred {n K T S l : Nat}
    (bp : ObliviousMultiOutBP n (Fin n) (Fin n) T S)
    (P : Fin K → Finset (Fin n)) (hcov : Finset.univ.biUnion P = Finset.univ)
    (s_stage m : Nat) (k : Fin l) (c : Fin K → Fin n) : Bool :=
  decide (m ≤ (stageOutLen bp (buildInput P hcov c) (k.1 * s_stage)
    (stateAt bp (buildInput P hcov c) (k.1 * s_stage)) s_stage).card)

/-- Pigeonhole across the `l` stages: there exists a stage `k₀ : Fin l` emitting `≥ m` distinct
elements with uniform probability at least `1 / l`. -/
theorem stage_counting_pigeonhole {n p T S l s_stage m : Nat}
    [Nonempty (Fin n)] (hp : 2 ≤ p)
    (bp : ObliviousMultiOutBP n (Fin n) (Fin n) T S)
    (hcorrect : ∀ X : Fin n → Fin n, bp.eval X = noeSet n p X)
    (P : Fin (n / p) → Finset (Fin n))
    (hcard : ∀ j, (P j).card = p)
    (hdisj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂))
    (hcov : Finset.univ.biUnion P = Finset.univ)
    (hl_pos : 0 < l) (hT_cov : T ≤ l * s_stage)
    (hm_lt : l * (m - 1) < n - n / p) :
    ∃ k₀ : Fin l,
      (1 : ℚ) / (l : ℚ) ≤
        probEvent (unifDist (Fin (n / p) → Fin n)) (stageGoodPred bp P hcov s_stage m k₀) := by
  have hgood_ex : ∀ c : Fin (n / p) → Fin n,
      ∃ k : Fin l, stageGoodPred bp P hcov s_stage m k c = true := by
    intro c
    by_contra hall
    have hlt_m : ∀ k : Fin l,
        (stageOutLen bp (buildInput P hcov c) (k.1 * s_stage)
          (stateAt bp (buildInput P hcov c) (k.1 * s_stage)) s_stage).card ≤ m - 1 := by
      intro k
      by_cases hmk : m ≤ (stageOutLen bp (buildInput P hcov c) (k.1 * s_stage)
          (stateAt bp (buildInput P hcov c) (k.1 * s_stage)) s_stage).card
      · exact False.elim (hall ⟨k, by simp [stageGoodPred, hmk]⟩)
      · have hlt : (stageOutLen bp (buildInput P hcov c) (k.1 * s_stage)
            (stateAt bp (buildInput P hcov c) (k.1 * s_stage)) s_stage).card < m :=
          Nat.lt_of_not_ge hmk
        omega
    have hcard_noe : n - n / p ≤ (bp.eval (buildInput P hcov c)).card := by
      rw [hcorrect]
      exact card_noeSet_ge_of_mult (by omega : 0 < p) _
        (buildInput_allFreqMultipleOf P hcard hdisj hcov c)
    have hdecomp := eval_eq_biUnion_stages bp (buildInput P hcov c) l s_stage hT_cov
    have hbi_le : (bp.eval (buildInput P hcov c)).card ≤
        ∑ k : Fin l, (stageOutLen bp (buildInput P hcov c) (k.1 * s_stage)
          (stateAt bp (buildInput P hcov c) (k.1 * s_stage)) s_stage).card := by
      rw [hdecomp]
      exact Finset.card_biUnion_le
    have hsum_le : (∑ k : Fin l, (stageOutLen bp (buildInput P hcov c) (k.1 * s_stage)
        (stateAt bp (buildInput P hcov c) (k.1 * s_stage)) s_stage).card) ≤ l * (m - 1) := by
      calc
        _ ≤ ∑ _k : Fin l, (m - 1) := Finset.sum_le_sum fun k _ => hlt_m k
        _ = l * (m - 1) := by simp [Finset.sum_const, nsmul_eq_mul]
    omega
  have h1_le_sum : (1 : ℚ) ≤
      ∑ k : Fin l, probEvent (unifDist (Fin (n / p) → Fin n))
        (stageGoodPred bp P hcov s_stage m k) := by
    let E : Fin l → (Fin (n / p) → Fin n) → Bool := stageGoodPred bp P hcov s_stage m
    have hsum := probEvent_exists_le_sum (unifDist (Fin (n / p) → Fin n))
      (Finset.univ : Finset (Fin l)) E
    refine le_trans (le_of_eq ?_) hsum
    rw [← probEvent_const_true (unifDist (Fin (n / p) → Fin n))]
    congr 1
    funext c
    obtain ⟨k, hk⟩ := hgood_ex c
    exact (@decide_eq_true _ Finset.decidableExistsAndFinsetCoe
      (⟨k, Finset.mem_univ k, hk⟩ :
        ∃ i ∈ (Finset.univ : Finset (Fin l)), E i c = true)).symm
  by_contra hlt_all
  push Not at hlt_all
  have hl_q_pos : (0 : ℚ) < (l : ℚ) := by exact_mod_cast hl_pos
  have hsum_lt : (∑ k : Fin l, probEvent (unifDist (Fin (n / p) → Fin n))
      (stageGoodPred bp P hcov s_stage m k)) < (1 : ℚ) := by
    calc
      _ < ∑ _k : Fin l, (1 : ℚ) / (l : ℚ) := by
            refine Finset.sum_lt_sum (fun k _ => le_of_lt (hlt_all k)) ?_
            exact ⟨⟨0, hl_pos⟩, Finset.mem_univ _, hlt_all ⟨0, hl_pos⟩⟩
      _ = (l : ℚ) * ((1 : ℚ) / (l : ℚ)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = 1 := mul_one_div_cancel (ne_of_gt hl_q_pos)
  linarith

/-- Stage-`k₀` free-parts upper bound: if `r` distinct parts `P (free q)` are disjoint from
`stageQuerySet hn bp s_stage k₀`, then
`probEvent (unifDist _) (stageGoodPred ... k₀) ≤ 2 ^ S * ((n - m) / n) ^ r`. -/
theorem stage_freeParts_upper_bound {n p T S s_stage r m l : Nat}
    [Nonempty (Fin n)] (hn : 0 < n) (hp : 0 < p)
    (bp : ObliviousMultiOutBP n (Fin n) (Fin n) T S)
    (hcorrect : ∀ X : Fin n → Fin n, bp.eval X = noeSet n p X)
    (P : Fin (n / p) → Finset (Fin n))
    (hcard : ∀ j, (P j).card = p)
    (hdisj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂))
    (hcov : Finset.univ.biUnion P = Finset.univ)
    (k₀ : Fin l) (free : Fin r → Fin (n / p)) (hfree_inj : Function.Injective free)
    (hfree_disj : ∀ q : Fin r, Disjoint (P (free q)) (stageQuerySet hn bp s_stage k₀.1)) :
    probEvent (unifDist (Fin (n / p) → Fin n)) (stageGoodPred bp P hcov s_stage m k₀) ≤
      (2 ^ S : ℚ) * (((n - m : Nat) : ℚ) / (n : ℚ)) ^ r := by
  let K := n / p
  let freeSet : Finset (Fin K) := Finset.univ.image free
  let freeEquiv : Fin r ≃ {j : Fin K // j ∈ freeSet} :=
    { toFun := fun q => ⟨free q, Finset.mem_image_of_mem free (Finset.mem_univ q)⟩
      invFun := fun ⟨j, hj⟩ => Classical.choose (Finset.mem_image.mp hj)
      left_inv := fun q => by
        apply hfree_inj
        exact (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image_of_mem free (Finset.mem_univ q)))).2
      right_inv := fun ⟨j, hj⟩ => by
        apply Subtype.ext
        exact (Classical.choose_spec (Finset.mem_image.mp hj)).2 }
  let kFun : Fin K → ({j : Fin K // j ∉ freeSet} ⊕ Fin r) := fun j =>
    if hj : j ∈ freeSet then Sum.inr (freeEquiv.symm ⟨j, hj⟩) else Sum.inl ⟨j, hj⟩
  let tupleEquiv : (Fin K → Fin n) ≃ (({j : Fin K // j ∉ freeSet} → Fin n) × (Fin r → Fin n)) :=
    { toFun := fun c => (fun a => c a.1, fun q => c (free q))
      invFun := fun gf j => match kFun j with | Sum.inl a => gf.1 a | Sum.inr q => gf.2 q
      left_inv := fun c => by
        funext j
        dsimp only [kFun]
        by_cases hj : j ∈ freeSet
        · simp only [hj, ↓reduceDIte]
          exact congrArg c (congrArg Subtype.val (freeEquiv.apply_symm_apply ⟨j, hj⟩))
        · simp only [hj, ↓reduceDIte]
      right_inv := fun ⟨g, f⟩ => Prod.ext
        (funext fun a => by
          dsimp only [kFun]
          simp only [a.2, ↓reduceDIte])
        (funext fun x => by
          have hj : free x ∈ freeSet := Finset.mem_image_of_mem free (Finset.mem_univ x)
          dsimp only [kFun]
          simp only [hj, ↓reduceDIte]
          exact congrArg f (freeEquiv.symm_apply_apply x)) }
  let f0 : Fin r → Fin n := fun _ => ⟨0, hn⟩
  let outOf : ({j : Fin K // j ∉ freeSet} → Fin n) → Fin (2 ^ S) → Finset (Fin n) :=
    fun g u => stageOutLen bp (buildInput P hcov (tupleEquiv.symm (g, f0)))
      (k₀.1 * s_stage) u s_stage
  have hout_eq : ∀ (g : {j : Fin K // j ∉ freeSet} → Fin n) (f : Fin r → Fin n) (u : Fin (2 ^ S)),
      stageOutLen bp (buildInput P hcov (tupleEquiv.symm (g, f))) (k₀.1 * s_stage) u s_stage =
        outOf g u := by
    intro g f u
    refine (stageState_and_out_congr bp _ _ (k₀.1 * s_stage) s_stage u fun t ht hlo hhi => ?_).2
    have hq_mem : bp.queryIdx ⟨t, ht⟩ ∈ stageQuerySet hn bp s_stage k₀.1 :=
      queryIdx_mem_stageQuerySet hn bp s_stage k₀.1 t ht hlo hhi
    have hpart_not_free : partOf P hcov (bp.queryIdx ⟨t, ht⟩) ∉ freeSet := by
      intro hmem
      obtain ⟨q, _, hq_eq⟩ := Finset.mem_image.mp hmem
      have hi_mem := mem_partOf P hcov (bp.queryIdx ⟨t, ht⟩)
      rw [← hq_eq] at hi_mem
      exact Finset.disjoint_left.mp (hfree_disj q) hi_mem hq_mem
    have hinv : ∀ (gf : ({j : Fin K // j ∉ freeSet} → Fin n) × (Fin r → Fin n)) (j : Fin K),
        tupleEquiv.symm gf j = match kFun j with | Sum.inl a => gf.1 a | Sum.inr q => gf.2 q :=
      fun _ _ => rfl
    dsimp only [buildInput]
    rw [hinv, hinv]
    simp only [kFun, hpart_not_free, ↓reduceDIte]
  have hfiber_le : ∀ g : {j : Fin K // j ∉ freeSet} → Fin n,
      (Finset.univ.filter fun f : Fin r → Fin n =>
        stageGoodPred bp P hcov s_stage m k₀ (tupleEquiv.symm (g, f)) = true).card ≤
        2 ^ S * (n - m) ^ r := by
    intro g
    let box : Fin (2 ^ S) → Finset (Fin r → Fin n) := fun u =>
      if m ≤ (outOf g u).card then Fintype.piFinset (fun _ : Fin r => (outOf g u)ᶜ) else ∅
    have hsub : (Finset.univ.filter fun f : Fin r → Fin n =>
        stageGoodPred bp P hcov s_stage m k₀ (tupleEquiv.symm (g, f)) = true) ⊆
        Finset.univ.biUnion box := by
      intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, stageGoodPred,
        decide_eq_true_eq] at hf
      let u0 : Fin (2 ^ S) := stateAt bp (buildInput P hcov (tupleEquiv.symm (g, f))) (k₀.1 * s_stage)
      refine Finset.mem_biUnion.mpr ⟨u0, Finset.mem_univ u0, ?_⟩
      have hcard_ge : m ≤ (outOf g u0).card := by
        rw [← hout_eq g f u0]
        exact hf
      dsimp only [box]
      simp only [hcard_ge, ↓reduceIte, Fintype.mem_piFinset, Finset.mem_compl]
      intro q hmem_out
      have hout_sub : outOf g u0 ⊆ bp.eval (buildInput P hcov (tupleEquiv.symm (g, f))) := by
        rw [← hout_eq g f u0]
        let Xgf := buildInput P hcov (tupleEquiv.symm (g, f))
        change stageOutLen bp Xgf (k₀.1 * s_stage) u0 s_stage ⊆ bp.eval Xgf
        unfold ObliviousMultiOutBP.eval
        by_cases hcovT : T ≤ k₀.1 * s_stage + s_stage
        · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hcovT
          have hrem0 : ∀ m' : Nat,
              stageOutLen bp Xgf T (stageStateFrom bp Xgf 0 bp.init T) m' = ∅ := by
            intro m'
            induction m' with
            | zero => rfl
            | succ d' ih =>
                rw [stageOutLen_succ, ih, Finset.empty_union]
                have hnot : ¬ (T + d' < T) := by omega
                simp [hnot]
          have h1 : stageOutLen bp Xgf 0 bp.init (k₀.1 * s_stage + s_stage) =
              stageOutLen bp Xgf 0 bp.init T ∪
                stageOutLen bp Xgf T (stageStateFrom bp Xgf 0 bp.init T) d := by
            rw [hd, stageOutLen_add, Nat.zero_add]
          have hadd := stageOutLen_add bp Xgf 0 bp.init (k₀.1 * s_stage) s_stage
          rw [Nat.zero_add] at hadd
          rw [hrem0 d, Finset.union_empty] at h1
          rw [← h1, hadd]
          exact Finset.subset_union_right
        · have hleT : k₀.1 * s_stage + s_stage ≤ T := Nat.le_of_lt (Nat.lt_of_not_ge hcovT)
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hleT
          have h1 : stageOutLen bp Xgf 0 bp.init T =
              stageOutLen bp Xgf 0 bp.init (k₀.1 * s_stage + s_stage) ∪
                stageOutLen bp Xgf (k₀.1 * s_stage + s_stage)
                  (stageStateFrom bp Xgf 0 bp.init (k₀.1 * s_stage + s_stage)) d := by
            have h_eq : stageOutLen bp Xgf 0 bp.init T =
                stageOutLen bp Xgf 0 bp.init (k₀.1 * s_stage + s_stage + d) :=
              congrArg (stageOutLen bp Xgf 0 bp.init) hd
            rw [h_eq, stageOutLen_add, Nat.zero_add]
          have hadd := stageOutLen_add bp Xgf 0 bp.init (k₀.1 * s_stage) s_stage
          rw [Nat.zero_add] at hadd
          rw [h1, hadd]
          exact Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
      have hmem_noe : f q ∈ noeSet n p (buildInput P hcov (tupleEquiv.symm (g, f))) := by
        rw [← hcorrect]; exact hout_sub hmem_out
      have hne_val := buildInput_mem_not_eq hp P hcard hdisj hcov
        (tupleEquiv.symm (g, f)) hmem_noe (free q)
      have hval_eq : tupleEquiv.symm (g, f) (free q) = f q := by
        change (tupleEquiv (tupleEquiv.symm (g, f))).2 q = f q
        rw [Equiv.apply_symm_apply]
      rw [hval_eq] at hne_val
      exact hne_val rfl
    have hbox_card : ∀ u : Fin (2 ^ S), (box u).card ≤ (n - m) ^ r := by
      intro u
      dsimp only [box]
      split_ifs with hge
      · rw [Fintype.card_piFinset]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hcomp : ((outOf g u)ᶜ : Finset (Fin n)).card ≤ n - m := by
          have hunion : (outOf g u)ᶜ ∪ outOf g u = Finset.univ :=
            Finset.sdiff_union_of_subset (Finset.subset_univ _)
          have hdisj_c : Disjoint (outOf g u)ᶜ (outOf g u) :=
            Finset.disjoint_left.mpr fun _ hx => Finset.mem_compl.mp hx
          have hsum : (outOf g u)ᶜ.card + (outOf g u).card = n := by
            rw [← Finset.card_union_of_disjoint hdisj_c, hunion,
              Finset.card_univ, Fintype.card_fin]
          omega
        exact Nat.pow_le_pow_left hcomp r
      · simp
    calc
      (Finset.univ.filter fun f : Fin r → Fin n =>
          stageGoodPred bp P hcov s_stage m k₀ (tupleEquiv.symm (g, f)) = true).card
          ≤ (Finset.univ.biUnion box).card := Finset.card_le_card hsub
      _ ≤ ∑ u : Fin (2 ^ S), (box u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u : Fin (2 ^ S), (n - m) ^ r := Finset.sum_le_sum fun u _ => hbox_card u
      _ = 2 ^ S * (n - m) ^ r := by simp [Finset.sum_const, nsmul_eq_mul]
  let G := {j : Fin K // j ∉ freeSet} → Fin n
  have hcard_prod : Fintype.card (Fin K → Fin n) = Fintype.card G * n ^ r := by
    calc
      Fintype.card (Fin K → Fin n) = Fintype.card (G × (Fin r → Fin n)) :=
            Fintype.card_congr tupleEquiv
      _ = Fintype.card G * Fintype.card (Fin r → Fin n) := Fintype.card_prod _ _
      _ = Fintype.card G * n ^ r := by simp [Fintype.card_fun, Fintype.card_fin]
  have hprob_eq : probEvent (unifDist (Fin K → Fin n)) (stageGoodPred bp P hcov s_stage m k₀) =
      (∑ c : Fin K → Fin n,
        if stageGoodPred bp P hcov s_stage m k₀ c = true then (1 : ℚ) else 0) /
        (Fintype.card (Fin K → Fin n) : ℚ) := by
    unfold probEvent
    simp_rw [unifDist_apply, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> ring
  have hsum_num :
      (∑ c : Fin K → Fin n,
        if stageGoodPred bp P hcov s_stage m k₀ c = true then (1 : ℚ) else 0) ≤
      (Fintype.card G : ℚ) * ((2 ^ S : ℚ) * ((n - m : Nat) : ℚ) ^ r) := by
    rw [← Equiv.sum_comp tupleEquiv.symm, Fintype.sum_prod_type]
    calc
      ∑ g : G, ∑ f : Fin r → Fin n,
          (if stageGoodPred bp P hcov s_stage m k₀ (tupleEquiv.symm (g, f)) = true
           then (1 : ℚ) else 0)
          = ∑ g : G, ((Finset.univ.filter fun f : Fin r → Fin n =>
              stageGoodPred bp P hcov s_stage m k₀ (tupleEquiv.symm (g, f)) = true).card : ℚ) := by
            refine Finset.sum_congr rfl fun g _ => ?_
            simp [Finset.sum_boole]
      _ ≤ ∑ _g : G, ((2 ^ S * (n - m) ^ r : Nat) : ℚ) := by
            refine Finset.sum_le_sum fun g _ => ?_
            exact_mod_cast hfiber_le g
      _ = (Fintype.card G : ℚ) * ((2 ^ S : ℚ) * ((n - m : Nat) : ℚ) ^ r) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            push_cast
            ring
  have hden_pos : (0 : ℚ) < (Fintype.card (Fin K → Fin n) : ℚ) := by
    exact_mod_cast Fintype.card_pos (α := Fin K → Fin n)
  have hG_pos : (0 : ℚ) < (Fintype.card G : ℚ) := by
    have : Nonempty G := ⟨fun _ => ⟨0, hn⟩⟩
    exact_mod_cast Fintype.card_pos (α := G)
  have hn_q_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  calc
    probEvent (unifDist (Fin K → Fin n)) (stageGoodPred bp P hcov s_stage m k₀)
        = (∑ c : Fin K → Fin n,
            if stageGoodPred bp P hcov s_stage m k₀ c = true then (1 : ℚ) else 0) /
          (Fintype.card (Fin K → Fin n) : ℚ) := hprob_eq
    _ ≤ ((Fintype.card G : ℚ) * ((2 ^ S : ℚ) * ((n - m : Nat) : ℚ) ^ r)) /
          (Fintype.card (Fin K → Fin n) : ℚ) :=
          div_le_div_of_nonneg_right hsum_num (le_of_lt hden_pos)
    _ = (2 ^ S : ℚ) * (((n - m : Nat) : ℚ) / (n : ℚ)) ^ r := by
          have hden_eq : (Fintype.card (Fin K → Fin n) : ℚ) =
              (Fintype.card G : ℚ) * (n : ℚ) ^ r := by
            exact_mod_cast hcard_prod
          rw [hden_eq, div_pow]
          field_simp [ne_of_gt hG_pos, ne_of_gt hn_q_pos]

end AdversarialInputAndStageCounting

/-! ## Section 4: `Lemma 7` Deterministic `OBP` Lower Bound & `Theorem 2` Separation -/

section Lemma7AndTheorem2

/-- **Yu–Zhan `Lemma 7` Deterministic Oblivious Lower Bound (`lemma7_det_obp_lower_bound`,
`[E-YZ-3]`):** Any deterministic `ObliviousMultiOutBP` of time `T` and space `S` that computes
`noeSet n p` for `2 ≤ p ≤ n / 2` (`p ∣ n`) satisfies
`n ^ 3 ≤ 64 * p * T ^ 2 * (S + Nat.clog 2 T + 2)`. -/
theorem lemma7_det_obp_lower_bound {n p T S : Nat}
    (hp : 2 ≤ p) (hpn : p ≤ n / 2) (hdiv : p ∣ n)
    (bp : ObliviousMultiOutBP n (Fin n) (Fin n) T S)
    (hcorrect : ∀ X : Fin n → Fin n, bp.eval X = noeSet n p X) :
    n ^ 3 ≤ 64 * p * T ^ 2 * (S + Nat.clog 2 T + 2) := by
  have hT_gt := detOBP_time_gt_n_sub_p hp hpn hdiv bp hcorrect
  obtain ⟨hn4, hhalf, h2T, hT3, hclogT⟩ := detOBP_time_facts hp hpn hT_gt
  have hnpos : 0 < n := by omega
  have hp_pos : 0 < p := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hnpos⟩⟩
  let s_stage := stageLen n
  let l := numStages n T
  let r := freePartsPerStage n p T
  let m := stageOutThreshold n p T
  have hl2 : 2 ≤ l := numStages_ge_two hn4 hhalf
  have hl_pos : 0 < l := by omega
  have hT_cov : T ≤ l * s_stage := time_le_numStages_mul_stageLen hn4
  have hln_lt_4T : l * n < 4 * T := numStages_mul_n_lt_four_mul_time hn4 hhalf
  by_cases hr0 : r = 0
  · have hlt_lp : n - s_stage < l * p := by
      by_contra hle
      have hge : 1 * (l * p) ≤ n - stageLen n := by
        simpa [Nat.one_mul, s_stage] using Nat.le_of_not_lt hle
      have hr1 : 1 ≤ r := (Nat.le_div_iff_mul_le (Nat.mul_pos hl_pos hp_pos)).mpr hge
      omega
    have hn_lt_2lp : n < 2 * (l * p) := by
      have hs_eq : n ≤ 2 * (n - s_stage) := by
        change n ≤ 2 * (n - stageLen n)
        unfold stageLen; omega
      omega
    have hn2 : n ^ 2 < 2 * p * (l * n) := by
      calc
        n ^ 2 = n * n := by ring
        _ < (2 * (l * p)) * n := Nat.mul_lt_mul_of_pos_right hn_lt_2lp hnpos
        _ = 2 * p * (l * n) := by ring
    have hn3_lt : n ^ 3 < 16 * p * T ^ 2 := by
      have hstep1 : n ^ 3 < (2 * p * (l * n)) * (2 * T) := by
        calc
          n ^ 3 = n ^ 2 * n := by ring
          _ < (2 * p * (l * n)) * n := Nat.mul_lt_mul_of_pos_right hn2 hnpos
          _ ≤ (2 * p * (l * n)) * (2 * T) := Nat.mul_le_mul_left _ (le_of_lt h2T)
      have hstep2 : (2 * p * (l * n)) * (2 * T) < (2 * p * (4 * T)) * (2 * T) :=
        Nat.mul_lt_mul_of_pos_right
          (Nat.mul_lt_mul_of_pos_left hln_lt_4T (by positivity)) (by positivity)
      calc
        n ^ 3 < (2 * p * (4 * T)) * (2 * T) := lt_trans hstep1 hstep2
        _ = 16 * p * T ^ 2 := by ring
    have h4_le : 4 ≤ S + Nat.clog 2 T + 2 := by omega
    have h64 : 16 * p * T ^ 2 ≤ 64 * p * T ^ 2 * (S + Nat.clog 2 T + 2) := by
      calc
        16 * p * T ^ 2 ≤ 64 * p * T ^ 2 * 1 := by nlinarith
        _ ≤ 64 * p * T ^ 2 * (S + Nat.clog 2 T + 2) := Nat.mul_le_mul_left _ (by omega)
    exact le_trans (le_of_lt hn3_lt) h64
  · have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hln_le_3T : l * n ≤ 3 * T :=
      numStages_mul_n_le_three_mul_time_of_freeParts_pos hn4 hhalf hT_gt hr_pos
    have hm_ge : 1 ≤ m := stageOutThreshold_pos hn4 hp hpn hhalf
    have h2m_lt : 2 * m < n := two_mul_threshold_lt_n hn4 hp hpn hhalf
    have h2lm_ge : n ≤ 2 * l * m := two_mul_numStages_mul_threshold_ge_n hn4 hp hpn hhalf
    have hfeas : l * r * p + s_stage ≤ n := freeParts_mul_numStages_mul_p_add_stageLen_le n p T
    let Q : Fin l → Finset (Fin n) := fun k => stageQuerySet hnpos bp s_stage k.1
    have hQ : ∀ k : Fin l, (Q k).card ≤ s_stage := fun k => card_stageQuerySet_le hnpos bp s_stage k.1
    obtain ⟨P, hP_card, hP_disj, hP_cov, hP_free⟩ :=
      stageAdaptivePartition hp_pos hdiv Q hQ hfeas
    have hm_lt : l * (m - 1) < n - n / p := numStages_mul_pred_threshold_lt hn4 hp hpn hhalf
    obtain ⟨k₀, hprob_ge⟩ :=
      stage_counting_pigeonhole hp bp hcorrect P hP_card hP_disj hP_cov hl_pos hT_cov hm_lt
    obtain ⟨free, hfree_inj, hfree_disj⟩ := hP_free k₀
    have hprob_le :=
      stage_freeParts_upper_bound (m := m) hnpos hp_pos bp hcorrect P hP_card hP_disj hP_cov
        k₀ free hfree_inj hfree_disj
    have hineq : (1 : ℚ) / (l : ℚ) ≤ (2 ^ S : ℚ) * (((n - m : Nat) : ℚ) / (n : ℚ)) ^ r :=
      le_trans hprob_ge hprob_le
    let q_step := (n - 1) / m
    have hq_ge2 : 2 ≤ q_step := by
      refine (Nat.le_div_iff_mul_le hm_ge).mpr ?_
      omega
    have hqm_lt_n : q_step * m < n := by
      have hle := Nat.mul_div_le (n - 1) m
      rw [Nat.mul_comm] at hle
      change q_step * m ≤ n - 1 at hle
      omega
    have hq1_m_ge_n : n ≤ (q_step + 1) * m := by
      have hlt : n - 1 < (q_step + 1) * m := by
        rw [Nat.add_mul, Nat.one_mul]
        change n - 1 < (n - 1) / m * m + m
        exact Nat.lt_div_mul_add hm_ge
      omega
    let k_bits := r / q_step
    by_cases hk0 : k_bits = 0
    · have hr_lt_q : r < q_step := by
        by_contra hge
        have hge' : 1 * q_step ≤ r := by simpa [Nat.one_mul] using Nat.le_of_not_lt hge
        have h1 : 1 ≤ k_bits := (Nat.le_div_iff_mul_le (by omega : 0 < q_step)).mpr hge'
        omega
      have h4rlp : n ≤ 4 * r * l * p := by
        have hr1_lp : n - s_stage < (r + 1) * (l * p) := by
          have hlt : n - s_stage < (l * p) * ((n - s_stage) / (l * p) + 1) :=
            Nat.lt_mul_div_succ (n - s_stage) (Nat.mul_pos hl_pos hp_pos)
          rw [Nat.mul_comm] at hlt
          exact hlt
        have hs_eq : n ≤ 2 * (n - s_stage) := by
          change n ≤ 2 * (n - stageLen n)
          unfold stageLen; omega
        have hr1_le : r + 1 ≤ 2 * r := by omega
        have hmul_lp : (r + 1) * (l * p) ≤ (2 * r) * (l * p) :=
          Nat.mul_le_mul_right (l * p) hr1_le
        have h2mul : 2 * ((r + 1) * (l * p)) ≤ 4 * r * l * p := by
          rw [show 4 * r * l * p = 2 * ((2 * r) * (l * p)) by ring]
          exact Nat.mul_le_mul_left 2 hmul_lp
        omega
      have hrm_lt_n : r * m < n := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hr_lt_q hm_ge)
        (le_of_lt hqm_lt_n)
      have hn_lt_8pl2 : n < 8 * p * l ^ 2 := by
        have hprod : n * n ≤ (4 * r * l * p) * (2 * l * m) := Nat.mul_le_mul h4rlp h2lm_ge
        have hrhs_eq : (4 * r * l * p) * (2 * l * m) = 8 * p * l ^ 2 * (r * m) := by ring
        have hlt : 8 * p * l ^ 2 * (r * m) < 8 * p * l ^ 2 * n :=
          Nat.mul_lt_mul_of_pos_left hrm_lt_n (by positivity)
        have hnn : n * n < (8 * p * l ^ 2) * n := by
          rw [hrhs_eq] at hprod
          exact lt_of_le_of_lt hprod hlt
        exact Nat.lt_of_mul_lt_mul_right hnn
      have hn3_lt : n ^ 3 < 72 * p * T ^ 2 := by
        have h1 : n ^ 3 < (8 * p * l ^ 2) * n ^ 2 := by
          calc
            n ^ 3 = n * n ^ 2 := by ring
            _ < (8 * p * l ^ 2) * n ^ 2 := Nat.mul_lt_mul_of_pos_right hn_lt_8pl2 (by positivity)
        have h2 : (l * n) ^ 2 ≤ (3 * T) ^ 2 := Nat.pow_le_pow_left hln_le_3T 2
        have h3 : (8 * p * l ^ 2) * n ^ 2 ≤ 8 * p * (3 * T) ^ 2 := by
          rw [show (8 * p * l ^ 2) * n ^ 2 = (8 * p) * (l * n) ^ 2 by ring]
          exact Nat.mul_le_mul_left (8 * p) h2
        calc
          n ^ 3 < (8 * p * l ^ 2) * n ^ 2 := h1
          _ ≤ 8 * p * (3 * T) ^ 2 := h3
          _ = 72 * p * T ^ 2 := by ring
      have h4_le : 4 ≤ S + Nat.clog 2 T + 2 := by omega
      have h64 : 72 * p * T ^ 2 ≤ 64 * p * T ^ 2 * (S + Nat.clog 2 T + 2) := by
        have h72_le : 72 * p * T ^ 2 ≤ 64 * p * T ^ 2 * 4 := by
          rw [show 64 * p * T ^ 2 * 4 = 256 * (p * T ^ 2) by ring,
            show 72 * p * T ^ 2 = 72 * (p * T ^ 2) by ring]
          exact Nat.mul_le_mul_right (p * T ^ 2) (by decide)
        exact le_trans h72_le (Nat.mul_le_mul_left _ h4_le)
      exact le_trans (le_of_lt hn3_lt) h64
    · have hk_pos : 1 ≤ k_bits := Nat.pos_of_ne_zero hk0
      have hq_le_r : q_step ≤ r := by
        by_contra hlt
        have h0 : k_bits = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_ge hlt)
        exact hk0 h0
      have hr2 : 2 ≤ r := le_trans hq_ge2 hq_le_r
      have h3rlp : n ≤ 3 * r * l * p := by
        have hr1_lp : n - s_stage < (r + 1) * (l * p) := by
          have hlt : n - s_stage < (l * p) * ((n - s_stage) / (l * p) + 1) :=
            Nat.lt_mul_div_succ (n - s_stage) (Nat.mul_pos hl_pos hp_pos)
          rw [Nat.mul_comm] at hlt
          exact hlt
        have hs_eq : n ≤ 2 * (n - s_stage) := by
          change n ≤ 2 * (n - stageLen n)
          unfold stageLen; omega
        have hr1_le : 2 * (r + 1) ≤ 3 * r := by omega
        have hmul_lp : 2 * ((r + 1) * (l * p)) ≤ 3 * r * l * p := by
          rw [show 2 * ((r + 1) * (l * p)) = (2 * (r + 1)) * (l * p) by ring,
            show 3 * r * l * p = (3 * r) * (l * p) by ring]
          exact Nat.mul_le_mul_right (l * p) hr1_le
        omega
      have hrm_lt : r * m < (k_bits + 1) * n := by
        have hr_lt : r < (k_bits + 1) * q_step := by
          have hlt := Nat.lt_mul_div_succ r (by omega : 0 < q_step)
          rw [Nat.mul_comm] at hlt
          exact hlt
        have h1 : r * m ≤ ((k_bits + 1) * q_step - 1) * m :=
          Nat.mul_le_mul_right m (Nat.le_pred_of_lt hr_lt)
        have h2 : ((k_bits + 1) * q_step - 1) * m < (k_bits + 1) * (q_step * m) := by
          have hpos_kq : 1 ≤ (k_bits + 1) * q_step := Nat.mul_pos (Nat.succ_pos _) (by omega)
          have hd : ((k_bits + 1) * q_step - 1) + 1 = (k_bits + 1) * q_step :=
            Nat.sub_add_cancel hpos_kq
          have h3 : ((k_bits + 1) * q_step - 1) * m + m = ((k_bits + 1) * q_step) * m := by
            rw [← Nat.succ_mul, Nat.succ_eq_add_one, hd]
          have h4 : (k_bits + 1) * (q_step * m) = ((k_bits + 1) * q_step) * m := by ring
          omega
        have h3 : (k_bits + 1) * (q_step * m) < (k_bits + 1) * n :=
          Nat.mul_lt_mul_of_pos_left hqm_lt_n (Nat.succ_pos k_bits)
        omega
      have hn_lt_6pl2 : n < 6 * p * l ^ 2 * (k_bits + 1) := by
        have hprod : n * n ≤ (3 * r * l * p) * (2 * l * m) := Nat.mul_le_mul h3rlp h2lm_ge
        have hrhs_eq : (3 * r * l * p) * (2 * l * m) = 6 * p * l ^ 2 * (r * m) := by ring
        have hlt : 6 * p * l ^ 2 * (r * m) < 6 * p * l ^ 2 * ((k_bits + 1) * n) :=
          Nat.mul_lt_mul_of_pos_left hrm_lt (by positivity)
        have hnn : n * n < (6 * p * l ^ 2 * (k_bits + 1)) * n := by
          rw [hrhs_eq] at hprod
          have heq2 : 6 * p * l ^ 2 * ((k_bits + 1) * n) = (6 * p * l ^ 2 * (k_bits + 1)) * n := by
            ring
          rw [heq2] at hlt
          exact lt_of_le_of_lt hprod hlt
        exact Nat.lt_of_mul_lt_mul_right hnn
      have hnm_pos : (0 : ℚ) < ((n - m : Nat) : ℚ) := by exact_mod_cast (by omega : 0 < n - m)
      have hn_q_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hnpos
      have hl_q_pos : (0 : ℚ) < (l : ℚ) := by exact_mod_cast hl_pos
      have hratio_step : (2 : ℚ) ≤ ((n : ℚ) / ((n - m : Nat) : ℚ)) ^ q_step := by
        have hsplit : (n : ℚ) / ((n - m : Nat) : ℚ) = 1 + (m : ℚ) / ((n - m : Nat) : ℚ) := by
          have hnm_sub : ((n - m : Nat) : ℚ) = (n : ℚ) - (m : ℚ) := by
            rw [Nat.cast_sub (by omega : m ≤ n)]
          rw [hnm_sub]
          field_simp [show (n : ℚ) - (m : ℚ) ≠ 0 by rw [← hnm_sub]; exact ne_of_gt hnm_pos]
          ring
        rw [hsplit]
        have hbern := rat_bernoulli (x := (m : ℚ) / ((n - m : Nat) : ℚ)) (by positivity) q_step
        have hqm_ge : ((n - m : Nat) : ℚ) ≤ (q_step : ℚ) * (m : ℚ) := by
          have hq_exp : (q_step + 1) * m = q_step * m + m := by ring
          have hnat : n - m ≤ q_step * m := by omega
          exact_mod_cast hnat
        have h1_le : (1 : ℚ) ≤ (q_step : ℚ) * ((m : ℚ) / ((n - m : Nat) : ℚ)) := by
          rw [show (q_step : ℚ) * ((m : ℚ) / ((n - m : Nat) : ℚ)) =
              ((q_step : ℚ) * (m : ℚ)) / ((n - m : Nat) : ℚ) by ring,
            one_le_div hnm_pos]
          exact hqm_ge
        linarith
      have hpow_r_le : (2 : ℚ) ^ k_bits ≤ ((n : ℚ) / ((n - m : Nat) : ℚ)) ^ r := by
        have hkqr : k_bits * q_step ≤ r := Nat.div_mul_le_self r q_step
        have h1 : (2 : ℚ) ^ k_bits ≤ (((n : ℚ) / ((n - m : Nat) : ℚ)) ^ q_step) ^ k_bits :=
          pow_le_pow_left₀ (by norm_num) hratio_step k_bits
        have h2 : (((n : ℚ) / ((n - m : Nat) : ℚ)) ^ q_step) ^ k_bits =
            ((n : ℚ) / ((n - m : Nat) : ℚ)) ^ (q_step * k_bits) := by rw [← pow_mul]
        have h3 : (1 : ℚ) ≤ (n : ℚ) / ((n - m : Nat) : ℚ) := by
          rw [one_le_div hnm_pos]
          exact_mod_cast Nat.sub_le n m
        have h4 : ((n : ℚ) / ((n - m : Nat) : ℚ)) ^ (q_step * k_bits) ≤
            ((n : ℚ) / ((n - m : Nat) : ℚ)) ^ r :=
          pow_le_pow_right₀ h3 (by rw [Nat.mul_comm]; exact hkqr)
        exact le_trans (by rw [← h2]; exact h1) h4
      have hinv_ineq : ((n : ℚ) / ((n - m : Nat) : ℚ)) ^ r ≤ (l : ℚ) * (2 : ℚ) ^ S := by
        have hpos_frac : (0 : ℚ) < (((n - m : Nat) : ℚ) / (n : ℚ)) ^ r := by positivity
        have hinv_eq : ((n : ℚ) / ((n - m : Nat) : ℚ)) ^ r =
            ((((n - m : Nat) : ℚ) / (n : ℚ)) ^ r)⁻¹ := by
          rw [← inv_div ((n - m : Nat) : ℚ) (n : ℚ), inv_pow]
        rw [hinv_eq]
        have hmul1 : (1 : ℚ) ≤ (l : ℚ) * (2 : ℚ) ^ S * (((n - m : Nat) : ℚ) / (n : ℚ)) ^ r := by
          calc
            (1 : ℚ) = (l : ℚ) * ((1 : ℚ) / (l : ℚ)) := by
                  rw [mul_one_div_cancel (ne_of_gt hl_q_pos)]
            _ ≤ (l : ℚ) * ((2 ^ S : ℚ) * (((n - m : Nat) : ℚ) / (n : ℚ)) ^ r) :=
                  mul_le_mul_of_nonneg_left hineq (le_of_lt hl_q_pos)
            _ = (l : ℚ) * (2 : ℚ) ^ S * (((n - m : Nat) : ℚ) / (n : ℚ)) ^ r := by ring
        have hmul2 : (1 : ℚ) * ((((n - m : Nat) : ℚ) / (n : ℚ)) ^ r)⁻¹ ≤
            ((l : ℚ) * (2 : ℚ) ^ S * (((n - m : Nat) : ℚ) / (n : ℚ)) ^ r) *
              ((((n - m : Nat) : ℚ) / (n : ℚ)) ^ r)⁻¹ :=
          mul_le_mul_of_nonneg_right hmul1 (by positivity)
        rwa [one_mul, mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos_frac), mul_one] at hmul2
      have h2k_le : (2 : ℚ) ^ k_bits ≤ (2 : ℚ) ^ (Nat.clog 2 l + S) := by
        have hl_clog : (l : ℚ) ≤ (2 : ℚ) ^ Nat.clog 2 l := by
          exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) l
        have hpow_add : (2 : ℚ) ^ Nat.clog 2 l * (2 : ℚ) ^ S = (2 : ℚ) ^ (Nat.clog 2 l + S) := by
          rw [pow_add]
        calc
          (2 : ℚ) ^ k_bits ≤ (l : ℚ) * (2 : ℚ) ^ S := le_trans hpow_r_le hinv_ineq
          _ ≤ (2 : ℚ) ^ Nat.clog 2 l * (2 : ℚ) ^ S :=
                mul_le_mul_of_nonneg_right hl_clog (by positivity)
          _ = (2 : ℚ) ^ (Nat.clog 2 l + S) := hpow_add
      have hnat_pow : 2 ^ k_bits ≤ 2 ^ (Nat.clog 2 l + S) := by exact_mod_cast h2k_le
      have hk_le_clog : k_bits ≤ Nat.clog 2 l + S :=
        (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hnat_pow
      have hl_le_T : l ≤ T := by
        have h4l : 4 * l ≤ l * n := by
          calc
            4 * l = l * 4 := by ring
            _ ≤ l * n := Nat.mul_le_mul_left l hn4
        omega
      have hclog_le : Nat.clog 2 l ≤ Nat.clog 2 T := Nat.clog_mono_right 2 hl_le_T
      have hk_le_bound : k_bits ≤ S + Nat.clog 2 T := by omega
      have hn3_lt : n ^ 3 < 54 * p * T ^ 2 * (k_bits + 1) := by
        have h1 : n ^ 3 < (6 * p * l ^ 2 * (k_bits + 1)) * n ^ 2 := by
          calc
            n ^ 3 = n * n ^ 2 := by ring
            _ < (6 * p * l ^ 2 * (k_bits + 1)) * n ^ 2 :=
                  Nat.mul_lt_mul_of_pos_right hn_lt_6pl2 (by positivity)
        have h2 : (l * n) ^ 2 ≤ (3 * T) ^ 2 := Nat.pow_le_pow_left hln_le_3T 2
        have h3 : (6 * p * l ^ 2 * (k_bits + 1)) * n ^ 2 ≤
            6 * p * (k_bits + 1) * (3 * T) ^ 2 := by
          rw [show (6 * p * l ^ 2 * (k_bits + 1)) * n ^ 2 =
              (6 * p * (k_bits + 1)) * (l * n) ^ 2 by ring]
          exact Nat.mul_le_mul_left _ h2
        calc
          n ^ 3 < (6 * p * l ^ 2 * (k_bits + 1)) * n ^ 2 := h1
          _ ≤ 6 * p * (k_bits + 1) * (3 * T) ^ 2 := h3
          _ = 54 * p * T ^ 2 * (k_bits + 1) := by ring
      have hk1_le : k_bits + 1 ≤ S + Nat.clog 2 T + 2 := by omega
      have h64 : 54 * p * T ^ 2 * (k_bits + 1) ≤
          64 * p * T ^ 2 * (S + Nat.clog 2 T + 2) := by
        calc
          54 * p * T ^ 2 * (k_bits + 1)
              ≤ 54 * p * T ^ 2 * (S + Nat.clog 2 T + 2) := Nat.mul_le_mul_left _ hk1_le
          _ ≤ 64 * p * T ^ 2 * (S + Nat.clog 2 T + 2) := by
                refine Nat.mul_le_mul_right _ ?_
                rw [show 64 * p * T ^ 2 = 64 * (p * T ^ 2) by ring,
                  show 54 * p * T ^ 2 = 54 * (p * T ^ 2) by ring]
                exact Nat.mul_le_mul_right (p * T ^ 2) (by decide)
      exact le_trans (le_of_lt hn3_lt) h64

/-- **Yu–Zhan `Theorem 2` Randomized vs. Deterministic Time-Space Tradeoff Separation
(`theorem2_noe_rand_vs_det_separation`):**
For every prime `p ≥ 97` (`n = p ^ 2`):
1. (**Randomized Upper Bound:**) There exists a `1`-way `RandObliviousMultiOutBP` solving
   `(n, p)-NOE` with space `S_rand ≤ 8 * Nat.clog 2 n`, time `T_rand ≤ 13 * n * (Nat.clog 2 n + 1)`,
   and error probability `≤ 2 / n` on every input `X : Fin n → Fin n`.
2. (**Deterministic Lower Bound:**) Every deterministic `ObliviousMultiOutBP` solving `(n, p)-NOE`
   requires `p ^ 5 ≤ 64 * T_det ^ 2 * (S_det + Nat.clog 2 T_det + 2)` (equivalently
   `n ^ 3 ≤ 64 * p * T_det ^ 2 * (S_det + Nat.clog 2 T_det + 2)`, forcing polynomial overhead
   `T_det = Ω(n^(5/4) / sqrt(log n))` at `O(log n)` space against `O(n log n)` randomized time). -/
theorem theorem2_noe_rand_vs_det_separation {p : Nat} (hp : Nat.Prime p) (hp97 : 97 ≤ p) :
    (∃ (T_rand S_rand : Nat)
      (rbp : RandObliviousMultiOutBP (p ^ 2) (Fin (p ^ 2)) (Fin (p ^ 2)) T_rand S_rand),
      S_rand ≤ 8 * Nat.clog 2 (p ^ 2) ∧
      T_rand ≤ 13 * p ^ 2 * (Nat.clog 2 (p ^ 2) + 1) ∧
      ∀ X : Fin (p ^ 2) → Fin (p ^ 2),
        rbp.errProb X (noeSet (p ^ 2) p X) ≤ 2 / ((p ^ 2 : Nat) : ℚ)) ∧
    (∀ {T_det S_det : Nat}
      (bp : ObliviousMultiOutBP (p ^ 2) (Fin (p ^ 2)) (Fin (p ^ 2)) T_det S_det),
      (∀ X : Fin (p ^ 2) → Fin (p ^ 2), bp.eval X = noeSet (p ^ 2) p X) →
      p ^ 5 ≤ 64 * T_det ^ 2 * (S_det + Nat.clog 2 T_det + 2)) := by
  refine ⟨noe_randomized_upper_bound_square hp hp97, ?_⟩
  intro T_det S_det bp hcorrect
  have hp2 : 2 ≤ p := hp.two_le
  have hpn : p ≤ p ^ 2 / 2 := by
    have hmul : p * 2 ≤ p ^ 2 := by nlinarith
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hmul
  have hdiv : p ∣ p ^ 2 := ⟨p, by ring⟩
  have hlb := lemma7_det_obp_lower_bound hp2 hpn hdiv bp hcorrect
  have hpow6 : p ^ 6 = (p ^ 2) ^ 3 := by ring
  have hmul_le : p * p ^ 5 ≤ p * (64 * T_det ^ 2 * (S_det + Nat.clog 2 T_det + 2)) := by
    calc
      p * p ^ 5 = (p ^ 2) ^ 3 := by rw [← hpow6]; ring
      _ ≤ 64 * p * T_det ^ 2 * (S_det + Nat.clog 2 T_det + 2) := hlb
      _ = p * (64 * T_det ^ 2 * (S_det + Nat.clog 2 T_det + 2)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul_le hp.pos

end Lemma7AndTheorem2

/-! ## Section 5: Classical & Bounded-Arithmetic Barrier Bridges & Incompleteness Capstone -/

section ClassicalAndBoundedArithBarrierBridges

/-- **Peano-Free Complexity Barriers & Yu–Zhan `Theorem 2` Unified Bridge
(`yz24_classical_and_bounded_arith_barriers`):**
Carries **zero** `Consistent Peano` hypothesis while uniting:
1. **Yu–Zhan `Theorem 2` (`theorem2_noe_rand_vs_det_separation`):** for every prime `p ≥ 97` and
   `n = p ^ 2`, randomized `1`-way oblivious `O(log n)`-space / `O(n log n)`-time computation of
   `(n, p)-NOE` vs. deterministic `OBP` tradeoff `p ^ 5 ≤ 64 * T ^ 2 * (S + Nat.clog 2 T + 2)`;
2. **Baker–Gill–Solovay Uniform Relativization Obstruction** (`AlgebrizationBarrier`);
3. **Aaronson–Wigderson Degree-`n` Algebrization Barrier** (`AlgebrizationBarrier`);
4. **Razborov–Rudich Natural-Proofs Barrier** (`NaturalProofsBarrier`);
5. **Bounded-Arithmetic Witnessing Separation (`V⁰ ⊬ Parity` vs. `VTC⁰ ⊢ Parity`)**
   (`PichVTC0AndVNC1Unprovability`). -/
theorem yz24_classical_and_bounded_arith_barriers :
    -- (1) Yu–Zhan `Theorem 2` randomized vs. deterministic OBP separation (`p ≥ 97`, `n = p ^ 2`):
    (∀ {p : Nat}, Nat.Prime p → 97 ≤ p →
      (∃ (T_rand S_rand : Nat)
        (rbp : RandObliviousMultiOutBP (p ^ 2) (Fin (p ^ 2)) (Fin (p ^ 2)) T_rand S_rand),
        S_rand ≤ 8 * Nat.clog 2 (p ^ 2) ∧
        T_rand ≤ 13 * p ^ 2 * (Nat.clog 2 (p ^ 2) + 1) ∧
        ∀ X : Fin (p ^ 2) → Fin (p ^ 2),
          rbp.errProb X (noeSet (p ^ 2) p X) ≤ 2 / ((p ^ 2 : Nat) : ℚ)) ∧
      (∀ {T_det S_det : Nat}
        (bp : ObliviousMultiOutBP (p ^ 2) (Fin (p ^ 2)) (Fin (p ^ 2)) T_det S_det),
        (∀ X : Fin (p ^ 2) → Fin (p ^ 2), bp.eval X = noeSet (p ^ 2) p X) →
        p ^ 5 ≤ 64 * T_det ^ 2 * (S_det + Nat.clog 2 T_det + 2))) ∧
    -- (2) Baker–Gill–Solovay uniform relativizing solver impossibility:
    (¬ ∃ e : Nat, ∀ A : PNP.HeytingRefutationLattice.Word → Bool,
      (∀ L : PNP.HeytingRefutationLattice.Word → Bool,
        PNP.OracleComplexityClasses.InNPA A L → PNP.OracleComplexityClasses.InPA A L) →
      ∃ c k : Nat, ∀ x : PNP.HeytingRefutationLattice.Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.OracleCircuit.Sat A x)) ∧
    -- (3) Aaronson–Wigderson degree-`n` algebrizing polynomial wall:
    (∀ {p n : Nat}, 2 ≤ p → ∀ (P : PNP.AlgebrizationBarrier.PolyTower p n),
      ((∀ b, P.eval (PNP.AlgebrizationBarrier.boolVec p b) =
          PNP.AlgebrizationBarrier.boolToZMod p (PNP.AlgebrizationBarrier.andBool b)) ∨
       (∀ b, P.eval (PNP.AlgebrizationBarrier.boolVec p b) =
          PNP.AlgebrizationBarrier.boolToZMod p (PNP.AlgebrizationBarrier.orBool b))) →
      n ≤ P.totalDeg) ∧
    -- (4) Razborov–Rudich natural-proofs barrier:
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
           PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
           PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    -- (5) `V⁰` vs. `VTC⁰` unconditional witnessing separation:
    (IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) :=
  ⟨fun hp hp97 => theorem2_noe_rand_vs_det_separation hp hp97,
   PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.2.2,
   PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np.2.2.2,
   fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
   ⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2,
    PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1⟩⟩

/-- **Isolated Peano Incompleteness Capstone (`yz24_peano_incompleteness_capstone`):**
The sole theorem in this module carrying `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`,
bridging `lemma7_det_obp_lower_bound` and `yz24_classical_and_bounded_arith_barriers` with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
`PNP.Incompleteness.classical_existence_without_certified_instance`. -/
theorem yz24_peano_incompleteness_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {n p T S : Nat}, 2 ≤ p → p ≤ n / 2 → p ∣ n →
      ∀ bp : ObliviousMultiOutBP n (Fin n) (Fin n) T S,
      (∀ X : Fin n → Fin n, bp.eval X = noeSet n p X) →
      n ^ 3 ≤ 64 * p * T ^ 2 * (S + Nat.clog 2 T + 2)) ∧
    (¬ ∃ e : Nat, ∀ A : PNP.HeytingRefutationLattice.Word → Bool,
      (∀ L : PNP.HeytingRefutationLattice.Word → Bool,
        PNP.OracleComplexityClasses.InNPA A L → PNP.OracleComplexityClasses.InPA A L) →
      ∃ c k : Nat, ∀ x : PNP.HeytingRefutationLattice.Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.OracleCircuit.Sat A x)) ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬
      PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
    ((FFL.FirstOrder.Arithmetic.Peano ⊢ PNP.Incompleteness.existential) ∧
      ∀ n : Nat, FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.Incompleteness.instanceAt n) :=
  ⟨fun hp hpn hdiv bp hcorrect => lemma7_det_obp_lower_bound hp hpn hdiv bp hcorrect,
   yz24_classical_and_bounded_arith_barriers.2.1,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2,
   PNP.Incompleteness.classical_existence_without_certified_instance⟩

end ClassicalAndBoundedArithBarrierBridges

end PNP.YZ24DeterministicOBPTradeoffTheorem
